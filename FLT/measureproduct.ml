(* ========================================================================= *)
(* Product measures.                                                         *)
(*                                                                           *)
(* For m1:A measure_space and m2:B measure_space (FLT/measurespace.ml):      *)
(* prod_measure m1 m2 as the Caratheodory measure of the covering sums by    *)
(* measurable rectangles, the measure of a rectangle, the monotone           *)
(* convergence theorem with almost-everywhere hypotheses, sections of sets   *)
(* of finite product measure (the Tonelli property), Fubini's theorem        *)
(* PROD_FUBINI for real functions integrable on the product (no              *)
(* sigma-finiteness needed), the Tonelli converse PROD_TONELLI for           *)
(* sigma-finite factors, and the vector-valued Fubini theorem.               *)
(* Products of sigma-finite measures are sigma-finite (PROD_SIGMA_FINITE),   *)
(* Lebesgue measure is sigma-finite (LEBESGUE_MEASURE_SIGMA_FINITE).         *)
(* Fubini in the other order (PROD_FUBINI_VECTOR_SWAP, from                  *)
(* PROD_MEASURE_SWAP) and the reversal of a triple iterated integral over    *)
(* prod_measure m1 (prod_measure m2 m3) (PROD_FUBINI_TRIPLE_COMM),           *)
(* neither needing sigma-finiteness.                                         *)
(* The iterated integral of the sum of a series of functions                 *)
(* integrable on prod_measure m1 m2 with summable integral norms is the sum  *)
(* of the iterated integrals (PROD_FUBINI_SERIES),                           *)
(* again with no sigma-finiteness.                                           *)
(* For a sigma-finite m, a function on prod_measure m m that is              *)
(* integrable on every s n CROSS s n (s increasing and measurable with a     *)
(* null complement) and has zero integrals over all measurable rectangles    *)
(* inside them is zero almost everywhere (PROD_AE_ZERO_RECTANGLE_INTEGRALS). *)
(* ========================================================================= *)
(* Pruned for this repository: 69 of the 73 theorems of this file are kept.  *)

needs "FLT/measureintegral.ml";;

(* ------------------------------------------------------------------------- *)
(* Covering sums by rectangles, the Caratheodory description of              *)
(* prod_measure; rectangles are measurable.                                  *)
(* ------------------------------------------------------------------------- *)

let MEASURE_VALUE_SPLIT = prove
 (`!m (a:A->bool) s.
        a IN measure_finite m /\ s IN measure_sets m
        ==> measure_value m a =
            measure_value m (a INTER s) + measure_value m (a DIFF s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `(a:A->bool) INTER s`;
                 `(a:A->bool) DIFF s`] MEASURE_VALUE_DISJOINT_UNION) THEN
  ASM_SIMP_TAC[MEASURE_FINITE_INTER; MEASURE_FINITE_DIFF] THEN
  ANTS_TAC THENL [SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN SET_TAC[]);;

let REAL_SUMS_DOMINATED = prove
 (`!(f:num->real) g l.
        (!n. &0 <= f n /\ f n <= g n) /\ (g real_sums l) (from 0)
        ==> ?k. (f real_sums k) (from 0) /\ k <= l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `real_summable (from 0) (f:num->real)` MP_TAC THENL
   [MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN EXISTS_TAC `g:num->real` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[REAL_SUMS_SUMMABLE]; ALL_TAC] THEN
    EXISTS_TAC `0` THEN
    ASM_SIMP_TAC[REAL_ARITH `!x:real. &0 <= x ==> abs x = x`];
    REWRITE_TAC[GSYM REAL_SUMS_INFSUM] THEN DISCH_TAC THEN
    EXISTS_TAC `real_infsum (from 0) (f:num->real)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_SERIES_LE THEN
    MAP_EVERY EXISTS_TAC [`f:num->real`; `g:num->real`; `from 0`] THEN
    ASM_REWRITE_TAC[]]);;

let PROD_COSTS_POS = prove
 (`!(m1:A measure_space) (m2:B measure_space) z.
        z IN {z | ?s t. s IN measure_finite (m1:A measure_space) /\ t IN
          measure_finite (m2:B measure_space) /\ z = (s CROSS t,measure_value
            m1 s * measure_value m2 t)} ==> &0 <= SND z`,
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[SND] THEN SIMP_TAC[REAL_LE_MUL; MEASURE_VALUE_POS]);;

let PROD_COVERING_SUMS = prove
 (`!(m1:A measure_space) (m2:B measure_space) e.
        covering_sums {z | ?s t. s IN measure_finite (m1:A measure_space) /\ t
          IN measure_finite (m2:B measure_space) /\ z = (s CROSS
            t,measure_value m1 s * measure_value m2 t)} (e) =
        {r | ?a b. (!n. a n IN measure_finite m1 /\ b n IN measure_finite m2) /\
                   e SUBSET UNIONS {a n CROSS b n | n IN (:num)} /\
                   ((\n. measure_value m1 (a n) * measure_value m2 (b n))
                    real_sums r) (from 0)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[covering_sums; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `r:real` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:num->(A#B->bool)#real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!n. ?s t. s IN measure_finite (m1:A measure_space) /\
                t IN measure_finite (m2:B measure_space) /\
                (c:num->(A#B->bool)#real) n =
                (s CROSS t,measure_value m1 s * measure_value m2 t)`
    MP_TAC THENL
     [GEN_TAC THEN FIRST_X_ASSUM(DISJ_CASES_TAC o SPEC `n:num`) THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MAP_EVERY EXISTS_TAC [`{}:A->bool`; `{}:B->bool`] THEN
        ASM_REWRITE_TAC[CROSS_EMPTY; MEASURE_VALUE_EMPTY; REAL_MUL_LZERO;
                        MEASURE_FINITE_EMPTY]];
      ALL_TAC] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool`
     (X_CHOOSE_THEN `b:num->B->bool` ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `c = (\n. ((a:num->A->bool) n CROSS (b:num->B->bool) n,
                measure_value (m1:A measure_space) (a n) *
                measure_value (m2:B measure_space) (b n)))`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`a:num->A->bool`; `b:num->B->bool`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool`
     (X_CHOOSE_THEN `b:num->B->bool` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC
     `\n. ((a:num->A->bool) n CROSS (b:num->B->bool) n,
           measure_value (m1:A measure_space) (a n) *
           measure_value (m2:B measure_space) (b n))` THEN
    ASM_REWRITE_TAC[FST; SND] THEN GEN_TAC THEN DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`(a:num->A->bool) n`; `(b:num->B->bool) n`] THEN
    ASM_REWRITE_TAC[]]);;

let PROD_COVERING_INF_POS = prove
 (`!(m1:A measure_space) (m2:B measure_space) e.
        ~(covering_sums {z | ?s t. s IN measure_finite (m1:A measure_space) /\
          t IN measure_finite (m2:B measure_space) /\ z = (s CROSS
            t,measure_value m1 s * measure_value m2 t)} (e) = {}) ==> &0 <=
              inf(covering_sums {z | ?s t. s IN measure_finite (m1:A
                measure_space) /\ t IN measure_finite (m2:B measure_space) /\ z
                  = (s CROSS t,measure_value m1 s * measure_value m2 t)} (e))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COVERING_INF_POS THEN
  ASM_REWRITE_TAC[PROD_COSTS_POS]);;

let PROD_COVERING_RECT = prove
 (`!(m1:A measure_space) (m2:B measure_space) s t e.
        s IN measure_finite m1 /\ t IN measure_finite m2 /\ e SUBSET s CROSS t
        ==> ~(covering_sums {z | ?s t. s IN measure_finite (m1:A measure_space)
          /\ t IN measure_finite (m2:B measure_space) /\ z = (s CROSS
            t,measure_value m1 s * measure_value m2 t)} (e) = {}) /\
            inf(covering_sums {z | ?s t. s IN measure_finite (m1:A
              measure_space) /\ t IN measure_finite (m2:B measure_space) /\ z =
                (s CROSS t,measure_value m1 s * measure_value m2 t)} (e)) <=
                  measure_value m1 s * measure_value m2 t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_value (m1:A measure_space) s * measure_value (m2:B measure_space) t
    IN covering_sums {z | ?s t. s IN measure_finite (m1:A measure_space) /\ t
      IN measure_finite (m2:B measure_space) /\ z = (s CROSS t,measure_value m1
        s * measure_value m2 t)} (e)`
  ASSUME_TAC THENL
   [REWRITE_TAC[PROD_COVERING_SUMS; IN_ELIM_THM] THEN
    EXISTS_TAC `\n:num. if n = 0 then s else {}:A->bool` THEN
    EXISTS_TAC `\n:num. if n = 0 then t else {}:B->bool` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[MEASURE_FINITE_EMPTY];
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `(s:A->bool) CROSS (t:B->bool)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE `(x:A#B->bool) IN u ==> x SUBSET UNIONS u`) THEN
      REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN EXISTS_TAC `0` THEN
      REWRITE_TAC[];
      MP_TAC(ISPECL [`measure_value (m1:A measure_space) s *
                      measure_value (m2:B measure_space) t`; `&0:real`]
        REAL_SUMS_PAIR_SEQ) THEN
      REWRITE_TAC[REAL_ADD_RID; COND_ID] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[MEASURE_VALUE_EMPTY; REAL_MUL_LZERO]];
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC COVERING_INF_LE THEN ASM_REWRITE_TAC[PROD_COSTS_POS]]);;

let PROD_MEASURE_CARA = prove
 (`!(m1:A measure_space) (m2:B measure_space).
        measure_carrier(prod_measure m1 m2) = measure_carrier (m1:A
          measure_space) CROSS measure_carrier (m2:B measure_space) /\
        (!s. s IN measure_sets(prod_measure m1 m2) <=>
             s SUBSET measure_carrier (m1:A measure_space) CROSS
               measure_carrier (m2:B measure_space) /\
             !e. e SUBSET measure_carrier (m1:A measure_space) CROSS
               measure_carrier (m2:B measure_space) /\ ~(covering_sums {z | ?s
                 t. s IN measure_finite (m1:A measure_space) /\ t IN
                   measure_finite (m2:B measure_space) /\ z = (s CROSS
                     t,measure_value m1 s * measure_value m2 t)} (e) = {})
                 ==> inf(covering_sums {z | ?s t. s IN measure_finite (m1:A
                   measure_space) /\ t IN measure_finite (m2:B measure_space)
                     /\ z = (s CROSS t,measure_value m1 s * measure_value m2
                       t)} (e INTER s)) + inf(covering_sums {z | ?s t. s IN
                         measure_finite (m1:A measure_space) /\ t IN
                           measure_finite (m2:B measure_space) /\ z = (s CROSS
                             t,measure_value m1 s * measure_value m2 t)} (e
                               DIFF s)) <= inf(covering_sums {z | ?s t. s IN
                                 measure_finite (m1:A measure_space) /\ t IN
                                   measure_finite (m2:B measure_space) /\ z =
                                     (s CROSS t,measure_value m1 s *
                                       measure_value m2 t)} (e))) /\
        (!s. s IN measure_finite(prod_measure m1 m2) <=>
             s IN measure_sets(prod_measure m1 m2) /\ ~(covering_sums {z | ?s
               t. s IN measure_finite (m1:A measure_space) /\ t IN
                 measure_finite (m2:B measure_space) /\ z = (s CROSS
                   t,measure_value m1 s * measure_value m2 t)} (s) = {})) /\
        (!s. s IN measure_finite(prod_measure m1 m2)
             ==> measure_value(prod_measure m1 m2) s = inf(covering_sums {z |
               ?s t. s IN measure_finite (m1:A measure_space) /\ t IN
                 measure_finite (m2:B measure_space) /\ z = (s CROSS
                   t,measure_value m1 s * measure_value m2 t)} (s)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `measure_carrier (m1:A measure_space) CROSS measure_carrier (m2:B
    measure_space)` (MATCH_MP CARATHEODORY_MEASURE
    (SPECL [`m1:A measure_space`; `m2:B measure_space`] PROD_COSTS_POS))) THEN
  REWRITE_TAC[GSYM prod_measure] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [measure_carrier] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[UNIONS_SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC(SET_RULE `(u:A#B->bool) IN s ==> u SUBSET UNIONS s`) THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[SET_RULE
     `(e:A#B->bool) SUBSET u ==> e INTER u = e /\ e DIFF u = {}`] THEN
    REWRITE_TAC[MATCH_MP COVERING_INF_EMPTY
     (SPECL [`m1:A measure_space`; `m2:B measure_space`] PROD_COSTS_POS)] THEN
    REWRITE_TAC[REAL_ADD_RID; REAL_LE_REFL]]);;

let PROD_RECTANGLE_SETS = prove
 (`!(m1:A measure_space) (m2:B measure_space) s t.
        s IN measure_finite m1 /\ t IN measure_finite m2
        ==> s CROSS t IN measure_sets(prod_measure m1 m2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PROD_MEASURE_CARA] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CROSS_MONO THEN ASM_SIMP_TAC[MEASURE_FINITE_SUBSET_CARRIER];
    ALL_TAC] THEN
  X_GEN_TAC `e:A#B->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_INF THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `r:real` THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[PROD_COVERING_SUMS; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool`
   (X_CHOOSE_THEN `b:num->B->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `s IN measure_sets (m1:A measure_space) /\
                t IN measure_sets (m2:B measure_space)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. &0 <= measure_value (m1:A measure_space) ((a:num->A->bool)
    n INTER s) * measure_value (m2:B measure_space) ((b:num->B->bool) n INTER
      t) /\ &0 <= measure_value (m1:A measure_space) ((a:num->A->bool) n DIFF
        s) * measure_value (m2:B measure_space) ((b:num->B->bool) n) +
          measure_value (m1:A measure_space) ((a:num->A->bool) n INTER s) *
            measure_value (m2:B measure_space) ((b:num->B->bool) n DIFF t) /\
              measure_value (m1:A measure_space) ((a:num->A->bool) n INTER s) *
                measure_value (m2:B measure_space) ((b:num->B->bool) n INTER t)
                  + measure_value (m1:A measure_space) ((a:num->A->bool) n DIFF
                    s) * measure_value (m2:B measure_space) ((b:num->B->bool)
                      n) + measure_value (m1:A measure_space) ((a:num->A->bool)
                        n INTER s) * measure_value (m2:B measure_space)
                          ((b:num->B->bool) n DIFF t) = measure_value (m1:A
                            measure_space) ((a:num->A->bool) n) * measure_value
                              (m2:B measure_space) ((b:num->B->bool) n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN SIMP_TAC[REAL_LE_MUL; REAL_LE_ADD; MEASURE_VALUE_POS] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `(a:num->A->bool) n`; `s:A->bool`]
      MEASURE_VALUE_SPLIT) THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `(b:num->B->bool) n`; `t:B->bool`]
      MEASURE_VALUE_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?xs ys. ((\n. measure_value (m1:A measure_space) ((a:num->A->bool) n INTER
     s) * measure_value (m2:B measure_space) ((b:num->B->bool) n INTER t))
       real_sums xs) (from 0) /\
            ((\n. measure_value (m1:A measure_space) ((a:num->A->bool) n DIFF
              s) * measure_value (m2:B measure_space) ((b:num->B->bool) n) +
                measure_value (m1:A measure_space) ((a:num->A->bool) n INTER s)
                  * measure_value (m2:B measure_space) ((b:num->B->bool) n DIFF
                    t)) real_sums ys) (from 0) /\ xs + ys = r`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `!n. measure_value (m1:A measure_space) ((a:num->A->bool) n
     INTER s) * measure_value (m2:B measure_space) ((b:num->B->bool) n INTER t)
       <= measure_value (m1:A measure_space) ((a:num->A->bool) n) *
         measure_value (m2:B measure_space) ((b:num->B->bool) n) /\
           measure_value (m1:A measure_space) ((a:num->A->bool) n DIFF s) *
             measure_value (m2:B measure_space) ((b:num->B->bool) n) +
               measure_value (m1:A measure_space) ((a:num->A->bool) n INTER s)
                 * measure_value (m2:B measure_space) ((b:num->B->bool) n DIFF
                   t) <= measure_value (m1:A measure_space) ((a:num->A->bool)
                     n) * measure_value (m2:B measure_space) ((b:num->B->bool)
                       n)` ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `n:num`) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\n:num. measure_value (m1:A measure_space)
      ((a:num->A->bool) n INTER s) * measure_value (m2:B measure_space)
        ((b:num->B->bool) n INTER t)`; `\n:num. measure_value (m1:A
          measure_space) ((a:num->A->bool) n) * measure_value (m2:B
            measure_space) ((b:num->B->bool) n)`; `r:real`]
      REAL_SUMS_DOMINATED) THEN
    MP_TAC(ISPECL [`\n:num. measure_value (m1:A measure_space)
      ((a:num->A->bool) n DIFF s) * measure_value (m2:B measure_space)
        ((b:num->B->bool) n) + measure_value (m1:A measure_space)
          ((a:num->A->bool) n INTER s) * measure_value (m2:B measure_space)
            ((b:num->B->bool) n DIFF t)`; `\n:num. measure_value (m1:A
              measure_space) ((a:num->A->bool) n) * measure_value (m2:B
                measure_space) ((b:num->B->bool) n)`; `r:real`]
      REAL_SUMS_DOMINATED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ys:real` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `xs:real` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`xs:real`; `ys:real`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_SERIES_UNIQUE THEN
    EXISTS_TAC `\n:num. measure_value (m1:A measure_space) ((a:num->A->bool) n)
      * measure_value (m2:B measure_space) ((b:num->B->bool) n)` THEN
        EXISTS_TAC `from 0` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\n:num. measure_value (m1:A measure_space) ((a:num->A->bool)
      n) * measure_value (m2:B measure_space) ((b:num->B->bool) n)) = (\n.
        measure_value (m1:A measure_space) ((a:num->A->bool) n INTER s) *
          measure_value (m2:B measure_space) ((b:num->B->bool) n INTER t) +
            measure_value (m1:A measure_space) ((a:num->A->bool) n DIFF s) *
              measure_value (m2:B measure_space) ((b:num->B->bool) n) +
                measure_value (m1:A measure_space) ((a:num->A->bool) n INTER s)
                  * measure_value (m2:B measure_space) ((b:num->B->bool) n DIFF
                    t))` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[FUN_EQ_THM];
      MATCH_MP_TAC REAL_SERIES_ADD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `inf(covering_sums {z | ?s t. s IN measure_finite (m1:A
    measure_space) /\ t IN measure_finite (m2:B measure_space) /\ z = (s CROSS
      t,measure_value m1 s * measure_value m2 t)} (e INTER (s CROSS t))) <= xs`
        ASSUME_TAC THENL
   [MATCH_MP_TAC COVERING_INF_LE THEN REWRITE_TAC[PROD_COSTS_POS] THEN
    REWRITE_TAC[PROD_COVERING_SUMS; IN_ELIM_THM] THEN
    EXISTS_TAC `\n. (a:num->A->bool) n INTER s` THEN
    EXISTS_TAC `\n. (b:num->B->bool) n INTER t` THEN
    ASM_SIMP_TAC[MEASURE_FINITE_INTER] THEN
    MP_TAC(ASSUME `e SUBSET UNIONS {(a:num->A->bool) n CROSS (b:num->B->bool) n
                                    | n IN (:num)}`) THEN
    REWRITE_TAC[UNIONS_GSPEC] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_UNIV; FORALL_PAIR_THM;
                IN_CROSS] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(covering_sums {z | ?s t. s IN measure_finite (m1:A measure_space) /\
     t IN measure_finite (m2:B measure_space) /\ z = (s CROSS t,measure_value
       m1 s * measure_value m2 t)} (((a:num->A->bool) n CROSS (b:num->B->bool)
         n) DIFF (s CROSS t)) = {}) /\ &0 <= inf(covering_sums {z | ?s t. s IN
           measure_finite (m1:A measure_space) /\ t IN measure_finite (m2:B
             measure_space) /\ z = (s CROSS t,measure_value m1 s *
               measure_value m2 t)} (((a:num->A->bool) n CROSS (b:num->B->bool)
                 n) DIFF (s CROSS t))) /\
        inf(covering_sums {z | ?s t. s IN measure_finite (m1:A measure_space)
          /\ t IN measure_finite (m2:B measure_space) /\ z = (s CROSS
            t,measure_value m1 s * measure_value m2 t)} (((a:num->A->bool) n
              CROSS (b:num->B->bool) n) DIFF (s CROSS t))) <= measure_value
                (m1:A measure_space) ((a:num->A->bool) n DIFF s) *
                  measure_value (m2:B measure_space) ((b:num->B->bool) n) +
                    measure_value (m1:A measure_space) ((a:num->A->bool) n
                      INTER s) * measure_value (m2:B measure_space)
                        ((b:num->B->bool) n DIFF t)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `(a:num->A->bool) n DIFF s`; `(b:num->B->bool) n`;
                   `((a:num->A->bool) n DIFF s) CROSS (b:num->B->bool) n`]
      PROD_COVERING_RECT) THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `(a:num->A->bool) n INTER s`; `(b:num->B->bool) n DIFF t`;
                   `((a:num->A->bool) n INTER s) CROSS
                    ((b:num->B->bool) n DIFF t)`]
      PROD_COVERING_RECT) THEN
    ASM_SIMP_TAC[MEASURE_FINITE_INTER; MEASURE_FINITE_DIFF; SUBSET_REFL] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`{z | ?s t. s IN measure_finite (m1:A measure_space) /\ t IN
      measure_finite (m2:B measure_space) /\ z = (s CROSS t,measure_value m1 s
        * measure_value m2 t)}`;
                   `((a:num->A->bool) n DIFF s) CROSS (b:num->B->bool) n`;
                   `((a:num->A->bool) n INTER s) CROSS
                    ((b:num->B->bool) n DIFF t)`] COVERING_INF_UNION) THEN
    ASM_REWRITE_TAC[PROD_COSTS_POS] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`{z | ?s t. s IN measure_finite (m1:A measure_space) /\ t IN
      measure_finite (m2:B measure_space) /\ z = (s CROSS t,measure_value m1 s
        * measure_value m2 t)}`; `((a:num->A->bool) n CROSS (b:num->B->bool) n)
          DIFF (s CROSS t)`;
                   `(((a:num->A->bool) n DIFF s) CROSS (b:num->B->bool) n) UNION
                    (((a:num->A->bool) n INTER s) CROSS
                     ((b:num->B->bool) n DIFF t))`] COVERING_INF_MONO) THEN
    ASM_REWRITE_TAC[PROD_COSTS_POS] THEN ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_DIFF; IN_UNION; FORALL_PAIR_THM; IN_CROSS;
                  IN_INTER] THEN MESON_TAC[];
      STRIP_TAC] THEN
    ASM_SIMP_TAC[PROD_COVERING_INF_POS] THEN
    MATCH_MP_TAC(REAL_ARITH
     `!q u p1 p2 c1 c2:real.
        q <= u /\ u <= p1 + p2 /\ p1 <= c1 /\ p2 <= c2 ==> q <= c1 + c2`) THEN
    EXISTS_TAC
     `inf(covering_sums {z | ?s t. s IN measure_finite (m1:A measure_space) /\
       t IN measure_finite (m2:B measure_space) /\ z = (s CROSS t,measure_value
         m1 s * measure_value m2 t)} ((((a:num->A->bool) n DIFF s) CROSS
           (b:num->B->bool) n) UNION
              (((a:num->A->bool) n INTER s) CROSS
               ((b:num->B->bool) n DIFF t))))` THEN
    EXISTS_TAC `inf(covering_sums {z | ?s t. s IN measure_finite (m1:A
      measure_space) /\ t IN measure_finite (m2:B measure_space) /\ z = (s
        CROSS t,measure_value m1 s * measure_value m2 t)} (((a:num->A->bool) n
          DIFF s) CROSS (b:num->B->bool) n))` THEN
    EXISTS_TAC `inf(covering_sums {z | ?s t. s IN measure_finite (m1:A
      measure_space) /\ t IN measure_finite (m2:B measure_space) /\ z = (s
        CROSS t,measure_value m1 s * measure_value m2 t)} (((a:num->A->bool) n
          INTER s) CROSS
                        ((b:num->B->bool) n DIFF t)))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?l. ((\n. inf(covering_sums {z | ?s t. s IN measure_finite
    (m1:A measure_space) /\ t IN measure_finite (m2:B measure_space) /\ z = (s
      CROSS t,measure_value m1 s * measure_value m2 t)} (((a:num->A->bool) n
        CROSS (b:num->B->bool) n) DIFF (s CROSS t)))) real_sums l) (from 0) /\
          l <= ys`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_SUMS_DOMINATED THEN EXISTS_TAC `\n:num. measure_value
     (m1:A measure_space) ((a:num->A->bool) n DIFF s) * measure_value (m2:B
       measure_space) ((b:num->B->bool) n) + measure_value (m1:A measure_space)
         ((a:num->A->bool) n INTER s) * measure_value (m2:B measure_space)
           ((b:num->B->bool) n DIFF t)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{z | ?s t. s IN measure_finite (m1:A measure_space) /\ t IN
    measure_finite (m2:B measure_space) /\ z = (s CROSS t,measure_value m1 s *
      measure_value m2 t)}`; `\n:num. ((a:num->A->bool) n CROSS
        (b:num->B->bool) n) DIFF (s CROSS t)`; `l:real`]
    COVERING_INF_COUNTABLE_UNIONS) THEN
  ASM_REWRITE_TAC[PROD_COSTS_POS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`{z | ?s t. s IN measure_finite (m1:A measure_space) /\ t IN
    measure_finite (m2:B measure_space) /\ z = (s CROSS t,measure_value m1 s *
      measure_value m2 t)}`; `e DIFF ((s:A->bool) CROSS (t:B->bool))`;
                 `UNIONS {((a:num->A->bool) n CROSS (b:num->B->bool) n) DIFF (s
                   CROSS t) | n IN (:num)}`] COVERING_INF_MONO) THEN
  ASM_REWRITE_TAC[PROD_COSTS_POS] THEN ANTS_TAC THENL
   [MP_TAC(ASSUME `e SUBSET UNIONS {(a:num->A->bool) n CROSS (b:num->B->bool) n
                                    | n IN (:num)}`) THEN
    REWRITE_TAC[UNIONS_GSPEC] THEN
    REWRITE_TAC[SUBSET; IN_DIFF; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[];
    STRIP_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!a b c l x y r:real.
      a <= x /\ b <= c /\ c <= l /\ l <= y /\ x + y = r ==> a + b <= r`) THEN
  MAP_EVERY EXISTS_TAC [`inf(covering_sums {z | ?s t. s IN measure_finite (m1:A
    measure_space) /\ t IN measure_finite (m2:B measure_space) /\ z = (s CROSS
      t,measure_value m1 s * measure_value m2 t)} (UNIONS {((a:num->A->bool) n
        CROSS (b:num->B->bool) n) DIFF (s CROSS t) | n IN (:num)}))`; `l:real`;
                        `xs:real`; `ys:real`] THEN
  ASM_REWRITE_TAC[]);;

let PROD_MEASURE_SWAP = prove
 (`!(m1:A measure_space) (m2:B measure_space).
        pushforward_measure (\z. SND z,FST z)
          (measure_carrier m2 CROSS measure_carrier m1) (prod_measure m1 m2) =
        prod_measure m2 m1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prod_measure] THEN
  MATCH_MP_TAC CARA_PUSHFORWARD_BIJ THEN
  EXISTS_TAC `\z:B#A. SND z,FST z` THEN
  REWRITE_TAC[PROD_COSTS_POS] THEN
  REWRITE_TAC[IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS; FST; SND; PAIR_EQ] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`a:B#A->bool`; `b:real`; `s2:B->bool`; `s1:A->bool`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`s1:A->bool`; `s2:B->bool`] THEN
    ASM_REWRITE_TAC[REAL_MUL_SYM] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; FST; SND] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `s1:A->bool`]
      MEASURE_FINITE_SUBSET_CARRIER) THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `s2:B->bool`]
      MEASURE_FINITE_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    MAP_EVERY X_GEN_TAC
     [`a:A#B->bool`; `b:real`; `s1:A->bool`; `s2:B->bool`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`s2:B->bool`; `s1:A->bool`] THEN
    ASM_REWRITE_TAC[REAL_MUL_SYM] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; FST; SND] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `s1:A->bool`]
      MEASURE_FINITE_SUBSET_CARRIER) THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `s2:B->bool`]
      MEASURE_FINITE_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    SIMP_TAC[];
    SIMP_TAC[]]);;

let CARATHEODORY_MEASURE_REFINE = prove
 (`!u (p:(A->bool)#real->bool) q.
        (!z. z IN p ==> &0 <= SND z) /\ (!z. z IN q ==> &0 <= SND z) /\
        p SUBSET q /\
        (!z. z IN q
             ==> ~(covering_sums p (FST z) = {}) /\
                 inf(covering_sums p (FST z)) <= SND z)
        ==> caratheodory_measure u p = caratheodory_measure u q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!e:A->bool. covering_sums p e SUBSET covering_sums q e`
  ASSUME_TAC THENL
   [REWRITE_TAC[covering_sums; SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(e:A->bool) r. r IN covering_sums q e
        ==> ~(covering_sums p e = {}) /\ inf(covering_sums p e) <= r`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [covering_sums] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->(A->bool)#real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!n. ~(covering_sums p (FST((c:num->(A->bool)#real) n)) = {}) /\
          &0 <= inf(covering_sums p (FST(c n))) /\
          inf(covering_sums p (FST(c n))) <= SND(c n)`
    ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_ASSUM(DISJ_CASES_TAC o SPEC `n:num`) THENL
       [ASM_SMT_TAC[COVERING_INF_POS];
        ASM_SIMP_TAC[COVERING_INF_EMPTY; REAL_LE_REFL] THEN
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
        MESON_TAC[COVERING_SUMS_EMPTY]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\n. inf(covering_sums p (FST((c:num->(A->bool)#real) n)))`;
      `\n. SND((c:num->(A->bool)#real) n)`; `from 0`]
     REAL_SERIES_COMPARISON) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `0` THEN ASM_SIMP_TAC[real_abs];
      DISCH_THEN(X_CHOOSE_TAC `l:real`)] THEN
    SUBGOAL_THEN `(l:real) <= r` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_SERIES_LE THEN
      MAP_EVERY EXISTS_TAC
       [`\n. inf(covering_sums p (FST((c:num->(A->bool)#real) n)))`;
        `\n. SND((c:num->(A->bool)#real) n)`; `from 0`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`p:(A->bool)#real->bool`;
                   `\n. FST((c:num->(A->bool)#real) n)`; `l:real`]
     COVERING_INF_COUNTABLE_UNIONS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `e:A->bool`;
                   `UNIONS {FST((c:num->(A->bool)#real) n) | n IN (:num)}`]
     COVERING_INF_MONO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inf(covering_sums p
       (UNIONS {FST((c:num->(A->bool)#real) n) | n IN (:num)}))` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[REAL_LE_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e:A->bool. (covering_sums p e = {} <=> covering_sums q e = {}) /\
                inf(covering_sums p e) = inf(covering_sums q e)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `covering_sums q (e:A->bool) = {}` THENL
     [ASM_MESON_TAC[SUBSET_EMPTY]; ALL_TAC] THEN
    SUBGOAL_THEN `~(covering_sums p (e:A->bool) = {})` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEMBER_NOT_EMPTY]; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INF THEN ASM_MESON_TAC[];
      MATCH_MP_TAC REAL_LE_INF_SUBSET THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[COVERING_SUMS_POS]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[caratheodory_measure]);;

let PUSHFORWARD_MEASURE_COMPOSE = prove
 (`!(f:A->B) (g:B->C) h u v (m:A measure_space).
        (!x. x IN measure_carrier m ==> f x IN u) /\
        (!y. y IN u ==> g y IN v) /\
        (!x. x IN measure_carrier m ==> g(f x) = h x)
        ==> pushforward_measure g v (pushforward_measure f u m) =
            pushforward_measure h v m`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [pushforward_measure] THEN
  GEN_REWRITE_TAC RAND_CONV [pushforward_measure] THEN
  ASM_SIMP_TAC[PUSHFORWARD_MEASURE] THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET_RESTRICT] THEN
  SUBGOAL_THEN
   `!t. {x | x IN measure_carrier m /\
             (f:A->B) x IN u /\ (g:B->C)(f x) IN t} =
        {x | x IN measure_carrier m /\ h x IN t}`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let PUSHFORWARD_MEASURE_ID = prove
 (`!m:A measure_space. pushforward_measure (\x. x) (measure_carrier m) m = m`,
  GEN_TAC THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
  SIMP_TAC[PUSHFORWARD_MEASURE] THEN
  SUBGOAL_THEN
   `!t. t SUBSET measure_carrier (m:A measure_space)
        ==> {x | x IN measure_carrier m /\ x IN t} = t`
  ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[MEASURE_FINITE_SUBSET_CARRIER];
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:A->bool` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[MEASURE_VALUE_NOT_FINITE; MEASURE_FINITE_SUBSET_CARRIER]]);;

let PROD_MEASURE_PUSHFORWARD_BIJ = prove
 (`!(m1:A measure_space) (m1':B measure_space) (m2:C measure_space)
   (f:A->B) (g:B->A).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        (!x. x IN measure_carrier m1
             ==> f x IN measure_carrier m1' /\ g(f x) = x) /\
        (!y. y IN measure_carrier m1'
             ==> g y IN measure_carrier m1 /\ f(g y) = y) /\
        pushforward_measure f (measure_carrier m1') m1 = m1'
        ==> pushforward_measure (\z. f(FST z),SND z)
             (measure_carrier m1' CROSS measure_carrier m2)
             (prod_measure m1 m2) =
            prod_measure m1' m2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->B`; `measure_carrier (m1':B measure_space)`;
                 `m1:A measure_space`] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. s SUBSET measure_carrier (m1:A measure_space)
        ==> {x | x IN measure_carrier m1 /\
                 (f:A->B) x IN {y | y IN measure_carrier m1' /\
                                    (g:B->A) y IN s}} = s`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[prod_measure] THEN MATCH_MP_TAC CARA_PUSHFORWARD_BIJ THEN
  EXISTS_TAC `\z:B#C. (g:B->A)(FST z),SND z` THEN
  REPEAT CONJ_TAC THENL
  [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
   ASM_SIMP_TAC[SND; REAL_LE_MUL; MEASURE_VALUE_POS];
   SIMP_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM; SND; REAL_LE_MUL;
            MEASURE_VALUE_POS];
   REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:(B#C->bool)#real` THEN
   DISCH_THEN(X_CHOOSE_THEN `s:B->bool`
    (X_CHOOSE_THEN `t:C->bool` STRIP_ASSUME_TAC)) THEN
   UNDISCH_TAC `(s:B->bool) IN measure_finite m1'` THEN
   ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
   MAP_EVERY EXISTS_TAC
    [`{x | x IN measure_carrier m1 /\ (f:A->B) x IN s}`; `t:C->bool`] THEN
   ASM_REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN
   TRY(SIMP_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS] THEN
       ASM_SMT_TAC[MEASURE_FINITE_SUBSET_CARRIER; SUBSET]) THEN
   ASM_REWRITE_TAC[];
   REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:(A#C->bool)#real` THEN
   DISCH_THEN(X_CHOOSE_THEN `s:A->bool`
    (X_CHOOSE_THEN `t:C->bool` STRIP_ASSUME_TAC)) THEN
   MAP_EVERY EXISTS_TAC
    [`{y | y IN measure_carrier m1' /\ (g:B->A) y IN s}`; `t:C->bool`] THEN
   SUBGOAL_THEN `(s:A->bool) SUBSET measure_carrier m1` ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_FINITE_SUBSET_CARRIER]; ALL_TAC] THEN
   ASM_SIMP_TAC[IN_ELIM_THM; PAIR_EQ; SUBSET_RESTRICT] THEN
   SIMP_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS] THEN
   ASM_SMT_TAC[MEASURE_FINITE_SUBSET_CARRIER; SUBSET];
   SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN ASM_SMT_TAC[];
   SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN ASM_SMT_TAC[]]);;

let PROD_MEASURE_PUSHFORWARD_BIJ_SND = prove
 (`!(m1:A measure_space) (m2:B measure_space) (m2':C measure_space)
    (f:B->C) (g:C->B).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        (!x. x IN measure_carrier m2
             ==> f x IN measure_carrier m2' /\ g(f x) = x) /\
        (!y. y IN measure_carrier m2'
             ==> g y IN measure_carrier m2 /\ f(g y) = y) /\
        pushforward_measure f (measure_carrier m2') m2 = m2'
        ==> pushforward_measure (\z. FST z,f(SND z))
             (measure_carrier m1 CROSS measure_carrier m2')
             (prod_measure m1 m2) =
            prod_measure m1 m2'`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [GSYM(ISPECL [`m2:B measure_space`; `m1:A measure_space`]
     PROD_MEASURE_SWAP)] THEN
  MP_TAC(ISPECL
   [`\z:B#A. SND z,FST z`; `\z:A#B. FST z,(f:B->C)(SND z)`;
    `\z:B#A. SND z,(f:B->C)(FST z)`;
    `measure_carrier (m1:A measure_space) CROSS
     measure_carrier (m2:B measure_space)`;
    `measure_carrier (m1:A measure_space) CROSS
     measure_carrier (m2':C measure_space)`;
    `prod_measure (m2:B measure_space) (m1:A measure_space)`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[CONJUNCT1(SPEC_ALL PROD_MEASURE_CARA); FORALL_PAIR_THM;
     IN_CROSS; FST; SND] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`\z:B#A. (f:B->C)(FST z),SND z`; `\z:C#A. SND z,FST z`;
    `\z:B#A. SND z,(f:B->C)(FST z)`;
    `measure_carrier (m2':C measure_space) CROSS
     measure_carrier (m1:A measure_space)`;
    `measure_carrier (m1:A measure_space) CROSS
     measure_carrier (m2':C measure_space)`;
    `prod_measure (m2:B measure_space) (m1:A measure_space)`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[CONJUNCT1(SPEC_ALL PROD_MEASURE_CARA); FORALL_PAIR_THM;
     IN_CROSS; FST; SND] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`m2:B measure_space`; `m2':C measure_space`;
                 `m1:A measure_space`; `f:B->C`; `g:C->B`]
    PROD_MEASURE_PUSHFORWARD_BIJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[PROD_MEASURE_SWAP]);;

(* ------------------------------------------------------------------------- *)
(* The premeasure inequality for rectangles and the measure of a rectangle.  *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_STEPS = prove
 (`!m (e:I->A->bool) c k.
        FINITE k /\ (!i. i IN k ==> e i IN measure_finite m /\ &0 <= c i)
        ==> measure_real_integrable m
              (\x. sum k (\i. if x IN e i then c i else &0)) /\
            measure_real_integral m
              (\x. sum k (\i. if x IN e i then c i else &0)) =
            sum k (\i. c i * measure_value m (e i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f:I->real. (!i. i IN k /\ (c:I->real) i = &0 ==> f i = &0)
                ==> sum k f = sum {i | i IN k /\ &0 < c i} f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MESON_TAC[]; ASM_MESON_TAC[REAL_LT_LE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COND_ID; REAL_MUL_LZERO] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. &0:real`; `e:I->A->bool`;
                 `c:I->real`; `{i | i IN k /\ &0 < (c:I->real) i}`]
    MEASURE_REAL_INTEGRAL_POS_STEPS) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM; MEASURE_REAL_INTEGRAL_ZERO;
               REAL_ADD_LID; REAL_LE_REFL]);;

let REAL_LE_FROM_FRACTIONS = prove
 (`!x r:real. &0 <= r /\ (!d. &0 < d /\ d < &1 ==> d * x <= r) ==> x <= r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (x:real) /\ ~(x = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(x + r) / (&2 * x)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_LDIV_EQ; REAL_LT_MUL; REAL_OF_NUM_LT;
               ARITH; REAL_ARITH `&0 < (x:real) /\ &0 <= r ==> &0 < x + r`] THEN
  ASM_SIMP_TAC[REAL_FIELD
   `~(x = &0) ==> (x + r) / (&2 * x) * x = (x + r) / &2`] THEN
  ASM_REAL_ARITH_TAC);;

let PROD_PREMEASURE = prove
 (`!(m1:A measure_space) (m2:B measure_space) s t a b r.
        s IN measure_finite m1 /\ t IN measure_finite m2 /\
        (!n. a n IN measure_finite m1 /\ b n IN measure_finite m2) /\
        s CROSS t SUBSET UNIONS {a n CROSS b n | n IN (:num)} /\
        ((\n. measure_value m1 (a n) * measure_value m2 (b n)) real_sums r)
        (from 0)
        ==> measure_value m1 s * measure_value m2 t <= r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!N. sum(0..N) (\n. measure_value (m1:A measure_space)
    ((a:num->A->bool) n) * measure_value (m2:B measure_space) ((b:num->B->bool)
      n)) <= r` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`\n:num. measure_value (m1:A measure_space)
      ((a:num->A->bool) n) * measure_value (m2:B measure_space)
        ((b:num->B->bool) n)`; `from 0`; `N:num`]
      REAL_PARTIAL_SUMS_LE_INFSUM) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP REAL_INFSUM_UNIQUE th;
                                      MATCH_MP REAL_SUMS_SUMMABLE th]) THEN
    REWRITE_TAC[FROM_0; INTER_UNIV; IN_UNIV] THEN
    SIMP_TAC[REAL_LE_MUL; MEASURE_VALUE_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (r:real)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sum(0..0) (\n. measure_value
     (m1:A measure_space) ((a:num->A->bool) n) * measure_value (m2:B
       measure_space) ((b:num->B->bool) n))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
    SIMP_TAC[REAL_LE_MUL; MEASURE_VALUE_POS];
    ALL_TAC] THEN
  ASM_CASES_TAC `measure_value (m2:B measure_space) t = &0` THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
  SUBGOAL_THEN `&0 < measure_value (m2:B measure_space) t` ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_VALUE_POS; REAL_LT_LE]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_FROM_FRACTIONS THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `d * measure_value (m2:B measure_space) t < measure_value m2 t`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. measure_real_integrable m1 (\x. sum(0..N) (\n. if x IN (a:num->A->bool)
     n then measure_value (m2:B measure_space) ((b:num->B->bool) n) else &0)) /\
        measure_real_integral m1 (\x. sum(0..N) (\n. if x IN (a:num->A->bool) n
          then measure_value (m2:B measure_space) ((b:num->B->bool) n) else
            &0)) = sum(0..N) (\n. measure_value (m1:A measure_space)
              ((a:num->A->bool) n) * measure_value (m2:B measure_space)
                ((b:num->B->bool) n))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `a:num->A->bool`;
                   `\n:num. measure_value (m2:B measure_space)
                                          ((b:num->B->bool) n)`; `0..N`]
      MEASURE_REAL_INTEGRAL_STEPS) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; MEASURE_VALUE_POS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!N x. &0 <= sum(0..N) (\n. if x IN (a:num->A->bool) n then
    measure_value (m2:B measure_space) ((b:num->B->bool) n) else &0) /\
      sum(0..N) (\n. if x IN (a:num->A->bool) n then measure_value (m2:B
        measure_space) ((b:num->B->bool) n) else &0) <= sum(0..SUC N) (\n. if x
          IN (a:num->A->bool) n then measure_value (m2:B measure_space)
            ((b:num->B->bool) n) else &0)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_LE_REFL; MEASURE_VALUE_POS];
      REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; REAL_LE_ADDR] THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL; MEASURE_VALUE_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!N. ({x | x IN measure_carrier (m1:A measure_space) /\ d *
    measure_value (m2:B measure_space) t < sum(0..N) (\n. if x IN
      (a:num->A->bool) n then measure_value (m2:B measure_space)
        ((b:num->B->bool) n) else &0)} INTER s) IN measure_sets (m1:A
          measure_space)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_SETS_INTER THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `\x:A. sum(0..N) (\n. if x IN
      (a:num->A->bool) n then measure_value (m2:B measure_space)
        ((b:num->B->bool) n) else &0)`]
      MEASURE_MEASURABLE_REAL) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE] THEN
    DISCH_THEN(MP_TAC o SPEC `d * measure_value (m2:B measure_space) t`) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `UNIONS {({x | x IN measure_carrier (m1:A measure_space) /\ d *
    measure_value (m2:B measure_space) t < sum(0..N) (\n. if x IN
      (a:num->A->bool) n then measure_value (m2:B measure_space)
        ((b:num->B->bool) n) else &0)} INTER s) | N IN (:num)} = s` ASSUME_TAC
          THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; UNIONS_GSPEC] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV; IN_INTER] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN measure_carrier m1` ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_FINITE_SUBSET_CARRIER; SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    PURE_REWRITE_TAC[NOT_EXISTS_THM; REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\n. if (x:A) IN a n then measure_value (m2:B measure_space)
                                              ((b:num->B->bool) n) else &0`;
                   `0`; `d * measure_value (m2:B measure_space) t`]
      REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
        REWRITE_TAC[REAL_LE_REFL; MEASURE_VALUE_POS];
        ASM_REWRITE_TAC[]];
      DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[GSYM REAL_SUMS_INFSUM])] THEN
    SUBGOAL_THEN
     `(\n. measure_value (m2:B measure_space)
             (if (x:A) IN a n then (b:num->B->bool) n else {})) =
      (\n. if x IN a n then measure_value m2 (b n) else &0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[MEASURE_VALUE_EMPTY];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`m2:B measure_space`;
      `\n. if (x:A) IN a n then (b:num->B->bool) n else {}`;
      `real_infsum (from 0)
        (\n. if (x:A) IN a n then measure_value (m2:B measure_space)
                                  ((b:num->B->bool) n) else &0)`]
     MEASURE_VALUE_COUNTABLE_SUBADDITIVE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [GEN_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[MEASURE_FINITE_EMPTY];
        ASM_REWRITE_TAC[]];
      DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[])] THEN
    SUBGOAL_THEN
     `t SUBSET UNIONS {(if (x:A) IN a n then (b:num->B->bool) n else {})
                       | n IN (:num)}`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `s CROSS t SUBSET UNIONS {(a:num->A->bool) n CROSS
                                              (b:num->B->bool) n
                                              | n IN (:num)}`) THEN
      REWRITE_TAC[UNIONS_GSPEC] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIV; FORALL_PAIR_THM; IN_CROSS] THEN
      DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:B`]) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `t:B->bool`;
                   `UNIONS {(if (x:A) IN a n then (b:num->B->bool) n else {})
                            | n IN (:num)}`] MEASURE_VALUE_MONO) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; DISCH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `!c u i e:real. c <= u /\ u <= i /\ i <= e /\ e < c ==> F`) THEN
    MAP_EVERY EXISTS_TAC
     [`measure_value (m2:B measure_space) t`;
      `measure_value (m2:B measure_space)
        (UNIONS {(if (x:A) IN a n then (b:num->B->bool) n else {})
                 | n IN (:num)})`;
      `real_infsum (from 0)
        (\n. if (x:A) IN a n then measure_value (m2:B measure_space)
                                  ((b:num->B->bool) n) else &0)`;
      `d * measure_value (m2:B measure_space) t`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. (d * measure_value (m2:B measure_space) t) *
        measure_value (m1:A measure_space) (({x | x IN measure_carrier (m1:A
          measure_space) /\ d * measure_value (m2:B measure_space) t <
            sum(0..N) (\n. if x IN (a:num->A->bool) n then measure_value (m2:B
              measure_space) ((b:num->B->bool) n) else &0)} INTER s)) <= r`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sum(0..N) (\n.
     measure_value (m1:A measure_space) ((a:num->A->bool) n) * measure_value
       (m2:B measure_space) ((b:num->B->bool) n))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `measure_real_integral (m1:A measure_space) (\x. sum(0..N) (\n.
      if x IN (a:num->A->bool) n then measure_value (m2:B measure_space)
        ((b:num->B->bool) n) else &0))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[REAL_LE_REFL]] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `\x:A. &0:real`; `({x | x IN
      measure_carrier (m1:A measure_space) /\ d * measure_value (m2:B
        measure_space) t < sum(0..N) (\n. if x IN (a:num->A->bool) n then
          measure_value (m2:B measure_space) ((b:num->B->bool) n) else &0)}
            INTER s)`;
                   `d * measure_value (m2:B measure_space) t`]
      MEASURE_REAL_INTEGRAL_POS_STEP) THEN
    REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO; REAL_LE_REFL; REAL_ADD_LID] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_MUL] THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[INTER_SUBSET];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))] THEN
    MP_TAC(ISPECL [`m1:A measure_space`;
                   `\x:A. if x IN ({x | x IN measure_carrier (m1:A
                     measure_space) /\ d * measure_value (m2:B measure_space) t
                       < sum(0..N) (\n. if x IN (a:num->A->bool) n then
                         measure_value (m2:B measure_space) ((b:num->B->bool)
                           n) else &0)} INTER s)
                          then d * measure_value (m2:B measure_space) t
                          else &0`;
                   `\x:A. sum(0..N) (\n. if x IN (a:num->A->bool) n then
                     measure_value (m2:B measure_space) ((b:num->B->bool) n)
                       else &0)`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE] THEN ANTS_TAC THENL
     [X_GEN_TAC `y:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_LE_REFL] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_INTER; IN_ELIM_THM]) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LT_MUL];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `\N:num. ({x | x IN measure_carrier
    (m1:A measure_space) /\ d * measure_value (m2:B measure_space) t <
      sum(0..N) (\n. if x IN (a:num->A->bool) n then measure_value (m2:B
        measure_space) ((b:num->B->bool) n) else &0)} INTER s)`]
    MEASURE_INCREASING_UNIONS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `N:num` THEN REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `y:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `sum(0..N) (\n. if y IN
      (a:num->A->bool) n then measure_value (m2:B measure_space)
        ((b:num->B->bool) n) else &0)` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `(d * measure_value (m2:B measure_space) t) *
    measure_value (m1:A measure_space) s <= r`
  MP_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
    EXISTS_TAC `\N. (d * measure_value (m2:B measure_space) t) *
                    measure_value (m1:A measure_space) (({x | x IN
                      measure_carrier (m1:A measure_space) /\ d * measure_value
                        (m2:B measure_space) t < sum(0..N) (\n. if x IN
                          (a:num->A->bool) n then measure_value (m2:B
                            measure_space) ((b:num->B->bool) n) else &0)} INTER
                              s))` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REALLIM_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_REWRITE_TAC[]];
    REAL_ARITH_TAC]);;

let PROD_MEASURE_FINITE = prove
 (`!(m1:A measure_space) (m2:B measure_space) s.
        s IN measure_finite(prod_measure m1 m2) <=>
        s IN measure_sets(prod_measure m1 m2) /\ ~(covering_sums {z | ?s t. s
          IN measure_finite (m1:A measure_space) /\ t IN measure_finite (m2:B
            measure_space) /\ z = (s CROSS t,measure_value m1 s * measure_value
              m2 t)} (s) = {})`,
  SMT_TAC[PROD_MEASURE_CARA]);;

let PROD_MEASURE_VALUE = prove
 (`!(m1:A measure_space) (m2:B measure_space) s.
        s IN measure_finite(prod_measure m1 m2)
        ==> measure_value(prod_measure m1 m2) s = inf(covering_sums {z | ?s t.
          s IN measure_finite (m1:A measure_space) /\ t IN measure_finite (m2:B
            measure_space) /\ z = (s CROSS t,measure_value m1 s * measure_value
              m2 t)} (s))`,
  SMT_TAC[PROD_MEASURE_CARA]);;

let PROD_MEASURE_RECTANGLE = prove
 (`!(m1:A measure_space) (m2:B measure_space) s t.
        s IN measure_finite m1 /\ t IN measure_finite m2
        ==> s CROSS t IN measure_finite(prod_measure m1 m2) /\
            measure_value(prod_measure m1 m2) (s CROSS t) =
            measure_value m1 s * measure_value m2 t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `s:A->bool`;
                 `t:B->bool`; `(s:A->bool) CROSS (t:B->bool)`]
    PROD_COVERING_RECT) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) CROSS (t:B->bool) IN
                measure_finite(prod_measure m1 m2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROD_MEASURE_FINITE; PROD_RECTANGLE_SETS]; ALL_TAC] THEN
  ASM_SIMP_TAC[PROD_MEASURE_VALUE] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_INF THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `r:real` THEN REWRITE_TAC[PROD_COVERING_SUMS; IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC PROD_PREMEASURE THEN
  MAP_EVERY EXISTS_TAC [`a:num->A->bool`; `b:num->B->bool`] THEN
  ASM_REWRITE_TAC[]);;

let PROD_MEASURE_ASSOC =
  let prod_assoc_l = prove
   (`!(m1:A measure_space) (m2:B measure_space) (m3:C measure_space).
          prod_measure (prod_measure m1 m2) m3 =
          caratheodory_measure
           ((measure_carrier m1 CROSS measure_carrier m2) CROSS
            measure_carrier m3)
           {z | ?s1 s2 s3. s1 IN measure_finite m1 /\ s2 IN measure_finite m2 /\
                           s3 IN measure_finite m3 /\
                           z = ((s1 CROSS s2) CROSS s3,
                                (measure_value m1 s1 * measure_value m2 s2) *
                                measure_value m3 s3)}`,
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [prod_measure] THEN
    REWRITE_TAC[CONJUNCT1(SPEC_ALL PROD_MEASURE_CARA)] THEN
      CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARATHEODORY_MEASURE_REFINE THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM; SND; REAL_LE_MUL;
               MEASURE_VALUE_POS];
      SIMP_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM; SND; REAL_LE_MUL;
               MEASURE_VALUE_POS];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `z:((A#B)#C->bool)#real` THEN
      DISCH_THEN(X_CHOOSE_THEN `s1:A->bool` (X_CHOOSE_THEN `s2:B->bool`
        (X_CHOOSE_THEN `s3:C->bool` STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC [`(s1:A->bool) CROSS (s2:B->bool)`;
        `s3:C->bool`] THEN
      ASM_SIMP_TAC[PROD_MEASURE_RECTANGLE];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:((A#B)#C->bool)#real` THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A#B->bool` (X_CHOOSE_THEN `t:C->bool`
      STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[PROD_MEASURE_VALUE] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROD_MEASURE_FINITE]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!r. r IN covering_sums {z | ?s' t'. s' IN measure_finite (m1:A
       measure_space) /\
                           t' IN measure_finite (m2:B measure_space) /\
                           z = (s' CROSS t',measure_value m1 s' * measure_value
                             m2 t')}
                  (w:A#B->bool)
          ==> r * measure_value (m3:C measure_space) t IN
              covering_sums
               {z | ?s1 s2 s3. s1 IN measure_finite m1 /\
                 s2 IN measure_finite m2 /\
                           s3 IN measure_finite m3 /\
                           z = ((s1 CROSS s2) CROSS s3,
                                (measure_value m1 s1 * measure_value m2 s2) *
                                measure_value m3 s3)} (w CROSS t)`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[PROD_COVERING_SUMS; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool` (X_CHOOSE_THEN `b:num->B->bool`
        STRIP_ASSUME_TAC)) THEN
      REWRITE_TAC[covering_sums; IN_ELIM_THM] THEN
      EXISTS_TAC `\n. (((a:num->A->bool) n CROSS (b:num->B->bool) n) CROSS
                       (t:C->bool),
                       (measure_value m1 (a n) * measure_value m2 (b n)) *
                       measure_value (m3:C measure_space) t)` THEN
      REWRITE_TAC[FST; SND] THEN REPEAT CONJ_TAC THENL
       [GEN_TAC THEN DISJ1_TAC THEN
        MAP_EVERY EXISTS_TAC [`(a:num->A->bool) n`; `(b:num->B->bool) n`;
                              `t:C->bool`] THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `(w:A#B->bool) SUBSET
                     UNIONS {(a:num->A->bool) n CROSS (b:num->B->bool) n |
                             n IN (:num)}` THEN
        REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV;
                    FORALL_PAIR_THM; IN_CROSS] THEN MESON_TAC[];
        MATCH_MP_TAC REAL_SERIES_RMUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    DISCH_THEN(X_CHOOSE_TAC `r0:real`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
    ASM_CASES_TAC `measure_value (m3:C measure_space) t = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
      SUBGOAL_THEN `&0 = r0 * measure_value (m3:C measure_space) t`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[REAL_MUL_RZERO]; ALL_TAC] THEN
      MATCH_MP_TAC COVERING_INF_LE THEN ASM_SIMP_TAC[] THEN
      SIMP_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM; SND; REAL_LE_MUL;
               MEASURE_VALUE_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < measure_value (m3:C measure_space) t` ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_VALUE_POS; REAL_LT_LE]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN MATCH_MP_TAC REAL_LE_INF THEN
    CONJ_TAC THENL [ASM_SMT_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC COVERING_INF_LE THEN ASM_SIMP_TAC[] THEN
    SIMP_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM; SND; REAL_LE_MUL;
             MEASURE_VALUE_POS]) in
  let prod_assoc_r = prove
   (`!(m1:A measure_space) (m2:B measure_space) (m3:C measure_space).
          prod_measure m1 (prod_measure m2 m3) =
          caratheodory_measure
           (measure_carrier m1 CROSS
            (measure_carrier m2 CROSS measure_carrier m3))
           {z | ?s1 s2 s3. s1 IN measure_finite m1 /\ s2 IN measure_finite m2 /\
                           s3 IN measure_finite m3 /\
                           z = (s1 CROSS (s2 CROSS s3),
                                measure_value m1 s1 *
                                (measure_value m2 s2 * measure_value m3 s3))}`,
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [prod_measure] THEN
    REWRITE_TAC[CONJUNCT1(SPEC_ALL PROD_MEASURE_CARA)] THEN
      CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARATHEODORY_MEASURE_REFINE THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM; SND; REAL_LE_MUL;
               MEASURE_VALUE_POS];
      SIMP_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM; SND; REAL_LE_MUL;
               MEASURE_VALUE_POS];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `z:(A#B#C->bool)#real` THEN
      DISCH_THEN(X_CHOOSE_THEN `s1:A->bool` (X_CHOOSE_THEN `s2:B->bool`
        (X_CHOOSE_THEN `s3:C->bool` STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC [`s1:A->bool`;
        `(s2:B->bool) CROSS (s3:C->bool)`] THEN
      ASM_SIMP_TAC[PROD_MEASURE_RECTANGLE];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:(A#B#C->bool)#real` THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A->bool` (X_CHOOSE_THEN `w:B#C->bool`
      STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[PROD_MEASURE_VALUE] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROD_MEASURE_FINITE] o
      check (fun th -> free_in `w:B#C->bool` (concl th))) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!r. r IN covering_sums {z | ?s' t'. s' IN measure_finite (m2:B
       measure_space) /\
                           t' IN measure_finite (m3:C measure_space) /\
                           z = (s' CROSS t',measure_value m2 s' * measure_value
                             m3 t')}
                  (w:B#C->bool)
          ==> r * measure_value (m1:A measure_space) s IN
              covering_sums
               {z | ?s1 s2 s3. s1 IN measure_finite m1 /\
                 s2 IN measure_finite m2 /\
                           s3 IN measure_finite m3 /\
                           z = (s1 CROSS (s2 CROSS s3),
                                measure_value m1 s1 *
                                (measure_value m2 s2 * measure_value m3 s3))}
               (s CROSS w)`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[PROD_COVERING_SUMS; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:num->B->bool` (X_CHOOSE_THEN `d:num->C->bool`
        STRIP_ASSUME_TAC)) THEN
      REWRITE_TAC[covering_sums; IN_ELIM_THM] THEN
      EXISTS_TAC `\n. ((s:A->bool) CROSS
                       ((b:num->B->bool) n CROSS (d:num->C->bool) n),
                       measure_value (m1:A measure_space) s *
                       (measure_value m2 (b n) * measure_value m3 (d n)))` THEN
      REWRITE_TAC[FST; SND] THEN REPEAT CONJ_TAC THENL
       [GEN_TAC THEN DISJ1_TAC THEN
        MAP_EVERY EXISTS_TAC [`s:A->bool`; `(b:num->B->bool) n`;
                              `(d:num->C->bool) n`] THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `(w:B#C->bool) SUBSET
                     UNIONS {(b:num->B->bool) n CROSS (d:num->C->bool) n |
                             n IN (:num)}` THEN
        REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV;
                    FORALL_PAIR_THM; IN_CROSS] THEN MESON_TAC[];
        GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
        MATCH_MP_TAC REAL_SERIES_LMUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY] o
      check (fun th -> free_in `w:B#C->bool` (concl th) && is_neg (concl th)))
        THEN
    DISCH_THEN(X_CHOOSE_TAC `r0:real`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    ASM_CASES_TAC `measure_value (m1:A measure_space) s = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
      SUBGOAL_THEN `&0 = r0 * measure_value (m1:A measure_space) s`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[REAL_MUL_RZERO]; ALL_TAC] THEN
      MATCH_MP_TAC COVERING_INF_LE THEN ASM_SIMP_TAC[] THEN
      SIMP_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM; SND; REAL_LE_MUL;
               MEASURE_VALUE_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < measure_value (m1:A measure_space) s` ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_VALUE_POS; REAL_LT_LE]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN MATCH_MP_TAC REAL_LE_INF THEN
    CONJ_TAC THENL [ASM_SMT_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC COVERING_INF_LE THEN ASM_SIMP_TAC[] THEN
    SIMP_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM; SND; REAL_LE_MUL;
             MEASURE_VALUE_POS]) in
  prove
   (`!(m1:A measure_space) (m2:B measure_space) (m3:C measure_space).
          sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
          sigma_finite_measure m3
          ==> pushforward_measure (\z. FST(FST z),(SND(FST z),SND z))
               (measure_carrier m1 CROSS
                (measure_carrier m2 CROSS measure_carrier m3))
               (prod_measure (prod_measure m1 m2) m3) =
              prod_measure m1 (prod_measure m2 m3)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[prod_assoc_l; prod_assoc_r] THEN
    MATCH_MP_TAC CARA_PUSHFORWARD_BIJ THEN
    EXISTS_TAC `\w:A#B#C. (FST w,FST(SND w)),SND(SND w)` THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM; SND; REAL_LE_MUL;
               MEASURE_VALUE_POS];
      SIMP_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM; SND; REAL_LE_MUL;
               MEASURE_VALUE_POS];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:(A#B#C->bool)#real` THEN
      DISCH_THEN(X_CHOOSE_THEN `s1:A->bool` (X_CHOOSE_THEN `s2:B->bool`
        (X_CHOOSE_THEN `s3:C->bool` STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC [`s1:A->bool`; `s2:B->bool`; `s3:C->bool`] THEN
      ASM_REWRITE_TAC[PAIR_EQ; REAL_MUL_ASSOC; FST; SND] THEN
      REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS] THEN
      ASM_SMT_TAC[MEASURE_FINITE_SUBSET_CARRIER; SUBSET];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:((A#B)#C->bool)#real` THEN
      DISCH_THEN(X_CHOOSE_THEN `s1:A->bool` (X_CHOOSE_THEN `s2:B->bool`
        (X_CHOOSE_THEN `s3:C->bool` STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC [`s1:A->bool`; `s2:B->bool`; `s3:C->bool`] THEN
      ASM_REWRITE_TAC[PAIR_EQ; REAL_MUL_ASSOC; FST; SND] THEN
      REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS] THEN
      ASM_SMT_TAC[MEASURE_FINITE_SUBSET_CARRIER; SUBSET];
      SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND];
      SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND]]);;

(* ------------------------------------------------------------------------- *)
(* Markov's inequality, integrals zero, changes on null sets and monotone    *)
(* convergence with almost-everywhere hypotheses.                            *)
(* ------------------------------------------------------------------------- *)

let REAL_ARCH_INV_SUC_EXISTS = prove
 (`!e. &0 < e ==> ?k. inv(&(SUC k)) < e`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `e:real` REAL_ARCH_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `PRE n` THEN
  ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> SUC(PRE n) = n`]);;

let REAL_POS_MUL_LE_ZERO = prove
 (`!c v. &0 < (c:real) /\ &0 <= v /\ c * v <= &0 ==> v = &0`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= (v:real) /\ ~(&0 < v) ==> v = &0`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (c:real) * v` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ASM_REAL_ARITH_TAC]);;

let MEASURE_REAL_MARKOV_POS = prove
 (`!m (f:A->real) t.
        measure_real_integrable m f /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\ &0 < t
        ==> {x | x IN measure_carrier m /\ t < f x} IN measure_finite m /\
            t * measure_value m {x | x IN measure_carrier m /\ t < f x}
            <= measure_real_integral m f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`]
    MEASURE_REAL_INTEGRABLE_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN
  MP_TAC(ISPECL
   [`\t. measure_value m {x | x IN measure_carrier m /\ t < (f:A->real) x}`;
    `t:real`] REAL_INTEGRAL_DECREASING_POS_MARKOV) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[MEASURE_VALUE_POS] THEN
  MATCH_MP_TAC MEASURE_LEVEL_DECREASING THEN ASM_REWRITE_TAC[]);;

let MEASURE_REAL_INTEGRAL_POS_EQ_0 = prove
 (`!m (f:A->real).
        measure_real_integrable m f /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        measure_real_integral m f = &0
        ==> measure_ae m (\x. f x = &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_ae] THEN
  EXISTS_TAC
   `UNIONS {{x | x IN measure_carrier m /\ inv(&(SUC k)) < (f:A->real) x} |
            k IN (:num)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN X_GEN_TAC `k:num` THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`; `inv(&(SUC k))`]
      MEASURE_REAL_MARKOV_POS) THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_LT; LT_0] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[measure_null] THEN
    MATCH_MP_TAC REAL_POS_MUL_LE_ZERO THEN
    EXISTS_TAC `inv(&(SUC k))` THEN
    ASM_REWRITE_TAC[MEASURE_VALUE_POS; REAL_LT_INV_EQ; REAL_OF_NUM_LT; LT_0];
    REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV; NOT_EXISTS_THM] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= (y:real) /\ ~(&0 < y) ==> y = &0`) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP REAL_ARCH_INV_SUC_EXISTS)
      THEN
    ASM_MESON_TAC[]]);;

let MEASURE_REAL_INTEGRAL_EQ_OFF_NULL = prove
 (`!m (f:A->real) g n.
        measure_real_integrable m f /\ measure_null m n /\
        (!x. x IN measure_carrier m /\ ~(x IN n) ==> g x = f x)
        ==> measure_real_integrable m g /\
            measure_real_integral m g = measure_real_integral m f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_AE_EQ THEN
  ASM_REWRITE_TAC[measure_ae] THEN EXISTS_TAC `n:A->bool` THEN
  ASM_MESON_TAC[]);;

let MEASURE_LEVEL_UNIONS_BOUND = prove
 (`!m (f:num->A->real) b t.
        (!n. measure_real_integrable m (f n)) /\
        (!n x. x IN measure_carrier m
               ==> &0 <= f n x /\ f n x <= f (SUC n) x) /\
        (!n. measure_real_integral m (f n) <= b) /\ &0 < t
        ==> UNIONS {{x | x IN measure_carrier m /\ t < f n x} | n IN (:num)}
            IN measure_finite m /\
            t * measure_value m
                 (UNIONS {{x | x IN measure_carrier m /\ t < f n x} |
                          n IN (:num)})
            <= b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. {x | x IN measure_carrier m /\ t < (f:num->A->real) n x} IN
        measure_finite m /\
        t * measure_value m {x | x IN measure_carrier m /\ t < f n x} <= b`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(f:num->A->real) n`; `t:real`]
      MEASURE_REAL_MARKOV_POS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `measure_real_integral m ((f:num->A->real) n)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\n. {x | x IN measure_carrier m /\ t < (f:num->A->real) n x}`]
   MEASURE_INCREASING_UNIONS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[REAL_LTE_TRANS];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `UNIONS {{x | x IN measure_carrier m /\ t < (f:num->A->real) n x} |
            n IN (:num)} IN measure_finite m`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `(b:real) / t` THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_iff(concl th) then ALL_TAC
                          else failwith "not iff") THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
  EXISTS_TAC
   `\n. t * measure_value m
             {x | x IN measure_carrier m /\ t < (f:num->A->real) n x}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_LMUL THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_REWRITE_TAC[]]);;

let MEASURE_MONOTONE_CONVERGENCE_POS = prove
 (`!m (f:num->A->real) b.
        (!n. measure_real_integrable m (f n)) /\
        (!n x. x IN measure_carrier m
               ==> &0 <= f n x /\ f n x <= f (SUC n) x) /\
        (!n. measure_real_integral m (f n) <= b)
        ==> ?g. measure_real_integrable m g /\
                measure_ae m (\x. ((\n. f n x) ---> g x) sequentially) /\
                ((\n. measure_real_integral m (f n)) --->
                 measure_real_integral m g) sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `L = \k. UNIONS {{x | x IN measure_carrier m /\
                         &(SUC k) < (f:num->A->real) n x} | n IN (:num)}` THEN
  SUBGOAL_THEN
   `!k. (L:num->A->bool) k IN measure_finite m /\
        &(SUC k) * measure_value m (L k) <= b`
  ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[] THEN GEN_TAC THEN
    MATCH_MP_TAC MEASURE_LEVEL_UNIONS_BOUND THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_0];
    ALL_TAC] THEN
  ABBREV_TAC `N = INTERS {(L:num->A->bool) k | k IN (:num)}` THEN
  SUBGOAL_THEN `!k. (N:A->bool) SUBSET (L:num->A->bool) k` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_null m (N:A->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(N:A->bool) IN measure_finite m` ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `(L:num->A->bool) 0` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "N" THEN MATCH_MP_TAC MEASURE_SETS_INTERS_SEQ THEN
      ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_null] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= (v:real) /\ ~(&0 < v) ==> v = &0`) THEN
    REWRITE_TAC[MEASURE_VALUE_POS] THEN
    DISCH_THEN(MP_TAC o SPEC `b:real` o MATCH_MP REAL_ARCH) THEN
    DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
    SUBGOAL_THEN `&(SUC k) * measure_value m (N:A->bool) <= b` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&(SUC k) * measure_value m ((L:num->A->bool) k)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC MEASURE_VALUE_MONO THEN
      ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
      `!b x y. (b:real) < x /\ x <= y ==> y <= b ==> F`) THEN
    EXISTS_TAC `&k * measure_value m (N:A->bool)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[MEASURE_VALUE_POS; REAL_OF_NUM_LE] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN measure_carrier m /\ ~(x IN N)
        ==> ?l. ((\n. (f:num->A->real) n x) ---> l) sequentially`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?k. ~((x:A) IN (L:num->A->bool) k)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~((x:A) IN N)` THEN EXPAND_TAC "N" THEN
      REWRITE_TAC[INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CONVERGENT_REAL_BOUNDED_MONOTONE THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[real_bounded; FORALL_IN_IMAGE; IN_UNIV] THEN
    EXISTS_TAC `&(SUC k):real` THEN X_GEN_TAC `n:num` THEN
    UNDISCH_TAC `~((x:A) IN (L:num->A->bool) k)` THEN EXPAND_TAC "L" THEN
    REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    SUBGOAL_THEN `&0 <= (f:num->A->real) n x` MP_TAC THENL
     [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x. if x IN N then &0
        else @l. ((\n. (f:num->A->real) n x) ---> l) sequentially` THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\n x. if x IN N then &0 else (f:num->A->real) n x`;
    `\x. if x IN N then &0
         else @l. ((\n. (f:num->A->real) n x) ---> l) sequentially`;
    `b:real`] MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n. measure_real_integrable m
          (\x. if x IN N then &0 else (f:num->A->real) n x) /\
        measure_real_integral m (\x. if x IN N then &0 else f n x) =
        measure_real_integral m (f n)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_OFF_NULL THEN
    EXISTS_TAC `N:A->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REALLIM_CONST] THEN
      CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[measure_ae] THEN EXISTS_TAC `N:A->bool` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[]);;

let MEASURE_MONOTONE_CONVERGENCE = prove
 (`!m (f:num->A->real) b.
        (!n. measure_real_integrable m (f n)) /\
        measure_ae m (\x. !n. &0 <= f n x /\ f n x <= f (SUC n) x) /\
        (!n. measure_real_integral m (f n) <= b)
        ==> ?g. measure_real_integrable m g /\
                measure_ae m (\x. ((\n. f n x) ---> g x) sequentially) /\
                ((\n. measure_real_integral m (f n)) --->
                 measure_real_integral m g) sequentially`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `z:A->bool` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`m:A measure_space`;
    `\n x. if x IN z then &0 else (f:num->A->real) n x`; `b:real`]
    MEASURE_MONOTONE_CONVERGENCE_POS) THEN
  REWRITE_TAC[measure_ae] THEN
  SUBGOAL_THEN
   `!n. measure_real_integrable m
          (\x. if x IN z then &0 else (f:num->A->real) n x) /\
        measure_real_integral m (\x. if x IN z then &0 else f n x) =
        measure_real_integral m (f n)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_OFF_NULL THEN
    EXISTS_TAC `z:A->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `w:A->bool` STRIP_ASSUME_TAC)
     ASSUME_TAC))) THEN
  EXISTS_TAC `g:A->real` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `(z:A->bool) UNION w` THEN
  ASM_SIMP_TAC[MEASURE_NULL_UNION; IN_UNION; DE_MORGAN_THM] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sections of sets of finite product measure: boxes, unions, differences,   *)
(* monotone limits, approximation by countable unions of boxes, null         *)
(* sections.                                                                 *)
(* ------------------------------------------------------------------------- *)

let PROD_MEASURE_CARRIER = prove
 (`!m1 m2. measure_carrier (prod_measure (m1:A measure_space) (m2:B
   measure_space)) =
           measure_carrier (m1:A measure_space) CROSS
           measure_carrier (m2:B measure_space)`,
  REWRITE_TAC[PROD_MEASURE_CARA]);;

let TP_AE_EQ = prove
 (`!m1 m2 (e:A#B->bool) g.
        e IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae m1 (\x. {y | (x:A,y:B) IN (e)} IN measure_finite m2 /\
                           measure_value m2 {y | (x:A,y:B) IN (e)} = g x) /\
        measure_real_integrable m1 g /\
        measure_real_integral m1 g = measure_value (prod_measure (m1:A
          measure_space) (m2:B measure_space)) e
        ==> (e) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (e)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `g:A->real`;
                 `\x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN
                   (e)}`]
    MEASURE_REAL_INTEGRAL_AE_EQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x. {y | (x:A,y:B) IN (e)} IN measure_finite (m2:B
      measure_space) /\
                    measure_value m2 {y | (x:A,y:B) IN (e)} = (g:A->real) x`
                      THEN
    ASM_SIMP_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x. {y | (x:A,y:B) IN (e)} IN measure_finite (m2:B
      measure_space) /\
                    measure_value m2 {y | (x:A,y:B) IN (e)} = (g:A->real) x`
                      THEN
    ASM_SIMP_TAC[]]);;

let TP_RECT = prove
 (`!m1 m2 (s:A->bool) (t:B->bool).
        s IN measure_finite m1 /\ t IN measure_finite m2 ==> (s CROSS t) IN
          measure_finite (prod_measure (m1:A measure_space) (m2:B
            measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (s CROSS t)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (s CROSS t)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (s CROSS t)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (s CROSS t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TP_AE_EQ THEN
  EXISTS_TAC `\x:A. if x IN s then measure_value (m2:B measure_space) t
                    else &0` THEN
  ASM_SIMP_TAC[PROD_MEASURE_RECTANGLE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_CROSS] THEN ASM_CASES_TAC `(x:A) IN s` THEN
    ASM_REWRITE_TAC[EMPTY_GSPEC; MEASURE_FINITE_EMPTY; MEASURE_VALUE_EMPTY] THEN
    REWRITE_TAC[SET_RULE `{y:B | y IN t} = t`] THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`m1:A measure_space`; `(\i:num. s):num->A->bool`;
                   `(\i:num. measure_value (m2:B measure_space) t)`;
                   `{0}`] MEASURE_REAL_INTEGRAL_STEPS) THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING; SUM_SING; MEASURE_VALUE_POS] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC]);;

let TP_UNION = prove
 (`!m1 m2 (e:A#B->bool) f.
        (e) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (e)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (e) /\ (f) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
            measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (f)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (f) /\ DISJOINT e f ==> (e UNION f) IN measure_finite (prod_measure
            (m1:A measure_space) (m2:B measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (e UNION f)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e UNION f)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e UNION f)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (e UNION f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TP_AE_EQ THEN
  EXISTS_TAC `\x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN (e)} +
                  measure_value m2 {y | (x:A,y:B) IN (f)}` THEN
  MP_TAC(ISPECL [`m1:A measure_space`;
                 `\x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN
                   (e)}`;
                 `\x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN
                   (f)}`]
    MEASURE_REAL_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MEASURE_FINITE_UNION; MEASURE_VALUE_DISJOINT_UNION] THEN
  MATCH_MP_TAC MEASURE_AE_MONO THEN
  EXISTS_TAC `\x. {y | (x:A,y:B) IN (e)} IN measure_finite (m2:B measure_space)
    /\
                  {y | (x:A,y:B) IN (f)} IN measure_finite m2` THEN
  ASM_REWRITE_TAC[MEASURE_AE_AND] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `{y | (x:A,y:B) IN (e UNION f)} = {y | (x:A,y:B) IN (e)} UNION
    {y | (x:A,y:B) IN (f)}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_FINITE_UNION] THEN
  MATCH_MP_TAC MEASURE_VALUE_DISJOINT_UNION THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `DISJOINT (e:A#B->bool) f` THEN SET_TAC[]);;

let TP_DIFF = prove
 (`!m1 m2 (e:A#B->bool) f.
        (e) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (e)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (e) /\ (f) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
            measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (f)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (f) /\ e SUBSET f ==> (f DIFF e) IN measure_finite (prod_measure
            (m1:A measure_space) (m2:B measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (f DIFF e)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f DIFF e)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f DIFF e)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (f DIFF e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TP_AE_EQ THEN
  EXISTS_TAC `\x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN (f)} -
                  measure_value m2 {y | (x:A,y:B) IN (e)}` THEN
  MP_TAC(ISPECL [`m1:A measure_space`;
                 `\x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN
                   (f)}`;
                 `\x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN
                   (e)}`]
    MEASURE_REAL_INTEGRAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MEASURE_FINITE_DIFF; MEASURE_FINITE_IMP_SETS;
               MEASURE_VALUE_DIFF_SUBSET] THEN
  MATCH_MP_TAC MEASURE_AE_MONO THEN
  EXISTS_TAC `\x. {y | (x:A,y:B) IN (e)} IN measure_finite (m2:B measure_space)
    /\
                  {y | (x:A,y:B) IN (f)} IN measure_finite m2` THEN
  ASM_REWRITE_TAC[MEASURE_AE_AND] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `{y | (x:A,y:B) IN (f DIFF e)} = {y | (x:A,y:B) IN (f)} DIFF {y
    | (x:A,y:B) IN (e)}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_FINITE_DIFF; MEASURE_FINITE_IMP_SETS] THEN
  MATCH_MP_TAC MEASURE_VALUE_DIFF_SUBSET THEN
  ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
  UNDISCH_TAC `(e:A#B->bool) SUBSET f` THEN SET_TAC[]);;

let TP_INCREASING = prove
 (`!m1 m2 (e:num->A#B->bool) u.
        (!n. (e n) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (e n)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e n)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e n)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (e n)) /\ (!n. e n SUBSET e(SUC n)) /\
        UNIONS {e n | n IN (:num)} = u /\ u IN measure_finite (prod_measure
          (m1:A measure_space) (m2:B measure_space))
        ==> (u) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (u)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x n. x IN measure_carrier (m1:A measure_space) /\
          (!n. {y | (x:A,y:B) IN (e n)} IN measure_finite (m2:B measure_space))
          ==> measure_value m2 {y | (x:A,y:B) IN (e n)} <=
              measure_value m2 {y | (x:A,y:B) IN (e(SUC n))}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_VALUE_MONO THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
    UNDISCH_TAC `!n. (e:num->A#B->bool) n SUBSET e(SUC n)` THEN
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`;
    `\n x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN
      ((e:num->A#B->bool) n)}`;
    `measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
      (u:A#B->bool)`] MEASURE_MONOTONE_CONVERGENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `\x. !n. {y | (x:A,y:B) IN ((e:num->A#B->bool) n)} IN
                          measure_finite (m2:B measure_space)` THEN
      ASM_REWRITE_TAC[MEASURE_AE_COUNTABLE] THEN
      ASM_SIMP_TAC[MEASURE_VALUE_POS];
      GEN_TAC THEN MATCH_MP_TAC MEASURE_VALUE_MONO THEN
      ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
      EXPAND_TAC "u" THEN REWRITE_TAC[MEASURE_SEQ_SUBSET_UNIONS]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(u:A#B->bool) IN measure_finite (prod_measure (m1:A
    measure_space) (m2:B measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (u:A#B->bool)}
          IN measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u:A#B->bool)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u:A#B->bool)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (u:A#B->bool)` (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC TP_AE_EQ THEN EXISTS_TAC `g:A->real` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\x. (!n. {y | (x:A,y:B) IN ((e:num->A#B->bool) n)} IN
               measure_finite (m2:B measure_space)) /\
          ((\n. measure_value m2 {y | (x:A,y:B) IN (e n)}) ---> (g:A->real) x)
          sequentially` THEN
    ASM_REWRITE_TAC[MEASURE_AE_AND; MEASURE_AE_COUNTABLE] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{y | (x:A,y:B) IN (u)} = UNIONS {{y | (x:A,y:B) IN ((e:num->A#B->bool)
       n)} | n IN (:num)}`
    SUBST1_TAC THENL
     [EXPAND_TAC "u" THEN
      REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m2:B measure_space`;
                   `\n. {y | (x:A,y:B) IN ((e:num->A#B->bool) n)}`]
      MEASURE_INCREASING_UNIONS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN GEN_TAC THEN
      UNDISCH_TAC `!n. (e:num->A#B->bool) n SUBSET e(SUC n)` THEN
      DISCH_THEN(MP_TAC o SPEC `n:num`) THEN SET_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `UNIONS {{y | (x:A,y:B) IN ((e:num->A#B->bool) n)} | n IN (:num)} IN
      measure_finite (m2:B measure_space)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `(g:A->real) x` THEN GEN_TAC THEN
      MP_TAC(ISPECL
       [`\n. measure_value (m2:B measure_space)
               {y | (x:A,y:B) IN ((e:num->A#B->bool) n)}`;
        `(g:A->real) x`; `n:num`] REALLIM_INCREASING_LE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> if is_iff(concl th) then ALL_TAC
                            else failwith "not iff") THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(ISPEC `sequentially:num net`
      REALLIM_UNIQUE) THEN
    EXISTS_TAC `\n. measure_value (m2:B measure_space)
                      {y | (x:A,y:B) IN ((e:num->A#B->bool) n)}` THEN
    ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY];
    MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B measure_space))`;
      `e:num->A#B->bool`]
      MEASURE_INCREASING_UNIONS) THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `sequentially:num net` REALLIM_UNIQUE) THEN
    EXISTS_TAC `\n. measure_value (prod_measure (m1:A measure_space) (m2:B
      measure_space)) ((e:num->A#B->bool) n)` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY]]);;

let TP_DECREASING = prove
 (`!m1 m2 (e:num->A#B->bool) u.
        (!n. (e n) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (e n)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e n)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e n)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (e n)) /\ (!n. e(SUC n) SUBSET e n) /\
        INTERS {e n | n IN (:num)} = u
        ==> (u) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (u)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. (e:num->A#B->bool) n SUBSET e 0` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[SUBSET_REFL] THEN
    ASM_SMT_TAC[SUBSET_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ((e:num->A#B->bool) 0 DIFF e n) IN measure_finite
    (prod_measure (m1:A measure_space) (m2:B measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN
          ((e:num->A#B->bool) 0 DIFF e n)} IN measure_finite (m2:B
            measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN ((e:num->A#B->bool) 0 DIFF e n)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN ((e:num->A#B->bool) 0 DIFF e n)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          ((e:num->A#B->bool) 0 DIFF e n)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TP_DIFF THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `v = UNIONS {(e:num->A#B->bool) 0 DIFF e n | n IN (:num)}` THEN
  SUBGOAL_THEN `(v:A#B->bool) SUBSET e 0` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:A#B->bool) IN measure_finite (prod_measure (m1:A
    measure_space) (m2:B measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (v:A#B->bool)}
          IN measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (v:A#B->bool)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (v:A#B->bool)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (v:A#B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC TP_INCREASING THEN
    EXISTS_TAC `\n. (e:num->A#B->bool) 0 DIFF e n` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN UNDISCH_TAC `!n. (e:num->A#B->bool)(SUC n) SUBSET e n` THEN
      DISCH_THEN(MP_TAC o SPEC `n:num`) THEN SET_TAC[];
      MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `(e:num->A#B->bool) 0` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "v" THEN MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN
      ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `u = (e:num->A#B->bool) 0 DIFF v` SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "v"] THEN SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC TP_DIFF THEN ASM_REWRITE_TAC[]);;

let TP_FINITE_UNIONS = prove
 (`!m1 m2 N (a:num->A->bool) (b:num->B->bool).
        (!n. n < N ==> a n IN measure_finite m1 /\ b n IN measure_finite m2)
        ==> (UNIONS {a n CROSS b n | n < N}) IN measure_finite (prod_measure
          (m1:A measure_space) (m2:B measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (UNIONS {a n
          CROSS b n | n < N})} IN measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (UNIONS {a n CROSS b n | n < N})}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (UNIONS {a n CROSS b n | n < N})}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (UNIONS {a n CROSS b n | n < N})`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `UNIONS {(a:num->A->bool) n CROSS (b:num->B->bool) n | n < 0} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; LT; NOT_IN_EMPTY];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `{}:A->bool`; `{}:B->bool`] TP_RECT) THEN
    REWRITE_TAC[CROSS_EMPTY; MEASURE_FINITE_EMPTY] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "H") THEN
  ABBREV_TAC
   `v = UNIONS {(a:num->A->bool) n CROSS (b:num->B->bool) n | n < N}` THEN
  ABBREV_TAC `r = (a:num->A->bool) N CROSS (b:num->B->bool) N` THEN
  SUBGOAL_THEN
   `UNIONS {(a:num->A->bool) n CROSS (b:num->B->bool) n | n < SUC N} =
    v UNION (r DIFF (r INTER v))`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["v"; "r"] THEN
    REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNION; IN_DIFF;
                IN_INTER; LT; RIGHT_OR_DISTRIB; EXISTS_OR_THM;
                UNWIND_THM2] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:A#B->bool) IN measure_finite (prod_measure (m1:A
    measure_space) (m2:B measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (v:A#B->bool)}
          IN measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (v:A#B->bool)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (v:A#B->bool)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (v:A#B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN FIRST_ASSUM MATCH_MP_TAC THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN USE_THEN "H" MATCH_MP_TAC THEN
    UNDISCH_TAC `(n:num) < N` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:A#B->bool) IN measure_finite (prod_measure (m1:A
    measure_space) (m2:B measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (r:A#B->bool)}
          IN measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (r:A#B->bool)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (r:A#B->bool)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (r:A#B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN MATCH_MP_TAC TP_RECT THEN
    USE_THEN "H" MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((r:A#B->bool) INTER v) IN measure_finite (prod_measure (m1:A
    measure_space) (m2:B measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN ((r:A#B->bool)
          INTER v)} IN measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN ((r:A#B->bool) INTER v)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN ((r:A#B->bool) INTER v)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          ((r:A#B->bool) INTER v)` ASSUME_TAC THENL
   [ABBREV_TAC `a' = \n. (a:num->A->bool) N INTER a n` THEN
    ABBREV_TAC `b' = \n. (b:num->B->bool) N INTER b n` THEN
    SUBGOAL_THEN
     `(r:A#B->bool) INTER v =
      UNIONS {(a':num->A->bool) n CROSS (b':num->B->bool) n | n < N}`
    SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["v"; "r"; "a'"; "b'"] THEN
      REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; UNIONS_GSPEC; IN_ELIM_THM;
                  IN_INTER; IN_CROSS] THEN MESON_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXPAND_TAC ["a'"; "b'"] THEN REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "H" (MP_TAC o SPEC `N:num`) THEN
    USE_THEN "H" (MP_TAC o SPEC `n:num`) THEN
    ASM_SIMP_TAC[ARITH_RULE `n < N ==> n < SUC N`; ARITH_RULE `N < SUC N`;
                 MEASURE_FINITE_INTER; MEASURE_FINITE_IMP_SETS];
    ALL_TAC] THEN
  MATCH_MP_TAC TP_UNION THEN
  ASM_REWRITE_TAC[SET_RULE `!v r:C->bool. DISJOINT v (r DIFF (r INTER v))`] THEN
  MATCH_MP_TAC TP_DIFF THEN ASM_REWRITE_TAC[INTER_SUBSET]);;

let TP_RECT_SEQ = prove
 (`!m1 m2 (a:num->A->bool) (b:num->B->bool) u.
        (!n. a n IN measure_finite m1 /\ b n IN measure_finite m2) /\
        UNIONS {a n CROSS b n | n IN (:num)} = u /\
        u IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space))
        ==> (u) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (u)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TP_INCREASING THEN
  EXISTS_TAC
   `\N. UNIONS {(a:num->A->bool) n CROSS (b:num->B->bool) n | n < N}` THEN
  ASM_SIMP_TAC[TP_FINITE_UNIONS] THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
    MESON_TAC[ARITH_RULE `!n N. n < N ==> n < SUC N`];
    EXPAND_TAC "u" THEN
    REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    MESON_TAC[ARITH_RULE `!n. n < SUC n`]]);;

let TP_RECT_COUNTABLE = prove
 (`!m1 m2 (c:(A#B->bool)->bool) u.
        COUNTABLE c /\
        (!r. r IN c ==> ?s t. s IN measure_finite m1 /\
                              t IN measure_finite m2 /\ r = s CROSS t) /\
        UNIONS c = u /\ u IN measure_finite (prod_measure (m1:A measure_space)
          (m2:B measure_space))
        ==> (u) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (u)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (u)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `({}:A#B->bool) INSERT c` COUNTABLE_AS_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COUNTABLE_INSERT; NOT_INSERT_EMPTY]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:num->A#B->bool`) THEN
  SUBGOAL_THEN
   `!n. ?s t. s IN measure_finite (m1:A measure_space) /\
              t IN measure_finite (m2:B measure_space) /\
              (q:num->A#B->bool) n = s CROSS t`
  MP_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(q:num->A#B->bool) n IN {} INSERT c` MP_TAC THENL
     [ASM_REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`{}:A->bool`; `{}:B->bool`] THEN
      ASM_REWRITE_TAC[CROSS_EMPTY; MEASURE_FINITE_EMPTY];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool`
    (X_CHOOSE_THEN `b:num->B->bool` ASSUME_TAC)) THEN
  MATCH_MP_TAC TP_RECT_SEQ THEN
  MAP_EVERY EXISTS_TAC [`a:num->A->bool`; `b:num->B->bool`] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "u" THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `UNIONS(({}:A#B->bool) INSERT c)` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[UNIONS_IMAGE; UNIONS_GSPEC; IN_UNIV];
    REWRITE_TAC[UNIONS_INSERT; UNION_EMPTY]]);;

let TP_APPROX = prove
 (`!m1 m2 (e:A#B->bool).
        e IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space))
        ==> ?f. (f) IN measure_finite (prod_measure (m1:A measure_space) (m2:B
          measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (f)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (f) /\ e SUBSET f /\ measure_null (prod_measure (m1:A measure_space)
            (m2:B measure_space)) (f DIFF e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k. ?c. COUNTABLE c /\
            (!r. r IN c ==> ?s t. s IN measure_finite (m1:A measure_space) /\
                                  t IN measure_finite (m2:B measure_space) /\
                                  r = s CROSS t) /\
            e SUBSET UNIONS c /\ UNIONS c IN measure_finite (prod_measure (m1:A
              measure_space) (m2:B measure_space)) /\
            measure_value (prod_measure (m1:A measure_space) (m2:B
              measure_space)) (UNIONS c) <=
            measure_value (prod_measure (m1:A measure_space) (m2:B
              measure_space)) e + inv(&(SUC k))`
  MP_TAC THENL
   [X_GEN_TAC `k:num` THEN
    MP_TAC(ISPECL [`covering_sums {z | ?s t. s IN measure_finite (m1:A
      measure_space) /\ t IN measure_finite (m2:B measure_space) /\ z = (s
        CROSS t,measure_value m1 s * measure_value m2 t)} (e)`;
                   `measure_value (prod_measure (m1:A measure_space) (m2:B
                     measure_space)) e + inv(&(SUC k))`] INF_APPROACH) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PROD_MEASURE_VALUE] THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROD_MEASURE_FINITE]) THEN
        SIMP_TAC[];
        EXISTS_TAC `&0:real` THEN X_GEN_TAC `r:real` THEN DISCH_TAC THEN
        MATCH_MP_TAC(ISPECL [`{z | ?s t. s IN measure_finite (m1:A
          measure_space) /\ t IN measure_finite (m2:B measure_space) /\ z = (s
            CROSS t,measure_value m1 s * measure_value m2 t)}`; `e:A#B->bool`]
              COVERING_SUMS_POS) THEN
        CONJ_TAC THENL
         [ACCEPT_TAC(SPECL [`m1:A measure_space`; `m2:B measure_space`]
            PROD_COSTS_POS);
          FIRST_ASSUM ACCEPT_TAC];
        REWRITE_TAC[REAL_LT_ADDR; REAL_LT_INV_EQ; REAL_OF_NUM_LT; LT_0]];
      ALL_TAC] THEN
    REWRITE_TAC[PROD_COVERING_SUMS; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `a:num->A->bool` (X_CHOOSE_THEN `b:num->B->bool`
        STRIP_ASSUME_TAC)) ASSUME_TAC)) THEN
    EXISTS_TAC `{(a:num->A->bool) n CROSS (b:num->B->bool) n | n IN (:num)}`
      THEN
    MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B measure_space))`;
                   `\n. (a:num->A->bool) n CROSS (b:num->B->bool) n`;
                   `r:real`] MEASURE_VALUE_COUNTABLE_SUBADDITIVE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[PROD_MEASURE_RECTANGLE]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[]) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN
      REWRITE_TAC[NUM_COUNTABLE];
      REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV] THEN ASM_MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `r:real` THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->(A#B->bool)->bool` ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!k. ?d. COUNTABLE d /\
            (!r. r IN d ==> ?s t. s IN measure_finite (m1:A measure_space) /\
                                  t IN measure_finite (m2:B measure_space) /\
                                  r = s CROSS t) /\
            INTERS {UNIONS((c:num->(A#B->bool)->bool) j) | j <= k} =
            UNIONS d`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `(c:num->(A#B->bool)->bool) 0` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[LE; INTERS_GSPEC; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:(A#B->bool)->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `{(r:A#B->bool) INTER s |
                 r IN d /\ s IN (c:num->(A#B->bool)->bool)(SUC k)}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`r:A#B->bool`; `s:A#B->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `?s1 t1. s1 IN measure_finite (m1:A measure_space) /\
                t1 IN measure_finite (m2:B measure_space) /\
                (r:A#B->bool) = s1 CROSS t1`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `?s2 t2. s2 IN measure_finite (m1:A measure_space) /\
                t2 IN measure_finite (m2:B measure_space) /\
                (s:A#B->bool) = s2 CROSS t2`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`(s1:A->bool) INTER s2`; `(t1:B->bool) INTER t2`]
        THEN
      ASM_SIMP_TAC[INTER_CROSS; MEASURE_FINITE_INTER; MEASURE_FINITE_IMP_SETS];
      SUBGOAL_THEN
       `INTERS {UNIONS((c:num->(A#B->bool)->bool) j) | j <= SUC k} =
        INTERS {UNIONS(c j) | j <= k} INTER UNIONS(c(SUC k))`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; INTERS_GSPEC; IN_ELIM_THM; IN_INTER; LE] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM SUBST1_TAC THEN
      REWRITE_TAC[EXTENSION; UNIONS_GSPEC] THEN
      REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; IN_INTER] THEN MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->(A#B->bool)->bool` ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!k. UNIONS((d:num->(A#B->bool)->bool) k) IN measure_finite (prod_measure
     (m1:A measure_space) (m2:B measure_space))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `UNIONS((c:num->(A#B->bool)->bool) k)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_SETS_UNIONS THEN ASM_REWRITE_TAC[SUBSET] THEN
      X_GEN_TAC `r:A#B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `?s t. s IN measure_finite (m1:A measure_space) /\
              t IN measure_finite (m2:B measure_space) /\
              (r:A#B->bool) = s CROSS t`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ASM_SIMP_TAC[PROD_RECTANGLE_SETS]];
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `INTERS {UNIONS((c:num->(A#B->bool)->bool) j) | j <= k} SUBSET
        UNIONS(c k)`
      MP_TAC THENL
       [REWRITE_TAC[SUBSET; INTERS_GSPEC; IN_ELIM_THM] THEN
        MESON_TAC[LE_REFL];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. (UNIONS((d:num->(A#B->bool)->bool) k)) IN measure_finite
    (prod_measure (m1:A measure_space) (m2:B measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN
          (UNIONS((d:num->(A#B->bool)->bool) k))} IN measure_finite (m2:B
            measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (UNIONS((d:num->(A#B->bool)->bool)
            k))}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (UNIONS((d:num->(A#B->bool)->bool)
            k))}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (UNIONS((d:num->(A#B->bool)->bool) k))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TP_RECT_COUNTABLE THEN
    EXISTS_TAC `(d:num->(A#B->bool)->bool) k` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = INTERS {UNIONS((d:num->(A#B->bool)->bool) k) | k IN (:num)}` THEN
  SUBGOAL_THEN `(f:A#B->bool) IN measure_finite (prod_measure (m1:A
    measure_space) (m2:B measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (f:A#B->bool)}
          IN measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f:A#B->bool)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (f:A#B->bool)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (f:A#B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC TP_DECREASING THEN
    EXISTS_TAC `\k. UNIONS((d:num->(A#B->bool)->bool) k)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `INTERS {UNIONS((c:num->(A#B->bool)->bool) j) | j <= SUC n} SUBSET
      INTERS {UNIONS(c j) | j <= n}`
    MP_TAC THENL
     [REWRITE_TAC[SUBSET_INTERS; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[SUBSET; INTERS_GSPEC; IN_ELIM_THM] THEN
      ASM_SMT_TAC[ARITH_RULE `!j n. j <= n ==> j <= SUC n`];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A#B->bool) SUBSET f` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[SUBSET_INTERS; FORALL_IN_GSPEC; IN_UNIV]
     THEN
    X_GEN_TAC `k:num` THEN
    SUBGOAL_THEN
     `(e:A#B->bool) SUBSET
      INTERS {UNIONS((c:num->(A#B->bool)->bool) j) | j <= k}`
    MP_TAC THENL
     [REWRITE_TAC[SUBSET_INTERS; FORALL_IN_GSPEC] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
     (f:A#B->bool) <=
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          e + inv(&(SUC k))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
       (UNIONS((c:num->(A#B->bool)->bool) k))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_VALUE_MONO THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `UNIONS((d:num->(A#B->bool)->bool) k)` THEN CONJ_TAC THENL
     [EXPAND_TAC "f" THEN
      REWRITE_TAC[SUBSET; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[];
      SUBGOAL_THEN
       `INTERS {UNIONS((c:num->(A#B->bool)->bool) j) | j <= k} SUBSET
        UNIONS(c k)`
      MP_TAC THENL
       [REWRITE_TAC[SUBSET; INTERS_GSPEC; IN_ELIM_THM] THEN
        MESON_TAC[LE_REFL];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  EXISTS_TAC `f:A#B->bool` THEN ASM_REWRITE_TAC[measure_null] THEN
  SUBGOAL_THEN `(f:A#B->bool) DIFF e IN measure_finite (prod_measure (m1:A
    measure_space) (m2:B measure_space))` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_DIFF THEN ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_VALUE_DIFF_SUBSET; MEASURE_FINITE_IMP_SETS] THEN
  MATCH_MP_TAC(REAL_ARITH `!a b. (b:real) <= a /\ a <= b ==> a - b = &0`) THEN
  ASM_SIMP_TAC[MEASURE_VALUE_MONO; MEASURE_FINITE_IMP_SETS] THEN
  MATCH_MP_TAC(REAL_ARITH `!a b. ~((b:real) < a) ==> a <= b`) THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `measure_value (prod_measure (m1:A measure_space) (m2:B
    measure_space)) (f:A#B->bool) - measure_value (prod_measure (m1:A
      measure_space) (m2:B measure_space)) e`
    REAL_ARCH_INV_SUC_EXISTS) THEN
  ASM_REWRITE_TAC[REAL_SUB_LT] THEN DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
  MATCH_MP_TAC(REAL_ARITH `!a b c. (c:real) < a - b ==> a <= b + c ==> F`) THEN
  ASM_REWRITE_TAC[]);;

let PROD_NULL_SECTIONS = prove
 (`!m1 m2 (e:A#B->bool).
        measure_null (prod_measure (m1:A measure_space) (m2:B measure_space)) e
        ==> measure_ae m1 (\x. measure_null m2 {y | (x:A,y:B) IN (e)})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `e:A#B->bool`]
    TP_APPROX) THEN
  ASM_SIMP_TAC[MEASURE_NULL_IMP_FINITE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A#B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `measure_value (prod_measure (m1:A measure_space) (m2:B
    measure_space)) (f:A#B->bool) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B measure_space))`;
     `f:A#B->bool`; `e:A#B->bool`]
      MEASURE_VALUE_SPLIT) THEN
    ASM_SIMP_TAC[MEASURE_NULL_IMP_SETS] THEN
    SUBGOAL_THEN `(f:A#B->bool) INTER e = e` SUBST1_TAC THENL
     [MP_TAC(ASSUME `(e:A#B->bool) SUBSET f`) THEN SET_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[measure_null]) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`;
                 `\x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN
                   (f)}`]
    MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
  ASM_REWRITE_TAC[MEASURE_VALUE_POS] THEN DISCH_TAC THEN
  MATCH_MP_TAC MEASURE_AE_MONO THEN
  EXISTS_TAC `\x. {y | (x:A,y:B) IN (f)} IN measure_finite (m2:B measure_space)
    /\
                  measure_value m2 {y | (x:A,y:B) IN (f)} = &0` THEN
  ASM_REWRITE_TAC[MEASURE_AE_AND] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `{y | (x:A,y:B) IN (f)}` THEN
  ASM_REWRITE_TAC[measure_null] THEN
  MP_TAC(ASSUME `(e:A#B->bool) SUBSET f`) THEN SET_TAC[]);;

let TONELLI_SETS = prove
 (`!m1 m2 (e:A#B->bool). e IN measure_finite (prod_measure (m1:A measure_space)
   (m2:B measure_space)) ==> (e) IN measure_finite (prod_measure (m1:A
     measure_space) (m2:B measure_space)) /\
        measure_ae (m1:A measure_space) (\x. {y | (x:A,y:B) IN (e)} IN
          measure_finite (m2:B measure_space)) /\
        measure_real_integrable (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e)}) /\
        measure_real_integral (m1:A measure_space) (\x. measure_value (m2:B
          measure_space) {y | (x:A,y:B) IN (e)}) =
        measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
          (e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `e:A#B->bool`]
    TP_APPROX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A#B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `(f:A#B->bool) DIFF e`] PROD_NULL_SECTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC TP_AE_EQ THEN
  EXISTS_TAC `\x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN (f)}`
    THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x. {y | (x:A,y:B) IN (f)} IN measure_finite (m2:B
      measure_space) /\
                    measure_null m2 {y | (x:A,y:B) IN (f DIFF e)}` THEN
    ASM_REWRITE_TAC[MEASURE_AE_AND] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `{y | (x:A,y:B) IN (f)}`; `{y |
      (x:A,y:B) IN (e)}`;
                   `{y | (x:A,y:B) IN (f DIFF e)}`] MEASURE_NULL_DIFF_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN CONJ_TAC THENL
       [MP_TAC(ASSUME `(e:A#B->bool) SUBSET f`) THEN SET_TAC[];
        MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B
          measure_space))`; `e:A#B->bool`]
          MEASURE_SETS_SUBSET_CARRIER) THEN
        ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS; PROD_MEASURE_CARRIER] THEN
        REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
        MESON_TAC[]];
      ASM_SIMP_TAC[]];
    MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B measure_space))`;
      `f:A#B->bool`; `e:A#B->bool`]
      MEASURE_VALUE_SPLIT) THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
    SUBGOAL_THEN `(f:A#B->bool) INTER e = e` SUBST1_TAC THENL
     [MP_TAC(ASSUME `(e:A#B->bool) SUBSET f`) THEN SET_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[measure_null]) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Fubini's theorem for real functions integrable on the product.            *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_POS_LE = prove
 (`!m (f:A->real).
        measure_real_integrable m f /\
        (!x. x IN measure_carrier m ==> &0 <= f x)
        ==> &0 <= measure_real_integral m f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. &0:real`; `f:A->real`]
    MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ASM_SIMP_TAC[REAL_LE_REFL; MEASURE_REAL_INTEGRAL_ZERO;
               MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE]);;

let MEASURE_REAL_INTEGRAL_SUM = prove
 (`!m (f:I->A->real) s.
        FINITE s /\ (!i. i IN s ==> measure_real_integrable m (f i))
        ==> measure_real_integrable m (\x. sum s (\i. f i x)) /\
            measure_real_integral m (\x. sum s (\i. f i x)) =
            sum s (\i. measure_real_integral m (f i))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[SUM_CLAUSES; MEASURE_REAL_INTEGRAL_ZERO; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `t:I->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[SUM_CLAUSES] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `(f:I->A->real) a`;
                 `\x. sum t (\i. (f:I->A->real) i x)`]
    MEASURE_REAL_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let MEASURE_AE_FINITE_FORALL = prove
 (`!m (P:I->A->bool) s.
        FINITE s /\ (!i. i IN s ==> measure_ae m (P i))
        ==> measure_ae m (\x. !i. i IN s ==> P i x)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `t:I->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[MEASURE_AE_AND; ETA_AX]);;

let PROD_FUBINI_STEPS = prove
 (`!m1 m2 (e:I->A#B->bool) c s.
        FINITE s /\
        (!i. i IN s ==> e i IN measure_finite (prod_measure (m1:A
          measure_space) (m2:B measure_space)) /\ &0 <= c i)
        ==> measure_ae m1
              (\x. measure_real_integrable m2
                     (\y. sum s (\i. if (x,y) IN e i then c i else &0))) /\
            measure_real_integrable m1
              (\x. measure_real_integral m2
                     (\y. sum s (\i. if (x,y) IN e i then c i else &0))) /\
            measure_real_integral m1
              (\x. measure_real_integral m2
                     (\y. sum s (\i. if (x,y) IN e i then c i else &0))) =
            sum s (\i. c i * measure_value (prod_measure (m1:A measure_space)
              (m2:B measure_space)) (e i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_ae (m1:A measure_space)
     (\x. !i. i IN s ==> {y | (x:A,y:B) IN ((e:I->A#B->bool) i)} IN
                         measure_finite (m2:B measure_space))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_FINITE_FORALL THEN ASM_SIMP_TAC[TONELLI_SETS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae (m1:A measure_space)
     (\x. measure_real_integrable (m2:B measure_space)
           (\y. sum s (\i. if (x,y) IN (e:I->A#B->bool) i then c i else &0)) /\
          measure_real_integral m2
           (\y. sum s (\i. if (x,y) IN e i then c i else &0)) =
          sum s (\i. c i * measure_value m2 {y | (x:A,y:B) IN (e i)}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\x. !i. i IN s ==> {y | (x:A,y:B) IN ((e:I->A#B->bool) i)} IN
                         measure_finite (m2:B measure_space)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `\i. {y | (x:A,y:B) IN
      ((e:I->A#B->bool) i)}`;
                   `c:I->real`; `s:I->bool`] MEASURE_REAL_INTEGRAL_STEPS) THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`;
    `\i x. (c:I->real) i *
           measure_value (m2:B measure_space) {y | (x:A,y:B) IN
             ((e:I->A#B->bool) i)}`;
    `s:I->bool`] MEASURE_REAL_INTEGRAL_SUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`;
      `\x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN
        ((e:I->A#B->bool) i)}`;
      `(c:I->real) i`] MEASURE_REAL_INTEGRAL_LMUL) THEN
    ASM_SIMP_TAC[TONELLI_SETS];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `sum s (\i. measure_real_integral (m1:A measure_space)
                (\x. (c:I->real) i * measure_value (m2:B measure_space)
                                       {y | (x:A,y:B) IN ((e:I->A#B->bool)
                                         i)})) =
    sum s (\i. c i * measure_value (prod_measure (m1:A measure_space) (m2:B
      measure_space)) (e i))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m1:A measure_space`;
      `\x. measure_value (m2:B measure_space) {y | (x:A,y:B) IN
        ((e:I->A#B->bool) i)}`;
      `(c:I->real) i`] MEASURE_REAL_INTEGRAL_LMUL) THEN
    ASM_SIMP_TAC[TONELLI_SETS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`;
    `\x. sum s (\i. (c:I->real) i *
                    measure_value (m2:B measure_space)
                      {y | (x:A,y:B) IN ((e:I->A#B->bool) i)})`;
    `\x. measure_real_integral (m2:B measure_space)
           (\y. sum s (\i. if (x,y) IN (e:I->A#B->bool) i then (c:I->real) i
                           else &0))`]
    MEASURE_REAL_INTEGRAL_AE_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\x. measure_real_integrable (m2:B measure_space)
           (\y. sum s (\i. if (x,y) IN (e:I->A#B->bool) i then c i else &0)) /\
          measure_real_integral m2
           (\y. sum s (\i. if (x,y) IN e i then c i else &0)) =
          sum s (\i. c i * measure_value m2 {y | (x:A,y:B) IN (e i)})` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_AE_MONO THEN
  EXISTS_TAC
   `\x. measure_real_integrable (m2:B measure_space)
         (\y. sum s (\i. if (x,y) IN (e:I->A#B->bool) i then c i else &0)) /\
        measure_real_integral m2
         (\y. sum s (\i. if (x,y) IN e i then c i else &0)) =
        sum s (\i. c i * measure_value m2 {y | (x:A,y:B) IN (e i)})` THEN
  ASM_SIMP_TAC[]);;

let PROD_FUBINI_MONOTONE = prove
 (`!m1 m2 (s:num->A#B->real) f l.
        (!n z. z IN measure_carrier (prod_measure (m1:A measure_space) (m2:B
          measure_space))
               ==> &0 <= s n z /\ s n z <= s (SUC n) z) /\
        (!z. z IN measure_carrier (prod_measure (m1:A measure_space) (m2:B
          measure_space))
             ==> ((\n. s n z) ---> f z) sequentially) /\
        (!n. measure_ae m1 (\x. measure_real_integrable m2 (\y. s n (x,y)))) /\
        (!n. measure_real_integrable m1
               (\x. measure_real_integral m2 (\y. s n (x,y)))) /\
        ((\n. measure_real_integral m1
                (\x. measure_real_integral m2 (\y. s n (x,y)))) ---> l)
        sequentially
        ==> measure_ae m1 (\x. measure_real_integrable m2 (\y. f(x,y))) /\
            measure_real_integrable m1
              (\x. measure_real_integral m2 (\y. f(x,y))) /\
            measure_real_integral m1
              (\x. measure_real_integral m2 (\y. f(x,y))) = l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN measure_carrier (m1:A measure_space) /\
        (!n. measure_real_integrable (m2:B measure_space)
               (\y. (s:num->A#B->real) n (x,y)))
        ==> !n. &0 <= measure_real_integral m2 (\y. s n (x,y)) /\
                measure_real_integral m2 (\y. s n (x,y)) <=
                measure_real_integral m2 (\y. s (SUC n) (x,y))`
  (LABEL_TAC "M") THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN
      ASM_SIMP_TAC[PROD_MEASURE_CARRIER; IN_CROSS];
      MP_TAC(ISPECL [`m2:B measure_space`; `\y. (s:num->A#B->real) n (x,y)`;
                     `\y. (s:num->A#B->real) (SUC n) (x,y)`]
        MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE;
                   PROD_MEASURE_CARRIER; IN_CROSS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b. !n. measure_real_integral (m1:A measure_space)
              (\x. measure_real_integral (m2:B measure_space)
                     (\y. (s:num->A#B->real) n (x,y))) <= b`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP REAL_CONVERGENT_IMP_BOUNDED) THEN
    REWRITE_TAC[real_bounded; FORALL_IN_IMAGE; IN_UNIV] THEN
    MESON_TAC[REAL_ARITH `!x b. abs(x:real) <= b ==> x <= b`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`;
                 `\n x. measure_real_integral (m2:B measure_space)
                          (\y. (s:num->A#B->real) n (x,y))`;
                 `b:real`] MEASURE_MONOTONE_CONVERGENCE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x. !n. measure_real_integrable (m2:B measure_space)
                          (\y. (s:num->A#B->real) n (x,y))` THEN
    ASM_REWRITE_TAC[MEASURE_AE_COUNTABLE] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    USE_THEN "M" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->real` (STRIP_ASSUME_TAC o BETA_RULE)) THEN
  SUBGOAL_THEN `measure_real_integral m1 (g:A->real) = l` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially:num net` REALLIM_UNIQUE) THEN
    EXISTS_TAC `\n. measure_real_integral (m1:A measure_space)
                      (\x. measure_real_integral (m2:B measure_space)
                             (\y. (s:num->A#B->real) n (x,y)))` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae (m1:A measure_space)
     (\x. measure_real_integrable (m2:B measure_space)
           (\y. (f:A#B->real)(x,y)) /\
          measure_real_integral m2 (\y. f(x,y)) = (g:A->real) x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\x. (!n. measure_real_integrable (m2:B measure_space)
                 (\y. (s:num->A#B->real) n (x,y))) /\
          ((\n. measure_real_integral m2 (\y. s n (x,y))) ---> (g:A->real) x)
          sequentially` THEN
    ASM_REWRITE_TAC[MEASURE_AE_AND; MEASURE_AE_COUNTABLE] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    USE_THEN "M" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `\n y. (s:num->A#B->real) n (x,y)`;
                   `\y. (f:A#B->real)(x,y)`; `(g:A->real) x`]
      MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[PROD_MEASURE_CARRIER; IN_CROSS] THEN GEN_TAC THEN
      MP_TAC(ISPECL
       [`\n. measure_real_integral (m2:B measure_space)
               (\y. (s:num->A#B->real) n (x,y))`;
        `(g:A->real) x`; `n:num`] REALLIM_INCREASING_LE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPEC `sequentially:num net` REALLIM_UNIQUE) THEN
      EXISTS_TAC `\n. measure_real_integral (m2:B measure_space)
                        (\y. (s:num->A#B->real) n (x,y))` THEN
      ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\x. measure_real_integrable (m2:B measure_space)
           (\y. (f:A#B->real)(x,y)) /\
          measure_real_integral m2 (\y. f(x,y)) = (g:A->real) x` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `g:A->real`;
                 `\x. measure_real_integral (m2:B measure_space)
                        (\y. (f:A#B->real)(x,y))`]
    MEASURE_REAL_INTEGRAL_AE_EQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\x. measure_real_integrable (m2:B measure_space)
           (\y. (f:A#B->real)(x,y)) /\
          measure_real_integral m2 (\y. f(x,y)) = (g:A->real) x` THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[]]);;

let PROD_FUBINI_POS = prove
 (`!m1 m2 (f:A#B->real).
        measure_real_integrable (prod_measure (m1:A measure_space) (m2:B
          measure_space)) f /\
        (!z. z IN measure_carrier (prod_measure (m1:A measure_space) (m2:B
          measure_space)) ==> &0 <= f z)
        ==> measure_ae m1 (\x. measure_real_integrable m2 (\y. f(x,y))) /\
            measure_real_integrable m1
              (\x. measure_real_integral m2 (\y. f(x,y))) /\
            measure_real_integral m1
              (\x. measure_real_integral m2 (\y. f(x,y))) =
            measure_real_integral (prod_measure (m1:A measure_space) (m2:B
              measure_space)) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B measure_space))`;
    `f:A#B->real`] MEASURE_REAL_DYADIC_STEPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. measure_ae (m1:A measure_space)
         (\x. measure_real_integrable (m2:B measure_space)
               (\y. sum(1..n * 2 EXP n)
                     (\k. if (x,y) IN
                             {w | w IN measure_carrier (prod_measure (m1:A
                               measure_space) (m2:B measure_space)) /\
                                  &k * inv(&2 pow n) <= (f:A#B->real) w}
                          then inv(&2 pow n) else &0))) /\
        measure_real_integrable m1
         (\x. measure_real_integral m2
               (\y. sum(1..n * 2 EXP n)
                     (\k. if (x,y) IN
                             {w | w IN measure_carrier (prod_measure (m1:A
                               measure_space) (m2:B measure_space)) /\
                                  &k * inv(&2 pow n) <= f w}
                          then inv(&2 pow n) else &0))) /\
        measure_real_integral m1
         (\x. measure_real_integral m2
               (\y. sum(1..n * 2 EXP n)
                     (\k. if (x,y) IN
                             {w | w IN measure_carrier (prod_measure (m1:A
                               measure_space) (m2:B measure_space)) /\
                                  &k * inv(&2 pow n) <= f w}
                          then inv(&2 pow n) else &0))) =
        sum(1..n * 2 EXP n)
         (\k. inv(&2 pow n) *
              measure_value (prod_measure (m1:A measure_space) (m2:B
                measure_space))
               {w | w IN measure_carrier (prod_measure (m1:A measure_space)
                 (m2:B measure_space)) /\
                    &k * inv(&2 pow n) <= f w})`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC PROD_FUBINI_STEPS THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; REAL_LE_INV_EQ; REAL_POW_LE;
                 REAL_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC PROD_FUBINI_MONOTONE THEN
  EXISTS_TAC
   `\n z. sum(1..n * 2 EXP n)
           (\k. if z IN {w | w IN measure_carrier (prod_measure (m1:A
             measure_space) (m2:B measure_space)) /\
                             &k * inv(&2 pow n) <= (f:A#B->real) w}
                then inv(&2 pow n) else &0)` THEN
  ASM_SIMP_TAC[]);;

let PROD_FUBINI_POS_SWAP = prove
 (`!m1 m2 (f:A#B->real).
        measure_real_integrable (prod_measure m1 m2) f /\
        (!z. z IN measure_carrier (prod_measure m1 m2) ==> &0 <= f z)
        ==> measure_ae m2 (\y. measure_real_integrable m1 (\x. f(x,y))) /\
            measure_real_integrable m2
              (\y. measure_real_integral m1 (\x. f(x,y))) /\
            measure_real_integral m2
              (\y. measure_real_integral m1 (\x. f(x,y))) =
            measure_real_integral (prod_measure m1 m2) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m2:B measure_space`; `m1:A measure_space`;
                 `\z:B#A. (f:A#B->real)(SND z,FST z)`] PROD_FUBINI_POS) THEN
  REWRITE_TAC[PROD_MEASURE_CARRIER] THEN
  SUBGOAL_THEN
   `measure_real_integrable (prod_measure m2 m1)
      (\z:B#A. (f:A#B->real)(SND z,FST z)) /\
    measure_real_integral (prod_measure m2 m1) (\z:B#A. f(SND z,FST z)) =
    measure_real_integral (prod_measure m1 m2) f`
  STRIP_ASSUME_TAC THENL
   [SUBST1_TAC(SYM(ISPECL [`m1:A measure_space`; `m2:B measure_space`]
      PROD_MEASURE_SWAP)) THEN
    SUBGOAL_THEN
     `(\z:B#A. (f:A#B->real)(SND z,FST z)) o (\z:A#B. SND z,FST z) = f`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
      REWRITE_TAC[FORALL_PAIR_THM; o_THM; FST; SND];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\z:A#B. SND z,FST z`;
                   `measure_carrier (m2:B measure_space) CROSS
                    measure_carrier (m1:A measure_space)`;
                   `prod_measure (m1:A measure_space) (m2:B measure_space)`;
                   `\z:B#A. (f:A#B->real)(SND z,FST z)`]
      MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS;
                  FST; SND] THEN SIMP_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; IN_CROSS];
    DISCH_THEN ACCEPT_TAC]);;

let PROD_FUBINI = prove
 (`!m1 m2 (f:A#B->real).
        measure_real_integrable (prod_measure (m1:A measure_space) (m2:B
          measure_space)) f
        ==> measure_ae m1 (\x. measure_real_integrable m2 (\y. f(x,y))) /\
            measure_real_integrable m1
              (\x. measure_real_integral m2 (\y. f(x,y))) /\
            measure_real_integral m1
              (\x. measure_real_integral m2 (\y. f(x,y))) =
            measure_real_integral (prod_measure (m1:A measure_space) (m2:B
              measure_space)) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MEASURE_REAL_INTEGRAL_POSNEG) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `\z. max ((f:A#B->real) z) (&0)`] PROD_FUBINI_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `\z. max (--((f:A#B->real) z)) (&0)`] PROD_FUBINI_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_ae (m1:A measure_space)
     (\x. measure_real_integrable (m2:B measure_space)
           (\y. (f:A#B->real)(x,y)) /\
          measure_real_integral m2 (\y. f(x,y)) =
          measure_real_integral m2 (\y. max (f(x,y)) (&0)) -
          measure_real_integral m2 (\y. max (--(f(x,y))) (&0)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\x. measure_real_integrable (m2:B measure_space)
           (\y. max ((f:A#B->real)(x,y)) (&0)) /\
          measure_real_integrable m2 (\y. max (--(f(x,y))) (&0))` THEN
    ASM_REWRITE_TAC[MEASURE_AE_AND] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m2:B measure_space`;
                   `\y. max ((f:A#B->real)(x,y)) (&0)`;
                   `\y. max (--((f:A#B->real)(x,y))) (&0)`]
      MEASURE_REAL_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[REAL_ARITH `max (x:real) (&0) - max (--x) (&0) = x`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\x. measure_real_integrable (m2:B measure_space)
           (\y. (f:A#B->real)(x,y)) /\
          measure_real_integral m2 (\y. f(x,y)) =
          measure_real_integral m2 (\y. max (f(x,y)) (&0)) -
          measure_real_integral m2 (\y. max (--(f(x,y))) (&0))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`;
    `\x. measure_real_integral (m2:B measure_space)
           (\y. max ((f:A#B->real)(x,y)) (&0))`;
    `\x. measure_real_integral (m2:B measure_space)
           (\y. max (--((f:A#B->real)(x,y))) (&0))`]
    MEASURE_REAL_INTEGRAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`;
    `\x. measure_real_integral (m2:B measure_space)
           (\y. max ((f:A#B->real)(x,y)) (&0)) -
         measure_real_integral m2 (\y. max (--(f(x,y))) (&0))`;
    `\x. measure_real_integral (m2:B measure_space)
           (\y. (f:A#B->real)(x,y))`]
    MEASURE_REAL_INTEGRAL_AE_EQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\x. measure_real_integrable (m2:B measure_space)
           (\y. (f:A#B->real)(x,y)) /\
          measure_real_integral m2 (\y. f(x,y)) =
          measure_real_integral m2 (\y. max (f(x,y)) (&0)) -
          measure_real_integral m2 (\y. max (--(f(x,y))) (&0))` THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Sigma-finite factors: products of sigma-finite measures, measurable       *)
(* boxes, the Tonelli converse and the vector-valued Fubini theorem.         *)
(* ------------------------------------------------------------------------- *)

let PROD_SIGMA_FINITE = prove
 (`!(m1:A measure_space) (m2:B measure_space).
      sigma_finite_measure m1 /\ sigma_finite_measure m2
      ==> sigma_finite_measure (prod_measure m1 m2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[sigma_finite_measure; PROD_MEASURE_CARRIER] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c1:(A->bool)->bool` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `c2:(B->bool)->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `{(s:A->bool) CROSS (t:B->bool) | s IN c1 /\ t IN c2}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COUNTABLE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    ASM_SMT_TAC[SUBSET; PROD_MEASURE_RECTANGLE];
    MAP_EVERY (fun t -> FIRST_X_ASSUM(SUBST1_TAC o SYM o
                 check (fun th -> rand(concl th) = t)))
     [`measure_carrier(m1:A measure_space)`;
      `measure_carrier(m2:B measure_space)`] THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_UNIONS;
                EXISTS_IN_GSPEC] THEN
    MESON_TAC[]]);;

let PROD_RECTANGLE_SETS_SIGMA = prove
 (`!m1 m2 (s:A->bool) (t:B->bool).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        s IN measure_sets m1 /\ t IN measure_sets m2
        ==> s CROSS t IN measure_sets (prod_measure (m1:A measure_space) (m2:B
          measure_space))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sigma_finite_measure] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c1:(A->bool)->bool` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c2:(B->bool)->bool` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(s:A->bool) CROSS (t:B->bool) =
    UNIONS {(s INTER u) CROSS (t INTER v) | u IN c1 /\ v IN c2}`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(s:A->bool) SUBSET UNIONS c1 /\ (t:B->bool) SUBSET UNIONS c2`
    MP_TAC THENL [ASM_SIMP_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_UNIONS] THEN STRIP_TAC THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `?u:A->bool. u IN c1 /\ x IN u` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `?v:B->bool. v IN c2 /\ y IN v` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`u:A->bool`; `v:B->bool`] THEN
      ASM_REWRITE_TAC[IN_CROSS; IN_INTER];
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC CROSS_MONO THEN REWRITE_TAC[INTER_SUBSET]];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SETS_UNIONS THEN CONJ_TAC THENL
   [MATCH_MP_TAC COUNTABLE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`u:A->bool`; `v:B->bool`] THEN STRIP_TAC THEN
    MATCH_MP_TAC PROD_RECTANGLE_SETS THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
    ASM_SIMP_TAC[MEASURE_FINITE_INTER]]);;

let MEASURE_MEASURABLE_EQ_ON = prove
 (`!m (f:A->real^N) g.
        measure_measurable m f /\
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> measure_measurable m g`,
  REWRITE_TAC[measure_measurable] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\ (g:A->real^N) x IN u} =
    {x | x IN measure_carrier m /\ f x IN u}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ASM_SIMP_TAC[]]);;

let MEASURE_REAL_INTEGRAL_LE_AE = prove
 (`!m (f:A->real) g.
        measure_real_integrable m f /\ measure_real_integrable m g /\
        measure_ae m (\x. f x <= g x)
        ==> measure_real_integral m f <= measure_real_integral m g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `z:A->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`; `f:A->real`]
    MEASURE_REAL_INTEGRAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x. (g:A->real) x - f x`;
                 `\x. if x IN z then &0 else (g:A->real) x - f x`;
                 `z:A->bool`] MEASURE_REAL_INTEGRAL_EQ_OFF_NULL) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\x. if x IN z then &0 else (g:A->real) x - f x`]
    MEASURE_REAL_INTEGRAL_POS_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_LE_REFL; REAL_SUB_LE];
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let PROD_TONELLI = prove
 (`!m1 m2 (f:A#B->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable (prod_measure (m1:A measure_space) (m2:B
          measure_space)) (lift o f) /\
        (!z. z IN measure_carrier (prod_measure (m1:A measure_space) (m2:B
          measure_space)) ==> &0 <= f z) /\
        measure_ae m1 (\x. measure_real_integrable m2 (\y. f(x,y))) /\
        measure_real_integrable m1
          (\x. measure_real_integral m2 (\y. f(x,y)))
        ==> measure_real_integrable (prod_measure (m1:A measure_space) (m2:B
          measure_space)) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SIGMA_FINITE_MEASURE_INCREASING] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:num->A->bool` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:num->B->bool` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!m n. m <= n ==> (a:num->A->bool) m SUBSET a n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m n. m <= n ==> (b:num->B->bool) m SUBSET b n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `h = \n z. if z IN (a:num->A->bool) n CROSS (b:num->B->bool) n
              then min ((f:A#B->real) z) (&n) else &0` THEN
  SUBGOAL_THEN
   `!n z. z IN measure_carrier (prod_measure (m1:A measure_space) (m2:B
     measure_space))
          ==> &0 <= (h:num->A#B->real) n z /\ h n z <= h (SUC n) z /\
              h n z <= f z`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= (f:A#B->real) z` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(z:A#B) IN (a:num->A->bool) n CROSS (b:num->B->bool) n
      ==> z IN a (SUC n) CROSS b (SUC n)`
    MP_TAC THENL
     [MATCH_MP_TAC(SET_RULE `!s t (x:A#B). s SUBSET t ==> x IN s ==> x IN t`)
       THEN
      MATCH_MP_TAC CROSS_MONO THEN ASM_SIMP_TAC[ARITH_RULE `n <= SUC n`];
      ALL_TAC] THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN EXPAND_TAC "h" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    ASM_CASES_TAC `(z:A#B) IN (a:num->A->bool) n CROSS (b:num->B->bool) n` THEN
    ASM_CASES_TAC
     `(z:A#B) IN (a:num->A->bool) (SUC n) CROSS (b:num->B->bool) (SUC n)` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN measure_carrier (prod_measure (m1:A measure_space) (m2:B
     measure_space))
        ==> ((\n. (h:num->A#B->real) n z) ---> f z) sequentially`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PROD_MEASURE_CARRIER; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?i. (x:A) IN (a:num->A->bool) i` (X_CHOOSE_TAC `i:num`)
    THENL
     [SUBGOAL_THEN `(x:A) IN UNIONS {(a:num->A->bool) n | n IN (:num)}`
      MP_TAC THENL
       [ASM_REWRITE_TAC[]; REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?j. (y:B) IN (b:num->B->bool) j` (X_CHOOSE_TAC `j:num`)
    THENL
     [SUBGOAL_THEN `(y:B) IN UNIONS {(b:num->B->bool) n | n IN (:num)}`
      MP_TAC THENL
       [ASM_REWRITE_TAC[]; REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV]];
      ALL_TAC] THEN
    X_CHOOSE_TAC `k:num` (SPEC `(f:A#B->real)(x,y)` REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC REALLIM_EVENTUALLY THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    EXISTS_TAC `MAX (MAX i j) k` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[IN_CROSS] THEN
    SUBGOAL_THEN `(x:A) IN (a:num->A->bool) n /\ (y:B) IN (b:num->B->bool) n`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `(a:num->A->bool) i SUBSET a n` MP_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            is_forall(concl th) &&
            can (find_term ((=) `a:num->A->bool`)) (concl th))) THEN
          UNDISCH_TAC `MAX (MAX i j) k <= n` THEN ARITH_TAC;
          ASM SET_TAC[]];
        SUBGOAL_THEN `(b:num->B->bool) j SUBSET b n` MP_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            is_forall(concl th) &&
            can (find_term ((=) `b:num->B->bool`)) (concl th))) THEN
          UNDISCH_TAC `MAX (MAX i j) k <= n` THEN ARITH_TAC;
          ASM SET_TAC[]]];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
      `!a b c. (a:real) <= b /\ b <= c ==> min a c = a`) THEN
    EXISTS_TAC `&k:real` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    UNDISCH_TAC `MAX (MAX i j) k <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. measure_real_integrable (prod_measure (m1:A measure_space)
    (m2:B measure_space)) ((h:num->A#B->real) n)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B measure_space))`;
      `(h:num->A#B->real) n`;
      `\z. if z IN (a:num->A->bool) n CROSS (b:num->B->bool) n
           then &n else &0:real`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
      EXISTS_TAC
       `lift o (\z. min ((f:A#B->real) z)
                       (if z IN (a:num->A->bool) n CROSS (b:num->B->bool) n
                        then &n else &0))` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B
         measure_space))`; `f:A#B->real`;
          `\z. if z IN (a:num->A->bool) n CROSS (b:num->B->bool) n
               then &n else &0:real`] MEASURE_MEASURABLE_REAL_MIN) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC MEASURE_MEASURABLE_REAL_INDICATOR THEN
        ASM_SIMP_TAC[PROD_RECTANGLE_SETS];
        X_GEN_TAC `z:A#B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `&0 <= (f:A#B->real) z` MP_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        EXPAND_TAC "h" THEN REWRITE_TAC[o_THM; LIFT_EQ] THEN
        COND_CASES_TAC THEN REAL_ARITH_TAC];
      MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B measure_space))`;
        `(\i:num. (a:num->A->bool) n CROSS (b:num->B->bool) n)`;
        `(\i:num. &n:real)`; `{0:num}`] MEASURE_REAL_INTEGRAL_STEPS) THEN
      ASM_SIMP_TAC[FINITE_SING; IN_SING; SUM_SING; REAL_POS;
                   PROD_MEASURE_RECTANGLE];
      X_GEN_TAC `z:A#B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 <= (f:A#B->real) z` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC `n:num` REAL_POS) THEN EXPAND_TAC "h" THEN
      COND_CASES_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. measure_real_integral (prod_measure (m1:A measure_space) (m2:B
     measure_space)) ((h:num->A#B->real) n) <=
        measure_real_integral m1
         (\x. measure_real_integral m2 (\y. (f:A#B->real)(x,y)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `(h:num->A#B->real) n`] PROD_FUBINI_POS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o SYM))) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\x. measure_real_integrable (m2:B measure_space)
           (\y. (h:num->A#B->real) n (x,y)) /\
          measure_real_integrable m2 (\y. (f:A#B->real)(x,y))` THEN
    ASM_REWRITE_TAC[MEASURE_AE_AND] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `\y. (h:num->A#B->real) n (x,y)`;
                   `\y. (f:A#B->real)(x,y)`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE;
                 PROD_MEASURE_CARRIER; IN_CROSS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B measure_space))`;
    `h:num->A#B->real`; `f:A#B->real`;
    `measure_real_integral m1
       (\x. measure_real_integral m2 (\y. (f:A#B->real)(x,y)))`]
    MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
  ASM_SIMP_TAC[]);;

let PROD_TONELLI_SWAP = prove
 (`!m1 m2 (f:A#B->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable (prod_measure m1 m2) (lift o f) /\
        (!z. z IN measure_carrier (prod_measure m1 m2) ==> &0 <= f z) /\
        measure_ae m2 (\y. measure_real_integrable m1 (\x. f(x,y))) /\
        measure_real_integrable m2
          (\y. measure_real_integral m1 (\x. f(x,y)))
        ==> measure_real_integrable (prod_measure m1 m2) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure m2 m1)
      (lift o (\z:B#A. (f:A#B->real)(SND z,FST z)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\z:A#B. SND z,FST z`;
                   `measure_carrier (m2:B measure_space) CROSS
                    measure_carrier (m1:A measure_space)`;
                   `prod_measure (m1:A measure_space) (m2:B measure_space)`;
                   `lift o (\z:B#A. (f:A#B->real)(SND z,FST z))`]
      MEASURE_MEASURABLE_PUSHFORWARD) THEN
    REWRITE_TAC[PROD_MEASURE_SWAP] THEN ANTS_TAC THENL
     [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS;
                  FST; SND] THEN SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `(lift o (\z:B#A. (f:A#B->real)(SND z,FST z))) o
      (\z:A#B. SND z,FST z) = lift o f`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
      REWRITE_TAC[FORALL_PAIR_THM; o_THM; FST; SND];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable (prod_measure m2 m1)
      (\z:B#A. (f:A#B->real)(SND z,FST z))`
  MP_TAC THENL
   [MATCH_MP_TAC PROD_TONELLI THEN
    ASM_REWRITE_TAC[FST; SND; PROD_MEASURE_CARRIER; FORALL_PAIR_THM;
                    IN_CROSS] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; IN_CROSS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z:A#B. SND z,FST z`;
                 `measure_carrier (m2:B measure_space) CROSS
                  measure_carrier (m1:A measure_space)`;
                 `prod_measure (m1:A measure_space) (m2:B measure_space)`;
                 `\z:B#A. (f:A#B->real)(SND z,FST z)`]
    MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  REWRITE_TAC[PROD_MEASURE_SWAP] THEN ANTS_TAC THENL
   [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS;
                FST; SND] THEN SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `(\z:B#A. (f:A#B->real)(SND z,FST z)) o (\z:A#B. SND z,FST z) = f`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    REWRITE_TAC[FORALL_PAIR_THM; o_THM; FST; SND];
    REWRITE_TAC[]]);;

let PROD_FUBINI_VECTOR = prove
 (`!m1 m2 (f:A#B->real^N).
        measure_integrable (prod_measure (m1:A measure_space) (m2:B
          measure_space)) f
        ==> measure_ae m1 (\x. measure_integrable m2 (\y. f(x,y))) /\
            measure_integrable m1 (\x. measure_integral m2 (\y. f(x,y))) /\
            measure_integral m1 (\x. measure_integral m2 (\y. f(x,y))) =
            measure_integral (prod_measure (m1:A measure_space) (m2:B
              measure_space)) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N)
        ==> measure_ae (m1:A measure_space)
             (\x. measure_real_integrable (m2:B measure_space)
                   (\y. (f:A#B->real^N)(x,y)$i)) /\
            measure_real_integrable m1
             (\x. measure_real_integral m2 (\y. f(x,y)$i)) /\
            measure_real_integral m1
             (\x. measure_real_integral m2 (\y. f(x,y)$i)) =
            measure_real_integral (prod_measure (m1:A measure_space) (m2:B
              measure_space)) (\z. f z$i)`
  (LABEL_TAC "R") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `\z. (f:A#B->real^N) z$i`] PROD_FUBINI) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `measure_integrable (prod_measure (m1:A measure_space) (m2:B
      measure_space)) (f:A#B->real^N)` THEN
    REWRITE_TAC[measure_integrable] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae (m1:A measure_space)
     (\x. measure_integrable (m2:B measure_space) (\y. (f:A#B->real^N)(x,y)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable] THEN
    MP_TAC(ISPECL [`m1:A measure_space`;
      `\i x. measure_real_integrable (m2:B measure_space)
               (\y. (f:A#B->real^N)(x,y)$i)`; `1..dimindex(:N)`]
      MEASURE_AE_FINITE_FORALL) THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N)
        ==> measure_real_integrable (m1:A measure_space)
             (\x. measure_integral (m2:B measure_space)
                   (\y. (f:A#B->real^N)(x,y))$i) /\
            measure_real_integral m1
             (\x. measure_integral m2 (\y. f(x,y))$i) =
            measure_real_integral (prod_measure (m1:A measure_space) (m2:B
              measure_space)) (\z. f z$i)`
  (LABEL_TAC "C") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "R" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`m1:A measure_space`;
      `\x. measure_real_integral (m2:B measure_space)
             (\y. (f:A#B->real^N)(x,y)$i)`;
      `\x. measure_integral (m2:B measure_space)
             (\y. (f:A#B->real^N)(x,y))$i`] MEASURE_REAL_INTEGRAL_AE_EQ) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\x. measure_integrable (m2:B measure_space) (\y. (f:A#B->real^N)(x,y))`
       THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `\y. (f:A#B->real^N)(x,y)`; `i:num`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable (m1:A measure_space)
     (\x. measure_integral (m2:B measure_space) (\y. (f:A#B->real^N)(x,y)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B measure_space))`;
    `f:A#B->real^N`; `i:num`]
    MEASURE_INTEGRAL_COMPONENT) THEN
  ASM_SIMP_TAC[]);;

(* PROD_FUBINI_VECTOR_SWAP: PROD_FUBINI_VECTOR with the iterated integral
   in the other order, by PROD_MEASURE_SWAP and the pushforward. *)

let PROD_FUBINI_VECTOR_SWAP = prove
 (`!m1 m2 (f:A#B->real^N).
        measure_integrable (prod_measure (m1:A measure_space) (m2:B
          measure_space)) f
        ==> measure_ae m2 (\y. measure_integrable m1 (\x. f(x,y))) /\
            measure_integrable m2 (\y. measure_integral m1 (\x. f(x,y))) /\
            measure_integral m2 (\y. measure_integral m1 (\x. f(x,y))) =
            measure_integral (prod_measure (m1:A measure_space) (m2:B
              measure_space)) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_integrable (prod_measure (m2:B measure_space) (m1:A
      measure_space)) (\z. (f:A#B->real^N)(SND z,FST z)) /\
    measure_integral (prod_measure m2 m1) (\z. f(SND z,FST z)) =
    measure_integral (prod_measure m1 m2) f`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\z:A#B. SND z,FST z`;
      `measure_carrier (m2:B measure_space) CROSS
       measure_carrier (m1:A measure_space)`;
      `prod_measure (m1:A measure_space) (m2:B measure_space)`;
      `\z:B#A. (f:A#B->real^N)(SND z,FST z)`]
     MEASURE_INTEGRAL_PUSHFORWARD) THEN
    REWRITE_TAC[PROD_MEASURE_SWAP; PROD_MEASURE_CARRIER] THEN
    ANTS_TAC THENL [SIMP_TAC[FORALL_PAIR_THM; IN_CROSS]; ALL_TAC] THEN
    SIMP_TAC[o_DEF; FST; SND; PAIR; ETA_AX] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m2:B measure_space`; `m1:A measure_space`;
                 `\z:B#A. (f:A#B->real^N)(SND z,FST z)`]
    PROD_FUBINI_VECTOR) THEN
  ASM_REWRITE_TAC[FST; SND]);;

(* For f:A#B#C->real^N integrable on prod_measure m1 (prod_measure m2 m3),
   the iterated integrals in the orders x, y, z and z, y, x agree;
   sigma-finiteness is not needed. *)

let PROD_FUBINI_TRIPLE_COMM = prove
 (`!(m1:A measure_space) (m2:B measure_space) (m3:C measure_space)
   (f:A#B#C->real^N).
    measure_integrable (prod_measure m1 (prod_measure m2 m3)) f
    ==> measure_integral m1
          (\x. measure_integral m2
                 (\y. measure_integral m3 (\z. f(x,y,z)))) =
        measure_integral m3
          (\z. measure_integral m2
                 (\y. measure_integral m1 (\x. f(x,y,z))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral (prod_measure (m1:A measure_space)
      (prod_measure (m2:B measure_space) (m3:C measure_space)))
      (f:A#B#C->real^N)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`m1:A measure_space`;
                   `prod_measure (m2:B measure_space) (m3:C measure_space)`;
                   `f:A#B#C->real^N`] PROD_FUBINI_VECTOR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`m1:A measure_space`;
      `\x. measure_integral (prod_measure (m2:B measure_space)
             (m3:C measure_space)) (\y. (f:A#B#C->real^N)(x,y))`;
      `\x. measure_integral (m2:B measure_space)
             (\y. measure_integral (m3:C measure_space)
                    (\z. (f:A#B#C->real^N)(x,y,z)))`]
     MEASURE_INTEGRAL_AE_EQ) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC
       `\x. measure_integrable (prod_measure (m2:B measure_space)
              (m3:C measure_space)) (\y. (f:A#B#C->real^N)(x,y))` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PROD_FUBINI_VECTOR) THEN
      REWRITE_TAC[] THEN MESON_TAC[];
      SIMP_TAC[]];
    MP_TAC(ISPECL [`m1:A measure_space`;
                   `prod_measure (m2:B measure_space) (m3:C measure_space)`;
                   `f:A#B#C->real^N`] PROD_FUBINI_VECTOR_SWAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PROD_FUBINI_VECTOR_SWAP) THEN SIMP_TAC[]]);;

let COUNTABLE_RECTANGLES_OPEN_IN_PROD_TOPOLOGY = prove
 (`!(top1:A topology) (top2:B topology) w.
        second_countable top1 /\ second_countable top2 /\
        open_in (prod_topology top1 top2) w
        ==> ?c. COUNTABLE c /\
                (!z. z IN c
                     ==> ?u v. open_in top1 u /\ open_in top2 v /\
                               z = u CROSS v) /\
                UNIONS c = w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[second_countable] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b1:(A->bool)->bool` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `b2:(B->bool)->bool` STRIP_ASSUME_TAC)
     ASSUME_TAC)) THEN
  EXISTS_TAC
   `{(u:A->bool) CROSS (v:B->bool) |
     u IN b1 /\ v IN b2 /\ u CROSS v SUBSET w}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COUNTABLE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\p:(A->bool)#(B->bool). FST p CROSS SND p) (b1 CROSS b2)` THEN
    ASM_SIMP_TAC[COUNTABLE_IMAGE; COUNTABLE_CROSS] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE; EXISTS_PAIR_THM;
                IN_CROSS; FST; SND] THEN
    MESON_TAC[];
    REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_MESON_TAC[];
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_UNIONS; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:B`] THEN EQ_TAC THENL
     [MESON_TAC[SUBSET]; ALL_TAC] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `open_in (prod_topology top1 top2) (w:A#B->bool)` THEN
    REWRITE_TAC[OPEN_IN_PROD_TOPOLOGY_ALT] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:A`; `y:B`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool`
     (X_CHOOSE_THEN `v:B->bool` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `y:B`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v':B->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:A->bool`; `x:A`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u':A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(u':A->bool) CROSS (v':B->bool)` THEN
    ASM_REWRITE_TAC[IN_CROSS] THEN
    MAP_EVERY EXISTS_TAC [`u':A->bool`; `v':B->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `(u:A->bool) CROSS (v:B->bool)` THEN
    ASM_REWRITE_TAC[SUBSET_CROSS]]);;

let BOREL_IN_PROD_MEASURE_SETS = prove
 (`!(top1:A topology) (top2:B topology) (m1:A measure_space)
    (m2:B measure_space) s.
        second_countable top1 /\ second_countable top2 /\
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_carrier m1 = topspace top1 /\
        measure_carrier m2 = topspace top2 /\
        (!u. open_in top1 u ==> u IN measure_sets m1) /\
        (!v. open_in top2 v ==> v IN measure_sets m2) /\
        borel_in (prod_topology top1 top2) s
        ==> s IN measure_sets (prod_measure m1 m2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a1 /\ a2 /\ a3 /\ a4 /\ a5 /\ a6 /\ a7 /\ a8 /\ b ==> c
                    <=> a1 /\ a2 /\ a3 /\ a4 /\ a5 /\ a6 /\ a7 /\ a8
                        ==> b ==> c`] THEN
  STRIP_TAC THEN SPEC_TAC(`s:A#B->bool`,`s:A#B->bool`) THEN
  MATCH_MP_TAC borel_in_INDUCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `w:A#B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`top1:A topology`; `top2:B topology`; `w:A#B->bool`]
      COUNTABLE_RECTANGLES_OPEN_IN_PROD_TOPOLOGY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(A#B->bool)->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MEASURE_SETS_UNIONS THEN ASM_REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `z:A#B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:A#B->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN ASM_SIMP_TAC[];
    X_GEN_TAC `s:A#B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY] THEN
    SUBGOAL_THEN
     `topspace top1 CROSS topspace top2 =
      measure_carrier (prod_measure (m1:A measure_space) (m2:B measure_space))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER]; ASM_SIMP_TAC[MEASURE_SETS_COMPL]];
    X_GEN_TAC `u:(A#B->bool)->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_SETS_UNIONS THEN ASM_REWRITE_TAC[SUBSET] THEN
    ASM_MESON_TAC[]]);;

let PROD_MEASURE_SHEAR =
  let cara_key = prove
   (`!(p:(A->bool)#real->bool) q.
          (!z. z IN p ==> &0 <= SND z) /\
          (!z. z IN q
               ==> ~(covering_sums p (FST z) = {}) /\
                   inf(covering_sums p (FST z)) <= SND z)
          ==> !(e:A->bool) r. r IN covering_sums q e
                  ==> ~(covering_sums p e = {}) /\ inf(covering_sums p e) <= r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [covering_sums] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:num->(A->bool)#real` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `!n. ~(covering_sums p (FST((c:num->(A->bool)#real) n)) = {}) /\
            &0 <= inf(covering_sums p (FST(c n))) /\
            inf(covering_sums p (FST(c n))) <= SND(c n)`
      ASSUME_TAC THENL
       [GEN_TAC THEN FIRST_ASSUM(DISJ_CASES_TAC o SPEC `n:num`) THENL
         [ASM_SMT_TAC[COVERING_INF_POS];
          ASM_SIMP_TAC[COVERING_INF_EMPTY; REAL_LE_REFL] THEN
          REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
          MESON_TAC[COVERING_SUMS_EMPTY]];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`\n. inf(covering_sums p (FST((c:num->(A->bool)#real) n)))`;
        `\n. SND((c:num->(A->bool)#real) n)`; `from 0`]
       REAL_SERIES_COMPARISON) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        EXISTS_TAC `0` THEN ASM_SIMP_TAC[real_abs];
        DISCH_THEN(X_CHOOSE_TAC `l:real`)] THEN
      SUBGOAL_THEN `(l:real) <= r` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_SERIES_LE THEN
        MAP_EVERY EXISTS_TAC
         [`\n. inf(covering_sums p (FST((c:num->(A->bool)#real) n)))`;
          `\n. SND((c:num->(A->bool)#real) n)`; `from 0`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`p:(A->bool)#real->bool`;
                     `\n. FST((c:num->(A->bool)#real) n)`; `l:real`]
       COVERING_INF_COUNTABLE_UNIONS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `e:A->bool`;
                     `UNIONS {FST((c:num->(A->bool)#real) n) | n IN (:num)}`]
       COVERING_INF_MONO) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `inf(covering_sums p
         (UNIONS {FST((c:num->(A->bool)#real) n) | n IN (:num)}))` THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[REAL_LE_TRANS]) in
  let cara_refine2 = prove
   (`!u (p:(A->bool)#real->bool) q.
          (!z. z IN p ==> &0 <= SND z) /\ (!z. z IN q ==> &0 <= SND z) /\
          (!z. z IN q
               ==> ~(covering_sums p (FST z) = {}) /\
                   inf(covering_sums p (FST z)) <= SND z) /\
          (!z. z IN p
               ==> ~(covering_sums q (FST z) = {}) /\
                   inf(covering_sums q (FST z)) <= SND z)
          ==> caratheodory_measure u p = caratheodory_measure u q`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `q:(A->bool)#real->bool`]
      cara_key) THEN
    MP_TAC(ISPECL [`q:(A->bool)#real->bool`; `p:(A->bool)#real->bool`]
      cara_key) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `!e:A->bool. covering_sums p e = {} <=> covering_sums q e = {}`
    ASSUME_TAC THENL [ASM_MESON_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!e:A->bool. inf(covering_sums p e) = inf(covering_sums q e)`
    ASSUME_TAC THENL
     [GEN_TAC THEN ASM_CASES_TAC `covering_sums q (e:A->bool) = {}` THENL
       [SUBGOAL_THEN `covering_sums p (e:A->bool) = {}` ASSUME_TAC THENL
         [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
        SUBGOAL_THEN `~(covering_sums p (e:A->bool) = {})` ASSUME_TAC THENL
         [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THEN
        MATCH_MP_TAC REAL_LE_INF THEN ASM_MESON_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[caratheodory_measure]) in
  let cara_bij_invariant = prove
   (`!u (p:(A->bool)#real->bool) f g.
          (!z. z IN p ==> &0 <= SND z) /\ (!z. z IN p ==> FST z SUBSET u) /\
          (!x. x IN u ==> f x IN u /\ g(f x) = x) /\
          (!y. y IN u ==> g y IN u /\ f(g y) = y) /\
          (!z. z IN p
               ==> ~(covering_sums p {x | x IN u /\ f x IN FST z} = {}) /\
                   inf(covering_sums p {x | x IN u /\
                     f x IN FST z}) <= SND z) /\
          (!z. z IN p
               ==> ~(covering_sums p {y | y IN u /\ g y IN FST z} = {}) /\
                   inf(covering_sums p {y | y IN u /\ g y IN FST z}) <= SND z)
          ==> pushforward_measure f u (caratheodory_measure u p) =
              caratheodory_measure u p`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `q = {({y | y IN u /\ (g:A->A) y IN FST z},SND z) |
           z IN (p:(A->bool)#real->bool)}` THEN
    SUBGOAL_THEN
     `!z:(A->bool)#real. z IN q ==> ({x | x IN u /\
       (f:A->A) x IN FST z},SND z) IN p`
    ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN REWRITE_TAC[FORALL_IN_GSPEC; FST; SND] THEN
      X_GEN_TAC `z:(A->bool)#real` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `{x | x IN u /\ (f:A->A) x IN
             {y | y IN u /\ (g:A->A) y IN FST(z:(A->bool)#real)}} = FST z`
       (fun th -> ASM_REWRITE_TAC[th; PAIR]) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:(A->bool)#real. z IN p ==> ({y | y IN u /\
       (g:A->A) y IN FST z},SND z) IN q`
    ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!z:(A->bool)#real. z IN q ==> &0 <= SND z` ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN REWRITE_TAC[FORALL_IN_GSPEC; SND] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `caratheodory_measure u (q:(A->bool)#real->bool)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARA_PUSHFORWARD_BIJ THEN EXISTS_TAC `g:A->A` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC cara_refine2 THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `z:(A->bool)#real` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`p:(A->bool)#real->bool`; `q:(A->bool)#real->bool`;
                       `u:A->bool`; `u:A->bool`; `f:A->A`; `g:A->A`;
                       `FST(z:(A->bool)#real)`] COVERING_SUMS_PREIMAGE_BIJ) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SMT_TAC[];
        EXPAND_TAC "q" THEN REWRITE_TAC[FORALL_IN_GSPEC; FST; SND] THEN
        FIRST_ASSUM ACCEPT_TAC]]) in
  let shear_bij = prove
   (`!(G:A group) (c:B->bool) (g:B->A).
       (!y. y IN c ==> g y IN group_carrier G)
       ==> (!x. x IN c CROSS group_carrier G
                ==> (\z. FST z,group_mul G (g(FST z)) (SND z)) x IN
                    c CROSS group_carrier G /\
                    (\z. FST z,group_mul G (group_inv G (g(FST z))) (SND z))
                    ((\z. FST z,group_mul G (g(FST z)) (SND z)) x) = x) /\
           (!y. y IN c CROSS group_carrier G
                ==> (\z. FST z,group_mul G (group_inv G (g(FST z))) (SND z)) y
                    IN c CROSS group_carrier G /\
                    (\z. FST z,group_mul G (g(FST z)) (SND z))
                    ((\z. FST z,group_mul G (group_inv G (g(FST z))) (SND z))
                     y) = y)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND; PAIR_EQ] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                 GROUP_MUL_RINV; GROUP_MUL_LID]) in
  let left_translate = prove
   (`!G (m:A measure_space) a s.
          left_invariant_measure G m /\ a IN group_carrier G /\
          s SUBSET group_carrier G
          ==> (left_coset G a s IN measure_sets m <=> s IN measure_sets m) /\
              (left_coset G a s IN measure_finite m <=>
               s IN measure_finite m) /\
              measure_value m (left_coset G a s) = measure_value m s`,
    REPEAT GEN_TAC THEN REWRITE_TAC[left_invariant_measure] THEN STRIP_TAC THEN
    SUBGOAL_THEN `left_coset G (a:A) s SUBSET group_carrier G` ASSUME_TAC THENL
     [REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[GROUP_MUL; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN group_carrier G /\
           group_mul G a x IN left_coset G a s} = (s:A->bool)`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `(x:A) IN group_carrier G` THENL
       [ASM_SIMP_TAC[IN_LEFT_COSET; GROUP_MUL; GROUP_MUL_ASSOC; GROUP_INV;
                     GROUP_MUL_LINV; GROUP_MUL_LID];
        ASM SET_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`group_mul G (a:A)`; `group_carrier G:A->bool`;
                   `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(a:A) IN group_carrier G`)) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      let th1,th23 = CONJ_PAIR th in
      let th2,th3 = CONJ_PAIR th23 in
      let tm = `left_coset G (a:A) s` in
      let inn = mk_comb(`(IN):(A->bool)->((A->bool)->bool)->bool`,tm) in
      MP_TAC(CONJ (AP_TERM inn th1) (CONJ (AP_TERM inn th2) (AP_THM th3 tm))))
    THEN ASM_REWRITE_TAC[IN_ELIM_THM]) in
  let shear_bound = prove
   (`!(G:A group) (m:B measure_space) (mu:A measure_space) (h:B->A) a s f.
          left_invariant_measure G mu /\
          (!y. y IN measure_carrier m ==> h y IN group_carrier G) /\
          a IN measure_finite m /\ s IN measure_finite mu /\
          f IN measure_finite (prod_measure m mu) /\
          f SUBSET {z | z IN measure_carrier m CROSS group_carrier G /\
                        FST z IN a /\ group_mul G (h(FST z)) (SND z) IN s}
          ==> measure_value (prod_measure m mu) f <=
              measure_value m a * measure_value mu s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    SUBGOAL_THEN `(s:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_FINITE_SUBSET_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:B measure_space`; `mu:A measure_space`; `a:B->bool`;
                   `s:A->bool`] PROD_MEASURE_RECTANGLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MP_TAC(ISPECL [`m:B measure_space`; `mu:A measure_space`;
                   `(a:B->bool) CROSS (s:A->bool)`] TONELLI_SETS) THEN
    MP_TAC(ISPECL [`m:B measure_space`; `mu:A measure_space`; `f:B#A->bool`]
      TONELLI_SETS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
      ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
      SUBST1_TAC(SYM(CONJUNCT2(CONJUNCT2 th)))) THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
      SUBST1_TAC(SYM(CONJUNCT2(CONJUNCT2 th)))) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x:B. {y:A | (x,y) IN f} IN measure_finite mu` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN BETA_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[IN_CROSS] THEN ASM_CASES_TAC `(x:B) IN a` THEN
    ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[SET_RULE `{y:A | y IN s} = s`] THEN
      MP_TAC(ISPECL [`G:A group`; `mu:A measure_space`;
                     `group_inv G ((h:B->A) x)`; `s:A->bool`]
        left_translate) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC MEASURE_VALUE_MONO THEN
      ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      EXISTS_TAC `group_mul G ((h:B->A) x) y` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(x:B,y:A)` o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_CROSS; FST; SND] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
      REWRITE_TAC[EMPTY_GSPEC] THEN
      SUBGOAL_THEN `{y:A | (x:B,y) IN f} = {}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
        X_GEN_TAC `y:A` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `(x:B,y:A)` o REWRITE_RULE[SUBSET]) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM; FST; SND];
        REWRITE_TAC[REAL_LE_REFL]]]) in
  let shear_fin = prove
   (`!(G:A group) (m:B measure_space) (mu:A measure_space) (h:B->A) a s.
          sigma_finite_measure mu /\ left_invariant_measure G mu /\
          (!y. y IN measure_carrier m ==> h y IN group_carrier G) /\
          {z | z IN measure_carrier m CROSS group_carrier G /\
               group_mul G (h(FST z)) (SND z) IN s} IN
          measure_sets (prod_measure m mu) /\
          a IN measure_finite m /\ s IN measure_finite mu
          ==> {z | z IN measure_carrier m CROSS group_carrier G /\
                   FST z IN a /\ group_mul G (h(FST z)) (SND z) IN s} IN
              measure_finite (prod_measure m mu) /\
              measure_value (prod_measure m mu)
               {z | z IN measure_carrier m CROSS group_carrier G /\
                    FST z IN a /\ group_mul G (h(FST z)) (SND z) IN s} <=
              measure_value m a * measure_value mu s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ALL_TAC;
      DISCH_TAC THEN MATCH_MP_TAC shear_bound THEN
      MAP_EVERY EXISTS_TAC [`G:A group`; `h:B->A`] THEN
      ASM_REWRITE_TAC[SUBSET_REFL]] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SIGMA_FINITE_MEASURE_INCREASING])
      THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num->A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `{z | z IN measure_carrier m CROSS group_carrier G /\
           FST z IN a /\ group_mul G ((h:B->A)(FST z)) (SND z) IN s} =
      UNIONS {{z | z IN measure_carrier m CROSS group_carrier G /\
                   group_mul G (h(FST z)) (SND z) IN s} INTER
              ((a:B->bool) CROSS (t:num->A->bool) n) | n IN (:num)}`
    SUBST1_TAC THENL
     [UNDISCH_TAC `UNIONS {t n | n IN (:num)} = measure_carrier(mu:A
       measure_space)`
      THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_INTER;
                  IN_CROSS; FORALL_PAIR_THM; FST; SND] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. {z | z IN measure_carrier m CROSS group_carrier G /\
               group_mul G ((h:B->A)(FST z)) (SND z) IN s} INTER
          ((a:B->bool) CROSS (t:num->A->bool) n) IN
          measure_finite (prod_measure m mu)`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:num` THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `(a:B->bool) CROSS (t:num->A->bool) n` THEN
      ASM_SIMP_TAC[PROD_MEASURE_RECTANGLE; INTER_SUBSET] THEN
      MATCH_MP_TAC MEASURE_SETS_INTER THEN
      ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS; PROD_MEASURE_RECTANGLE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`prod_measure (m:B measure_space) (mu:A measure_space)`;
      `\n. {z | z IN measure_carrier m CROSS group_carrier G /\
                group_mul G ((h:B->A)(FST z)) (SND z) IN s} INTER
           ((a:B->bool) CROSS (t:num->A->bool) n)`]
     MEASURE_INCREASING_UNIONS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN X_GEN_TAC `n:num` THEN
      MP_TAC(SPEC `n:num`
       (ASSUME `!n. (t:num->A->bool) n SUBSET t(SUC n)`)) THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_CROSS; FORALL_PAIR_THM] THEN
      MESON_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `measure_value m (a:B->bool) * measure_value mu (s:A->bool)` THEN
    X_GEN_TAC `n:num` THEN MATCH_MP_TAC shear_bound THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `h:B->A`] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_CROSS; FORALL_PAIR_THM] THEN
    MESON_TAC[]) in
  let shear_cover = prove
   (`!(G:A group) (m:B measure_space) (mu:A measure_space) (h:B->A) a s.
          sigma_finite_measure mu /\ left_invariant_measure G mu /\
          (!y. y IN measure_carrier m ==> h y IN group_carrier G) /\
          {z | z IN measure_carrier m CROSS group_carrier G /\
               group_mul G (h(FST z)) (SND z) IN s} IN
          measure_sets (prod_measure m mu) /\
          a IN measure_finite m /\ s IN measure_finite mu
          ==> ~(covering_sums
                 {z | ?s t. s IN measure_finite m /\ t IN measure_finite mu /\
                            z = (s CROSS t,measure_value m s *
                                           measure_value mu t)}
                 {z | z IN measure_carrier m CROSS group_carrier G /\
                      FST z IN a /\ group_mul G (h(FST z)) (SND z) IN s} =
                {}) /\
              inf(covering_sums
                 {z | ?s t. s IN measure_finite m /\ t IN measure_finite mu /\
                            z = (s CROSS t,measure_value m s *
                                           measure_value mu t)}
                 {z | z IN measure_carrier m CROSS group_carrier G /\
                      FST z IN a /\ group_mul G (h(FST z)) (SND z) IN s}) <=
              measure_value m a * measure_value mu s`,
    REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP shear_fin) THEN
    SMT_TAC[PROD_MEASURE_CARA; PROD_MEASURE_VALUE]) in
  prove
   (`!(G:A group) (m:B measure_space) (mu:A measure_space) (g:B->A).
          sigma_finite_measure m /\ sigma_finite_measure mu /\
          left_invariant_measure G mu /\
          (!y. y IN measure_carrier m ==> g y IN group_carrier G) /\
          (!s. s IN measure_sets mu
               ==> {z | z IN measure_carrier m CROSS group_carrier G /\
                        group_mul G (g(FST z)) (SND z) IN s} IN
                   measure_sets (prod_measure m mu) /\
                   {z | z IN measure_carrier m CROSS group_carrier G /\
                        group_mul G (group_inv G (g(FST z))) (SND z) IN s} IN
                   measure_sets (prod_measure m mu))
          ==> pushforward_measure (\z. FST z,group_mul G (g(FST z)) (SND z))
               (measure_carrier m CROSS group_carrier G) (prod_measure m mu) =
              prod_measure m mu`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP shear_bij) THEN
    REWRITE_TAC[prod_measure] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC cara_bij_invariant THEN
    EXISTS_TAC
     `\z. FST z,group_mul G (group_inv G ((g:B->A)(FST z))) (SND z)` THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[SND] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[MEASURE_VALUE_POS];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[FST] THEN
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS] THEN
      ASM_SMT_TAC[MEASURE_FINITE_SUBSET_CARRIER; SUBSET];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`z:(B#A->bool)#real`; `a:B->bool`; `s:A->bool`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[FST; SND; IN_CROSS] THEN
      MATCH_MP_TAC shear_cover THEN
      ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS];
      REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`z:(B#A->bool)#real`; `a:B->bool`; `s:A->bool`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[FST; SND; IN_CROSS] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`G:A group`; `m:B measure_space`; `mu:A measure_space`;
        `\y. group_inv G ((g:B->A) y)`; `a:B->bool`; `s:A->bool`]
       shear_cover)) THEN
      ASM_SIMP_TAC[GROUP_INV; MEASURE_FINITE_IMP_SETS]]);;

(* ------------------------------------------------------------------------- *)
(* Lebesgue measure as a factor: it is sigma-finite.                         *)
(* ------------------------------------------------------------------------- *)

let LEBESGUE_MEASURE_SIGMA_FINITE = prove
 (`sigma_finite_measure (lebesgue_measure:(real^N)measure_space)`,
  REWRITE_TAC[sigma_finite_measure; LEBESGUE_MEASURE_CARRIER] THEN
  EXISTS_TAC `IMAGE (\n. cball(vec 0:real^N,&n)) (:num)` THEN
  SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; LEBESGUE_MEASURE_FINITE;
              MEASURABLE_CBALL] THEN
  REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE; IN_UNIV; IN_CBALL_0] THEN
  MESON_TAC[REAL_ARCH_SIMPLE]);;

(* ------------------------------------------------------------------------- *)
(* Finite products: the pi measure pi_measure n m on functions num->A,       *)
(* with carrier cartesian_product (0..n) (\j. measure_carrier m), built      *)
(* by num recursion from prod_measure, adding the coordinate SUC n by the    *)
(* "snoc" map (x,a) |-> (\j. if j = SUC n then a else x j); it is            *)
(* sigma-finite with m, and left invariant for product_group (0..n) (\j. G)  *)
(* when m is left invariant for G.                                           *)
(* ------------------------------------------------------------------------- *)

let pi_measure = define
 `(!m:A measure_space.
     pi_measure 0 m =
     pushforward_measure (\a:A. \j:num. if j = 0 then a else ARB)
      (cartesian_product (0..0) (\j:num. measure_carrier m)) m) /\
  (!n m:A measure_space.
     pi_measure (SUC n) m =
     pushforward_measure
      (\p:(num->A)#A. \j:num. if j = SUC n then SND p else FST p j)
      (cartesian_product (0..SUC n) (\j:num. measure_carrier m))
      (prod_measure (pi_measure n m) m))`;;

let PI_MEASURE_CARRIER =
  let pi_pf_carrier = prove
   (`!(f:A->B) u (m:A measure_space).
          (!x. x IN measure_carrier m ==> f x IN u)
          ==> measure_carrier (pushforward_measure f u m) = u`,
    SIMP_TAC[PUSHFORWARD_MEASURE]) in
  prove
   (`!n (m:A measure_space).
          measure_carrier (pi_measure n m) =
          cartesian_product (0..n) (\j. measure_carrier m)`,
    INDUCT_TAC THEN GEN_TAC THEN REWRITE_TAC[pi_measure] THEN
    MATCH_MP_TAC pi_pf_carrier THEN
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG;
                LE_0] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[LE_REFL; LE; ARITH_RULE `!x n. ~(x <= SUC n) ==> ~(x <= n)`;
                  ARITH_RULE `!i n. i <= SUC n /\ ~(i = SUC n) ==> i <= n`]);;

let PI_MEASURE_SIGMA_FINITE =
  let pi_snoc_in = prove
   (`!n (m:A measure_space) p.
          p IN measure_carrier (prod_measure (pi_measure n m) m)
          ==> (\j. if j = SUC n then SND p else FST p j) IN
              cartesian_product (0..SUC n) (\j. measure_carrier m)`,
    REWRITE_TAC[FORALL_PAIR_THM; PROD_MEASURE_CARRIER; IN_CROSS;
                PI_MEASURE_CARRIER] THEN
    REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG;
                LE_0] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[LE_REFL; LE; ARITH_RULE `!x n. ~(x <= SUC n) ==> ~(x <= n)`;
                  ARITH_RULE `!i n. i <= SUC n /\ ~(i = SUC n) ==> i <= n`]) in
  let pi_sigma_inj = prove
   (`!(f:A->B) u (m:A measure_space).
          sigma_finite_measure m /\
          (!x. x IN measure_carrier m ==> f x IN u) /\
          (!x y. x IN measure_carrier m /\ y IN measure_carrier m /\ f x = f y
                 ==> x = y) /\
          (!y. y IN u ==> ?x. x IN measure_carrier m /\ f x = y)
          ==> sigma_finite_measure (pushforward_measure f u m)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[sigma_finite_measure] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c:(A->bool)->bool` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PUSHFORWARD_MEASURE) THEN
    EXISTS_TAC `IMAGE (IMAGE (f:A->B)) c` THEN
    ASM_SIMP_TAC[COUNTABLE_IMAGE; GSYM IMAGE_UNIONS] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `s IN measure_finite (m:A measure_space)` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_FINITE_SUBSET_CARRIER) THEN
      SUBGOAL_THEN
       `{x | x IN measure_carrier m /\ (f:A->B) x IN IMAGE f s} = s`
       SUBST1_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
      ASM SET_TAC[];
      ASM SET_TAC[]]) in
  prove
   (`!n (m:A measure_space).
          sigma_finite_measure m ==> sigma_finite_measure (pi_measure n m)`,
    INDUCT_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[pi_measure] THEN
    MATCH_MP_TAC pi_sigma_inj THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG;
                  LE_0; LE; FUN_EQ_THM] THEN
      REPEAT CONJ_TAC THENL
       [SIMP_TAC[];
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
        REWRITE_TAC[];
        REPEAT STRIP_TAC THEN EXISTS_TAC `(y:num->A) 0` THEN
        ASM_SIMP_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[PROD_SIGMA_FINITE; pi_snoc_in] THEN
      REWRITE_TAC[PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER; FORALL_PAIR_THM;
                  EXISTS_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
      REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG;
                  LE_0] THEN
      CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`x1:num->A`; `a1:A`; `x2:num->A`; `a2:A`] THEN
        REWRITE_TAC[FUN_EQ_THM] THEN STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[] THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN
        ASM_CASES_TAC `j = SUC n` THENL
         [ASM_MESON_TAC[ARITH_RULE `~(SUC n <= n)`];
          FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[]];
        X_GEN_TAC `y:num->A` THEN STRIP_TAC THEN
        MAP_EVERY EXISTS_TAC
         [`\j. if j <= n then (y:num->A) j else ARB`; `(y:num->A) (SUC n)`] THEN
        REWRITE_TAC[FUN_EQ_THM] THEN
        REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[LE_REFL; ARITH_RULE `!i n. i <= n ==> i <= SUC n`;
          ARITH_RULE `!x n. ~(x = SUC n) /\ ~(x <= n) ==> ~(x <= SUC n)`]]]);;

let PI_MEASURE_REAL_INTEGRAL_SUC =
  let pi_snoc_in = prove
   (`!n (m:A measure_space) p.
          p IN measure_carrier (prod_measure (pi_measure n m) m)
          ==> (\j. if j = SUC n then SND p else FST p j) IN
              cartesian_product (0..SUC n) (\j. measure_carrier m)`,
    REWRITE_TAC[FORALL_PAIR_THM; PROD_MEASURE_CARRIER; IN_CROSS;
                PI_MEASURE_CARRIER] THEN
    REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG;
                LE_0] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[LE_REFL; LE; ARITH_RULE `!x n. ~(x <= SUC n) ==> ~(x <= n)`;
                  ARITH_RULE `!i n. i <= SUC n /\ ~(i = SUC n) ==> i <= n`]) in
  prove
   (`!n (m:A measure_space) (h:(num->A)->real).
          (measure_real_integrable (pi_measure (SUC n) m) h <=>
           measure_real_integrable (prod_measure (pi_measure n m) m)
            (\p. h (\j. if j = SUC n then SND p else FST p j))) /\
          measure_real_integral (pi_measure (SUC n) m) h =
          measure_real_integral (prod_measure (pi_measure n m) m)
           (\p. h (\j. if j = SUC n then SND p else FST p j))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT2 pi_measure] THEN
    MP_TAC(ISPECL
     [`\p:(num->A)#A. \j:num. if j = SUC n then SND p else FST p j`;
      `cartesian_product (0..SUC n)
      (\j:num. measure_carrier (m:A measure_space))`;
      `prod_measure (pi_measure n m) (m:A measure_space)`;
      `h:(num->A)->real`] MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    REWRITE_TAC[pi_snoc_in] THEN REWRITE_TAC[o_DEF]);;

let LEFT_INVARIANT_PI_MEASURE =
  let pi_compose = prove
     (`!(f:A->B) (g:B->C) (v:B->bool) (u:C->bool) (m:A measure_space).
          (!x. x IN measure_carrier m ==> f x IN v) /\
          (!y. y IN v ==> g y IN u)
          ==> pushforward_measure g u (pushforward_measure f v m) =
              pushforward_measure (g o f) u m`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
      MP_TAC(ISPECL [`f:A->B`; `v:B->bool`; `m:A measure_space`]
        PUSHFORWARD_MEASURE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      MP_TAC(ISPECL [`g:B->C`; `u:C->bool`;
                     `pushforward_measure (f:A->B) v (m:A measure_space)`]
        PUSHFORWARD_MEASURE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`(g:B->C) o (f:A->B)`; `u:C->bool`; `m:A measure_space`]
        PUSHFORWARD_MEASURE) THEN
      ANTS_TAC THENL [REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN
       `!t:C->bool.
          {x | x IN measure_carrier m /\ (f:A->B) x IN v /\
               (g:B->C)(f x) IN t} =
          {x | x IN measure_carrier m /\ g(f x) IN t}`
      ASSUME_TAC THENL
       [GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; o_THM; SUBSET_RESTRICT]) in
  let pi_eq_on = prove
     (`!(f:A->B) (g:A->B) (u:B->bool) (m:A measure_space).
          (!x. x IN measure_carrier m ==> f x = g x)
          ==> pushforward_measure f u m = pushforward_measure g u m`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[pushforward_measure] THEN
      SUBGOAL_THEN
       `!t:B->bool. {x | x IN measure_carrier m /\ (f:A->B) x IN t} =
                    {x | x IN measure_carrier m /\ g x IN t}`
      (fun th -> REWRITE_TAC[th]) THEN
      GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]) in
  let pi_snoc_in = prove
   (`!n (m:A measure_space) p.
          p IN measure_carrier (prod_measure (pi_measure n m) m)
          ==> (\j. if j = SUC n then SND p else FST p j) IN
              cartesian_product (0..SUC n) (\j. measure_carrier m)`,
    REWRITE_TAC[FORALL_PAIR_THM; PROD_MEASURE_CARRIER; IN_CROSS;
                PI_MEASURE_CARRIER] THEN
    REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG;
                LE_0] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[LE_REFL; LE; ARITH_RULE `!x n. ~(x <= SUC n) ==> ~(x <= n)`;
                  ARITH_RULE `!i n. i <= SUC n /\ ~(i = SUC n) ==> i <= n`]) in
  let pi_inv_fin = prove
   (`!(f:A->A) (m:A measure_space) s.
          pushforward_measure f (measure_carrier m) m = m /\
          (!x. x IN measure_carrier m ==> f x IN measure_carrier m) /\
          s IN measure_finite m
          ==> {x | x IN measure_carrier m /\ f x IN s} IN measure_finite m /\
              measure_value m {x | x IN measure_carrier m /\ f x IN s} =
              measure_value m s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:A->bool) SUBSET measure_carrier m` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_FINITE_SUBSET_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A->A`; `measure_carrier (m:A measure_space)`;
                   `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXTENSION; FUN_EQ_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (MP_TAC o SPEC `s:A->bool`) (MP_TAC o SPEC `s:A->bool`))) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    UNDISCH_TAC `(s:A->bool) IN measure_finite m` THEN
    REWRITE_TAC[IN] THEN SMT_TAC[]) in
  let pi_prod_bij = prove
   (`!(m1:A measure_space) (m2:B measure_space) f1 g1 f2 g2.
          (!x. x IN measure_carrier m1
               ==> f1 x IN measure_carrier m1 /\ g1(f1 x) = x) /\
          (!x. x IN measure_carrier m1
               ==> g1 x IN measure_carrier m1 /\ f1(g1 x) = x) /\
          (!y. y IN measure_carrier m2
               ==> f2 y IN measure_carrier m2 /\ g2(f2 y) = y) /\
          (!y. y IN measure_carrier m2
               ==> g2 y IN measure_carrier m2 /\ f2(g2 y) = y) /\
          pushforward_measure f1 (measure_carrier m1) m1 = m1 /\
          pushforward_measure g1 (measure_carrier m1) m1 = m1 /\
          pushforward_measure f2 (measure_carrier m2) m2 = m2 /\
          pushforward_measure g2 (measure_carrier m2) m2 = m2
          ==> pushforward_measure (\z. f1(FST z),f2(SND z))
               (measure_carrier m1 CROSS measure_carrier m2)
               (prod_measure m1 m2) =
              prod_measure m1 m2`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[prod_measure] THEN
    MATCH_MP_TAC CARA_PUSHFORWARD_BIJ THEN
    EXISTS_TAC `\z:A#B. (g1:A->A)(FST z),(g2:B->B)(SND z)` THEN
    REWRITE_TAC[PROD_COSTS_POS] THEN
    REWRITE_TAC[IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS; FST; SND; PAIR_EQ] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`a:A#B->bool`; `b:real`; `s1:A->bool`; `s2:B->bool`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[IN_CROSS; FST; SND] THEN
      MAP_EVERY EXISTS_TAC
       [`{x | x IN measure_carrier m1 /\ (f1:A->A) x IN s1}`;
        `{y | y IN measure_carrier m2 /\ (f2:B->B) y IN s2}`] THEN
      MP_TAC(ISPECL [`f1:A->A`; `m1:A measure_space`; `s1:A->bool`]
        pi_inv_fin) THEN
      MP_TAC(ISPECL [`f2:B->B`; `m2:B measure_space`; `s2:B->bool`]
        pi_inv_fin) THEN
      ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS] THEN
      MESON_TAC[];
      MAP_EVERY X_GEN_TAC
       [`a:A#B->bool`; `b:real`; `s1:A->bool`; `s2:B->bool`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[IN_CROSS; FST; SND] THEN
      MAP_EVERY EXISTS_TAC
       [`{x | x IN measure_carrier m1 /\ (g1:A->A) x IN s1}`;
        `{y | y IN measure_carrier m2 /\ (g2:B->B) y IN s2}`] THEN
      MP_TAC(ISPECL [`g1:A->A`; `m1:A measure_space`; `s1:A->bool`]
        pi_inv_fin) THEN
      MP_TAC(ISPECL [`g2:B->B`; `m2:B measure_space`; `s2:B->bool`]
        pi_inv_fin) THEN
      ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS] THEN
      MESON_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]]) in
  let pi_group_bij = prove
   (`!(H:B group) a.
          a IN group_carrier H
          ==> (!x. x IN group_carrier H
                   ==> group_mul H a x IN group_carrier H /\
                       group_mul H (group_inv H a) (group_mul H a x) = x) /\
              (!x. x IN group_carrier H
                   ==> group_mul H (group_inv H a) x IN group_carrier H /\
                       group_mul H a (group_mul H (group_inv H a) x) = x)`,
    SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
             GROUP_MUL_RINV; GROUP_MUL_LID]) in
  let pi_e_in = prove
   (`!(m:A measure_space) x.
          x IN measure_carrier m
          ==> (\j. if j = 0 then x else ARB) IN
              cartesian_product (0..0) (\j. measure_carrier m)`,
    REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG;
                LE_0; LE] THEN
    SIMP_TAC[]) in
  let pi_li_base = prove
   (`!(G:A group) (m:A measure_space) a.
          left_invariant_measure G m /\
          a IN group_carrier (product_group (0..0) (\j. G))
          ==> pushforward_measure (group_mul (product_group (0..0) (\j. G)) a)
               (group_carrier (product_group (0..0) (\j. G))) (pi_measure 0 m) =
              pi_measure 0 m`,
    REPEAT GEN_TAC THEN REWRITE_TAC[left_invariant_measure] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_carrier (product_group (0..0) (\j:num. G)) =
      cartesian_product (0..0) (\j:num. measure_carrier (m:A measure_space))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[PRODUCT_GROUP]; ALL_TAC] THEN
    REWRITE_TAC[pi_measure] THEN FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
    TRANS_TAC EQ_TRANS
     `pushforward_measure
       (group_mul (product_group (0..0) (\j:num. G)) a o
        (\b:A. \j:num. if j = 0 then b else ARB))
       (cartesian_product (0..0) (\j:num. measure_carrier (m:A measure_space)))
       m` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC pi_compose THEN REWRITE_TAC[pi_e_in] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `pushforward_measure
       ((\b:A. \j:num. if j = 0 then b else ARB) o
        group_mul G ((a:num->A) 0))
       (cartesian_product (0..0) (\j:num. measure_carrier (m:A measure_space)))
       m` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC pi_eq_on THEN
      REWRITE_TAC[o_THM; PRODUCT_GROUP; RESTRICTION; FUN_EQ_THM; IN_NUMSEG;
                  LE_0; LE] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `pushforward_measure (\b:A. \j:num. if j = 0 then b else ARB)
       (cartesian_product (0..0) (\j:num. measure_carrier (m:A measure_space)))
       (pushforward_measure (group_mul G ((a:num->A) 0)) (group_carrier G)
         m)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC pi_compose THEN
      REWRITE_TAC[pi_e_in] THEN
      SUBGOAL_THEN `(a:num->A) 0 IN group_carrier G` ASSUME_TAC THENL
       [UNDISCH_TAC
         `(a:num->A) IN
          group_carrier (product_group (0..0) (\j:num. (G:A group)))` THEN
        REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; IN_NUMSEG;
                    LE_0; LE] THEN
        MESON_TAC[];
        ASM_SMT_TAC[GROUP_MUL; pi_e_in]];
      AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC
         `(a:num->A) IN
          group_carrier (product_group (0..0) (\j:num. (G:A group)))` THEN
      REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0; LE] THEN
      MESON_TAC[]]) in
  let pi_cq = prove
   (`!(G:A group) (m:A measure_space).
          measure_carrier m = group_carrier G
          ==> !k. group_carrier (product_group k (\j:num. G)) =
                  cartesian_product k (\j. measure_carrier m)`,
    SIMP_TAC[PRODUCT_GROUP]) in
  let pi_li_step = prove
   (`!(G:A group) (m:A measure_space) n.
          left_invariant_measure G m /\
          (!a. a IN group_carrier (product_group (0..n) (\j. G))
               ==> pushforward_measure
                    (group_mul (product_group (0..n) (\j. G)) a)
                    (group_carrier (product_group (0..n) (\j. G)))
                    (pi_measure n m) =
                   pi_measure n m)
          ==> !a. a IN group_carrier (product_group (0..SUC n) (\j. G))
                  ==> pushforward_measure
                       (group_mul (product_group (0..SUC n) (\j. G)) a)
                       (group_carrier (product_group (0..SUC n) (\j. G)))
                       (pi_measure (SUC n) m) =
                      pi_measure (SUC n) m`,
    let CQ = MATCH_MP pi_cq
      (ASSUME `measure_carrier (m:A measure_space) = group_carrier G`) in
    REPEAT GEN_TAC THEN REWRITE_TAC[left_invariant_measure] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    X_GEN_TAC `a:num->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION (0..n) (a:num->A) IN
      group_carrier (product_group (0..n) (\j:num. G)) /\
      a (SUC n) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(a:num->A) IN
        group_carrier (product_group (0..SUC n) (\j:num. (G:A group)))` THEN
      REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; RESTRICTION;
        REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; IN_NUMSEG; LE_0] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[LE_REFL; ARITH_RULE `!i n. i <= n ==> i <= SUC n`];
      ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2 pi_measure; GSYM CQ] THEN
    TRANS_TAC EQ_TRANS
     `pushforward_measure
       (group_mul (product_group (0..SUC n) (\j:num. G)) a o
        (\p:(num->A)#A. \j:num. if j = SUC n then SND p else FST p j))
       (group_carrier (product_group (0..SUC n) (\j:num. G)))
       (prod_measure (pi_measure n m) (m:A measure_space))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC pi_compose THEN CONJ_TAC THENL
       [REWRITE_TAC[CQ] THEN MESON_TAC[pi_snoc_in];
        ASM_SIMP_TAC[GROUP_MUL]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `pushforward_measure
       ((\p:(num->A)#A. \j:num. if j = SUC n then SND p else FST p j) o
        (\z:(num->A)#A.
           group_mul (product_group (0..n) (\j:num. G))
            (RESTRICTION (0..n) (a:num->A)) (FST z),
           group_mul G (a (SUC n)) (SND z)))
       (group_carrier (product_group (0..SUC n) (\j:num. G)))
       (prod_measure (pi_measure n m) (m:A measure_space))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC pi_eq_on THEN
      REWRITE_TAC[o_THM; FORALL_PAIR_THM; FST; SND; PRODUCT_GROUP; RESTRICTION;
                  FUN_EQ_THM; IN_NUMSEG; LE_0] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
      ASM_REWRITE_TAC[LE_REFL] THEN
      ASM_SMT_TAC[LE_REFL; ARITH_RULE `!x n. ~(x <= SUC n) ==> ~(x <= n)`;
                    ARITH_RULE `!i n. i <= SUC n /\ ~(i = SUC n) ==> i <= n`;
                    ARITH_RULE `!n. ~(SUC n <= n)`];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `pushforward_measure
       (\p:(num->A)#A. \j:num. if j = SUC n then SND p else FST p j)
       (group_carrier (product_group (0..SUC n) (\j:num. G)))
       (pushforward_measure
         (\z:(num->A)#A.
            group_mul (product_group (0..n) (\j:num. G))
             (RESTRICTION (0..n) (a:num->A)) (FST z),
            group_mul G (a (SUC n)) (SND z))
         (measure_carrier (pi_measure n m) CROSS measure_carrier m)
         (prod_measure (pi_measure n m) (m:A measure_space)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC pi_compose THEN CONJ_TAC THENL
       [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; FST; SND;
                    PI_MEASURE_CARRIER; GSYM CQ] THEN
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_MUL];
        REWRITE_TAC[GSYM PROD_MEASURE_CARRIER; CQ] THEN MESON_TAC[pi_snoc_in]];
      AP_TERM_TAC THEN MATCH_MP_TAC pi_prod_bij THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul (product_group (0..n) (\j:num. G))
          (group_inv (product_group (0..n) (\j:num. G))
            (RESTRICTION (0..n) (a:num->A)))`;
        `group_mul G (group_inv G ((a:num->A) (SUC n)))`] THEN
      REWRITE_TAC[PI_MEASURE_CARRIER; GSYM CQ] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[pi_group_bij; GROUP_INV]]) in
  prove
   (`!(G:A group) (m:A measure_space) n.
          left_invariant_measure G m
          ==> left_invariant_measure (product_group (0..n) (\j. G))
               (pi_measure n m)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [left_invariant_measure] THEN CONJ_TAC THENL
     [REWRITE_TAC[PI_MEASURE_CARRIER] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`] pi_cq) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[left_invariant_measure]; SIMP_TAC[]];
      SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
       [ASM_MESON_TAC[pi_li_base];
        MATCH_MP_TAC pi_li_step THEN ASM_REWRITE_TAC[]]]);;

let PI_MEASURE_CONS =
  let cart_tac =
    REWRITE_TAC[PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER; FORALL_PAIR_THM;
                IN_CROSS; PAIR_EQ; FUN_EQ_THM; RESTRICTION;
                RESTRICTION_IN_CARTESIAN_PRODUCT; cartesian_product;
                EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG; LE_0; FST; SND] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] in
  let leaf_tac =
    FIRST [ASM_ARITH_TAC;
           FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC);
           CONV_TAC SYM_CONV THEN
           FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC);
           AP_TERM_TAC THEN ASM_ARITH_TAC] in
  let pi_cons_0 = prove
   (`!m:A measure_space.
          sigma_finite_measure m
          ==> pushforward_measure
               (\x:num->A. x 0,RESTRICTION (0..0) (\j. x(j + 1)))
               (measure_carrier m CROSS
                cartesian_product (0..0) (\j. measure_carrier m))
               (pi_measure (SUC 0) m) =
              prod_measure m (pi_measure 0 m)`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(!a:A. a IN measure_carrier m
             ==> (\j. if j = 0 then a else ARB) IN
                 cartesian_product (0..0) (\j. measure_carrier m)) /\
      (!y. y IN cartesian_product (0..0) (\j. measure_carrier (m:A
        measure_space))
           ==> y 0 IN measure_carrier m /\
               (\j. if j = 0 then y 0 else ARB) = y)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG; LE_0;
                  FUN_EQ_THM; ARITH_RULE `!j:num. j <= 0 <=> j = 0`] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `pushforward_measure (\y:num->A. y 0) (measure_carrier m)
       (pi_measure 0 m) = m`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [CONJUNCT1 pi_measure] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM PUSHFORWARD_MEASURE_ID] THEN
      MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`pi_measure 0 (m:A measure_space)`; `m:A measure_space`;
                   `m:A measure_space`; `\y:num->A. y 0`;
                   `\a:A. \j:num. if j = 0 then a else ARB`]
      PROD_MEASURE_PUSHFORWARD_BIJ) THEN
    ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE;
      PI_MEASURE_CARRIER] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`;
                   `pi_measure 0 (m:A measure_space)`;
                   `\a:A. \j:num. if j = 0 then a else ARB`; `\y:num->A. y 0`]
      PROD_MEASURE_PUSHFORWARD_BIJ_SND) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[PI_MEASURE_CARRIER] THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[CONJUNCT1 pi_measure];
      DISCH_THEN(ASSUME_TAC o REWRITE_RULE[PI_MEASURE_CARRIER])] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [CONJUNCT2 pi_measure] THEN
    MP_TAC(ISPECL
     [`\p:(num->A)#A. \j:num. if j = SUC 0 then SND p else FST p j`;
      `\x:num->A. x 0,RESTRICTION (0..0) (\j. x(j + 1))`;
      `\p:(num->A)#A. FST p 0,(\j:num. if j = 0 then SND p else ARB)`;
      `cartesian_product (0..SUC 0) (\j. measure_carrier (m:A measure_space))`;
      `measure_carrier (m:A measure_space) CROSS
       cartesian_product (0..0) (\j. measure_carrier (m:A measure_space))`;
      `prod_measure (pi_measure 0 (m:A measure_space)) m`]
     PUSHFORWARD_MEASURE_COMPOSE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
         [REWRITE_TAC[PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER; FORALL_PAIR_THM;
                      IN_CROSS] THEN
          REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG;
                      LE_0] THEN
          REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
            ASM_REWRITE_TAC[] THEN
          ASM_SMT_TAC[LE_REFL; LE;
            ARITH_RULE `!x n. ~(x <= SUC n) ==> ~(x <= n)`;
                        ARITH_RULE `!i n. i <= SUC n /\
                          ~(i = SUC n) ==> i <= n`];
          REWRITE_TAC[IN_CROSS; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
          REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
          REPEAT STRIP_TAC THEN
          ASM_SIMP_TAC[ARITH_RULE `0 <= SUC 0`;
                       ARITH_RULE `i <= 0 ==> i + 1 <= SUC 0`];
          REWRITE_TAC[PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER; FORALL_PAIR_THM;
                      IN_CROSS; PAIR_EQ; FUN_EQ_THM; RESTRICTION; IN_NUMSEG;
                        LE_0;
                      FST; SND; ARITH_RULE `~(0 = SUC 0)`;
                      ARITH_RULE `!j:num. j <= 0 <=> j = 0`;
                      ARITH_RULE `!j. j + 1 = SUC 0 <=> j = 0`] THEN
          REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`\p:(num->A)#A. FST p 0,SND p`;
      `\z:A#A. FST z,(\j:num. if j = 0 then SND z else ARB)`;
      `\p:(num->A)#A. FST p 0,(\j:num. if j = 0 then SND p else ARB)`;
      `measure_carrier (m:A measure_space) CROSS measure_carrier m`;
      `measure_carrier (m:A measure_space) CROSS
       cartesian_product (0..0) (\j. measure_carrier (m:A measure_space))`;
      `prod_measure (pi_measure 0 (m:A measure_space)) m`]
     PUSHFORWARD_MEASURE_COMPOSE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER; FORALL_PAIR_THM;
                  IN_CROSS; FST; SND] THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[]) in
  let pi_cons_suc = prove
   (`!n (m:A measure_space).
       sigma_finite_measure m /\
       pushforward_measure (\x:num->A. x 0,RESTRICTION (0..n) (\j. x(j + 1)))
        (measure_carrier m CROSS cartesian_product (0..n) (\j. measure_carrier
          m))
        (pi_measure (SUC n) m) = prod_measure m (pi_measure n m)
       ==> pushforward_measure
            (\x:num->A. x 0,RESTRICTION (0..SUC n) (\j. x(j + 1)))
            (measure_carrier m CROSS
             cartesian_product (0..SUC n) (\j. measure_carrier m))
            (pi_measure (SUC(SUC n)) m) =
           prod_measure m (pi_measure (SUC n) m)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [CONJUNCT2 pi_measure] THEN
    MP_TAC(ISPECL
     [`\p:(num->A)#A. \j:num. if j = SUC(SUC n) then SND p else FST p j`;
      `\x:num->A. x 0,RESTRICTION (0..SUC n) (\j. x(j + 1))`;
      `\p:(num->A)#A. FST p 0,
         (\j:num. if j = SUC n then SND p
                  else RESTRICTION (0..n) (\j. FST p (j + 1)) j)`;
      `cartesian_product (0..SUC(SUC n)) (\j. measure_carrier (m:A
        measure_space))`;
      `measure_carrier (m:A measure_space) CROSS
       cartesian_product (0..SUC n) (\j. measure_carrier (m:A measure_space))`;
      `prod_measure (pi_measure (SUC n) (m:A measure_space)) m`]
     PUSHFORWARD_MEASURE_COMPOSE) THEN
    ANTS_TAC THENL [cart_tac THEN leaf_tac; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`pi_measure (SUC n) (m:A measure_space)`;
      `prod_measure (m:A measure_space) (pi_measure n m)`; `m:A measure_space`;
      `\x:num->A. x 0,RESTRICTION (0..n) (\j. x(j + 1))`;
      `\p:A#(num->A). RESTRICTION (0..SUC n)
                       (\j. if j = 0 then FST p else SND p (j - 1))`]
     PROD_MEASURE_PUSHFORWARD_BIJ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE; PROD_MEASURE_CARRIER;
                   PI_MEASURE_CARRIER] THEN
      cart_tac THEN leaf_tac;
      DISCH_THEN(ASSUME_TAC o REWRITE_RULE[PROD_MEASURE_CARRIER;
                                           PI_MEASURE_CARRIER])] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `pi_measure n (m:A measure_space)`;
                   `m:A measure_space`] PROD_MEASURE_ASSOC) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE];
      DISCH_THEN(ASSUME_TAC o REWRITE_RULE[PI_MEASURE_CARRIER])] THEN
    MP_TAC(ISPECL
     [`m:A measure_space`; `prod_measure (pi_measure n (m:A measure_space)) m`;
      `pi_measure (SUC n) (m:A measure_space)`;
      `\p:(num->A)#A. \j:num. if j = SUC n then SND p else FST p j`;
      `\x:num->A. RESTRICTION (0..n) x,x(SUC n)`]
        PROD_MEASURE_PUSHFORWARD_BIJ_SND) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[PI_MEASURE_CARRIER; PROD_MEASURE_CARRIER] THEN
      ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE; PROD_SIGMA_FINITE] THEN
      REPEAT CONJ_TAC THEN TRY(REWRITE_TAC[CONJUNCT2 pi_measure] THEN
        NO_TAC) THEN
      cart_tac THEN leaf_tac;
      DISCH_THEN(ASSUME_TAC o REWRITE_RULE[PI_MEASURE_CARRIER])] THEN
    MP_TAC(ISPECL
     [`\p:(num->A)#A. FST p 0,(RESTRICTION (0..n) (\j. FST p (j + 1)),SND p)`;
      `\z:A#((num->A)#A). FST z,
         (\j:num. if j = SUC n then SND(SND z) else FST(SND z) j)`;
      `\p:(num->A)#A. FST p 0,
         (\j:num. if j = SUC n then SND p
                  else RESTRICTION (0..n) (\j. FST p (j + 1)) j)`;
      `measure_carrier (m:A measure_space) CROSS
       (cartesian_product (0..n) (\j. measure_carrier (m:A measure_space)) CROSS
        measure_carrier m)`;
      `measure_carrier (m:A measure_space) CROSS
       cartesian_product (0..SUC n) (\j. measure_carrier (m:A measure_space))`;
      `prod_measure (pi_measure (SUC n) (m:A measure_space)) m`]
     PUSHFORWARD_MEASURE_COMPOSE) THEN
    ANTS_TAC THENL
     [cart_tac THEN leaf_tac; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL
     [`\z:(num->A)#A. (FST z 0,RESTRICTION (0..n) (\j. FST z (j + 1))),SND z`;
      `\z:(A#(num->A))#A. FST(FST z),(SND(FST z),SND z)`;
      `\p:(num->A)#A. FST p 0,(RESTRICTION (0..n) (\j. FST p (j + 1)),SND p)`;
      `(measure_carrier (m:A measure_space) CROSS
        cartesian_product (0..n) (\j. measure_carrier (m:A measure_space)))
          CROSS
       measure_carrier m`;
      `measure_carrier (m:A measure_space) CROSS
       (cartesian_product (0..n) (\j. measure_carrier (m:A measure_space)) CROSS
        measure_carrier m)`;
      `prod_measure (pi_measure (SUC n) (m:A measure_space)) m`]
     PUSHFORWARD_MEASURE_COMPOSE) THEN
    ANTS_TAC THENL
     [cart_tac THEN leaf_tac; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!n (m:A measure_space).
          sigma_finite_measure m
          ==> pushforward_measure
               (\x:num->A. x 0,RESTRICTION (0..n) (\j. x(j + 1)))
               (measure_carrier m CROSS
                cartesian_product (0..n) (\j. measure_carrier m))
               (pi_measure (SUC n) m) =
              prod_measure m (pi_measure n m)`,
    INDUCT_TAC THENL
     [MATCH_ACCEPT_TAC pi_cons_0;
      GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC pi_cons_suc THEN
        ASM_SIMP_TAC[]]);;

let BOREL_IN_PI_MEASURE_SETS =
  let cart_tac =
    REWRITE_TAC[PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER; FORALL_PAIR_THM;
                IN_CROSS; PAIR_EQ; FUN_EQ_THM; RESTRICTION;
                RESTRICTION_IN_CARTESIAN_PRODUCT; cartesian_product;
                EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG; LE_0; FST; SND] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] in
  let leaf_tac =
    FIRST [ASM_ARITH_TAC;
           FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC);
           CONV_TAC SYM_CONV THEN
           FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC);
           AP_TERM_TAC THEN ASM_ARITH_TAC] in
  let sc_fin = prove
   (`!k (top:A topology).
          FINITE k /\ second_countable top
          ==> second_countable (product_topology k (\j:K. top))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[second_countable] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:(A->bool)->bool` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC
     `IMAGE (cartesian_product k)
            (cartesian_product k (\j:K. (b:(A->bool)->bool)))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_IMAGE THEN
      REWRITE_TAC[COUNTABLE_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
      ASM_SIMP_TAC[FINITE_RESTRICT];
      REWRITE_TAC[FORALL_IN_IMAGE; IN_CARTESIAN_PRODUCT] THEN
      X_GEN_TAC `u:K->A->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[OPEN_IN_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
      ASM_MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`w:(K->A)->bool`; `x:K->A`] THEN
      REWRITE_TAC[OPEN_IN_PRODUCT_TOPOLOGY_ALT] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `x:K->A`) ASSUME_TAC) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; IN_CARTESIAN_PRODUCT] THEN
      X_GEN_TAC `u:K->A->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `?v. !i. i IN k
                ==> (v:K->A->bool) i IN b /\ (x:K->A) i IN v i /\
                    v i SUBSET u i`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
        ASM_MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[EXISTS_IN_IMAGE] THEN
      EXISTS_TAC `RESTRICTION k (v:K->A->bool)` THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION;
                     REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION];
        TRANS_TAC SUBSET_TRANS `cartesian_product k (u:K->A->bool)` THEN
        ASM_REWRITE_TAC[] THEN
        SIMP_TAC[SUBSET; IN_CARTESIAN_PRODUCT; RESTRICTION] THEN
        ASM_SMT_TAC[SUBSET]]]) in
  let borel_sets = prove
   (`!(top:A topology) m.
          measure_carrier m = topspace top /\
          (!u. open_in top u ==> u IN measure_sets m)
          ==> !s. borel_in top s ==> s IN measure_sets m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC borel_in_INDUCT THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[MEASURE_SETS_COMPL];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
      ASM_REWRITE_TAC[SUBSET]]) in
  let borel_pi = prove
   (`!n (top:A topology) (m:A measure_space) s.
          second_countable top /\ sigma_finite_measure m /\
          measure_carrier m = topspace top /\
          (!u. open_in top u ==> u IN measure_sets m) /\
          borel_in (product_topology (0..n) (\j. top)) s
          ==> s IN measure_sets (pi_measure n m)`,
    INDUCT_TAC THEN REPEAT STRIP_TAC THENL
     [REWRITE_TAC[CONJUNCT1 pi_measure] THEN
      MP_TAC(ISPECL [`\a:A. \j:num. if j = 0 then a else ARB`;
                     `cartesian_product (0..0) (\j. measure_carrier (m:A
                       measure_space))`;
                     `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
      ANTS_TAC THENL
       [POP_ASSUM_LIST(K ALL_TAC) THEN cart_tac THEN leaf_tac;
        DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
        ASM_REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF];
        MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`] borel_sets) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC BOREL_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `product_topology (0..0) (\j:num. (top:A topology))` THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; EXTENSIONAL; IN_ELIM_THM;
                      IN_NUMSEG;
                        ARITH_RULE `0 <= k /\ k <= 0 <=> (k:num) = 0`] THEN
          SIMP_TAC[];
          REWRITE_TAC[IN_NUMSEG;
            ARITH_RULE `0 <= k /\ k <= 0 <=> (k:num) = 0`] THEN
          REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[CONTINUOUS_MAP_ID]]];
      REWRITE_TAC[CONJUNCT2 pi_measure] THEN
      MP_TAC(ISPECL
       [`\p:(num->A)#A. \j:num. if j = SUC n then SND p else FST p j`;
        `cartesian_product (0..SUC n) (\j. measure_carrier (m:A
          measure_space))`;
        `prod_measure (pi_measure n (m:A measure_space)) m`]
       PUSHFORWARD_MEASURE) THEN
      ANTS_TAC THENL
       [POP_ASSUM_LIST(K ALL_TAC) THEN cart_tac THEN leaf_tac;
        DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
        ASM_REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_carrier (prod_measure (pi_measure n m) m) =
        topspace (prod_topology (product_topology (0..n) (\j:num. top))
                                (top:A topology))`
      SUBST1_TAC THENL
       [REWRITE_TAC[PROD_MEASURE_CARRIER; PI_MEASURE_CARRIER;
                    TOPSPACE_PROD_TOPOLOGY; TOPSPACE_PRODUCT_TOPOLOGY;
                      o_DEF] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
      MAP_EVERY EXISTS_TAC
       [`product_topology (0..n) (\j:num. (top:A topology))`;
         `top:A topology`] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC sc_fin THEN ASM_REWRITE_TAC[FINITE_NUMSEG];
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE];
        ASM_REWRITE_TAC[];
        REWRITE_TAC[PI_MEASURE_CARRIER; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF] THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        EXISTS_TAC `top:A topology` THEN ASM_SIMP_TAC[borel_in_RULES];
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC BOREL_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `product_topology (0..SUC n) (\j:num. (top:A topology))` THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
                      TOPSPACE_PROD_TOPOLOGY; TOPSPACE_PRODUCT_TOPOLOGY;
                        IN_CROSS;
                      o_DEF; cartesian_product; EXTENSIONAL; IN_ELIM_THM;
                      IN_NUMSEG; LE_0] THEN
          REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
            ASM_REWRITE_TAC[] THEN
          leaf_tac;
          X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_NUMSEG;
            LE_0] THEN DISCH_TAC THEN
          ASM_CASES_TAC `k = SUC n` THEN
          ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND] THEN
          SUBGOAL_THEN `(\x:(num->A)#A. FST x k) = (\y:num->A. y k) o FST`
          SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
          MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
          EXISTS_TAC `product_topology (0..n) (\j:num. (top:A topology))` THEN
          REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
          MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..n`; `k:num`]
            CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
          REWRITE_TAC[IN_NUMSEG; LE_0] THEN
          ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]]]]) in
  prove
   (`!(top:A topology) (m:A measure_space) n s.
          second_countable top /\ sigma_finite_measure m /\
          measure_carrier m = topspace top /\
          (!u. open_in top u ==> u IN measure_sets m) /\
          borel_in (product_topology (0..n) (\j. top)) s
          ==> s IN measure_sets (pi_measure n m)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC borel_pi THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[]);;
