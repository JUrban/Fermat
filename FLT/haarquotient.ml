(* ========================================================================= *)
(* Haar measure on the right cosets of a closed subgroup.                    *)
(*                                                                           *)
(* Setting: G a second countable locally compact Hausdorff topological group *)
(* with a Haar measure m, h a closed subgroup with a Haar measure mh on it   *)
(* that is also right invariant. The constants: compact_exhaustion top (an   *)
(* exhausting sequence of compact sets, each inside the interior of the      *)
(* next), haar_quotient_weight (a positive bounded lower semicontinuous      *)
(* weight built from it), haar_quotient_density (the weight divided by its   *)
(* integral over the right coset h z) and haar_quotient_measure G top m h mh *)
(* (the image under right_coset G h of the measure with that density).       *)
(*                                                                           *)
(* HAAR_QUOTIENT_DENSITY_INTEGRAL: the integral of the density over each     *)
(* right coset is 1. HAAR_QUOTIENT_INTEGRAL_ITERATED (Weil's formula): a     *)
(* nonnegative measurable f is m-integrable iff its integrals over the       *)
(* cosets (representative CHOICE q) are almost everywhere defined and        *)
(* integrable on the quotient, and then the integral of f is the iterated    *)
(* integral. HAAR_QUOTIENT_INTEGRAL_ITERATED_DOMAINS: the same for a         *)
(* countable subgroup gam of h, a gam-invariant f and the integrals over     *)
(* fundamental domains s of gam in G and t of gam in h.                      *)
(* HAAR_QUOTIENT_INTEGRAL_ITERATED_DOMAINS_COMPLEX: the same for a           *)
(* measurable complex-valued f whose norm is integrable on s.                *)
(*                                                                           *)
(* Sections: the four constants; generic measure tools (restriction, density *)
(* measures, almost everywhere statements under pushforward, Tonelli,        *)
(* fundamental domains, componentwise integrals); generic Haar tools         *)
(* (subgroup actions, coset representatives, right invariant integrals,      *)
(* inversion); facts about the new constants; the main theorems (with the    *)
(* facts about the fibres over the quotient that follow from                 *)
(* HAAR_QUOTIENT_INTEGRAL_ITERATED). One-use helpers are local (let ... in). *)
(*                                                                           *)
(* HAAR_QUOTIENT_DENSITY_INTEGRAL_MUL_RIGHT (after                           *)
(* HAAR_QUOTIENT_INTEGRAL_ITERATED: the density-weighted integral of an      *)
(* h-invariant f is unchanged by a right translation x |-> x z that pushes m *)
(* forward to m) and HAAR_QUOTIENT_INTEGRAL_ITERATED_COMPLEX (after          *)
(* HAAR_QUOTIENT_INTEGRAL_ITERATED_DOMAINS_COMPLEX: that theorem on the      *)
(* whole group); helpers local.                                              *)
(* HAAR_QUOTIENT_MEASURE_IMAGE_COMPACT_FINITE (after the Bourbaki function   *)
(* lemma: compact images have finite quotient measure) and                   *)
(* HAAR_QUOTIENT_DENSITY_INTEGRAL_INDICATOR_SUBGROUP_MUL (after              *)
(* SET_LINTEGRAL_WITHDENSITY_EQ_INV_MUL_SET_LINTEGRAL_OF_FORALL_LINTEGRAL_   *)
(* EQ: the density integral of the indicator of h k for an open compact      *)
(* subgroup k); helpers local.                                               *)
(* HAAR_QUOTIENT_INTEGRAL_MUL_RIGHT and                                      *)
(* HAAR_QUOTIENT_DENSITY_INTEGRAL_MUL_RIGHT_SCALE, both right after          *)
(* HAAR_QUOTIENT_DENSITY_INTEGRAL_MUL_RIGHT: right translates of quotient    *)
(* and density integrals; helpers local.                                     *)
(* HAAR_QUOTIENT_DENSITY_INTEGRAL_MUL_RIGHT_SCALE_COMPLEX, right after       *)
(* HAAR_QUOTIENT_DENSITY_INTEGRAL_MUL_RIGHT_SCALE: its complex form; helpers *)
(* local.                                                                    *)
(* HAAR_QUOTIENT_DENSITY_INTEGRAL_HAAR_SCALE and                             *)
(* HAAR_QUOTIENT_DENSITY_INTEGRAL_INVOLUTION, right after                    *)
(* HAAR_QUOTIENT_DENSITY_INTEGRAL_MUL_RIGHT_SCALE_COMPLEX: two Haar pairs    *)
(* give proportional density integrals, and involutive automorphisms         *)
(* preserve them; helpers local.                                             *)
(* HAAR_QUOTIENT_MEASURE_PUSHFORWARD_IMAGE_HAAR, right after                 *)
(* HAAR_QUOTIENT_MEASURE_IMAGE_COMPACT_FINITE: the pushforward of the        *)
(* quotient measure along an open-image continuous homomorphism is Haar;     *)
(* helpers local except two before it: the open exhaustion of a second       *)
(* countable locally compact space and the open map onto the open image.     *)
(* HAAR_QUOTIENT_MEASURE_KERNEL_IMAGE_EQ_MULTIPLE, right after               *)
(* HAAR_QUOTIENT_MEASURE_PUSHFORWARD_IMAGE_HAAR: for an open-image           *)
(* continuous homomorphism of abelian groups, the quotient measure by the    *)
(* kernel pushed to the image is a positive multiple of the Haar measure;    *)
(* helpers local.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 59 of the 81 theorems of this file are kept.  *)

needs "FLT/haarmeasure.ml";;

(* ------------------------------------------------------------------------- *)
(* The four new constants.                                                   *)
(* ------------------------------------------------------------------------- *)

let compact_exhaustion = new_definition
 `compact_exhaustion (top:A topology) =
        @k:num->A->bool.
            (!n. compact_in top (k n)) /\
            (!n. k n SUBSET top interior_of k(SUC n)) /\
            UNIONS {k n | n IN (:num)} = topspace top`;;

let haar_quotient_weight = new_definition
 `haar_quotient_weight (G:A group) (top:A topology) (h:A->bool)
                       (mh:A measure_space) (z:A) =
        real_infsum (from 0)
         (\n. inv(&2) pow n *
              inv(&1 + measure_value mh
                        (h INTER
                         group_setmul G (compact_exhaustion top (SUC n))
                          (group_setinv G (compact_exhaustion top (SUC n))))) *
              (if z IN top interior_of compact_exhaustion top (SUC n)
               then &1 else &0))`;;

let haar_quotient_density = new_definition
 `haar_quotient_density (G:A group) (top:A topology) (h:A->bool)
                        (mh:A measure_space) (z:A) =
        haar_quotient_weight G top h mh z /
        measure_real_integral mh
         (\x. haar_quotient_weight G top h mh (group_mul G x z))`;;

let haar_quotient_measure = new_definition
 `haar_quotient_measure (G:A group) (top:A topology) (m:A measure_space)
                        (h:A->bool) (mh:A measure_space) =
        pushforward_measure (right_coset G h)
         (IMAGE (right_coset G h) (group_carrier G))
         (density_measure m (haar_quotient_density G top h mh))`;;

(* ------------------------------------------------------------------------- *)
(* Generic measure tools.                                                    *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_SERIES_POS = prove
 (`!(m:A measure_space) (f:num->A->real).
        (!n. measure_real_integrable m (f n)) /\
        (!n x. x IN measure_carrier m ==> &0 <= f n x) /\
        (!x. x IN measure_carrier m ==> real_summable (from 0) (\n. f n x)) /\
        real_summable (from 0) (\n. measure_real_integral m (f n))
        ==> measure_real_integrable m
             (\x. real_infsum (from 0) (\n. f n x)) /\
            measure_real_integral m (\x. real_infsum (from 0) (\n. f n x)) =
            real_infsum (from 0) (\n. measure_real_integral m (f n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = \k (x:A). sum (from 0 INTER (0..k))
                              (\n. (f:num->A->real) n x)` THEN
  SUBGOAL_THEN
   `!k. measure_real_integrable m ((S:num->A->real) k) /\
        measure_real_integral m (S k) =
        sum (from 0 INTER (0..k)) (\n. measure_real_integral m (f n))`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "S" THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:num->A->real`;
                   `from 0 INTER (0..k)`] MEASURE_REAL_INTEGRAL_SUM) THEN
    ASM_REWRITE_TAC[FINITE_INTER_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x. x IN measure_carrier m
          ==> &0 <= (S:num->A->real) k x /\ S k x <= S (SUC k) x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "S" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[FINITE_INTER_NUMSEG];
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_SIMP_TAC[FINITE_INTER_NUMSEG; SUBSET; IN_INTER; IN_NUMSEG;
                   IN_FROM; IN_DIFF] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `S:num->A->real`;
                 `real_infsum (from 0)
                   (\n. measure_real_integral m ((f:num->A->real) n))`]
    MEASURE_MONOTONE_CONVERGENCE_POS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM THEN
    ASM_REWRITE_TAC[IN_FROM; LE_0] THEN BETA_TAC THEN
    ASM_MESON_TAC[MEASURE_REAL_INTEGRAL_POS_LE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `measure_ae m (\x:A. g x = real_infsum (from 0)
                                (\n. (f:num->A->real) n x))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `measure_ae m (\x:A. ((\n. (S:num->A->real) n x) ---> g x)
                          sequentially)` THEN
    REWRITE_TAC[measure_ae] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `z:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
    EXISTS_TAC `\n. (S:num->A->real) n x` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      EXPAND_TAC "S" THEN REWRITE_TAC[GSYM real_sums] THEN
      ASM_SIMP_TAC[REAL_SUMS_INFSUM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`;
                 `\x:A. real_infsum (from 0) (\n. (f:num->A->real) n x)`]
    MEASURE_REAL_INTEGRAL_AE_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC `\k. measure_real_integral m ((S:num->A->real) k)` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; GSYM real_sums;
                  REAL_SUMS_INFSUM]);;

let MEASURE_MEASURABLE_RESTRICT = prove
 (`!(m:A measure_space) (e:A->bool) (g:A->real).
        e IN measure_sets m
        ==> (measure_measurable (restrict_measure m e) (lift o g) <=>
             measure_measurable m (lift o (\x. if x IN e then g x else &0)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RESTRICT_MEASURE) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
  ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL; IN_ELIM_THM; SUBSET_RESTRICT] THEN
  BETA_TAC THEN EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `t:real` THENL
   [ASM_CASES_TAC `(t:real) < &0` THENL
     [SUBGOAL_THEN
       `{x | x IN measure_carrier m /\
             t < (if x IN e then (g:A->real) x else &0)} =
        {x | x IN e /\ t < g x} UNION (measure_carrier m DIFF e)`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION; IN_DIFF] THEN
        X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC MEASURE_SETS_UNION THEN
        ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_SETS_CARRIER]];
      SUBGOAL_THEN
       `{x | x IN measure_carrier m /\
             t < (if x IN e then (g:A->real) x else &0)} =
        {x | x IN e /\ t < g x}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
        X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[]]];
    SUBGOAL_THEN
     `{x | x IN e /\ t < (g:A->real) x} =
      {x | x IN measure_carrier m /\
           t < (if x IN e then g x else &0)} INTER e`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN
      X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[MEASURE_SETS_INTER]]]);;

let MEASURE_MEASURABLE_REAL_CASES_ZERO = prove
 (`!(m:A measure_space) (e:A->bool) (g:A->real).
        e IN measure_sets m /\ measure_measurable m (lift o g)
        ==> measure_measurable m (lift o (\x. if x IN e then g x else &0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `g:A->real` o
    MATCH_MP MEASURE_MEASURABLE_RESTRICT) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RESTRICT_MEASURE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
  UNDISCH_TAC `measure_measurable m (lift o (g:A->real))` THEN
  ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL; IN_ELIM_THM; SUBSET_RESTRICT] THEN
  DISCH_TAC THEN X_GEN_TAC `t:real` THEN
  SUBGOAL_THEN
   `{x | x IN e /\ t < (g:A->real) x} =
    e INTER {x | x IN measure_carrier m /\ t < g x}`
  SUBST1_TAC THENL
   [MP_TAC(ASSUME `(e:A->bool) SUBSET measure_carrier m`) THEN SET_TAC[];
    ASM_SIMP_TAC[MEASURE_SETS_INTER]]);;

let MEASURE_REAL_INTEGRAL_RESTRICT = prove
 (`!(m:A measure_space) (e:A->bool) (g:A->real).
        e IN measure_sets m
        ==> (measure_real_integrable (restrict_measure m e) g <=>
             measure_real_integrable m (\x. if x IN e then g x else &0)) /\
            measure_real_integral (restrict_measure m e) g =
            measure_real_integral m (\x. if x IN e then g x else &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_MEASURABLE_RESTRICT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RESTRICT_MEASURE) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
  SUBGOAL_THEN
   `!t. &0 < t
        ==> {x | x IN measure_carrier m /\
                 t < (if x IN e then (g:A->real) x else &0)} =
            {x | x IN e /\ t < g x} /\
            {x | x IN measure_carrier m /\
                 t < --(if x IN e then g x else &0)} =
            {x | x IN e /\ t < --g x} /\
            {x | x IN measure_carrier m /\
                 t < abs(if x IN e then g x else &0)} =
            {x | x IN e /\ t < abs(g x)}`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_NEG_0; REAL_ABS_0;
                 REAL_ARITH `&0 < (t:real) ==> ~(t < &0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable (restrict_measure m e) (g:A->real) <=>
    measure_real_integrable m (\x. if x IN e then g x else &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_real_integrable] THEN ASM_REWRITE_TAC[] THEN
    BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM; SUBSET_RESTRICT] THEN
    MATCH_MP_TAC(TAUT
     `(b <=> b') /\ (c <=> c') ==> (a /\ b /\ c <=> a /\ b' /\ c')`) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      EQ_TAC THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_INTEGRABLE_EQ) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_real_integral] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN BETA_TAC THEN
  REWRITE_TAC[SUBSET_RESTRICT] THEN
  BINOP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[]);;

let MEASURE_NULL_RESTRICT = prove
 (`!(m:A measure_space) (s:A->bool) (k:A->bool).
        s IN measure_sets m
        ==> (measure_null (restrict_measure m s) k <=>
             measure_null m k /\ k SUBSET s)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[measure_null; RESTRICT_MEASURE; IN_ELIM_THM] THEN
  ASM_CASES_TAC `(k:A->bool) SUBSET s` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC TAUT);;

let DENSITY_MEASURE =
  let in_unions_seq = prove
   (`!(x:A) (a:num->A->bool).
        x IN UNIONS {a n | n IN (:num)} <=> ?n. x IN a n`,
    REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[]) in
  let cut_series = prove
   (`!(m:A measure_space) (f:A->real) (a:num->A->bool).
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        (!n. a n IN measure_sets m) /\
        (!i j. ~(i = j) ==> DISJOINT (a i) (a j))
        ==> (measure_real_integrable m
              (\x. if x IN UNIONS {a n | n IN (:num)} then f x else &0) <=>
             (!n. measure_real_integrable m
                   (\x. if x IN a n then f x else &0)) /\
             real_summable (from 0)
              (\n. measure_real_integral m
                    (\x. if x IN a n then f x else &0))) /\
            (measure_real_integrable m
              (\x. if x IN UNIONS {a n | n IN (:num)} then f x else &0)
             ==> ((\n. measure_real_integral m
                        (\x. if x IN a n then f x else &0)) real_sums
                  measure_real_integral m
                   (\x. if x IN UNIONS {a n | n IN (:num)} then f x else &0))
                 (from 0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(ASSUME_TAC o
      REWRITE_RULE[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY]) THEN
    ABBREV_TAC `u = UNIONS {(a:num->A->bool) n | n IN (:num)}` THEN
    SUBGOAL_THEN `(u:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN measure_carrier m
          ==> ((\n. if x IN (a:num->A->bool) n then (f:A->real) x else &0)
               real_sums (if x IN u then f x else &0)) (from 0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "u" THEN
      REWRITE_TAC[in_unions_seq] THEN
      ASM_CASES_TAC `?n. x IN (a:num->A->bool) n` THEN ASM_REWRITE_TAC[] THENL
       [FIRST_X_ASSUM(X_CHOOSE_TAC `k:num`) THEN
        MP_TAC(ISPECL
         [`\n. if x IN (a:num->A->bool) n then (f:A->real) x else &0`;
          `{k:num}`; `from 0`] REAL_SERIES_FINITE_SUPPORT) THEN
        SUBGOAL_THEN `{k:num} INTER from 0 = {k}` SUBST1_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; IN_FROM; LE_0] THEN
          MESON_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[FINITE_SING; SUM_SING; IN_SING] THEN
        ANTS_TAC THENL
         [X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
          REWRITE_TAC[] THEN ASM_MESON_TAC[];
          DISCH_THEN MATCH_ACCEPT_TAC];
        FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
        ASM_REWRITE_TAC[REAL_SERIES_0]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n x. x IN measure_carrier m
            ==> &0 <= (if x IN (a:num->A->bool) n then (f:A->real) x else &0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. measure_measurable m
           (lift o (\x. if x IN (a:num->A->bool) n then (f:A->real) x
                        else &0))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN
       ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN measure_carrier m
          ==> real_summable (from 0)
               (\n. if x IN (a:num->A->bool) n then (f:A->real) x else &0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SUMS_SUMMABLE THEN
      EXISTS_TAC `if x IN u then (f:A->real) x else &0` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n x. x IN measure_carrier m
            ==> (if x IN (a:num->A->bool) n then (f:A->real) x else &0) <=
                (if x IN u then f x else &0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "u" THEN
      REWRITE_TAC[in_unions_seq] THEN
      ASM_CASES_TAC `x IN (a:num->A->bool) n` THEN ASM_REWRITE_TAC[] THENL
       [SUBGOAL_THEN `?j. x IN (a:num->A->bool) j` (fun th -> REWRITE_TAC[th])
        THENL [ASM_SMT_TAC[]; REWRITE_TAC[REAL_LE_REFL]];
        COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL]];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT
     `(b ==> a /\ c) /\ (a ==> b) ==> (a <=> b) /\ (a ==> c)`) THEN
    CONJ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`;
        `\n x. if x IN (a:num->A->bool) n then (f:A->real) x else &0`]
        MEASURE_REAL_INTEGRAL_SERIES_POS) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`;
        `\x. if x IN u then (f:A->real) x else &0`;
        `\x. real_infsum (from 0)
               (\n. if x IN (a:num->A->bool) n then (f:A->real) x else &0)`]
        MEASURE_REAL_INTEGRAL_EQ_ON) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN ASM_SIMP_TAC[];
        STRIP_TAC] THEN
      ASM_REWRITE_TAC[REAL_SUMS_INFSUM];
      DISCH_TAC THEN
      SUBGOAL_THEN
       `!n. measure_real_integrable m
             (\x. if x IN (a:num->A->bool) n then (f:A->real) x else &0)`
      ASSUME_TAC THENL
       [X_GEN_TAC `k:num` THEN
        MP_TAC(ISPECL [`m:A measure_space`;
          `\x. if x IN (a:num->A->bool) k then (f:A->real) x else &0`;
          `\x. if x IN u then (f:A->real) x else &0`]
          MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`\n. measure_real_integral m
              (\x. if x IN (a:num->A->bool) n then (f:A->real) x else &0)`;
        `0:num`;
        `measure_real_integral m (\x. if x IN u then (f:A->real) x else &0)`]
       REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN
          ASM_SIMP_TAC[];
          X_GEN_TAC `N:num` THEN
          MP_TAC(ISPECL [`m:A measure_space`;
            `\n x. if x IN (a:num->A->bool) n then (f:A->real) x else &0`;
            `0..N`] MEASURE_REAL_INTEGRAL_SUM) THEN
          ASM_REWRITE_TAC[FINITE_NUMSEG] THEN STRIP_TAC THEN
          FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
          MP_TAC(ISPECL [`m:A measure_space`;
            `\x. sum (0..N)
                  (\n. if x IN (a:num->A->bool) n then (f:A->real) x else &0)`;
            `\x. if x IN u then (f:A->real) x else &0`]
            MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
          REWRITE_TAC[] THEN ANTS_TAC THENL
           [REPEAT CONJ_TAC THENL
             [MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE THEN
              ASM_REWRITE_TAC[];
              ASM_REWRITE_TAC[];
              X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
               [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_SIMP_TAC[];
                SUBGOAL_THEN
                 `(if x IN u then (f:A->real) x else &0) =
                  real_infsum (from 0)
                   (\n. if x IN (a:num->A->bool) n then f x else &0)`
                SUBST1_TAC THENL
                 [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
                  ASM_SIMP_TAC[];
                  MP_TAC(ISPECL
                   [`\n. if x IN (a:num->A->bool) n then (f:A->real) x
                         else &0`;
                    `from 0`; `N:num`] REAL_PARTIAL_SUMS_LE_INFSUM) THEN
                  REWRITE_TAC[FROM_INTER_NUMSEG; IN_FROM; LE_0] THEN
                  ASM_SIMP_TAC[]]]];
            SIMP_TAC[]]];
        SIMP_TAC[]]]) in
  let cut_sigma = prove
   (`!(m:A measure_space) (q:A->bool).
        q IN measure_sets m
        ==> UNIONS {s | s SUBSET measure_carrier m /\
                        s INTER q IN measure_sets m} = measure_carrier m /\
            sigma_algebra {s | s SUBSET measure_carrier m /\
                               s INTER q IN measure_sets m}`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[UNIONS_SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
        MATCH_MP_TAC(SET_RULE `(c:A->bool) IN d ==> c SUBSET UNIONS d`) THEN
        REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL] THEN
        ASM_SIMP_TAC[SET_RULE `(q:A->bool) SUBSET c ==> c INTER q = q`]];
      DISCH_THEN(fun th -> REWRITE_TAC[sigma_algebra; th])] THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SET_RULE `(q:A->bool) SUBSET c ==> c INTER q = q`];
      X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[SUBSET_DIFF] THEN
      SUBGOAL_THEN
       `(measure_carrier (m:A measure_space) DIFF t) INTER q =
        q DIFF (t INTER q)`
      SUBST1_TAC THENL
       [ASM SET_TAC[]; ASM_SIMP_TAC[MEASURE_SETS_DIFF]];
      X_GEN_TAC `c:(A->bool)->bool` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_UNIONS] THEN ASM_MESON_TAC[];
        REWRITE_TAC[INTER_UNIONS] THEN MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
        ASM_SIMP_TAC[SIMPLE_IMAGE; COUNTABLE_IMAGE; SUBSET;
          FORALL_IN_IMAGE]]]) in
  prove
   (`!(m:A measure_space) (f:A->real).
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x)
        ==> measure_carrier(density_measure m f) = measure_carrier m /\
            measure_sets(density_measure m f) =
            {s | s SUBSET measure_carrier m /\
                 s INTER {x | x IN measure_carrier m /\ &0 < f x} IN
                 measure_sets m} /\
            measure_finite(density_measure m f) =
            {s | s IN measure_sets(density_measure m f) /\
                 measure_real_integrable
                  (restrict_measure m
                    (s INTER {x | x IN measure_carrier m /\ &0 < f x})) f} /\
            measure_value(density_measure m f) =
            (\s. if s IN measure_finite(density_measure m f)
                 then measure_real_integral
                       (restrict_measure m
                         (s INTER {x | x IN measure_carrier m /\ &0 < f x})) f
                 else &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[density_measure; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
    ABBREV_TAC `q = {x | x IN measure_carrier m /\ &0 < (f:A->real) x}` THEN
    SUBGOAL_THEN `(q:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MEASURE_MEASURABLE_REAL]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN q ==> x IN measure_carrier m /\ &0 < (f:A->real) x`
    ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!s x. x IN measure_carrier m
            ==> &0 <= (if x IN s INTER q then (f:A->real) x else &0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    ABBREV_TAC
     `ds = {s | s SUBSET measure_carrier m /\
                s INTER q IN measure_sets (m:A measure_space)}` THEN
    SUBGOAL_THEN
     `UNIONS ds = measure_carrier (m:A measure_space) /\
      sigma_algebra (ds:(A->bool)->bool)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "ds" THEN MATCH_MP_TAC cut_sigma THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `df = {s | s IN ds /\
                measure_real_integrable
                 (restrict_measure m (s INTER q)) (f:A->real)}` THEN
    ABBREV_TAC
     `v = \s. if s IN df
              then measure_real_integral
                    (restrict_measure m (s INTER q)) (f:A->real)
              else &0` THEN
    SUBGOAL_THEN `!s:A->bool. s IN df ==> s IN ds` ASSUME_TAC THENL
     [EXPAND_TAC "df" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!s:A->bool. s IN ds
          ==> s SUBSET measure_carrier m /\ s INTER q IN measure_sets m /\
              (s IN df <=>
               measure_real_integrable m
                (\x. if x IN s INTER q then (f:A->real) x else &0)) /\
              (v:(A->bool)->real) s =
              measure_real_integral m (\x. if x IN s INTER q then f x else &0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(s:A->bool) SUBSET measure_carrier m /\ s INTER q IN measure_sets m`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(s:A->bool) IN ds` THEN EXPAND_TAC "ds" THEN
        SIMP_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `f:A->real` o
        MATCH_MP MEASURE_REAL_INTEGRAL_RESTRICT) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "df" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
        EXPAND_TAC "v" THEN EXPAND_TAC "df" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[measure_real_integral]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_sets(measure_space(ds,df,v)) = ds /\
      measure_finite(measure_space(ds,df,v)) = df /\
      measure_value(measure_space(ds,df,v)) = (v:(A->bool)->real)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_SPACE_COMPONENTS THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
        SUBGOAL_THEN `({}:A->bool) IN ds` ASSUME_TAC THENL
         [EXPAND_TAC "ds" THEN
          REWRITE_TAC[IN_ELIM_THM; EMPTY_SUBSET; INTER_EMPTY;
                      MEASURE_SETS_EMPTY];
          ASM_SIMP_TAC[INTER_EMPTY; NOT_IN_EMPTY; MEASURE_REAL_INTEGRAL_ZERO]];
        X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(s:A->bool) IN ds` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `(s:A->bool) IN df` THEN ASM_SIMP_TAC[] THEN
        DISCH_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN
        ASM_SIMP_TAC[];
        EXPAND_TAC "v" THEN SIMP_TAC[];
        X_GEN_TAC `a:num->A->bool` THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `!n. (a:num->A->bool) n SUBSET measure_carrier m /\
              a n INTER q IN measure_sets m`
        ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `UNIONS {(a:num->A->bool) n INTER q | n IN (:num)} =
          UNIONS {a n | n IN (:num)} INTER q`
        ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `UNIONS {(a:num->A->bool) n | n IN (:num)} IN ds`
        ASSUME_TAC THENL
         [EXPAND_TAC "ds" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
           [ASM_REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV];
            MP_TAC(ISPECL [`m:A measure_space`; `\n. (a:num->A->bool)
              n INTER q`]
              MEASURE_SETS_UNIONS_SEQ) THEN
            ASM_REWRITE_TAC[]];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`;
                       `\n. (a:num->A->bool) n INTER q`] cut_series) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
         [REPEAT STRIP_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
          ASM_REWRITE_TAC[] THEN SET_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `!n. (a:num->A->bool) n IN df <=>
              measure_real_integrable m
               (\x. if x IN a n INTER q then (f:A->real) x else &0)`
        (fun th -> REWRITE_TAC[th]) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `!n. (v:(A->bool)->real) (a n) =
              measure_real_integral m
               (\x. if x IN (a:num->A->bool) n INTER q then (f:A->real) x
                    else &0)`
        (fun th -> REWRITE_TAC[th]) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[];
        MAP_EVERY X_GEN_TAC [`r:A->bool`; `t:A->bool`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(t:A->bool) IN ds` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `(v:(A->bool)->real) t = &0` THEN
        UNDISCH_TAC `(t:A->bool) IN df` THEN
        ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
        MP_TAC(ISPECL [`m:A measure_space`;
          `\x. if x IN t INTER q then (f:A->real) x else &0`]
          MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[measure_ae] THEN
        DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
        UNDISCH_TAC `(t:A->bool) IN ds` THEN EXPAND_TAC "ds" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `t:A->bool` THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC MEASURE_NULL_COMPLETE THEN EXISTS_TAC `n:A->bool` THEN
          ASM_REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `x:A` THEN
          STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
          SUBGOAL_THEN
           `(x:A) IN t /\ x IN measure_carrier m /\ &0 < (f:A->real) x`
          STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
          ASM_REWRITE_TAC[IN_INTER] THEN ASM_CASES_TAC `(x:A) IN n` THEN
          ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < (f:A->real) x` THEN
          REAL_ARITH_TAC]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_carrier]);;

let DENSITY_MEASURE_POS = prove
 (`!(m:A measure_space) (f:A->real).
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 < f x)
        ==> measure_carrier(density_measure m f) = measure_carrier m /\
            measure_sets(density_measure m f) = measure_sets m /\
            measure_finite(density_measure m f) =
            {s | s IN measure_sets m /\
                 measure_real_integrable (restrict_measure m s) f} /\
            measure_value(density_measure m f) =
            (\s. if s IN measure_sets m /\
                    measure_real_integrable (restrict_measure m s) f
                 then measure_real_integral (restrict_measure m s) f
                 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`]
    DENSITY_MEASURE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\ &0 < (f:A->real) x} = measure_carrier m`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN measure_sets m ==> s SUBSET measure_carrier (m:A measure_space)`
  ASSUME_TAC THENL [REWRITE_TAC[measure_carrier] THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{s | s SUBSET measure_carrier m /\
         s INTER measure_carrier m IN measure_sets m} =
    measure_sets (m:A measure_space)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `s:A->bool` THEN
    ASM_CASES_TAC `(s:A->bool) SUBSET measure_carrier m` THEN
    ASM_SIMP_TAC[SET_RULE `(s:A->bool) SUBSET c ==> s INTER c = s`] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `s:A->bool` THEN
    ASM_CASES_TAC `(s:A->bool) IN measure_sets m` THEN
    ASM_SIMP_TAC[SET_RULE `(s:A->bool) SUBSET c ==> s INTER c = s`];
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `s:A->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(s:A->bool) IN measure_sets m` THEN
    ASM_SIMP_TAC[SET_RULE `(s:A->bool) SUBSET c ==> s INTER c = s`]]);;

let MEASURE_REAL_INTEGRAL_DENSITY =
  let le_inv_mul = prove
   (`!(c:real) (y:real) (z:real).
        &0 < c /\ c <= y /\ &0 <= z ==> z <= inv c * (y * z)`,
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN ASM_SIMP_TAC[REAL_LE_LMUL]) in
  let density_sets = prove
   (`!(m:A measure_space) (f:A->real).
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x)
        ==> measure_carrier(density_measure m f) = measure_carrier m /\
            (!s. s IN measure_sets m
                 ==> s IN measure_sets(density_measure m f) /\
                     (s IN measure_finite(density_measure m f) <=>
                      measure_real_integrable m
                       (\x. if x IN s then f x else &0)) /\
                     measure_value(density_measure m f) s =
                     measure_real_integral m
                      (\x. if x IN s then f x else &0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`] DENSITY_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    ABBREV_TAC `q = {x | x IN measure_carrier m /\ &0 < (f:A->real) x}` THEN
    SUBGOAL_THEN `(q:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MEASURE_MEASURABLE_REAL]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->bool) SUBSET measure_carrier m` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->bool) INTER q IN measure_sets m` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_SETS_INTER]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `f:A->real` o
      MATCH_MP MEASURE_REAL_INTEGRAL_RESTRICT) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x. if x IN s INTER q then (f:A->real) x else &0`;
      `\x. if x IN s then (f:A->real) x else &0`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 <= (f:A->real) x` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "q" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
      ASM_CASES_TAC `(x:A) IN s` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[measure_real_integral]) in
  let density_steps = prove
   (`!(m:A measure_space) (f:A->real) (e:num->A->bool) (c:num->real) k.
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        FINITE k /\
        (!i. i IN k ==> e i IN measure_sets m /\
                        e i IN measure_finite(density_measure m f) /\
                        &0 <= c i)
        ==> measure_real_integrable (density_measure m f)
             (\x. sum k (\i. if x IN e i then c i else &0)) /\
            measure_real_integrable m
             (\x. sum k (\i. if x IN e i then c i else &0) * f x) /\
            measure_real_integral (density_measure m f)
             (\x. sum k (\i. if x IN e i then c i else &0)) =
            measure_real_integral m
             (\x. sum k (\i. if x IN e i then c i else &0) * f x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`] density_sets) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. i IN k
          ==> measure_real_integrable m
               (\x. if x IN (e:num->A->bool) i then (f:A->real) x else &0) /\
              measure_value (density_measure m f) (e i) =
              measure_real_integral m (\x. if x IN e i then f x else &0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `(e:num->A->bool) i`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i IN k
          ==> measure_real_integrable m
               (\x. (c:num->real) i *
                    (if x IN (e:num->A->bool) i then (f:A->real) x else &0)) /\
              measure_real_integral m
               (\x. c i * (if x IN e i then f x else &0)) =
              c i * measure_value (density_measure m f) (e i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`;
        `\x. if x IN (e:num->A->bool) i then (f:A->real) x else &0`;
        `(c:num->real) i`] MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`density_measure (m:A measure_space) f`; `e:num->A->bool`;
                   `c:num->real`; `k:num->bool`]
                     MEASURE_REAL_INTEGRAL_STEPS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\i x. (c:num->real) i *
             (if x IN (e:num->A->bool) i then (f:A->real) x else &0)`;
      `k:num->bool`] MEASURE_REAL_INTEGRAL_SUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `sum k (\i. measure_real_integral m
                  (\x. (c:num->real) i *
                       (if x IN (e:num->A->bool) i then (f:A->real) x
                        else &0))) =
      sum k (\i. c i * measure_value (density_measure m f) (e i))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x. sum k (\i. if x IN (e:num->A->bool) i then (c:num->real) i
                      else &0) * (f:A->real) x`;
      `\x. sum k (\i. (c:num->real) i *
             (if x IN (e:num->A->bool) i then (f:A->real) x else &0))`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_RMUL] THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      BETA_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!(m:A measure_space) (f:A->real) (u:A->real).
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        measure_measurable m (lift o u) /\
        (!x. x IN measure_carrier m ==> &0 <= u x)
        ==> (measure_real_integrable (density_measure m f) u <=>
             measure_real_integrable m (\x. u x * f x)) /\
            measure_real_integral (density_measure m f) u =
            measure_real_integral m (\x. u x * f x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC
     `measure_real_integrable (density_measure m f) (u:A->real) \/
      measure_real_integrable m (\x. u x * (f:A->real) x)`
    THENL
     [ALL_TAC;
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
      ASM_REWRITE_TAC[measure_real_integral]] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`] density_sets) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n k. {x | x IN measure_carrier m /\
                 &k * inv(&2 pow n) <= (u:A->real) x} IN measure_sets m`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `u:A->real`]
        MEASURE_MEASURABLE_REAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MEASURE_SETS_LE_FROM_GT) THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n k. 1 <= k
            ==> {x | x IN measure_carrier m /\
                     &k * inv(&2 pow n) <= (u:A->real) x}
                IN measure_finite(density_measure m f)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM DISJ_CASES_TAC THENL
       [MP_TAC(ISPECL [`density_measure (m:A measure_space) f`; `u:A->real`]
          MEASURE_REAL_DYADIC_STEPS) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_ACCEPT_TAC o CONJUNCT1);
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `&0 < (&k:real) * inv(&2 pow n)` ASSUME_TAC THENL
         [MATCH_MP_TAC REAL_LT_MUL THEN
          REWRITE_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_LT] THEN
          SIMP_TAC[REAL_POW_LT; REAL_OF_NUM_LT; ARITH] THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o SPEC
         `{x | x IN measure_carrier m /\
               &k * inv(&2 pow n) <= (u:A->real) x}`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC THEN
          ASM_REWRITE_TAC[]] THEN
        MP_TAC(ISPECL [`m:A measure_space`;
          `\x. if x IN {x | x IN measure_carrier m /\
                            &k * inv(&2 pow n) <= (u:A->real) x}
               then (f:A->real) x else &0`;
          `\x. inv(&k * inv(&2 pow n)) * ((u:A->real) x * (f:A->real) x)`]
          MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN
             ASM_REWRITE_TAC[];
            ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL];
            X_GEN_TAC `x:A` THEN DISCH_TAC THEN
            SUBGOAL_THEN `&0 <= (u:A->real) x /\ &0 <= (f:A->real) x`
            STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
            REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
            COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL] THENL
             [MATCH_MP_TAC le_inv_mul THEN ASM_REWRITE_TAC[];
              ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_INV_EQ; REAL_LT_IMP_LE]]];
          SIMP_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. measure_real_integrable (density_measure m f)
           (\x. sum(1..n * 2 EXP n)
                 (\k. if x IN {x | x IN measure_carrier m /\
                                   &k * inv(&2 pow n) <= (u:A->real) x}
                      then inv(&2 pow n) else &0)) /\
          measure_real_integrable m
           (\x. sum(1..n * 2 EXP n)
                 (\k. if x IN {x | x IN measure_carrier m /\
                                   &k * inv(&2 pow n) <= u x}
                      then inv(&2 pow n) else &0) * (f:A->real) x) /\
          measure_real_integral (density_measure m f)
           (\x. sum(1..n * 2 EXP n)
                 (\k. if x IN {x | x IN measure_carrier m /\
                                   &k * inv(&2 pow n) <= u x}
                      then inv(&2 pow n) else &0)) =
          measure_real_integral m
           (\x. sum(1..n * 2 EXP n)
                 (\k. if x IN {x | x IN measure_carrier m /\
                                   &k * inv(&2 pow n) <= u x}
                      then inv(&2 pow n) else &0) * f x)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`;
        `\k. {x | x IN measure_carrier m /\
                  &k * inv(&2 pow n) <= (u:A->real) x}`;
        `\k:num. inv((&2:real) pow n)`; `1..n * 2 EXP n`]
        density_steps) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; REAL_LE_INV_EQ; REAL_POW_LE;
                   REAL_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n x. x IN measure_carrier m
            ==> &0 <= sum(1..n * 2 EXP n)
                       (\k. if x IN {x | x IN measure_carrier m /\
                                         &k * inv(&2 pow n) <= (u:A->real) x}
                            then inv(&2 pow n) else &0) /\
                sum(1..n * 2 EXP n)
                 (\k. if x IN {x | x IN measure_carrier m /\
                                   &k * inv(&2 pow n) <= u x}
                      then inv(&2 pow n) else &0) <=
                sum(1..SUC n * 2 EXP SUC n)
                 (\k. if x IN {x | x IN measure_carrier m /\
                                   &k * inv(&2 pow SUC n) <= u x}
                      then inv(&2 pow SUC n) else &0) /\
                sum(1..n * 2 EXP n)
                 (\k. if x IN {x | x IN measure_carrier m /\
                                   &k * inv(&2 pow n) <= u x}
                      then inv(&2 pow n) else &0) <= u x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[DYADIC_SUM_FLOOR; DYADIC_FLOOR_MONO; DYADIC_FLOOR_BOUNDS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN measure_carrier m
          ==> ((\n. sum(1..n * 2 EXP n)
                     (\k. if x IN {x | x IN measure_carrier m /\
                                       &k * inv(&2 pow n) <= (u:A->real) x}
                          then inv(&2 pow n) else &0)) ---> u x) sequentially`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[DYADIC_SUM_FLOOR; DYADIC_FLOOR_LIMIT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?b. !n. measure_real_integral m
               (\x. sum(1..n * 2 EXP n)
                     (\k. if x IN {x | x IN measure_carrier m /\
                                       &k * inv(&2 pow n) <= (u:A->real) x}
                          then inv(&2 pow n) else &0) * (f:A->real) x) <= b`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM DISJ_CASES_TAC THENL
       [EXISTS_TAC `measure_real_integral (density_measure m f)
         (u:A->real)` THEN
        X_GEN_TAC `n:num` THEN
        MP_TAC(ISPECL [`density_measure (m:A measure_space) f`;
          `\x. sum(1..n * 2 EXP n)
                (\k. if x IN {x | x IN measure_carrier m /\
                                  &k * inv(&2 pow n) <= (u:A->real) x}
                     then inv(&2 pow n) else &0)`;
          `u:A->real`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL
         [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE];
          ASM_SIMP_TAC[]];
        EXISTS_TAC
         `measure_real_integral m (\x. (u:A->real) x * (f:A->real) x)` THEN
        X_GEN_TAC `n:num` THEN
        MP_TAC(ISPECL [`m:A measure_space`;
          `\x. sum(1..n * 2 EXP n)
                (\k. if x IN {x | x IN measure_carrier m /\
                                  &k * inv(&2 pow n) <= (u:A->real) x}
                     then inv(&2 pow n) else &0) * (f:A->real) x`;
          `\x. (u:A->real) x * (f:A->real) x`]
          MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL
         [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE; REAL_LE_MUL;
                       REAL_LE_RMUL];
          SIMP_TAC[]]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`density_measure (m:A measure_space) f`;
      `\n x. sum(1..n * 2 EXP n)
              (\k. if x IN {x | x IN measure_carrier m /\
                                &k * inv(&2 pow n) <= (u:A->real) x}
                   then inv(&2 pow n) else &0)`;
      `u:A->real`; `b:real`] MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\n x. sum(1..n * 2 EXP n)
              (\k. if x IN {x | x IN measure_carrier m /\
                                &k * inv(&2 pow n) <= (u:A->real) x}
                   then inv(&2 pow n) else &0) * (f:A->real) x`;
      `\x. (u:A->real) x * (f:A->real) x`; `b:real`]
      MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_RMUL];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_RMUL THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[]];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
    EXISTS_TAC
     `\n. measure_real_integral m
           (\x. sum(1..n * 2 EXP n)
                 (\k. if x IN {x | x IN measure_carrier m /\
                                   &k * inv(&2 pow n) <= (u:A->real) x}
                      then inv(&2 pow n) else &0) * (f:A->real) x)` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY]);;

let MEASURE_NULL_DENSITY_POS = prove
 (`!(m:A measure_space) (f:A->real) (n:A->bool).
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 < f x)
        ==> (measure_null (density_measure m f) n <=> measure_null m n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`]
    DENSITY_MEASURE_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `measure_null (density_measure (m:A measure_space) (f:A->real))
                 (n:A->bool) <=>
    n IN measure_sets m /\
    measure_real_integrable (restrict_measure m n) f /\
    measure_real_integral (restrict_measure m n) f = &0`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[measure_null; IN_ELIM_THM] THEN
    ASM_CASES_TAC `(n:A->bool) IN measure_sets (m:A measure_space)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `measure_real_integrable (restrict_measure (m:A measure_space)
        (n:A->bool)) (f:A->real)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `!x:A. x IN n ==> &0 < (f:A->real) x` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`restrict_measure (m:A measure_space) (n:A->bool)`;
                   `f:A->real`] MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN ASM_MESON_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    REWRITE_TAC[measure_ae] THEN
    ASM_SIMP_TAC[MEASURE_NULL_RESTRICT; RESTRICT_MEASURE] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `k:A->bool` THEN
    ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(x:A) IN k` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:A->real) x = &0 /\ &0 < f x` MP_TAC THENL
     [ASM_SMT_TAC[]; REAL_ARITH_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN `(n:A->bool) IN measure_sets (m:A measure_space)`
    ASSUME_TAC THENL [ASM_MESON_TAC[MEASURE_NULL_IMP_SETS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`restrict_measure (m:A measure_space) (n:A->bool)`;
                   `\x:A. (&0:real)`; `f:A->real`; `n:A->bool`]
      MEASURE_REAL_INTEGRAL_EQ_OFF_NULL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_NULL_RESTRICT; MEASURE_REAL_INTEGRAL_ZERO;
                   RESTRICT_MEASURE; SUBSET_REFL] THEN
      MESON_TAC[];
      REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[]]]);;

let MEASURE_AE_DENSITY_POS = prove
 (`!(m:A measure_space) (f:A->real) (P:A->bool).
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 < f x)
        ==> (measure_ae (density_measure m f) P <=> measure_ae m P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`]
    DENSITY_MEASURE_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `!n:A->bool. measure_null (density_measure m (f:A->real)) n <=>
                measure_null m n`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_NULL_DENSITY_POS THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[measure_ae]]);;

let MEASURE_AE_PUSHFORWARD =
  let ae_pushforward = prove
   (`!(f:A->B) u (m:A measure_space) (P:B->bool).
        (!x. x IN measure_carrier m ==> f x IN u) /\
        measure_ae (pushforward_measure f u m) P
        ==> measure_ae m (\x. P(f x))`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PUSHFORWARD_MEASURE) THEN
    REWRITE_TAC[measure_ae; measure_null] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(n:B->bool) SUBSET u /\
      {x | x IN measure_carrier m /\ (f:A->B) x IN n} IN measure_finite m`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(n:B->bool) IN measure_finite (pushforward_measure (f:A->B) u m)` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    EXISTS_TAC `{x | x IN measure_carrier m /\ (f:A->B) x IN n}` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC
       `measure_value (pushforward_measure (f:A->B) u m) n = &0` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]]) in
  prove
   (`!(f:A->B) u (m:A measure_space) (P:B->bool).
        (!x. x IN measure_carrier m ==> f x IN u)
        ==> (measure_ae (pushforward_measure f u m) P <=>
             measure_ae m (\x. P(f x)))`,
    REPEAT STRIP_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`f:A->B`; `u:B->bool`; `m:A measure_space`; `P:B->bool`]
        ae_pushforward) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[measure_ae] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `{y:B | y IN u /\ ~P y}` THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PUSHFORWARD_MEASURE) THEN
    SUBGOAL_THEN `{y:B | y IN u /\ ~P y} SUBSET u` ASSUME_TAC THENL
     [SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_null (m:A measure_space)
       {x | x IN measure_carrier m /\ (f:A->B) x IN u /\ ~P(f x)}`
    MP_TAC THENL
     [MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `n:A->bool` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      REWRITE_TAC[measure_null] THEN STRIP_TAC] THEN
    ASM_REWRITE_TAC[measure_null; IN_ELIM_THM] THEN MESON_TAC[]);;

let MEASURE_AE_IFF = prove
 (`!(m:A measure_space) (P:A->bool) (Q:A->bool).
        measure_ae m (\x. P x <=> Q x)
        ==> (measure_ae m P <=> measure_ae m Q)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC MEASURE_AE_MONO THENL
   [EXISTS_TAC `\x:A. ((P:A->bool) x <=> (Q:A->bool) x) /\ P x`;
    EXISTS_TAC `\x:A. ((P:A->bool) x <=> (Q:A->bool) x) /\ Q x`] THEN
  ASM_REWRITE_TAC[MEASURE_AE_AND; ETA_AX] THEN MESON_TAC[]);;

let FUNDAMENTAL_DOMAIN_AE_UNIQUE = prove
 (`!(H:B group) (act:B->A->A) (m:A measure_space) (u:A->bool).
        group_action H (measure_carrier m) act /\
        COUNTABLE(group_carrier H) /\
        fundamental_domain (group_carrier H) act m u
        ==> measure_ae m (\x. ?!z. z IN group_carrier H /\ act z x IN u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fundamental_domain]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dj"))) THEN
  SUBGOAL_THEN
   `?en:num->B. (!i. en i IN group_carrier H) /\
                (!z. z IN group_carrier H ==> ?i. en i = z)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `group_carrier(H:B group)` COUNTABLE_AS_IMAGE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[GROUP_ID; MEMBER_NOT_EMPTY]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `en:num->B` THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae m
     (\x:A. (?z. z IN group_carrier H /\ (act:B->A->A) z x IN u) /\
            !i j. act ((en:num->B) i) x IN u /\ act (en j) x IN u
                  ==> en i = en j)`
  MP_TAC THENL
   [REWRITE_TAC[MEASURE_AE_AND; MEASURE_AE_COUNTABLE] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    ASM_CASES_TAC `(en:num->B) i = en j` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "dj" (MP_TAC o SPECL
     [`group_inv H ((en:num->B) i)`; `group_inv H ((en:num->B) j)`]) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_EQ] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO) o MATCH_MP MEASURE_AE_NULL) THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_INTER; IN_IMAGE] THEN
    ASM_SMT_TAC[GROUP_ACTION_LINV; GROUP_ACTION_RINV];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
  X_GEN_TAC `x:A` THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uq")) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`z:B`; `w:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?i j. (en:num->B) i = z /\ en j = w`
   (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
     (CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)))) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  USE_THEN "uq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ = prove
 (`!(m:A measure_space) (f:A->real) (g:A->real).
        measure_ae m (\x. f x = g x)
        ==> (measure_real_integrable m f <=> measure_real_integrable m g) /\
            measure_real_integral m f = measure_real_integral m g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `measure_ae m (\x:A. (g:A->real) x = f x)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    DISCH_THEN MATCH_MP_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `measure_real_integrable m (f:A->real)` THEN
  ASM_CASES_TAC `measure_real_integrable m (g:A->real)` THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[MEASURE_REAL_INTEGRAL_AE_EQ];
    ASM_MESON_TAC[MEASURE_REAL_INTEGRAL_AE_EQ];
    ASM_MESON_TAC[MEASURE_REAL_INTEGRAL_AE_EQ];
    REWRITE_TAC[measure_real_integral] THEN ASM_REWRITE_TAC[]]);;

let MEASURE_REAL_INTEGRABLE_COMPONENT_NORM = prove
 (`!(m:A measure_space) (f:A->real^N) i.
        measure_measurable m (lift o (\x. f x$i)) /\
        measure_real_integrable m (\x. norm(f x)) /\
        1 <= i /\ i <= dimindex(:N)
        ==> measure_real_integrable m (\x. f x$i)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x. abs((f:A->real^N) x$i)`;
                 `\x. norm((f:A->real^N) x)`]
    MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS; REAL_ABS_POS; COMPONENT_LE_NORM]);;

let MEASURE_INTEGRAL_EQ_COMPONENTS_ITERATED =
  let aecomp = prove
   (`!(Q:B measure_space) (R:A measure_space) (fam:B->A->real^N) i.
        measure_ae Q (\q. measure_integrable R (fam q)) /\
        1 <= i /\ i <= dimindex(:N)
        ==> measure_ae Q
             (\q. measure_real_integral R (\x. fam q x$i) =
                  measure_integral R (fam q)$i)`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    X_GEN_TAC `q:B` THEN REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT]) in
  prove
   (`!(Q:B measure_space) (R:A measure_space) (fam:B->A->real^N) (y:real^N).
        measure_ae Q (\q. measure_integrable R (fam q)) /\
        (!i. 1 <= i /\ i <= dimindex(:N)
             ==> measure_real_integrable Q
                  (\q. measure_real_integral R (\x. fam q x$i)) /\
                 measure_real_integral Q
                  (\q. measure_real_integral R (\x. fam q x$i)) = y$i)
        ==> measure_integrable Q (\q. measure_integral R (fam q)) /\
            measure_integral Q (\q. measure_integral R (fam q)) = y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:N)
          ==> measure_real_integrable Q
               (\q. measure_integral R ((fam:B->A->real^N) q)$i) /\
              measure_real_integral Q
               (\q. measure_integral R (fam q)$i) = (y:real^N)$i`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`Q:B measure_space`;
        `\q. measure_real_integral R (\x. (fam:B->A->real^N) q x$i)`;
        `\q. measure_integral R ((fam:B->A->real^N) q)$i`]
       MEASURE_REAL_INTEGRAL_AE_EQ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC aecomp THEN ASM_REWRITE_TAC[];
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable Q (\q. measure_integral R ((fam:B->A->real^N) q))`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS]);;

let MEASURE_REAL_INTEGRAL_SERIES_POS_TRANSFER = prove
 (`!(m:A measure_space) (g:num->A->real) (h:num->A->real) (fs:A->real)
    (ft:A->real).
        (!n. measure_real_integrable m (g n)) /\
        (!n. measure_real_integrable m (h n)) /\
        (!n. measure_real_integral m (h n) = measure_real_integral m (g n)) /\
        (!n x. x IN measure_carrier m ==> &0 <= g n x /\ &0 <= h n x) /\
        (!x. ((\n. g n x) real_sums fs x) (from 0)) /\
        (!x. ((\n. h n x) real_sums ft x) (from 0)) /\
        measure_real_integrable m fs
        ==> measure_real_integrable m ft /\
            measure_real_integral m ft = measure_real_integral m fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:A. real_infsum (from 0) (\n. (g:num->A->real) n x)) = fs /\
    (\x:A. real_infsum (from 0) (\n. (h:num->A->real) n x)) = ft`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. real_summable (from 0) (\n. (g:num->A->real) n x) /\
          real_summable (from 0) (\n. (h:num->A->real) n x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[real_summable] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `real_summable (from 0)
      (\n. measure_real_integral m ((g:num->A->real) n))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\n. measure_real_integral m ((g:num->A->real) n)`; `0`;
      `measure_real_integral m (fs:A->real)`]
     REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    REWRITE_TAC[LE_0] THEN CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `N:num` THEN
    MP_TAC(ISPECL [`m:A measure_space`; `g:num->A->real`; `0..N`]
      MEASURE_REAL_INTEGRAL_SUM) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\n. (g:num->A->real) n x`; `from 0`; `N:num`]
      REAL_PARTIAL_SUMS_LE_INFSUM) THEN
    REWRITE_TAC[FROM_INTER_NUMSEG] THEN
    SUBGOAL_THEN `real_infsum (from 0) (\n. (g:num->A->real) n x) = fs x`
    SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `h:num->A->real`]
    MEASURE_REAL_INTEGRAL_SERIES_POS) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:num->A->real`]
    MEASURE_REAL_INTEGRAL_SERIES_POS) THEN
  ASM_SIMP_TAC[] THEN MESON_TAC[]);;

let FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ =
  let aetrans = prove
   (`!(f:A->A) (m:A measure_space) (P:A->bool).
        (!x. x IN measure_carrier m ==> f x IN measure_carrier m) /\
        pushforward_measure f (measure_carrier m) m = m /\
        measure_ae m P
        ==> measure_ae m (\x. P(f x))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A->A`; `measure_carrier(m:A measure_space)`;
                   `m:A measure_space`; `P:A->bool`]
                     MEASURE_AE_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[]) in
  let cnt1 = prove
   (`!(en:num->B) (gm:B->bool) (P:B->bool) (z0:B).
        (!i. en i IN gm) /\ (!z. z IN gm ==> ?i. en i = z) /\
        z0 IN gm /\ P z0 /\ (!z. z IN gm /\ P z ==> z = z0)
        ==> ((\n. if (!k. k < n ==> ~(en k = en n)) /\ P(en n)
                  then &1 else &0) real_sums &1) (from 0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?i. (en:num->B) i = z0` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n0:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!n:num. ((!k. k < n ==> ~((en:num->B) k = en n)) /\ P(en n)) <=>
              n = n0`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN EQ_TAC THENL
       [STRIP_TAC THEN
        SUBGOAL_THEN `(en:num->B) n = z0` ASSUME_TAC THENL
         [ASM_MESON_TAC[]; ASM_MESON_TAC[LT_CASES]];
        DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\n:num. if n = n0 then (&1:real) else &0`;
                   `{n0:num}`; `from 0`] REAL_SERIES_FINITE_SUPPORT) THEN
    SUBGOAL_THEN `{n0:num} INTER from 0 = {n0}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; IN_FROM; LE_0]; ALL_TAC] THEN
    REWRITE_TAC[FINITE_SING; SUM_SING; IN_SING] THEN
    ANTS_TAC THENL [SIMP_TAC[]; REWRITE_TAC[]]) in
  let cnt2 = prove
   (`!(en:num->B) (gm:B->bool) (P:B->bool) (b:bool) (c:real).
        (!i. en i IN gm) /\ (!z. z IN gm ==> ?i. en i = z) /\
        (b ==> ?!z. z IN gm /\ P z)
        ==> ((\n. if b /\ (!k. k < n ==> ~(en k = en n)) /\ P(en n)
                  then c else &0) real_sums (if b then c else &0)) (from 0)`,
    REPEAT GEN_TAC THEN ASM_CASES_TAC `b:bool` THEN
    ASM_REWRITE_TAC[REAL_SERIES_0] THEN
    REWRITE_TAC[EXISTS_UNIQUE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`en:num->B`; `gm:B->bool`; `P:B->bool`; `z:B`] cnt1) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `c:real` o MATCH_MP REAL_SERIES_LMUL) THEN
    REWRITE_TAC[COND_RAND; REAL_MUL_RID; REAL_MUL_RZERO]) in
  let preim = prove
   (`!(f:A->A) (m:A measure_space) (e:A->bool).
        (!x. x IN measure_carrier m ==> f x IN measure_carrier m) /\
        pushforward_measure f (measure_carrier m) m = m /\
        e IN measure_sets m
        ==> {x | x IN measure_carrier m /\ f x IN e} IN measure_sets m`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A->A`; `measure_carrier(m:A measure_space)`;
                   `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\a:(A->bool)->bool. (e:A->bool) IN a` o
               CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]) in
  let transl = prove
   (`!(H:B group) (act:B->A->A) (m:A measure_space) (s:A->bool) (t:A->bool)
    (f:A->real) (gd:A->bool) (b:bool) (z:B).
        group_action H (measure_carrier m) act /\
        z IN group_carrier H /\
        pushforward_measure (act z) (measure_carrier m) m = m /\
        s IN measure_sets m /\ t IN measure_sets m /\
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        (!x. x IN measure_carrier m ==> f(act z x) = f x) /\
        measure_real_integrable m (\x. if x IN s then f x else &0) /\
        measure_ae m gd /\ measure_ae m (\x. gd(act z x))
        ==> measure_real_integrable m
              (\x. if gd x /\ b /\ act z x IN t
                   then (if x IN s then f x else &0) else &0) /\
            measure_real_integrable m
              (\y. if gd y /\ b /\ act (group_inv H z) y IN s
                   then (if y IN t then f y else &0) else &0) /\
            measure_real_integral m
              (\y. if gd y /\ b /\ act (group_inv H z) y IN s
                   then (if y IN t then f y else &0) else &0) =
            measure_real_integral m
              (\x. if gd x /\ b /\ act z x IN t
                   then (if x IN s then f x else &0) else &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:A. x IN measure_carrier m
            ==> (act:B->A->A) z x IN measure_carrier m`
    ASSUME_TAC THENL [ASM_SMT_TAC[group_action]; ALL_TAC] THEN
    ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC;
      SUBGOAL_THEN `measure_real_integrable m (\x:A. &0)` ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`m:A measure_space`; `\x:A. (&0:real)`;
          `\x:A. if x IN s then (f:A->real) x else &0`]
         MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
        ASM_REWRITE_TAC[o_DEF; MEASURE_MEASURABLE_CONST; REAL_LE_REFL] THEN
        ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[REAL_LE_REFL];
        ASM_REWRITE_TAC[]]] THEN
    SUBGOAL_THEN
     `{x:A | x IN measure_carrier m /\ (act:B->A->A) z x IN t}
      IN measure_sets m`
    ASSUME_TAC THENL
     [MATCH_MP_TAC preim THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable m
       (\x:A. if x IN {x | x IN measure_carrier m /\ (act:B->A->A) z x IN t}
              then (if x IN s then (f:A->real) x else &0) else &0)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`m:A measure_space`;
        `\x:A. if x IN {x | x IN measure_carrier m /\ (act:B->A->A) z x IN t}
               then (if x IN s then (f:A->real) x else &0) else &0`;
        `\x:A. if x IN s then (f:A->real) x else &0`]
       MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN
        ASM_REWRITE_TAC[ETA_AX];
        REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
        ASM_SIMP_TAC[REAL_LE_REFL]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `\x:A. if x IN {x | x IN measure_carrier m /\ (act:B->A->A) z x IN t}
             then (if x IN s then (f:A->real) x else &0) else &0`;
      `\x:A. if gd x /\ (act:B->A->A) z x IN t
             then (if x IN s then (f:A->real) x else &0) else &0`]
     MEASURE_REAL_INTEGRAL_AE_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `gd:A->bool` THEN ASM_SIMP_TAC[IN_ELIM_THM];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL
     [`(act:B->A->A) z`; `measure_carrier m:A->bool`; `m:A measure_space`;
      `\y:A. if gd y /\ (act:B->A->A) (group_inv H z) y IN s
             then (if y IN t then (f:A->real) y else &0) else &0`]
     MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `\x:A. if gd x /\ (act:B->A->A) z x IN t
             then (if x IN s then (f:A->real) x else &0) else &0`;
      `(\y:A. if gd y /\ (act:B->A->A) (group_inv H z) y IN s
              then (if y IN t then (f:A->real) y else &0) else &0) o
       (act:B->A->A) z`]
     MEASURE_REAL_INTEGRAL_AE_EQ) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x:A. gd x /\ gd((act:B->A->A) z x)` THEN
    ASM_REWRITE_TAC[MEASURE_AE_AND; ETA_AX] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MP_TAC(CONJ
     (ISPECL [`H:B group`; `measure_carrier m:A->bool`; `act:B->A->A`;
              `z:B`; `x:A`] GROUP_ACTION_LINV)
     (ISPECL [`H:B group`; `measure_carrier m:A->bool`; `act:B->A->A`;
              `z:B`; `x:A`] GROUP_ACTION_RINV)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[o_THM] THEN
    ASM_CASES_TAC `(x:A) IN s` THEN
    ASM_CASES_TAC `(act:B->A->A) z x IN t` THEN ASM_REWRITE_TAC[]) in
  let uniqinv = prove
   (`!(H:B group) (P:B->bool).
        (?!w. w IN group_carrier H /\ P w)
        ==> (?!z. z IN group_carrier H /\ P(group_inv H z))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[EXISTS_UNIQUE] THEN
    SMT_TAC[GROUP_INV; GROUP_INV_INV]) in
  let fdcore0 = prove
   (`!(H:B group) (act:B->A->A) (m:A measure_space) (s:A->bool) (t:A->bool)
    (f:A->real) (gd:A->bool) (en:num->B).
        group_action H (measure_carrier m) act /\
        (!z. z IN group_carrier H
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        s IN measure_sets m /\ t IN measure_sets m /\
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        (!z x. z IN group_carrier H /\ x IN measure_carrier m
               ==> f(act z x) = f x) /\
        measure_real_integrable m (\x. if x IN s then f x else &0) /\
        (!i. en i IN group_carrier H) /\
        (!z. z IN group_carrier H ==> ?i. en i = z) /\
        measure_ae m gd /\
        (!z. z IN group_carrier H ==> measure_ae m (\x. gd(act z x))) /\
        (!x. gd x ==> (?!z. z IN group_carrier H /\ act z x IN s) /\
                      (?!z. z IN group_carrier H /\ act z x IN t))
        ==> measure_real_integrable m (\x. if x IN t then f x else &0) /\
            measure_real_integral m (\x. if x IN t then f x else &0) =
            measure_real_integral m (\x. if x IN s then f x else &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n. measure_real_integrable m
           (\x:A. if gd x /\ (!k. k < n ==> ~((en:num->B) k = en n)) /\
                     (act:B->A->A) (en n) x IN t
                  then (if x IN s then (f:A->real) x else &0) else &0) /\
          measure_real_integrable m
           (\y:A. if gd y /\ (!k. k < n ==> ~((en:num->B) k = en n)) /\
                     (act:B->A->A) (group_inv H (en n)) y IN s
                  then (if y IN t then (f:A->real) y else &0) else &0) /\
          measure_real_integral m
           (\y:A. if gd y /\ (!k. k < n ==> ~((en:num->B) k = en n)) /\
                     (act:B->A->A) (group_inv H (en n)) y IN s
                  then (if y IN t then (f:A->real) y else &0) else &0) =
          measure_real_integral m
           (\x:A. if gd x /\ (!k. k < n ==> ~((en:num->B) k = en n)) /\
                     (act:B->A->A) (en n) x IN t
                  then (if x IN s then (f:A->real) x else &0) else &0)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC transl THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `\n (x:A). if gd x /\ (!k. k < n ==> ~((en:num->B) k = en n)) /\
                    (act:B->A->A) (en n) x IN t
                 then (if x IN s then (f:A->real) x else &0) else &0`;
      `\n (y:A). if gd y /\ (!k. k < n ==> ~((en:num->B) k = en n)) /\
                    (act:B->A->A) (group_inv H (en n)) y IN s
                 then (if y IN t then (f:A->real) y else &0) else &0`;
      `\x:A. if gd x then (if x IN s then (f:A->real) x else &0) else &0`;
      `\y:A. if gd y then (if y IN t then (f:A->real) y else &0) else &0`]
     MEASURE_REAL_INTEGRAL_SERIES_POS_TRANSFER) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
        ASM_SIMP_TAC[REAL_LE_REFL];
        X_GEN_TAC `x:A` THEN
        MP_TAC(ISPECL [`en:num->B`; `group_carrier H:B->bool`;
                       `\z:B. (act:B->A->A) z x IN t`; `(gd:A->bool) x`;
                       `if x IN s then (f:A->real) x else &0`] cnt2) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        DISCH_THEN ACCEPT_TAC;
        X_GEN_TAC `y:A` THEN
        MP_TAC(ISPECL [`en:num->B`; `group_carrier H:B->bool`;
                       `\z:B. (act:B->A->A) (group_inv H z) y IN s`;
                       `(gd:A->bool) y`;
                       `if y IN t then (f:A->real) y else &0`] cnt2) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`H:B group`; `\w:B. (act:B->A->A) w y IN s`]
          uniqinv) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
        MP_TAC(ISPECL [`m:A measure_space`;
                       `\x:A. if x IN s then (f:A->real) x else &0`;
                       `\x:A. if gd x then (if x IN s then (f:A->real)
                         x else &0)
                              else &0`] MEASURE_REAL_INTEGRAL_AE_EQ) THEN
        ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_MONO THEN
        EXISTS_TAC `gd:A->bool` THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\x:A. if gd x then (if x IN t then (f:A->real) x else &0)
                          else &0`;
                   `\x:A. if x IN t then (f:A->real) x else &0`]
       MEASURE_REAL_INTEGRAL_AE_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `gd:A->bool` THEN ASM_SIMP_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\x:A. if x IN s then (f:A->real) x else &0`;
                   `\x:A. if gd x then (if x IN s then (f:A->real) x else &0)
                          else &0`] MEASURE_REAL_INTEGRAL_AE_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `gd:A->bool` THEN ASM_SIMP_TAC[];
      SIMP_TAC[]]) in
  let fdcore = prove
   (`!(H:B group) (act:B->A->A) (m:A measure_space) (s:A->bool) (t:A->bool)
    (f:A->real).
        group_action H (measure_carrier m) act /\
        COUNTABLE(group_carrier H) /\
        (!z. z IN group_carrier H
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        fundamental_domain (group_carrier H) act m s /\
        fundamental_domain (group_carrier H) act m t /\
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        (!z x. z IN group_carrier H /\ x IN measure_carrier m
               ==> f(act z x) = f x) /\
        measure_real_integrable m (\x. if x IN s then f x else &0)
        ==> measure_real_integrable m (\x. if x IN t then f x else &0) /\
            measure_real_integral m (\x. if x IN t then f x else &0) =
            measure_real_integral m (\x. if x IN s then f x else &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:A->bool) IN measure_sets m /\ (t:A->bool) IN
      measure_sets m`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?en:num->B. (!i. en i IN group_carrier H) /\
                  (!z. z IN group_carrier H ==> ?i. en i = z)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `group_carrier(H:B group)` COUNTABLE_AS_IMAGE) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[GROUP_ID; MEMBER_NOT_EMPTY]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `en:num->B` THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_ae m
       (\x:A. (?!z. z IN group_carrier H /\ (act:B->A->A) z x IN s) /\
              (?!z. z IN group_carrier H /\ act z x IN t))`
    ASSUME_TAC THENL
     [REWRITE_TAC[MEASURE_AE_AND] THEN CONJ_TAC THEN
      MATCH_MP_TAC FUNDAMENTAL_DOMAIN_AE_UNIQUE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC fdcore0 THEN
    MAP_EVERY EXISTS_TAC
     [`H:B group`; `act:B->A->A`;
      `\x:A. (?!z. z IN group_carrier H /\ (act:B->A->A) z x IN s) /\
             (?!z. z IN group_carrier H /\ act z x IN t)`;
      `en:num->B`] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`(act:B->A->A) z`; `m:A measure_space`;
      `\x:A. (?!z. z IN group_carrier H /\ (act:B->A->A) z x IN s) /\
             (?!z. z IN group_carrier H /\ act z x IN t)`] aetrans) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[group_action]) in
  prove
   (`!(H:B group) (act:B->A->A) (m:A measure_space) (s:A->bool) (t:A->bool)
   (f:A->real).
        group_action H (measure_carrier m) act /\
        COUNTABLE(group_carrier H) /\
        (!z. z IN group_carrier H
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        fundamental_domain (group_carrier H) act m s /\
        fundamental_domain (group_carrier H) act m t /\
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        (!z x. z IN group_carrier H /\ x IN measure_carrier m
               ==> f(act z x) = f x)
        ==> (measure_real_integrable (restrict_measure m s) f <=>
             measure_real_integrable (restrict_measure m t) f) /\
            measure_real_integral (restrict_measure m s) f =
            measure_real_integral (restrict_measure m t) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:A->bool) IN measure_sets m /\ (t:A->bool) IN
      measure_sets m`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
    MP_TAC(ISPECL [`H:B group`; `act:B->A->A`; `m:A measure_space`;
                   `t:A->bool`; `s:A->bool`; `f:A->real`] fdcore) THEN
    MP_TAC(ISPECL [`H:B group`; `act:B->A->A`; `m:A measure_space`;
                   `s:A->bool`; `t:A->bool`; `f:A->real`] fdcore) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `measure_real_integrable m (\x:A. if x IN s then (f:A->real) x
       else &0)` THEN
    ASM_CASES_TAC
     `measure_real_integrable m (\x:A. if x IN t then (f:A->real) x
       else &0)` THEN
    ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[measure_real_integral]);;

(* ------------------------------------------------------------------------- *)
(* For a left invariant measure m on an abelian group G, a fundamental       *)
(* domain s of a countable subgroup gam acting by left multiplication, a     *)
(* character xi of G trivial on gam with xi t <> 1, and f invariant under    *)
(* gam on the left and under t on the right, the integral of xi * f over s   *)
(* is 0 (no integrability hypothesis: measure_integral is 0 off the          *)
(* integrable functions). The idele class character case is G = the ideles,  *)
(* gam = the principal ideles.                                               *)
(* ------------------------------------------------------------------------- *)

let IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0 =
  let fdreal = prove
   (`!(H:B group) (act:B->A->A) (m:A measure_space) s t (f:A->real).
          group_action H (measure_carrier m) act /\
          COUNTABLE(group_carrier H) /\
          (!z. z IN group_carrier H
               ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
          fundamental_domain (group_carrier H) act m s /\
          fundamental_domain (group_carrier H) act m t /\
          measure_measurable m (lift o f) /\
          (!z x. z IN group_carrier H /\ x IN measure_carrier m
                 ==> f(act z x) = f x)
          ==> (measure_real_integrable (restrict_measure m s) f <=>
               measure_real_integrable (restrict_measure m t) f) /\
              measure_real_integral (restrict_measure m s) f =
              measure_real_integral (restrict_measure m t) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`H:B group`; `act:B->A->A`; `m:A measure_space`;
      `s:A->bool`; `t:A->bool`; `\x:A. max (--(f:A->real) x) (&0)`]
      FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ) THEN
    MP_TAC(ISPECL [`H:B group`; `act:B->A->A`; `m:A measure_space`;
      `s:A->bool`; `t:A->bool`; `\x:A. max ((f:A->real) x) (&0)`]
      FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ) THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_NEG;
                 MEASURE_MEASURABLE_REAL_CONST; ETA_AX;
                 REAL_ARITH `&0 <= max (x:real) (&0)`] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
    SUBGOAL_THEN
     `!e. e IN measure_sets m
          ==> ((measure_real_integrable (restrict_measure m e) (f:A->real) <=>
                measure_real_integrable (restrict_measure m e)
                  (\x. max (f x) (&0)) /\
                measure_real_integrable (restrict_measure m e)
                  (\x. max (--f x) (&0))) /\
               (measure_real_integrable (restrict_measure m e) f
                ==> measure_real_integral (restrict_measure m e) f =
                    measure_real_integral (restrict_measure m e)
                      (\x. max (f x) (&0)) -
                    measure_real_integral (restrict_measure m e)
                      (\x. max (--f x) (&0))))`
    ASSUME_TAC THENL
     [X_GEN_TAC `e:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
        `measure_measurable (restrict_measure m e) (lift o (f:A->real))`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT;
                     MEASURE_MEASURABLE_REAL_CASES_ZERO];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`restrict_measure m (e:A->bool)`; `f:A->real`]
        MEASURE_REAL_INTEGRAL_POSNEG) THEN
      MP_TAC(ISPECL [`restrict_measure m (e:A->bool)`; `f:A->real`;
        `\x:A. max ((f:A->real) x) (&0)`; `\x:A. max (--(f:A->real) x) (&0)`]
        MEASURE_REAL_INTEGRAL_DIFF_POS) THEN
      ASM_REWRITE_TAC[REAL_ARITH `&0 <= max (x:real) (&0)`;
        REAL_ARITH `x:real = max x (&0) - max (--x) (&0)`] THEN
      SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
      `(s:A->bool) IN measure_sets m /\ (t:A->bool) IN measure_sets m`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable (restrict_measure m s) (f:A->real) <=>
      measure_real_integrable (restrict_measure m t) f`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
      `measure_real_integrable (restrict_measure m t) (f:A->real)` THENL
     [ASM_SMT_TAC[]; ASM_REWRITE_TAC[measure_real_integral]]) in
  let fdvec = prove
   (`!(H:B group) (act:B->A->A) (m:A measure_space) s t (f:A->real^N).
          group_action H (measure_carrier m) act /\
          COUNTABLE(group_carrier H) /\
          (!z. z IN group_carrier H
               ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
          fundamental_domain (group_carrier H) act m s /\
          fundamental_domain (group_carrier H) act m t /\
          measure_measurable m f /\
          (!z x. z IN group_carrier H /\ x IN measure_carrier m
                 ==> f(act z x) = f x)
          ==> (measure_integrable (restrict_measure m s) f <=>
               measure_integrable (restrict_measure m t) f) /\
              measure_integral (restrict_measure m s) f =
              measure_integral (restrict_measure m t) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:N)
          ==> (measure_real_integrable (restrict_measure m s)
                 (\x. (f:A->real^N) x$i) <=>
               measure_real_integrable (restrict_measure m t)
                 (\x. f x$i)) /\
              measure_real_integral (restrict_measure m s) (\x. f x$i) =
              measure_real_integral (restrict_measure m t) (\x. f x$i)`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC fdreal THEN
      EXISTS_TAC `H:B group` THEN EXISTS_TAC `act:B->A->A` THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
        [MEASURE_MEASURABLE_COMPONENTWISE]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable (restrict_measure m s) (f:A->real^N) <=>
      measure_integrable (restrict_measure m t) f`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
      `measure_integrable (restrict_measure m t) (f:A->real^N)` THENL
     [ASM_SIMP_TAC[measure_integral; CART_EQ; LAMBDA_BETA];
      ASM_REWRITE_TAC[measure_integral]]) in
  let glue = prove
   (`!(H:B group) (act:B->A->A) (m:A measure_space) s (f:A->real^N).
          group_action H (measure_carrier m) act /\
          COUNTABLE(group_carrier H) /\
          (!z. z IN group_carrier H
               ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
          fundamental_domain (group_carrier H) act m s /\
          measure_measurable (restrict_measure m s) f /\
          (!z x. z IN group_carrier H /\ x IN measure_carrier m
                 ==> f(act z x) = f x)
          ==> measure_measurable m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fundamental_domain]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
      (K ALL_TAC))) THEN
    REWRITE_TAC[measure_ae] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!z (b:A->bool). z IN group_carrier H /\ b IN measure_sets m
            ==> {x | x IN measure_carrier m /\ (act:B->A->A) z x IN b} IN
                measure_sets m`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `pushforward_measure ((act:B->A->A) z) (measure_carrier m) m = m`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`(act:B->A->A) z`; `measure_carrier(m:A measure_space)`;
                     `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[group_action]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `b:A->bool`) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[measure_measurable] THEN
    X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `{y | y IN s /\ (f:A->real^N) y IN u} IN measure_sets m`
    ASSUME_TAC THENL
     [UNDISCH_TAC `measure_measurable (restrict_measure m s) (f:A->real^N)` THEN
      ASM_SIMP_TAC[measure_measurable; RESTRICT_MEASURE] THEN
      DISCH_THEN(MP_TAC o SPEC `u:real^N->bool`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ (f:A->real^N) x IN u} =
      UNIONS (IMAGE (\z. {x | x IN measure_carrier m /\
                              (act:B->A->A) z x IN
                              {y | y IN s /\ f y IN u}})
                    (group_carrier H)) UNION
      {x | x IN measure_carrier m /\ f x IN u /\ x IN n}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; UNIONS_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SETS_UNION THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
      ASM_SIMP_TAC[COUNTABLE_IMAGE; SUBSET; FORALL_IN_IMAGE];
      MATCH_MP_TAC MEASURE_NULL_COMPLETE THEN EXISTS_TAC `n:A->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]]) in
  let fdtrans = prove
   (`!(G:A group) (m:A measure_space) gam s t.
          abelian_group G /\ left_invariant_measure G m /\
          gam subgroup_of G /\
          fundamental_domain gam (group_mul G) m s /\ t IN group_carrier G
          ==> fundamental_domain gam (group_mul G) m
                {x | x IN group_carrier G /\ group_mul G t x IN s}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    SUBGOAL_THEN `gam SUBSET group_carrier(G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b c. a IN group_carrier G /\ b IN group_carrier G /\
              c IN group_carrier G
              ==> group_mul G a (group_mul G b c) =
                  group_mul G b (group_mul G a (c:A))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[abelian_group];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `pushforward_measure (group_mul G t) (group_carrier G) m =
      (m:A measure_space)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`group_mul G (t:A)`; `group_carrier(G:A group)`;
                   `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "s") (CONJUNCTS_THEN2 (LABEL_TAC "f")
       (LABEL_TAC "v")))) THEN
    SUBGOAL_THEN
     `!b. b IN measure_sets (m:A measure_space)
          ==> {x | x IN group_carrier(G:A group) /\
                   group_mul G t x IN b} IN
              measure_sets m`
    ASSUME_TAC THENL
     [X_GEN_TAC `b:A->bool` THEN DISCH_TAC THEN
      REMOVE_THEN "s" (MP_TAC o SPEC `b:A->bool` o REWRITE_RULE[EXTENSION]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. measure_null (m:A measure_space) b
          ==> measure_null m
               {x | x IN group_carrier(G:A group) /\
                    group_mul G t x IN b}`
    ASSUME_TAC THENL
     [X_GEN_TAC `b:A->bool` THEN REWRITE_TAC[measure_null] THEN STRIP_TAC THEN
      REMOVE_THEN "f" (MP_TAC o SPEC `b:A->bool` o REWRITE_RULE[EXTENSION]) THEN
      REMOVE_THEN "v" (MP_TAC o C AP_THM `b:A->bool`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fundamental_domain]) THEN
    REWRITE_TAC[fundamental_domain; measure_ae] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `n:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ae")))
      ASSUME_TAC)) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      EXISTS_TAC `{x | x IN group_carrier(G:A group) /\
                       group_mul G t x IN (n:A->bool)}` THEN
      ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      USE_THEN "ae" (MP_TAC o SPEC `group_mul G t (x:A)`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:A` THEN STRIP_TAC THEN
      ASM_SMT_TAC[SUBSET; GROUP_MUL];
      MAP_EVERY X_GEN_TAC [`z:A`; `w:A`] THEN STRIP_TAC THEN
      MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
      EXISTS_TAC `{x | x IN group_carrier G /\ group_mul G t x IN
                       IMAGE (group_mul G z) s INTER
                       IMAGE (group_mul G w) (s:A->bool)}` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[SUBSET; GROUP_MUL]]) in
  let transint = prove
   (`!(G:A group) (m:A measure_space) s t (h:A->real^N).
          left_invariant_measure G m /\ s IN measure_sets m /\
          t IN group_carrier G /\
          {x | x IN group_carrier G /\ group_mul G t x IN s} IN measure_sets m
          ==> (measure_integrable (restrict_measure m s) h <=>
               measure_integrable
                (restrict_measure m
                   {x | x IN group_carrier G /\ group_mul G t x IN s})
                (\x. h(group_mul G t x))) /\
              measure_integral (restrict_measure m s) h =
              measure_integral
               (restrict_measure m
                  {x | x IN group_carrier G /\ group_mul G t x IN s})
               (\x. h(group_mul G t x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    SUBGOAL_THEN
     `!k:A->real.
        (measure_real_integrable (restrict_measure m s) k <=>
         measure_real_integrable
          (restrict_measure m
             {x | x IN group_carrier G /\ group_mul G t x IN s})
          (\x. k(group_mul G t x))) /\
        measure_real_integral (restrict_measure m s) k =
        measure_real_integral
         (restrict_measure m
            {x | x IN group_carrier G /\ group_mul G t x IN s})
         (\x. k(group_mul G t x))`
    ASSUME_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `t:A`;
        `\y:A. if y IN s then (k:A->real) y else &0`]
        LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integrable (restrict_measure m s) (h:A->real^N) <=>
      measure_integrable
       (restrict_measure m
          {x | x IN group_carrier G /\ group_mul G t x IN s})
       (\x. h(group_mul G t x))`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `measure_integrable
       (restrict_measure m
          {x | x IN group_carrier G /\ group_mul G t x IN s})
       (\x. (h:A->real^N)(group_mul G t x))` THENL
     [ASM_SIMP_TAC[measure_integral; CART_EQ; LAMBDA_BETA];
      ASM_REWRITE_TAC[measure_integral]]) in
  prove
   (`!(G:A group) (m:A measure_space) (gam:A->bool) (s:A->bool)
     (xi:A->complex) (f:A->complex) (t:A).
        abelian_group G /\ left_invariant_measure G m /\
        gam subgroup_of G /\ COUNTABLE gam /\
        fundamental_domain gam (group_mul G) m s /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> xi(group_mul G x y) = xi x * xi y) /\
        (!z. z IN gam ==> xi z = Cx(&1)) /\
        t IN group_carrier G /\ ~(xi t = Cx(&1)) /\
        (!g z. g IN gam /\ z IN group_carrier G
               ==> f(group_mul G g z) = f z) /\
        (!z. z IN group_carrier G ==> f(group_mul G z t) = f z)
        ==> measure_integral (restrict_measure m s) (\z. xi z * f z) =
            Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    ABBREV_TAC `g = \z:A. (xi:A->complex) z * (f:A->complex) z` THEN
    SUBGOAL_THEN `gam SUBSET group_carrier(G:A group)` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN gam
          ==> pushforward_measure (group_mul G z) (group_carrier G) m =
              (m:A measure_space)`
    ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z x. z IN gam /\ x IN group_carrier G
            ==> (g:A->complex)(group_mul G z x) = g x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN
      SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ASM_SIMP_TAC[COMPLEX_MUL_LID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier G
          ==> (g:A->complex)(group_mul G t x) = xi t * g x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `group_mul G t x = group_mul G x (t:A)` SUBST1_TAC THENL
       [ASM_SMT_TAC[abelian_group]; ASM_SIMP_TAC[COMPLEX_MUL_ASSOC]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `fundamental_domain gam (group_mul G) m
       {x | x IN group_carrier G /\ group_mul G t x IN (s:A->bool)}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC fdtrans THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:A->bool) IN measure_sets m /\
      {x | x IN group_carrier G /\ group_mul G t x IN s} IN measure_sets m`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    ASM_CASES_TAC `measure_integrable (restrict_measure m s) (g:A->complex)`
    THENL [ALL_TAC; ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0]] THEN
    SUBGOAL_THEN `measure_measurable (restrict_measure m s) (g:A->complex)`
    ASSUME_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `r:real`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `i:num` o
        GEN_REWRITE_RULE I [measure_integrable]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [MEASURE_REAL_INTEGRABLE_ABS_EQ]) THEN
      REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable m (g:A->complex)` ASSUME_TAC THENL
     [MATCH_MP_TAC(INST_TYPE [`:A`,`:B`] glue) THEN
      MAP_EVERY EXISTS_TAC [`subgroup_generated G (gam:A->bool)`;
        `group_mul G:A->A->A`; `s:A->bool`] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   GROUP_ACTION_SUBGROUP_TRANSLATION];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subgroup_generated G (gam:A->bool)`; `group_mul G:A->A->A`;
      `m:A measure_space`; `s:A->bool`;
      `{x | x IN group_carrier G /\ group_mul G t x IN (s:A->bool)}`;
      `g:A->complex`] fdvec) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   GROUP_ACTION_SUBGROUP_TRANSLATION];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fd"))] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `s:A->bool`; `t:A`;
                   `g:A->complex`] transint) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tr"))] THEN
    MP_TAC(ISPECL
     [`restrict_measure m
        {x | x IN group_carrier G /\ group_mul G t x IN (s:A->bool)}`;
      `\x. (g:A->complex)(group_mul G t x)`;
      `\x. (xi:A->complex) t * (g:A->complex) x`] MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))] THEN
    MP_TAC(ISPECL
     [`restrict_measure m
        {x | x IN group_carrier G /\ group_mul G t x IN (s:A->bool)}`;
      `g:A->complex`; `(xi:A->complex) t`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC
        `measure_integrable (restrict_measure m s) (g:A->complex)` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lm"))] THEN
    SUBGOAL_THEN
     `measure_integral (restrict_measure m s) (g:A->complex) =
      xi(t:A) * measure_integral (restrict_measure m s) g`
    MP_TAC THENL
     [USE_THEN "tr" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      USE_THEN "eq" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      USE_THEN "lm" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      USE_THEN "fd" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    UNDISCH_TAC `~((xi:A->complex) t = Cx(&1))` THEN
    CONV_TAC COMPLEX_FIELD);;

let PROD_TONELLI_IFF = prove
 (`!(m1:A measure_space) (m2:B measure_space) (k:A#B->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable (prod_measure m1 m2) (lift o k) /\
        (!z. z IN measure_carrier (prod_measure m1 m2) ==> &0 <= k z)
        ==> ((measure_real_integrable (prod_measure m1 m2) k <=>
              measure_ae m1 (\x. measure_real_integrable m2 (\y. k(x,y))) /\
              measure_real_integrable m1
               (\x. measure_real_integral m2 (\y. k(x,y)))) /\
             (measure_real_integrable (prod_measure m1 m2) k <=>
              measure_ae m2 (\y. measure_real_integrable m1 (\x. k(x,y))) /\
              measure_real_integrable m2
               (\y. measure_real_integral m1 (\x. k(x,y))))) /\
            (measure_real_integrable (prod_measure m1 m2) k
             ==> measure_real_integral (prod_measure m1 m2) k =
                 measure_real_integral m1
                  (\x. measure_real_integral m2 (\y. k(x,y))) /\
                 measure_real_integral (prod_measure m1 m2) k =
                 measure_real_integral m2
                  (\y. measure_real_integral m1 (\x. k(x,y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `k:A#B->real`]
    PROD_FUBINI_POS) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `k:A#B->real`]
    PROD_FUBINI_POS_SWAP) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `k:A#B->real`]
    PROD_TONELLI) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `k:A#B->real`]
    PROD_TONELLI_SWAP) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

let PROD_SECTION_INTEGRAL_MEASURABLE =
  let prod_truncation = prove
   (`!(m1:A measure_space) (m2:B measure_space) (f:A#B->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable (prod_measure m1 m2) (lift o f) /\
        (!z. z IN measure_carrier (prod_measure m1 m2) ==> &0 <= f z)
        ==> ?h:num->A#B->real.
              (!n z. z IN measure_carrier (prod_measure m1 m2)
                     ==> &0 <= h n z /\ h n z <= h (SUC n) z /\
                         h n z <= f z) /\
              (!z. z IN measure_carrier (prod_measure m1 m2)
                   ==> ((\n. h n z) ---> f z) sequentially) /\
              (!n. measure_real_integrable (prod_measure m1 m2) (h n))`,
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
      ASM_CASES_TAC `(z:A#B) IN (a:num->A->bool) n CROSS
        (b:num->B->bool) n` THEN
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
        MP_TAC(ISPECL [`(prod_measure (m1:A measure_space) (m2:B
          measure_space))`;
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
    EXISTS_TAC `h:num->A#B->real` THEN ASM_REWRITE_TAC[]) in
  let bounded_sets = prove
   (`!(m:A measure_space) (g:num->A->real).
        (!n. measure_measurable m (lift o g n))
        ==> {x | x IN measure_carrier m /\ ?b. !n. g n x <= b} IN
            measure_sets m`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ ?b. !n. (g:num->A->real) n x <= b} =
      UNIONS {INTERS {{x | x IN measure_carrier m /\ g n x <= &k} |
                      n IN (:num)} | k IN (:num)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; INTERS_GSPEC; IN_ELIM_THM;
                  IN_UNIV] THEN
      X_GEN_TAC `x:A` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `b:real`)) THEN
        X_CHOOSE_TAC `k:num` (SPEC `b:real` REAL_ARCH_SIMPLE) THEN
        EXISTS_TAC `k:num` THEN X_GEN_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[REAL_LE_TRANS];
        DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN CONJ_TAC THENL
         [ASM_MESON_TAC[]; EXISTS_TAC `&k:real` THEN ASM_MESON_TAC[]]];
      MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN X_GEN_TAC `k:num` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_SETS_INTERS_SEQ THEN
      X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
      REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP MEASURE_SETS_LE_FROM_GT) THEN
      DISCH_THEN(ACCEPT_TAC o SPEC `&k:real`)]) in
  let measurable_null_eq = prove
   (`!(m:A measure_space) (f:A->real) (g:A->real) (n:A->bool).
        measure_measurable m (lift o f) /\ measure_null m n /\
        (!x. x IN measure_carrier m /\ ~(x IN n) ==> f x = g x)
        ==> measure_measurable m (lift o g)`,
    REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `{x | x IN measure_carrier m /\ t < (f:A->real) x}`;
                   `{x | x IN measure_carrier m /\ t < (g:A->real) x}`;
                   `n:A->bool`] MEASURE_NULL_DIFF_EQ) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    REWRITE_TAC[EXTENSION; IN_DIFF; IN_ELIM_THM] THEN ASM_SMT_TAC[]) in
  prove
   (`!(m1:A measure_space) (m2:B measure_space) (f:A#B->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable (prod_measure m1 m2) (lift o f) /\
        (!w. w IN measure_carrier (prod_measure m1 m2) ==> &0 <= f w)
        ==> measure_measurable m1
             (lift o (\x. measure_real_integral m2 (\y. f(x,y)))) /\
            {x | x IN measure_carrier m1 /\
                 measure_real_integrable m2 (\y. f(x,y))} IN measure_sets m1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `f:A#B->real`] prod_truncation) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:num->A#B->real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!n. measure_ae m1
           (\x. measure_real_integrable m2
                 (\y. (h:num->A#B->real) n (x:A,y:B))) /\
          measure_real_integrable m1
           (\x. measure_real_integral m2
                 (\y. (h:num->A#B->real) n (x:A,y:B)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                     `(h:num->A#B->real) n`] PROD_FUBINI_POS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_ae m1
       (\x. !n. measure_real_integrable m2
                 (\y. (h:num->A#B->real) n (x:A,y:B)))`
    MP_TAC THENL [ASM_REWRITE_TAC[MEASURE_AE_COUNTABLE]; ALL_TAC] THEN
    REWRITE_TAC[measure_ae; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `nul:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x. x IN measure_carrier m1 /\ ~(x IN nul)
          ==> (!n. measure_real_integral m2
                    (\y. (h:num->A#B->real) n (x:A,y:B)) <=
                   measure_real_integral m2 (\y. h (SUC n) (x,y))) /\
              (measure_real_integrable m2 (\y. (f:A#B->real)(x,y)) <=>
               ?b. !n. measure_real_integral m2 (\y. h n (x,y)) <= b) /\
              (measure_real_integrable m2 (\y. f(x,y))
               ==> ((\n. measure_real_integral m2 (\y. h n (x,y))) --->
                    measure_real_integral m2 (\y. f(x,y))) sequentially)`
    (LABEL_TAC "q") THENL
     [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!n. measure_real_integrable m2
             (\y. (h:num->A#B->real) n (x:A,y:B))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!y. y IN measure_carrier m2
            ==> (x:A,y:B) IN measure_carrier (prod_measure m1 m2)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[PROD_MEASURE_CARRIER; IN_CROSS]; ALL_TAC] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `n:num` THEN
        MP_TAC(ISPECL [`m2:B measure_space`;
                       `\y. (h:num->A#B->real) n (x:A,y:B)`;
                       `\y. (h:num->A#B->real) (SUC n) (x:A,y:B)`]
          MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE]; SIMP_TAC[]];
        ALL_TAC] THEN
      MATCH_MP_TAC(TAUT
       `(p ==> q) /\ (q ==> p /\ r) ==> (p <=> q) /\ (p ==> r)`) THEN
      CONJ_TAC THENL
       [DISCH_TAC THEN
        EXISTS_TAC `measure_real_integral m2 (\y. (f:A#B->real)(x:A,y:B))` THEN
        X_GEN_TAC `n:num` THEN
        MP_TAC(ISPECL [`m2:B measure_space`;
                       `\y. (h:num->A#B->real) n (x:A,y:B)`;
                       `\y. (f:A#B->real)(x:A,y:B)`]
          MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE]; SIMP_TAC[]];
        DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
        MP_TAC(ISPECL [`m2:B measure_space`;
                       `\n y. (h:num->A#B->real) n (x:A,y:B)`;
                       `\y. (f:A#B->real)(x:A,y:B)`; `b:real`]
          MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. measure_measurable m1
           (lift o (\x. measure_real_integral m2
                         (\y. (h:num->A#B->real) n (x:A,y:B))))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN measure_carrier m1 /\
           measure_real_integrable m2 (\y. (f:A#B->real)(x:A,y:B))} IN
      measure_sets m1`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m1:A measure_space`;
                     `\n x. measure_real_integral m2
                             (\y. (h:num->A#B->real) n (x:A,y:B))`]
        bounded_sets) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_TAC] THEN
      MP_TAC(ISPECL [`m1:A measure_space`;
        `{x | x IN measure_carrier m1 /\
              ?b. !n. measure_real_integral m2
                       (\y. (h:num->A#B->real) n (x:A,y:B)) <= b}`;
        `{x | x IN measure_carrier m1 /\
              measure_real_integrable m2 (\y. (f:A#B->real)(x:A,y:B))}`;
        `nul:A->bool`] MEASURE_NULL_DIFF_EQ) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
      REWRITE_TAC[EXTENSION; IN_DIFF; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN measure_carrier m1` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(x:A) IN nul` THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "q" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC measurable_null_eq THEN
    MAP_EVERY EXISTS_TAC
     [`\x. if x IN {x | x IN measure_carrier m1 /\
                        measure_real_integrable m2
                         (\y. (f:A#B->real)(x:A,y:B))} DIFF nul
           then measure_real_integral m2 (\y. f(x,y)) else &0`;
      `nul:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC;
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[measure_real_integral]] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_REAL_INCREASING_LIMIT THEN
    EXISTS_TAC
     `\n x. if x IN {x | x IN measure_carrier m1 /\
                         measure_real_integrable m2
                          (\y. (f:A#B->real)(x:A,y:B))} DIFF nul
            then measure_real_integral m2 (\y. (h:num->A#B->real) n (x,y))
            else &0` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN MATCH_MP_TAC
       MEASURE_MEASURABLE_REAL_CASES_ZERO THEN
      ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_NULL_IMP_SETS];
      MAP_EVERY X_GEN_TAC [`n:num`; `x:A`] THEN DISCH_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_DIFF; IN_ELIM_THM]) THEN
      REMOVE_THEN "q" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[REALLIM_CONST] THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_DIFF; IN_ELIM_THM]) THEN
      REMOVE_THEN "q" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Generic Haar tools.                                                       *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_SUBGROUP_TRANSLATION_SUBGROUP = prove
 (`!(G:A group) (h:A->bool) (gam:A->bool).
        h subgroup_of G /\ gam subgroup_of G /\ gam SUBSET h
        ==> group_action (subgroup_generated G gam) h (group_mul G)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_ACTION_ON_SUBSET THEN
  EXISTS_TAC `group_carrier G:A->bool` THEN
  REWRITE_TAC[GROUP_ACTION_SUBGROUP_TRANSLATION] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[subgroup_of];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_MESON_TAC[SUBSET]]);;

(* Mirror of LEFT_INVARIANT_MEASURE_REAL_INTEGRAL. *)
let RIGHT_INVARIANT_MEASURE_REAL_INTEGRAL = prove
 (`!G (m:A measure_space) a (f:A->real).
        right_invariant_measure G m /\ a IN group_carrier G
        ==> (measure_real_integrable m (\x. f(group_mul G x a)) <=>
             measure_real_integrable m f) /\
            measure_real_integral m (\x. f(group_mul G x a)) =
            measure_real_integral m f`,
  REWRITE_TAC[right_invariant_measure] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:A. group_mul G x (a:A)`; `group_carrier G:A->bool`;
                 `m:A measure_space`; `f:A->real`]
    MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  REWRITE_TAC[o_DEF] THEN MESON_TAC[]);;

let RIGHT_INVARIANT_MEASURE_REAL_INTEGRAL_SHIFT = prove
 (`!(G:A group) (h:A->bool) (mh:A measure_space) (f:A->real) (a:A) (z:A).
        h subgroup_of G /\
        right_invariant_measure (subgroup_generated G h) mh /\
        a IN h /\ z IN group_carrier G
        ==> measure_real_integral mh (\x. f(group_mul G x (group_mul G a z))) =
            measure_real_integral mh (\x. f(group_mul G x z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_carrier (mh:A measure_space) = (h:A->bool) /\
    (h:A->bool) SUBSET group_carrier (G:A group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[right_invariant_measure;
                  CARRIER_SUBGROUP_GENERATED_SUBGROUP; subgroup_of];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated (G:A group) (h:A->bool)`;
                 `mh:A measure_space`; `a:A`;
                 `\y:A. (f:A->real)(group_mul (G:A group) y (z:A))`]
         RIGHT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2(CONJUNCT2(CONJUNCT2 SUBGROUP_GENERATED))] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
   `!m (f:A->real) g. (!x. x IN measure_carrier m ==> f x = g x)
                      ==> measure_real_integral m f =
                          measure_real_integral m g`) THEN
  X_GEN_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  AP_TERM_TAC THEN ASM_MESON_TAC[GROUP_MUL_ASSOC; SUBSET]);;

(* The CHOICE coset representative, used again by
   HAAR_QUOTIENT_INTEGRAL_ITERATED_DOMAINS and its complex form. *)
let RIGHT_INVARIANT_MEASURE_REAL_INTEGRAL_COSET =
  let right_coset_choice = prove
   (`!(G:A group) h x.
        h subgroup_of G /\ x IN group_carrier G
        ==> ?y. y IN h /\ CHOICE(right_coset G h x) = group_mul G y x`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `x:A`] RIGHT_COSET_NONEMPTY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP CHOICE_DEF) THEN
    REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[]) in
  let integrable_right_shift = prove
   (`!(G:A group) (h:A->bool) (mh:A measure_space) (f:A->real) (a:A) (z:A).
        h subgroup_of G /\
        right_invariant_measure (subgroup_generated G h) mh /\
        a IN h /\ z IN group_carrier G
        ==> (measure_real_integrable mh
              (\x. f(group_mul G x (group_mul G a z))) <=>
             measure_real_integrable mh (\x. f(group_mul G x z)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier (mh:A measure_space) = (h:A->bool) /\
      (h:A->bool) SUBSET group_carrier (G:A group)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[right_invariant_measure;
                    CARRIER_SUBGROUP_GENERATED_SUBGROUP; subgroup_of];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subgroup_generated (G:A group) (h:A->bool)`;
                   `mh:A measure_space`; `a:A`;
                   `\y:A. (f:A->real)(group_mul (G:A group) y (z:A))`]
           RIGHT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2(CONJUNCT2(CONJUNCT2 SUBGROUP_GENERATED))] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
     `!m (f:A->real) g. (!x. x IN measure_carrier m ==> f x = g x)
                        ==> (measure_real_integrable m f <=>
                             measure_real_integrable m g)`) THEN
    X_GEN_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN ASM_MESON_TAC[GROUP_MUL_ASSOC; SUBSET]) in
  prove
   (`!(G:A group) (h:A->bool) (mh:A measure_space) (f:A->real) (z:A).
        h subgroup_of G /\
        right_invariant_measure (subgroup_generated G h) mh /\
        z IN group_carrier G
        ==> (measure_real_integrable mh
              (\x. f(group_mul G x (CHOICE(right_coset G h z)))) <=>
             measure_real_integrable mh (\x. f(group_mul G x z))) /\
            measure_real_integral mh
             (\x. f(group_mul G x (CHOICE(right_coset G h z)))) =
            measure_real_integral mh (\x. f(group_mul G x z))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `z:A`]
      right_coset_choice) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC integrable_right_shift;
      MATCH_MP_TAC RIGHT_INVARIANT_MEASURE_REAL_INTEGRAL_SHIFT] THEN
    EXISTS_TAC `h:A->bool` THEN ASM_REWRITE_TAC[]);;

let HAAR_MEASURE_SIGMA_FINITE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space).
        haar_measure G top m /\ second_countable top
        ==> sigma_finite_measure m`,
  REWRITE_TAC[haar_measure; radon_measure] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SIGMA_FINITE_COMPACTS_FINITE THEN
  EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[]);;

let HAAR_MEASURE_PUSHFORWARD_INV =
  let pushforward_compose = prove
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
        {x | x IN measure_carrier m /\ (f:A->B) x IN v /\ (g:B->C)(f x) IN t} =
        {x | x IN measure_carrier m /\ g(f x) IN t}`
    ASSUME_TAC THENL
     [GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; o_THM; SUBSET_RESTRICT]) in
  let pushforward_eq_on = prove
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
  let inv_pushforward = prove
   (`!(G:A group) (m:A measure_space).
        measure_carrier m = group_carrier G
        ==> measure_carrier
             (pushforward_measure (group_inv G) (group_carrier G) m) =
            group_carrier G /\
            !t. t SUBSET group_carrier G
                ==> (t IN measure_sets
                      (pushforward_measure (group_inv G) (group_carrier G) m)
                     <=> IMAGE (group_inv G) t IN measure_sets m) /\
                    (t IN measure_finite
                      (pushforward_measure (group_inv G) (group_carrier G) m)
                     <=> IMAGE (group_inv G) t IN measure_finite m) /\
                    measure_value
                     (pushforward_measure (group_inv G) (group_carrier G) m)
                     t = measure_value m (IMAGE (group_inv G) t)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`group_inv (G:A group)`; `group_carrier (G:A group)`;
                   `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    X_GEN_TAC `t:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{x | x IN group_carrier G /\ group_inv G x IN t} =
      IMAGE (group_inv (G:A group)) t`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
      ASM_MESON_TAC[GROUP_INV; GROUP_INV_INV; SUBSET];
      ASM_REWRITE_TAC[IN_ELIM_THM]]) in
  let haar_image_extend = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->A) (c:real).
     haar_measure G top m /\ homeomorphic_map (top,top) f /\
     (!s. borel_in top s
          ==> (IMAGE f s IN measure_finite m <=> s IN measure_finite m) /\
              measure_value m (IMAGE f s) = c * measure_value m s)
     ==> !s. s IN measure_sets m
             ==> IMAGE f s IN measure_sets m /\
                 (IMAGE f s IN measure_finite m <=> s IN measure_finite m) /\
                 measure_value m (IMAGE f s) = c * measure_value m s`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tw"))) THEN
    X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
    FIRST_ASSUM(LABEL_TAC "rb" o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    FIRST_ASSUM(ASSUME_TAC o el 0 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    FIRST_ASSUM(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC o
      C MATCH_MP (ASSUME `(s:A->bool) IN measure_sets m`) o el 2 o
      CONJUNCTS o GEN_REWRITE_RULE I [radon_measure]) THEN
    MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`;
                   `(s DIFF t) UNION (t DIFF s):A->bool`]
                     RADON_MEASURE_NULL_BOREL_HULL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(s:A->bool) SUBSET group_carrier G /\ t SUBSET group_carrier G /\
      b SUBSET group_carrier G`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`]
        MEASURE_SETS_SUBSET_CARRIER) THEN
      MP_TAC(ISPECL [`top:A topology`; `t:A->bool`]
        BOREL_IN_SUBSET_TOPSPACE) THEN
      MP_TAC(ISPECL [`top:A topology`; `b:A->bool`]
        BOREL_IN_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `t DIFF b = (s:A->bool) DIFF b` ASSUME_TAC THENL
     [UNDISCH_TAC `(s DIFF t) UNION (t DIFF s) SUBSET (b:A->bool)` THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u:A->bool. u SUBSET group_carrier G
                  ==> IMAGE (f:A->A) u DIFF IMAGE f b = IMAGE f (u DIFF b)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC IMAGE_DIFF_INJ THEN
      MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `f:A->A`]
        HOMEOMORPHIC_IMP_INJECTIVE_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_null m (IMAGE (f:A->A) b)` ASSUME_TAC THENL
     [UNDISCH_TAC `measure_null m (b:A->bool)` THEN
      REWRITE_TAC[measure_null] THEN STRIP_TAC THEN
      USE_THEN "tw" (fun th -> MP_TAC(MATCH_MP (SPEC `b:A->bool` th)
      (ASSUME `borel_in top (b:A->bool)`))) THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `borel_in top (IMAGE (f:A->A) t) /\ IMAGE f s SUBSET group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC BOREL_IN_HOMEOMORPHIC_MAP_IMAGE THEN
        EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `f:A->A`]
          HOMEOMORPHIC_IMP_SURJECTIVE_MAP) THEN
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `IMAGE (f:A->A) t`;
                   `IMAGE (f:A->A) s`; `IMAGE (f:A->A) b`]
      MEASURE_NULL_DIFF_EQ) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `t:A->bool`; `s:A->bool`;
                   `b:A->bool`] MEASURE_NULL_DIFF_EQ) THEN
    USE_THEN "tw" (fun th -> MP_TAC(MATCH_MP (SPEC `t:A->bool` th)
      (ASSUME `borel_in top (t:A->bool)`))) THEN
    USE_THEN "rb" (fun th -> MP_TAC(MATCH_MP (SPEC `t:A->bool` th)
      (ASSUME `borel_in top (t:A->bool)`))) THEN
    USE_THEN "rb" (fun th -> MP_TAC(MATCH_MP (SPEC `IMAGE (f:A->A) t` th)
      (ASSUME `borel_in top (IMAGE (f:A->A) t)`))) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let square_eq_one = prove
   (`!(c:real) (x:real). &0 <= c /\ &0 < x /\ x = c * c * x ==> c = &1`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      MP_TAC)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REAL_RING
     `(x:real) = c * c * x ==> (c - &1) * ((c + &1) * x) = &0`)) THEN
    REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC) in
  let haar_inv_borel = prove
   (`!(G:A group) (top:A topology) (m:A measure_space).
     haar_measure G top m /\ second_countable top /\
     right_invariant_measure G m
     ==> !s. borel_in top s
             ==> (IMAGE (group_inv G) s IN measure_finite m <=>
                  s IN measure_finite m) /\
                 measure_value m (IMAGE (group_inv G) s) =
                 measure_value m s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier (m:A measure_space) = group_carrier (G:A group) /\
      topspace (top:A topology) = group_carrier G /\
      continuous_map (top,top) (group_inv G) /\
      (!s. borel_in top s ==> s IN measure_sets m) /\
      (!k. compact_in top k ==> k IN measure_finite m)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (G:A group) (top:A topology) (m:A
       measure_space)`
      THEN SIMP_TAC[haar_measure; topological_group; left_invariant_measure;
                    radon_measure];
      ALL_TAC] THEN
    SUBGOAL_THEN `homeomorphic_map (top,top) (group_inv (G:A group))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOMEOMORPHIC_MAP_INVOLUTION THEN
      ASM_SIMP_TAC[GROUP_INV_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`] inv_pushforward) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ip")) THEN
    SUBGOAL_THEN
     `!s:A->bool. borel_in top s
                  ==> s SUBSET group_carrier G /\
                      borel_in top (IMAGE (group_inv (G:A group)) s)`
    (LABEL_TAC "bs") THENL
     [REPEAT STRIP_TAC THENL
       [ASM_MESON_TAC[BOREL_IN_SUBSET_TOPSPACE];
        MATCH_MP_TAC BOREL_IN_HOMEOMORPHIC_MAP_IMAGE THEN
        EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `left_invariant_measure (G:A group)
       (pushforward_measure (group_inv G) (group_carrier G) (m:A
         measure_space))`
    ASSUME_TAC THENL
     [REWRITE_TAC[left_invariant_measure] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`group_inv (G:A group)`; `group_mul (G:A group) a`;
                     `group_carrier (G:A group)`; `group_carrier (G:A group)`;
                     `m:A measure_space`] pushforward_compose) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`\x:A. group_mul (G:A group) x (group_inv G a)`;
                     `group_inv (G:A group)`;
                     `group_carrier (G:A group)`; `group_carrier (G:A group)`;
                     `m:A measure_space`] pushforward_compose) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `pushforward_measure (\x:A. group_mul (G:A group) x (group_inv G a))
          (group_carrier G) (m:A measure_space) = m`
      SUBST1_TAC THENL
       [UNDISCH_TAC `right_invariant_measure (G:A group) (m:A measure_space)`
        THEN REWRITE_TAC[right_invariant_measure] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[GROUP_INV];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC pushforward_eq_on THEN
      ASM_SIMP_TAC[o_THM; GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `pushforward_measure (group_inv (G:A group))
                     (group_carrier G)
                      (m:A measure_space)`]
      LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `s:A->bool` THEN
      DISCH_TAC THENL
       [USE_THEN "bs" (MP_TAC o C MATCH_MP (ASSUME `borel_in top (s:A->bool)`) o
          SPEC `s:A->bool`) THEN STRIP_TAC THEN
        USE_THEN "ip" (MP_TAC o C MATCH_MP
          (ASSUME `(s:A->bool) SUBSET group_carrier (G:A group)`) o
          SPEC `s:A->bool`) THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[];
        SUBGOAL_THEN `(s:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
         [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
        USE_THEN "ip" (MP_TAC o C MATCH_MP
          (ASSUME `(s:A->bool) SUBSET group_carrier (G:A group)`) o
          SPEC `s:A->bool`) THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        ASM_MESON_TAC[IMAGE_COMPACT_IN]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c"))) THEN
    SUBGOAL_THEN
     `!s:A->bool. borel_in top s
         ==> (IMAGE (group_inv (G:A group)) s IN measure_finite m <=>
              c = &0 \/ s IN measure_finite m) /\
             measure_value m (IMAGE (group_inv G) s) = c * measure_value m s`
    (LABEL_TAC "cs") THENL
     [X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
      USE_THEN "bs" (MP_TAC o C MATCH_MP (ASSUME `borel_in top (s:A->bool)`) o
          SPEC `s:A->bool`) THEN STRIP_TAC THEN
      USE_THEN "ip" (MP_TAC o C MATCH_MP
          (ASSUME `(s:A->bool) SUBSET group_carrier (G:A group)`) o
          SPEC `s:A->bool`) THEN
      USE_THEN "c" (MP_TAC o C MATCH_MP (ASSUME `borel_in top (s:A->bool)`) o
          SPEC `s:A->bool`) THEN
      SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:real) = &1` SUBST_ALL_TAC THENL
     [X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC
       (MATCH_MP HAAR_MEASURE_OPEN_FINITE_POS
         (ASSUME `haar_measure (G:A group) (top:A topology) (m:A
           measure_space)`))
      THEN
      SUBGOAL_THEN `borel_in top (u:A->bool)` ASSUME_TAC THENL
       [MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN FIRST_ASSUM ACCEPT_TAC;
         ALL_TAC] THEN
      USE_THEN "bs" (MP_TAC o C MATCH_MP (ASSUME `borel_in top (u:A->bool)`) o
        SPEC `u:A->bool`) THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `IMAGE (group_inv (G:A group)) (IMAGE (group_inv G) u) = u`
      ASSUME_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
        ASM_SMT_TAC[GROUP_INV; GROUP_INV_INV; SUBSET];
        ALL_TAC] THEN
      MATCH_MP_TAC square_eq_one THEN
      EXISTS_TAC `measure_value (m:A measure_space) u` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "cs" (MP_TAC o C MATCH_MP
        (ASSUME `borel_in top (IMAGE (group_inv (G:A group)) u)`) o
        SPEC `IMAGE (group_inv (G:A group)) u`) THEN
      USE_THEN "cs" (MP_TAC o C MATCH_MP (ASSUME `borel_in top (u:A->bool)`) o
        SPEC `u:A->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 th]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    USE_THEN "cs" (MP_TAC o C MATCH_MP (ASSUME `borel_in top (s:A->bool)`) o
      SPEC `s:A->bool`) THEN
    REWRITE_TAC[REAL_MUL_LID; REAL_OF_NUM_EQ; ARITH_EQ]) in
  prove
   (`!(G:A group) (top:A topology) (m:A measure_space).
        haar_measure G top m /\ second_countable top /\
        right_invariant_measure G m
        ==> pushforward_measure (group_inv G) (group_carrier G) m = m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier (m:A measure_space) = group_carrier (G:A group) /\
      topspace (top:A topology) = group_carrier G /\
      continuous_map (top,top) (group_inv G)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (G:A group) (top:A topology) (m:A
       measure_space)`
      THEN SIMP_TAC[haar_measure; topological_group; left_invariant_measure];
      ALL_TAC] THEN
    SUBGOAL_THEN `homeomorphic_map (top,top) (group_inv (G:A group))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOMEOMORPHIC_MAP_INVOLUTION THEN
      ASM_SIMP_TAC[GROUP_INV_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `group_inv (G:A group)`; `&1:real`] haar_image_extend) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC haar_inv_borel THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(LABEL_TAC "ex")] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `group_inv (G:A group)`;
                   `group_carrier (G:A group)`]
                     PUSHFORWARD_MEASURE_EQ_SELF) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
    X_GEN_TAC `t:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{x | x IN group_carrier G /\ group_inv G x IN t} =
      IMAGE (group_inv (G:A group)) t /\
      IMAGE (group_inv G) (IMAGE (group_inv G) t) = t`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
      ASM_SMT_TAC[GROUP_INV; GROUP_INV_INV; SUBSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(t:A->bool) IN measure_sets m` THENL
     [USE_THEN "ex" (MP_TAC o C MATCH_MP
        (ASSUME `(t:A->bool) IN measure_sets m`) o SPEC `t:A->bool`) THEN
      ASM_REWRITE_TAC[REAL_MUL_LID] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(IMAGE (group_inv (G:A group)) t IN measure_sets m)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN USE_THEN "ex" (MP_TAC o CONJUNCT1 o C MATCH_MP
        (ASSUME `IMAGE (group_inv (G:A group)) t IN measure_sets m`) o
        SPEC `IMAGE (group_inv (G:A group)) t`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(IMAGE (group_inv (G:A group)) t IN measure_finite m) /\
      ~((t:A->bool) IN measure_finite m)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP MEASURE_FINITE_IMP_SETS) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE]]);;

let HAAR_MEASURE_REAL_INTEGRAL_INV = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->real).
        haar_measure G top m /\ second_countable top /\
        right_invariant_measure G m
        ==> (measure_real_integrable m (\x. f(group_inv G x)) <=>
             measure_real_integrable m f) /\
            measure_real_integral m (\x. f(group_inv G x)) =
            measure_real_integral m f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`]
   HAAR_MEASURE_PUSHFORWARD_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group)` ASSUME_TAC
  THENL [ASM_MESON_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL [`group_inv (G:A group)`; `group_carrier G:A->bool`;
                 `m:A measure_space`; `f:A->real`]
    MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ASM_SIMP_TAC[GROUP_INV; o_DEF] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Facts about the new constants.                                            *)
(* ------------------------------------------------------------------------- *)

let COMPACT_EXHAUSTION =
  let compact_enlarge = prove
   (`!(top:A topology) k.
        locally_compact_space top /\ hausdorff_space top /\ compact_in top k
        ==> ?l. compact_in top l /\ k SUBSET top interior_of l`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `top:A topology`
      LOCALLY_COMPACT_SPACE_COMPACT_CLOSED_COMPACT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `k:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool`
     (X_CHOOSE_THEN `l:A->bool` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `l:A->bool` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC SUBSET_TRANS `u:A->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTERIOR_OF_MAXIMAL THEN ASM_REWRITE_TAC[]) in
  let compact_exhaustion_exists = prove
   (`!(top:A topology).
        locally_compact_space top /\ hausdorff_space top /\
        second_countable top
        ==> ?k:num->A->bool.
                (!n. compact_in top (k n)) /\
                (!n. k n SUBSET top interior_of k(SUC n)) /\
                UNIONS {k n | n IN (:num)} = topspace top`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`top:A topology`; `topspace top:A->bool`]
      OPEN_IN_COMPACT_EXHAUSTION) THEN
    ASM_REWRITE_TAC[OPEN_IN_TOPSPACE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `?d:(A->bool)->(A->bool). !k. compact_in top k
          ==> compact_in top (d k) /\ k SUBSET top interior_of (d k)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      ASM_MESON_TAC[compact_enlarge];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(c:num->A->bool) 0`;
                   `\(k:A->bool) (n:num). (d:(A->bool)->(A->bool))
                       (k UNION c(SUC n))`] num_RECURSION) THEN
    BETA_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num->A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!n. compact_in top ((k:num->A->bool) n)` ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[COMPACT_IN_UNION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. (k:num->A->bool) n UNION c(SUC n) SUBSET top interior_of k(SUC n)`
    (LABEL_TAC "int") THENL
     [GEN_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[COMPACT_IN_UNION];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. (c:num->A->bool) n SUBSET k n` ASSUME_TAC THENL
     [INDUCT_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
      USE_THEN "int" (MP_TAC o SPEC `n:num`) THEN
      MP_TAC(ISPECL [`top:A topology`; `(k:num->A->bool)(SUC n)`]
        INTERIOR_OF_SUBSET) THEN
      SET_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `k:num->A->bool` THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      X_GEN_TAC `n:num` THEN USE_THEN "int" (MP_TAC o SPEC `n:num`) THEN
      SET_TAC[];
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN
        ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE];
        UNDISCH_TAC
         `UNIONS {(c:num->A->bool) n | n IN (:num)} = topspace top` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
        ASM_MESON_TAC[SUBSET]]]) in
  prove
   (`!(top:A topology).
        locally_compact_space top /\ hausdorff_space top /\
        second_countable top
        ==> (!n. compact_in top (compact_exhaustion top n)) /\
            (!n. compact_exhaustion top n SUBSET
                 top interior_of compact_exhaustion top (SUC n)) /\
            UNIONS {compact_exhaustion top n | n IN (:num)} = topspace top`,
    GEN_TAC THEN
    DISCH_THEN(MP_TAC o SELECT_RULE o
      MATCH_MP compact_exhaustion_exists) THEN
    REWRITE_TAC[compact_exhaustion]);;

let HAAR_QUOTIENT_WEIGHT_BOUNDS =
  let term_pos = prove
   (`!(p:real) (v:real). &0 < p /\ &0 <= v ==> &0 < p * inv(&1 + v) * &1`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC) in
  let series_bounds = prove
   (`!t:num->real.
        (!n. &0 <= t n /\ t n <= inv(&2) pow n) /\ (?N. &0 < t N)
        ==> &0 < real_infsum (from 0) t /\ real_infsum (from 0) t <= &2`,
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_TAC `N:num`)) THEN
    SUBGOAL_THEN `((\n:num. inv(&2:real) pow n) real_sums &2) (from 0)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`0:num`; `inv(&2:real)`] REAL_SUMS_GP) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`t:num->real`; `\n:num. inv(&2:real) pow n`; `from 0`;
                   `&2:real`] REAL_SERIES_COMPARISON_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      BETA_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MP_TAC(ISPECL [`t:num->real`; `from 0`; `N:num`]
      REAL_PARTIAL_SUMS_LE_INFSUM) THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[REAL_SUMS_SUMMABLE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`{N:num}`; `from 0 INTER (0..N)`; `t:num->real`]
      SUM_SUBSET_SIMPLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_INTER_NUMSEG; SING_SUBSET; IN_INTER; IN_FROM;
                      IN_NUMSEG; LE_0; LE_REFL];
      REWRITE_TAC[SUM_SING] THEN ASM_REAL_ARITH_TAC]) in
  let term_bound = prove
   (`!(p:real) (v:real) (e:real).
        &0 <= p /\ &0 <= v /\ (e = &0 \/ e = &1)
        ==> &0 <= p * inv(&1 + v) * e /\ p * inv(&1 + v) * e <= p`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `&0 < inv(&1 + v:real) /\ inv(&1 + v:real) <= &1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_RID; REAL_LE_REFL] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(G:A group) (top:A topology) (h:A->bool) (mh:A measure_space) (z:A).
        topological_group G top /\ locally_compact_space top /\
        hausdorff_space top /\ second_countable top /\
        z IN group_carrier G
        ==> &0 < haar_quotient_weight G top h mh z /\
            haar_quotient_weight G top h mh z <= &2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[haar_quotient_weight] THEN
    MATCH_MP_TAC series_bounds THEN BETA_TAC THEN CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC term_bound THEN
      REWRITE_TAC[MEASURE_VALUE_POS] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV;
        COND_CASES_TAC THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPEC `top:A topology` COMPACT_EXHAUSTION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN topspace top` MP_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
    SUBGOAL_THEN `(z:A) IN top interior_of compact_exhaustion top (SUC n)`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    MATCH_MP_TAC term_pos THEN REWRITE_TAC[MEASURE_VALUE_POS] THEN
    MATCH_MP_TAC REAL_POW_LT THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let HAAR_QUOTIENT_WEIGHT_INTEGRAL =
  let compact_setmul_inv = prove
   (`!(G:A group) (top:A topology) (k:A->bool).
        topological_group G top /\ compact_in top k
        ==> compact_in top (group_setmul G k (group_setinv G k))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_setmul G k (group_setinv G k) =
      IMAGE (\w:A#A. group_mul G (FST w) (group_inv G (SND w))) (k CROSS k)`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_setmul; group_setinv; EXTENSION; IN_IMAGE; IN_CROSS;
                  EXISTS_PAIR_THM; IN_ELIM_THM; FST; SND] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`;
                   `prod_topology (top:A topology) top`; `FST:A#A->A`;
                   `\w:A#A. group_inv G (SND w)`] CONTINUOUS_MAP_GROUP_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_SND]) in
  let right_section_setmul = prove
   (`!(G:A group) k x z.
        x IN group_carrier G /\ z IN group_carrier G /\
        group_mul G x z IN k /\ z IN k
        ==> x IN group_setmul G k (group_setinv G k)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[group_setmul; group_setinv; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`group_mul G x z:A`; `group_inv G z:A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID]]) in
  let right_section_open = prove
   (`!(G:A group) (top:A topology) (h:A->bool) u z.
        topological_group G top /\ h SUBSET group_carrier G /\
        open_in top u /\ z IN group_carrier G
        ==> open_in (subtopology top h) {x | x IN h /\ group_mul G x z IN u}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
    MP_TAC(ISPECL [`\x:A. group_mul G x z`; `subtopology top (h:A->bool)`;
                   `top:A topology`; `u:A->bool`]
      OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
    SUBGOAL_THEN `group_carrier G INTER h = (h:A->bool)` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST]) in
  let right_section_finite = prove
   (`!(G:A group) (top:A topology) (h:A->bool) (mh:A measure_space) k u z.
        topological_group G top /\ h SUBSET group_carrier G /\
        closed_in top h /\ radon_measure (subtopology top h) mh /\
        compact_in top k /\ open_in top u /\ u SUBSET k /\
        z IN group_carrier G
        ==> {x | x IN h /\ group_mul G x z IN u} IN measure_finite mh`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC
     `h INTER {y | y IN group_carrier G /\ group_mul G y (z:A) IN k}` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
        GEN_REWRITE_RULE I [radon_measure]) THEN
      MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
      MATCH_MP_TAC right_section_open THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
        GEN_REWRITE_RULE I [radon_measure]) THEN
      REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; INTER_SUBSET] THEN
      MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `k:A->bool`; `z:A`]
        COMPACT_IN_TOPOLOGICAL_GROUP_RIGHT_SECTION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_MESON_TAC[SUBSET]]) in
  let right_section_value_le = prove
   (`!(G:A group) (top:A topology) (h:A->bool) (mh:A measure_space) k u z.
        topological_group G top /\ h SUBSET group_carrier G /\
        closed_in top h /\ radon_measure (subtopology top h) mh /\
        compact_in top k /\ open_in top u /\ u SUBSET k /\ z IN k
        ==> measure_value mh {x | x IN h /\ group_mul G x z IN u} <=
            measure_value mh (h INTER group_setmul G k (group_setinv G k))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
     [SUBGOAL_THEN `topspace top = group_carrier (G:A group)`
       (SUBST1_TAC o SYM) THENL [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
      ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_VALUE_MONO THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_IMP_SETS THEN
      MATCH_MP_TAC right_section_finite THEN
      MAP_EVERY EXISTS_TAC [`top:A topology`; `k:A->bool`] THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
        GEN_REWRITE_RULE I [radon_measure]) THEN
      REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; INTER_SUBSET] THEN
      MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC compact_setmul_inv THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC right_section_setmul THEN EXISTS_TAC `z:A` THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET]]) in
  let abs_mul_le = prove
   (`!(p:real) (q:real). &0 <= p /\ &0 <= q /\ q <= &1 ==> abs(p * q) <= p`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `!x:real. &0 <= x ==> abs x = x`] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]) in
  let term_abs_le = prove
   (`!(p:real) (v:real) (s:real).
        &0 <= p /\ &0 <= v /\ &0 <= s /\ s <= &1 + v
        ==> abs((p * inv(&1 + v)) * s) <= p`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC abs_mul_le THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < &1 + (v:real)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC) in
  let term_abs_ind = prove
   (`!(p:real) (v:real) (e:bool).
        &0 <= p /\ &0 <= v
        ==> abs((p * inv(&1 + v)) * (if e then &1 else &0)) <= p`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC term_abs_le THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC) in
  let coef_pos = prove
   (`!(n:num) (v:real). &0 <= v ==> &0 <= inv(&2) pow n * inv(&1 + v)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC]) in
  let integral_indicator = prove
   (`!(m:A measure_space) (P:A->bool) (c:real).
        {x | x IN measure_carrier m /\ P x} IN measure_finite m
        ==> measure_real_integrable m (\x. c * (if P x then &1 else &0)) /\
            measure_real_integral m (\x. c * (if P x then &1 else &0)) =
            c * measure_value m {x | x IN measure_carrier m /\ P x}`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\i:num. {x:A | x IN measure_carrier m /\ P x}`;
                   `\i:num. (&1:real)`; `{0:num}`]
      MEASURE_REAL_INTEGRAL_STEPS) THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING; SUM_SING; FORALL_UNWIND_THM2;
                    REAL_POS; REAL_MUL_LID] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\x:A. if x IN {x | x IN measure_carrier m /\ P x}
                          then (&1:real) else &0`; `c:real`]
      MEASURE_REAL_INTEGRAL_LMUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\x:A. (c:real) * (if (P:A->bool) x then &1 else &0)`;
                   `\x:A. (c:real) *
                          (if x IN {x | x IN measure_carrier m /\ P x}
                           then &1 else &0)`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]]) in
  let integral_step_series = prove
   (`!(m:A measure_space) (e:num->A->bool) (c:num->real).
        (!n. {x | x IN measure_carrier m /\ e n x} IN measure_finite m) /\
        (!n. &0 <= c n) /\
        (!x. x IN measure_carrier m
             ==> real_summable (from 0)
                  (\n. c n * (if e n x then &1 else &0))) /\
        real_summable (from 0)
         (\n. c n * measure_value m {x | x IN measure_carrier m /\ e n x})
        ==> measure_real_integrable m
             (\x. real_infsum (from 0)
                   (\n. c n * (if e n x then &1 else &0))) /\
            measure_real_integral m
             (\x. real_infsum (from 0)
                   (\n. c n * (if e n x then &1 else &0))) =
            real_infsum (from 0)
             (\n. c n * measure_value m {x | x IN measure_carrier m /\ e n x})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n. measure_real_integrable m
           (\x:A. (c:num->real) n * (if e n x then &1 else &0)) /\
          measure_real_integral m (\x:A. c n * (if e n x then &1 else &0)) =
          c n * measure_value m {x | x IN measure_carrier m /\ e n x}`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC integral_indicator THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\n (x:A). (c:num->real) n * (if e n x then &1 else &0)`]
      MEASURE_REAL_INTEGRAL_SERIES_POS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_LE_REFL];
      DISCH_THEN(fun th -> REWRITE_TAC[th])]) in
  let weight_integral = prove
   (`!(G:A group) (top:A topology) (h:A->bool) (mh:A measure_space) (z:A).
        topological_group G top /\ locally_compact_space top /\
        hausdorff_space top /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        z IN group_carrier G
        ==> measure_real_integrable mh
             (\x. haar_quotient_weight G top h mh (group_mul G x z)) /\
            &0 < measure_real_integral mh
             (\x. haar_quotient_weight G top h mh (group_mul G x z))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (mh:A measure_space) = h` ASSUME_TAC THENL
     [ASM_MESON_TAC[haar_measure; left_invariant_measure;
                    CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `radon_measure (subtopology top h) (mh:A measure_space)`
    ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
    MP_TAC(ISPEC `top:A topology` COMPACT_EXHAUSTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `?N. (z:A) IN compact_exhaustion top N` STRIP_ASSUME_TAC
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!m n. m <= n
            ==> compact_exhaustion top m SUBSET
                compact_exhaustion (top:A topology) n`
    ASSUME_TAC THENL
     [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN REWRITE_TAC[SUBSET_REFL] THEN
      CONJ_TAC THENL
       [MESON_TAC[SUBSET_TRANS];
        ASM_MESON_TAC[INTERIOR_OF_SUBSET; SUBSET_TRANS]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable mh
       (\x. haar_quotient_weight G top h mh (group_mul G x (z:A)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[haar_quotient_weight; REAL_MUL_ASSOC] THEN
      MP_TAC(ISPECL
       [`mh:A measure_space`;
        `\n (x:A). group_mul G x z IN
                   top interior_of compact_exhaustion top (SUC n)`;
        `\n. inv(&2:real) pow n *
             inv(&1 + measure_value (mh:A measure_space)
                       ((h:A->bool) INTER
                        group_setmul (G:A group)
                         (compact_exhaustion (top:A topology) (SUC n))
                         (group_setinv G (compact_exhaustion top (SUC n)))))`]
       integral_step_series) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)] THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `n:num` THEN MATCH_MP_TAC right_section_finite THEN
        MAP_EVERY EXISTS_TAC
         [`top:A topology`; `compact_exhaustion top (SUC n):A->bool`] THEN
        ASM_REWRITE_TAC[OPEN_IN_INTERIOR_OF; INTERIOR_OF_SUBSET];
        X_GEN_TAC `n:num` THEN MATCH_MP_TAC coef_pos THEN
        REWRITE_TAC[MEASURE_VALUE_POS];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
        EXISTS_TAC `\n:num. inv(&2:real) pow n` THEN REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_SUMMABLE_GP THEN CONV_TAC REAL_RAT_REDUCE_CONV;
          EXISTS_TAC `0:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
          MATCH_MP_TAC term_abs_ind THEN REWRITE_TAC[MEASURE_VALUE_POS] THEN
          MATCH_MP_TAC REAL_POW_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV];
        MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
        EXISTS_TAC `\n:num. inv(&2:real) pow n` THEN REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_SUMMABLE_GP THEN CONV_TAC REAL_RAT_REDUCE_CONV;
          ALL_TAC] THEN
        EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
        MATCH_MP_TAC term_abs_le THEN REWRITE_TAC[MEASURE_VALUE_POS] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV;
          ALL_TAC] THEN
        MATCH_MP_TAC(REAL_ARITH `!a b:real. a <= b ==> a <= &1 + b`) THEN
        MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                       `mh:A measure_space`;
                       `compact_exhaustion top (SUC n):A->bool`;
                       `top interior_of compact_exhaustion top (SUC n):A->bool`;
                       `z:A`] right_section_value_le) THEN
        ASM_REWRITE_TAC[OPEN_IN_INTERIOR_OF; INTERIOR_OF_SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        SUBGOAL_THEN
         `compact_exhaustion top N SUBSET
          compact_exhaustion (top:A topology) (SUC n)`
        MP_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `(n:num) >= N` THEN
          ARITH_TAC;
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN h ==> &0 < haar_quotient_weight G top h mh (group_mul G x (z:A))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                     `mh:A measure_space`; `group_mul G x (z:A)`]
        HAAR_QUOTIENT_WEIGHT_BOUNDS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET];
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN h ==> &0 <= haar_quotient_weight G top h mh (group_mul
       G x (z:A))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~measure_null (mh:A measure_space) h` ASSUME_TAC THENL
     [ASM_MESON_TAC[haar_measure; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `!c:real. &0 <= c /\ ~(c = &0) ==> &0 < c`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`mh:A measure_space`;
                   `\x. haar_quotient_weight G top h mh (group_mul G x (z:A))`]
      MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
    ASM_REWRITE_TAC[measure_ae] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~measure_null (mh:A measure_space) h` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `n:A->bool` THEN
    ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_MESON_TAC[REAL_LT_REFL]) in
  let lsc_add = prove
   (`!(top:A topology) (f:A->real) (g:A->real).
        (!a. open_in top {x | x IN topspace top /\ a < f x}) /\
        (!a. open_in top {x | x IN topspace top /\ a < g x})
        ==> !a. open_in top {x | x IN topspace top /\ a < f x + g x}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{x | x IN topspace top /\ (a:real) < (f:A->real) x + g x} =
      UNIONS {{x | x IN topspace top /\ (q:real) < f x} INTER
              {x | x IN topspace (top:A topology) /\ a - q < g x} |
              q IN (:real)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_INTER; IN_UNIV] THEN
      X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN topspace top` THEN ASM_REWRITE_TAC[] THEN
      EQ_TAC THENL
       [DISCH_TAC THEN EXISTS_TAC `((f:A->real) x + a - g x) / &2` THEN
        ASM_REAL_ARITH_TAC;
        STRIP_TAC THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC OPEN_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC;
        IN_UNIV] THEN
      X_GEN_TAC `q:real` THEN MATCH_MP_TAC OPEN_IN_INTER THEN
      ASM_REWRITE_TAC[]]) in
  let lsc_indicator = prove
   (`!(top:A topology) (u:A->bool) (c:real) (a:real).
        open_in top u /\ &0 <= c
        ==> open_in top
             {x | x IN topspace top /\ a < c * (if x IN u then &1 else &0)}`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    ASM_CASES_TAC `(a:real) < &0` THENL
     [SUBGOAL_THEN
       `{x | x IN topspace top /\ (a:real) < c * (if x IN u then &1 else &0)} =
        topspace (top:A topology)`
       (fun th -> REWRITE_TAC[th; OPEN_IN_TOPSPACE]) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN topspace top` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `a < c:real` THENL
     [SUBGOAL_THEN
       `{x | x IN topspace top /\ (a:real) < c * (if x IN u then &1 else &0)} =
        (u:A->bool)`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO] THEN
      ASM SET_TAC[];
      SUBGOAL_THEN
       `{x | x IN topspace top /\ (a:real) < c * (if x IN u then &1 else &0)} =
        ({}:A->bool)`
       (fun th -> REWRITE_TAC[th; OPEN_IN_EMPTY]) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN X_GEN_TAC
        `x:A` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO]]) in
  let lsc_cmul = prove
   (`!(top:A topology) (f:A->real) (c:real) (a:real).
        &0 < c /\ (!b. open_in top {x | x IN topspace top /\ b < f x})
        ==> open_in top {x | x IN topspace top /\ a < c * f x}`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a / c:real`) THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ]) in
  let coef_lt = prove
   (`!(n:num) (v:real). &0 <= v ==> &0 < inv(&2) pow n * inv(&1 + v)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC]) in
  let lsc_sum = prove
   (`!(top:A topology) (f:num->A->real) (n:num).
        (!k a. open_in top {x | x IN topspace top /\ a < f k x})
        ==> !a. open_in top
                 {x | x IN topspace top /\ a < sum(0..n) (\k. f k x)}`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THENL
     [DISCH_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`top:A topology`;
                     `\x:A. sum(0..n) (\k. (f:num->A->real) k x)`;
                     `(f:num->A->real) (SUC n)`] lsc_add) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]) in
  let lsc_infsum = prove
   (`!(top:A topology) (f:num->A->real) (a:real).
        (!k b. open_in top {x | x IN topspace top /\ b < f k x}) /\
        (!k x. x IN topspace top ==> &0 <= f k x) /\
        (!x. x IN topspace top ==> real_summable (from 0) (\k. f k x))
        ==> open_in top
             {x | x IN topspace top /\ a < real_infsum (from 0) (\k. f k x)}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{x | x IN topspace top /\
           a < real_infsum (from 0) (\k. (f:num->A->real) k x)} =
      UNIONS {{x | x IN topspace (top:A topology) /\
                   a < sum(0..n) (\k. f k x)} | n IN (:num)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
      X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN topspace top` THEN ASM_REWRITE_TAC[] THEN
      EQ_TAC THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN
         `((\k. (f:num->A->real) k x) real_sums
           real_infsum (from 0) (\k. f k x)) (from 0)`
        MP_TAC THENL
         [REWRITE_TAC[REAL_SUMS_INFSUM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[real_sums; FROM_INTER_NUMSEG; REALLIM_SEQUENTIALLY] THEN
        DISCH_THEN(MP_TAC o SPEC
         `real_infsum (from 0) (\k. (f:num->A->real) k x) - a`) THEN
        ASM_REWRITE_TAC[REAL_SUB_LT] THEN
        DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
        REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN EXISTS_TAC `N:num` THEN
        ASM_REAL_ARITH_TAC;
        DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
        MATCH_MP_TAC REAL_LTE_TRANS THEN
        EXISTS_TAC `sum(0..n) (\k. (f:num->A->real) k x)` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`\k. (f:num->A->real) k x`; `from 0`; `n:num`]
          REAL_PARTIAL_SUMS_LE_INFSUM) THEN
        REWRITE_TAC[FROM_INTER_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC OPEN_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC;
        IN_UNIV] THEN
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL [`top:A topology`; `f:num->A->real`; `n:num`]
        lsc_sum) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o SPEC `a:real`)]]) in
  let right_section_lsc = prove
   (`!(G:A group) (top:A topology) (h:A->bool) (mh:A measure_space)
    (k:A->bool) (u:A->bool) (t:real).
        topological_group G top /\ h SUBSET group_carrier G /\
        closed_in top h /\ radon_measure (subtopology top h) mh /\
        compact_in top k /\ open_in top u /\ u SUBSET k
        ==> open_in top
             {z | z IN topspace top /\
                  t < measure_value mh {x | x IN h /\ group_mul G x z IN u}}`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
    GEN_REWRITE_TAC I [OPEN_IN_SUBOPEN] THEN
    X_GEN_TAC `z0:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z0:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`{x | x IN h /\ group_mul G x (z0:A) IN u}`; `t:real`] o
      el 5 o CONJUNCTS o GEN_REWRITE_RULE I [radon_measure]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC right_section_open THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `compact_in top (c:A->bool) /\ c SUBSET h` STRIP_ASSUME_TAC
    THENL [ASM_SMT_TAC[COMPACT_IN_SUBTOPOLOGY]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:A->bool) IN measure_finite mh` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
        GEN_REWRITE_RULE I [radon_measure]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `c:A->bool`; `z0:A`;
      `{p | p IN topspace(prod_topology top top) /\
            group_mul G (FST p) (SND p) IN (u:A->bool)}`]
      TUBE_LEMMA_LEFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_SING; IN_ELIM_THM;
                    TOPSPACE_PROD_TOPOLOGY; FST; SND] THEN
        MAP_EVERY X_GEN_TAC [`p:A`; `q:A`] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A->bool`
     (X_CHOOSE_THEN `v:A->bool` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(v:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`top:A topology`; `v:A->bool`] OPEN_IN_SUBSET) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `measure_value mh (c:A->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_VALUE_MONO THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_IMP_SETS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC right_section_finite THEN
      MAP_EVERY EXISTS_TAC [`top:A topology`; `k:A->bool`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(x,z):A#A` o REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[IN_CROSS; IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; FST; SND] THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM SET_TAC[]]) in
  let weight_integral_series = prove
   (`!(G:A group) (top:A topology) (h:A->bool) (mh:A measure_space) (z:A).
        topological_group G top /\ locally_compact_space top /\
        hausdorff_space top /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        z IN group_carrier G
        ==> real_summable (from 0)
             (\n. (inv(&2) pow n *
                   inv(&1 + measure_value mh
                             (h INTER
                              group_setmul G (compact_exhaustion top (SUC n))
                               (group_setinv G
                                (compact_exhaustion top (SUC n)))))) *
                  measure_value mh
                   {x | x IN h /\
                        group_mul G x z IN
                        top interior_of compact_exhaustion top (SUC n)}) /\
            measure_real_integral mh
             (\x. haar_quotient_weight G top h mh (group_mul G x z)) =
            real_infsum (from 0)
             (\n. (inv(&2) pow n *
                   inv(&1 + measure_value mh
                             (h INTER
                              group_setmul G (compact_exhaustion top (SUC n))
                               (group_setinv G
                                (compact_exhaustion top (SUC n)))))) *
                  measure_value mh
                   {x | x IN h /\
                        group_mul G x z IN
                        top interior_of compact_exhaustion top (SUC n)})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (mh:A measure_space) = h` ASSUME_TAC THENL
     [ASM_MESON_TAC[haar_measure; left_invariant_measure;
                    CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `radon_measure (subtopology top h) (mh:A measure_space)`
    ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
    MP_TAC(ISPEC `top:A topology` COMPACT_EXHAUSTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `?N. (z:A) IN compact_exhaustion top N` STRIP_ASSUME_TAC
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!m n. m <= n
            ==> compact_exhaustion top m SUBSET
                compact_exhaustion (top:A topology) n`
    ASSUME_TAC THENL
     [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN REWRITE_TAC[SUBSET_REFL] THEN
      CONJ_TAC THENL
       [MESON_TAC[SUBSET_TRANS];
        ASM_MESON_TAC[INTERIOR_OF_SUBSET; SUBSET_TRANS]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `real_summable (from 0)
       (\n. (inv(&2) pow n *
             inv(&1 + measure_value (mh:A measure_space)
                       (h INTER
                        group_setmul (G:A group)
                         (compact_exhaustion (top:A topology) (SUC n))
                         (group_setinv G
                          (compact_exhaustion top (SUC n)))))) *
            measure_value mh
             {x | x IN h /\
                  group_mul G x (z:A) IN
                  top interior_of compact_exhaustion top (SUC n)})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
        EXISTS_TAC `\n:num. inv(&2:real) pow n` THEN REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_SUMMABLE_GP THEN CONV_TAC REAL_RAT_REDUCE_CONV;
          ALL_TAC] THEN
        EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
        MATCH_MP_TAC term_abs_le THEN REWRITE_TAC[MEASURE_VALUE_POS] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV;
          ALL_TAC] THEN
        MATCH_MP_TAC(REAL_ARITH `!a b:real. a <= b ==> a <= &1 + b`) THEN
        MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                       `mh:A measure_space`;
                       `compact_exhaustion top (SUC n):A->bool`;
                       `top interior_of compact_exhaustion top (SUC n):A->bool`;
                       `z:A`] right_section_value_le) THEN
        ASM_REWRITE_TAC[OPEN_IN_INTERIOR_OF; INTERIOR_OF_SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        SUBGOAL_THEN
         `compact_exhaustion top N SUBSET
          compact_exhaustion (top:A topology) (SUC n)`
        MP_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `(n:num) >= N` THEN
          ARITH_TAC;
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[haar_quotient_weight; REAL_MUL_ASSOC] THEN
      MP_TAC(ISPECL
       [`mh:A measure_space`;
        `\n (x:A). group_mul G x z IN
                   top interior_of compact_exhaustion top (SUC n)`;
        `\n. inv(&2:real) pow n *
             inv(&1 + measure_value (mh:A measure_space)
                       ((h:A->bool) INTER
                        group_setmul (G:A group)
                         (compact_exhaustion (top:A topology) (SUC n))
                         (group_setinv G (compact_exhaustion top (SUC n)))))`]
       integral_step_series) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)] THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `n:num` THEN MATCH_MP_TAC right_section_finite THEN
        MAP_EVERY EXISTS_TAC
         [`top:A topology`; `compact_exhaustion top (SUC n):A->bool`] THEN
        ASM_REWRITE_TAC[OPEN_IN_INTERIOR_OF; INTERIOR_OF_SUBSET];
        X_GEN_TAC `n:num` THEN MATCH_MP_TAC coef_pos THEN
        REWRITE_TAC[MEASURE_VALUE_POS];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
        EXISTS_TAC `\n:num. inv(&2:real) pow n` THEN REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_SUMMABLE_GP THEN CONV_TAC REAL_RAT_REDUCE_CONV;
          EXISTS_TAC `0:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
          MATCH_MP_TAC term_abs_ind THEN REWRITE_TAC[MEASURE_VALUE_POS] THEN
          MATCH_MP_TAC REAL_POW_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV]]) in
  prove
   (`!(G:A group) (top:A topology) (h:A->bool) (mh:A measure_space).
        topological_group G top /\ locally_compact_space top /\
        hausdorff_space top /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh
        ==> (!z. z IN group_carrier G
                 ==> measure_real_integrable mh
                      (\x. haar_quotient_weight G top h mh (group_mul G x z)) /\
                     &0 < measure_real_integral mh
                      (\x. haar_quotient_weight G top h mh
                            (group_mul G x z))) /\
            (!b. open_in top
                  {z | z IN topspace top /\
                       b < haar_quotient_weight G top h mh z}) /\
            (!b. open_in top
                  {z | z IN topspace top /\
                       b < measure_real_integral mh
                            (\x. haar_quotient_weight G top h mh
                                  (group_mul G x z))})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN `radon_measure (subtopology top h) (mh:A measure_space)`
    ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    MP_TAC(ISPEC `top:A topology` COMPACT_EXHAUSTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC weight_integral THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `b:real` THEN
      REWRITE_TAC[haar_quotient_weight; REAL_MUL_ASSOC] THEN
      MP_TAC(ISPECL [`top:A topology`;
        `\n (z:A). (inv(&2:real) pow n *
                    inv(&1 + measure_value (mh:A measure_space)
                              ((h:A->bool) INTER
                               group_setmul (G:A group)
                                (compact_exhaustion top (SUC n))
                                (group_setinv G
                                  (compact_exhaustion top (SUC n)))))) *
                   (if z IN top interior_of compact_exhaustion top (SUC n)
                    then &1 else &0)`;
        `b:real`] lsc_infsum) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`n:num`; `c:real`] THEN
        MATCH_MP_TAC lsc_indicator THEN
        REWRITE_TAC[OPEN_IN_INTERIOR_OF] THEN MATCH_MP_TAC coef_pos THEN
        REWRITE_TAC[MEASURE_VALUE_POS];
        MAP_EVERY X_GEN_TAC [`n:num`; `z:A`] THEN DISCH_TAC THEN
        MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC coef_pos THEN REWRITE_TAC[MEASURE_VALUE_POS];
          COND_CASES_TAC THEN REAL_ARITH_TAC];
        X_GEN_TAC `z:A` THEN DISCH_TAC THEN
        MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
        EXISTS_TAC `\n:num. inv(&2:real) pow n` THEN REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_SUMMABLE_GP THEN CONV_TAC REAL_RAT_REDUCE_CONV;
          EXISTS_TAC `0:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
          MATCH_MP_TAC term_abs_ind THEN REWRITE_TAC[MEASURE_VALUE_POS] THEN
          MATCH_MP_TAC REAL_POW_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV]];
      X_GEN_TAC `b:real` THEN
      SUBGOAL_THEN
       `{z | z IN topspace top /\
             b < measure_real_integral mh
                  (\x. haar_quotient_weight G top h mh (group_mul G x z))} =
        {z | z IN topspace (top:A topology) /\
             b < real_infsum (from 0)
                  (\n. (inv(&2) pow n *
                        inv(&1 + measure_value (mh:A measure_space)
                                  ((h:A->bool) INTER
                                   group_setmul (G:A group)
                                    (compact_exhaustion top (SUC n))
                                    (group_setinv G
                                     (compact_exhaustion top (SUC n)))))) *
                       measure_value mh
                        {x | x IN h /\
                             group_mul G x z IN
                             top interior_of compact_exhaustion top (SUC n)})}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN
        ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `(z:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
        AP_TERM_TAC THEN
        MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                       `mh:A measure_space`; `z:A`]
          weight_integral_series) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`top:A topology`;
        `\n (z:A). (inv(&2:real) pow n *
                    inv(&1 + measure_value (mh:A measure_space)
                              ((h:A->bool) INTER
                               group_setmul (G:A group)
                                (compact_exhaustion top (SUC n))
                                (group_setinv G
                                  (compact_exhaustion top (SUC n)))))) *
                   measure_value mh
                    {x | x IN h /\
                         group_mul G x z IN
                         top interior_of compact_exhaustion top (SUC n)}`;
        `b:real`] lsc_infsum) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`n:num`; `c:real`] THEN
        MATCH_MP_TAC lsc_cmul THEN CONJ_TAC THENL
         [MATCH_MP_TAC coef_lt THEN REWRITE_TAC[MEASURE_VALUE_POS];
          X_GEN_TAC `d:real` THEN MATCH_MP_TAC right_section_lsc THEN
          EXISTS_TAC `compact_exhaustion top (SUC n):A->bool` THEN
          ASM_REWRITE_TAC[OPEN_IN_INTERIOR_OF; INTERIOR_OF_SUBSET]];
        MAP_EVERY X_GEN_TAC [`n:num`; `z:A`] THEN DISCH_TAC THEN
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[MEASURE_VALUE_POS] THEN
        MATCH_MP_TAC coef_pos THEN REWRITE_TAC[MEASURE_VALUE_POS];
        X_GEN_TAC `z:A` THEN DISCH_TAC THEN
        UNDISCH_TAC `(z:A) IN topspace top` THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                       `mh:A measure_space`; `z:A`]
          weight_integral_series) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]]]);;

let HAAR_QUOTIENT_DENSITY_POS_BOREL =
  let borel_lt_lsc = prove
   (`!(top:A topology) (f:A->real) (g:A->real).
        (!a. open_in top {x | x IN topspace top /\ a < f x}) /\
        (!a. open_in top {x | x IN topspace top /\ a < g x})
        ==> borel_in top {x | x IN topspace top /\ g x < f x}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{x | x IN topspace top /\ (g:A->real) x < f x} =
      UNIONS (IMAGE (\q. {x | x IN topspace top /\ q < f x} INTER
                         (topspace top DIFF
                          {x | x IN topspace (top:A topology) /\ q < g x}))
                    rational)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM;
                  IN_INTER; IN_DIFF] THEN
      X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN topspace top` THEN ASM_REWRITE_TAC[] THEN
      EQ_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(ISPECL [`((f:A->real) x + g x) / &2`;
                       `((f:A->real) x - g x) / &2`]
                         RATIONAL_APPROXIMATION) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `q:real` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `q:real` THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[IN]; ASM_REAL_ARITH_TAC];
        DISCH_THEN(X_CHOOSE_THEN `q:real` STRIP_ASSUME_TAC) THEN
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC BOREL_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC[COUNTABLE_RATIONAL];
        X_GEN_TAC `q:real` THEN DISCH_TAC THEN
        MATCH_MP_TAC BOREL_IN_INTER THEN CONJ_TAC THENL
         [MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC BOREL_IN_COMPLEMENT THEN
          MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN ASM_REWRITE_TAC[]]]]) in
  prove
   (`!(G:A group) (top:A topology) (h:A->bool) (mh:A measure_space).
        topological_group G top /\ locally_compact_space top /\
        hausdorff_space top /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh
        ==> (!z. z IN group_carrier G
                 ==> &0 < haar_quotient_density G top h mh z) /\
            (!a. borel_in top
                  {z | z IN topspace top /\
                       a < haar_quotient_density G top h mh z})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN `radon_measure (subtopology top h) (mh:A measure_space)`
    ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    MP_TAC(ISPEC `top:A topology` COMPACT_EXHAUSTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `!z:A. z IN group_carrier G
            ==> &0 < measure_real_integral mh
                      (\x. haar_quotient_weight G top h mh (group_mul G x z))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                     `mh:A measure_space`]
        HAAR_QUOTIENT_WEIGHT_INTEGRAL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `z:A` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:A. z IN group_carrier G ==> &0 < haar_quotient_weight G top h mh z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                     `mh:A measure_space`; `z:A`]
                       HAAR_QUOTIENT_WEIGHT_BOUNDS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:A. z IN group_carrier G ==> &0 < haar_quotient_density G top h mh z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[haar_quotient_density] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. open_in (top:A topology)
           {z | z IN topspace top /\ b < haar_quotient_weight G top h mh z}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                     `mh:A measure_space`]
        HAAR_QUOTIENT_WEIGHT_INTEGRAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. open_in (top:A topology)
           {z | z IN topspace top /\
                b < measure_real_integral mh
                     (\x. haar_quotient_weight G top h mh (group_mul G x z))}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                     `mh:A measure_space`]
        HAAR_QUOTIENT_WEIGHT_INTEGRAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; X_GEN_TAC `a:real`] THEN
    ASM_CASES_TAC `&0 < (a:real)` THENL
     [ALL_TAC;
      MATCH_MP_TAC(MESON[BOREL_IN_TOPSPACE]
       `s = topspace top ==> borel_in top (s:A->bool)`) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(z:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `!a b:real. ~(&0 < a) /\ &0 < b ==> a < b`) THEN
      ASM_SIMP_TAC[]] THEN
    SUBGOAL_THEN
     `{z | z IN topspace top /\ a < haar_quotient_density G top h mh z} =
      {z | z IN topspace (top:A topology) /\
           (a:real) * measure_real_integral (mh:A measure_space)
                (\x. haar_quotient_weight (G:A group) top h mh
                      (group_mul G x z)) <
           haar_quotient_weight G top (h:A->bool) mh z}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; haar_quotient_density] THEN
      X_GEN_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(z:A) IN group_carrier G` THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`top:A topology`; `haar_quotient_weight G top h (mh:A measure_space)`;
      `\z:A. a * measure_real_integral mh
                (\x. haar_quotient_weight G top h mh (group_mul G x z))`]
     borel_lt_lsc) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `b:real` THEN
      SUBGOAL_THEN `!y:real. b < a * y <=> b / a < y`
       (fun th -> REWRITE_TAC[th]) THENL
       [X_GEN_TAC `y:real` THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
        REAL_ARITH_TAC;
        FIRST_ASSUM MATCH_ACCEPT_TAC]]);;

let HAAR_QUOTIENT_MEASURE_INTEGRAL = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
   (mh:A measure_space) (u:(A->bool)->real).
        haar_measure G top m /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh /\
        measure_measurable m (lift o (\z. u(right_coset G h z))) /\
        (!z. z IN group_carrier G ==> &0 <= u(right_coset G h z))
        ==> (measure_real_integrable (haar_quotient_measure G top m h mh) u <=>
             measure_real_integrable m
              (\z. u(right_coset G h z) *
                   haar_quotient_density G top h mh z)) /\
            measure_real_integral (haar_quotient_measure G top m h mh) u =
            measure_real_integral m
             (\z. u(right_coset G h z) * haar_quotient_density G top h mh z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (G:A group) (top:A topology) /\
    locally_compact_space top /\ hausdorff_space top /\
    radon_measure top (m:A measure_space)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                 `mh:A measure_space`] HAAR_QUOTIENT_DENSITY_POS_BOREL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (m:A measure_space)
     (lift o haar_quotient_density (G:A group) (top:A topology) (h:A->bool)
               (mh:A measure_space))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN X_GEN_TAC `t:real` THEN
    SUBGOAL_THEN
     `measure_carrier (m:A measure_space) = topspace (top:A topology) /\
      (!s:A->bool. borel_in top s ==> s IN measure_sets m)`
    (CONJUNCTS_THEN2 SUBST1_TAC MATCH_MP_TAC) THENL
     [ASM_SMT_TAC[radon_measure]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (m:A measure_space) = group_carrier (G:A group)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN measure_carrier (m:A measure_space)
          ==> &0 <= haar_quotient_density (G:A group) (top:A topology)
                      (h:A->bool) (mh:A measure_space) x`
  ASSUME_TAC THENL [ASM_SMT_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `haar_quotient_density (G:A group) (top:A topology)
                    (h:A->bool) (mh:A measure_space)`]
         DENSITY_MEASURE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[haar_quotient_measure] THEN
  MP_TAC(ISPECL [`right_coset (G:A group) (h:A->bool)`;
                 `IMAGE (right_coset (G:A group) (h:A->bool))
                        (group_carrier G)`;
                 `density_measure (m:A measure_space)
                   (haar_quotient_density (G:A group) (top:A topology)
                      (h:A->bool) (mh:A measure_space))`;
                 `u:(A->bool)->real`] MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `haar_quotient_density (G:A group) (top:A topology)
                    (h:A->bool) (mh:A measure_space)`;
                 `(u:(A->bool)->real) o right_coset (G:A group) (h:A->bool)`]
         MEASURE_REAL_INTEGRAL_DENSITY) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      SUBGOAL_THEN
       `(u:(A->bool)->real) o right_coset (G:A group) (h:A->bool) =
        (\z. u(right_coset G h z))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[]];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  REWRITE_TAC[o_THM]);;

let HAAR_QUOTIENT_MEASURE_CARRIER = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
    (mh:A measure_space).
        haar_measure G top m /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh
        ==> measure_carrier (haar_quotient_measure G top m h mh) =
            IMAGE (right_coset G h) (group_carrier G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (G:A group) (top:A topology) /\
    locally_compact_space top /\ hausdorff_space top /\
    radon_measure top (m:A measure_space)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                 `mh:A measure_space`] HAAR_QUOTIENT_DENSITY_POS_BOREL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (m:A measure_space)
     (lift o haar_quotient_density (G:A group) (top:A topology) (h:A->bool)
               (mh:A measure_space))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN X_GEN_TAC `t:real` THEN
    SUBGOAL_THEN
     `measure_carrier (m:A measure_space) = topspace (top:A topology) /\
      (!s:A->bool. borel_in top s ==> s IN measure_sets m)`
    (CONJUNCTS_THEN2 SUBST1_TAC MATCH_MP_TAC) THENL
     [ASM_SMT_TAC[radon_measure]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (m:A measure_space) = group_carrier (G:A group)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN measure_carrier (m:A measure_space)
          ==> &0 <= haar_quotient_density (G:A group) (top:A topology)
                      (h:A->bool) (mh:A measure_space) x`
  ASSUME_TAC THENL [ASM_MESON_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `haar_quotient_density (G:A group) (top:A topology)
                    (h:A->bool) (mh:A measure_space)`]
         DENSITY_MEASURE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[haar_quotient_measure] THEN
  MP_TAC(ISPECL
   [`right_coset (G:A group) (h:A->bool)`;
    `IMAGE (right_coset (G:A group) (h:A->bool)) (group_carrier G)`;
    `density_measure (m:A measure_space)
      (haar_quotient_density (G:A group) (top:A topology) (h:A->bool)
                             (mh:A measure_space))`]
   PUSHFORWARD_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [SIMP_TAC[FUN_IN_IMAGE]; SIMP_TAC[]]);;

let HAAR_QUOTIENT_DENSITY_INTEGRAL =
  let weight_integral = prove
   (`!(G:A group) (top:A topology) (h:A->bool) (mh:A measure_space) (z:A).
        topological_group G top /\ locally_compact_space top /\
        hausdorff_space top /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        z IN group_carrier G
        ==> measure_real_integrable mh
             (\x. haar_quotient_weight G top h mh (group_mul G x z)) /\
            &0 < measure_real_integral mh
             (\x. haar_quotient_weight G top h mh (group_mul G x z))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                   `mh:A measure_space`]
      HAAR_QUOTIENT_WEIGHT_INTEGRAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `z:A` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!(G:A group) (top:A topology) (h:A->bool) (mh:A measure_space) (z:A).
        topological_group G top /\ locally_compact_space top /\
        hausdorff_space top /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh /\
        z IN group_carrier G
        ==> measure_real_integrable mh
             (\x. haar_quotient_density G top h mh (group_mul G x z)) /\
            measure_real_integral mh
             (\x. haar_quotient_density G top h mh (group_mul G x z)) = &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier (mh:A measure_space) = (h:A->bool) /\
      (h:A->bool) SUBSET group_carrier (G:A group)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[right_invariant_measure;
                    CARRIER_SUBGROUP_GENERATED_SUBGROUP; subgroup_of];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                   `mh:A measure_space`; `z:A`] weight_integral) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`mh:A measure_space`;
      `\x:A. haar_quotient_density (G:A group) (top:A topology) (h:A->bool)
               (mh:A measure_space) (group_mul G x (z:A))`;
      `\x:A. inv(measure_real_integral (mh:A measure_space)
                  (\x:A. haar_quotient_weight (G:A group) (top:A topology)
                           (h:A->bool) mh (group_mul G x (z:A)))) *
             haar_quotient_weight G top h mh (group_mul G x z)`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REWRITE_TAC[haar_quotient_density] THEN
      MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `mh:A measure_space`;
                     `haar_quotient_weight (G:A group) (top:A topology)
                        (h:A->bool) (mh:A measure_space)`;
                     `x:A`; `z:A`]
                       RIGHT_INVARIANT_MEASURE_REAL_INTEGRAL_SHIFT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[real_div] THEN MATCH_ACCEPT_TAC REAL_MUL_SYM;
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    MP_TAC(ISPECL
     [`mh:A measure_space`;
      `\x:A. haar_quotient_weight (G:A group) (top:A topology) (h:A->bool)
               (mh:A measure_space) (group_mul G x (z:A))`;
      `inv(measure_real_integral (mh:A measure_space)
            (\x:A. haar_quotient_weight (G:A group) (top:A topology)
                     (h:A->bool) mh (group_mul G x (z:A))))`]
     MEASURE_REAL_INTEGRAL_LMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC REAL_MUL_LINV THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ]);;

(* HAAR_QUOTIENT_INTEGRAL_ITERATED (Weil's formula). *)
let HAAR_QUOTIENT_INTEGRAL_ITERATED =
  let haar_sub_sigma_finite = prove
   (`!(G:A group) (top:A topology) (h:A->bool) (mh:A measure_space).
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        second_countable top
        ==> sigma_finite_measure mh`,
    MESON_TAC[HAAR_MEASURE_SIGMA_FINITE; SECOND_COUNTABLE_SUBTOPOLOGY]) in
  let measurable_real_mul = prove
   (`!(m:A measure_space) (f:A->real) (g:A->real).
        measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
        ==> measure_measurable m (lift o (\x. f x * g x))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `\x:A. pastecart ((lift o (f:A->real)) x) ((lift o (g:A->real)) x)`;
      `\v:real^(1,1)finite_sum. lift(drop(fstcart v) * drop(sndcart v))`]
      MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_PASTECART THEN
        ASM_REWRITE_TAC[ETA_AX];
        GEN_TAC THEN REWRITE_TAC[LIFT_CMUL; LIFT_DROP] THEN
        MATCH_MP_TAC CONTINUOUS_MUL THEN
        REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
        SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]];
      REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]]) in
  let sets_symdiff = prove
   (`!(m:A measure_space) (s:A->bool) (t:A->bool) (n:A->bool).
        s IN measure_sets m /\ measure_null m n /\
        (s DIFF t) UNION (t DIFF s) SUBSET n
        ==> t IN measure_sets m`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `t:A->bool = (s DIFF (s DIFF t)) UNION (t DIFF s)`
     SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SETS_UNION THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_SETS_DIFF THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_NULL_COMPLETE THEN EXISTS_TAC `n:A->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]) in
  let prod_null_from_sections = prove
   (`!(m1:A measure_space) (m2:B measure_space) (e:A#B->bool).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        e IN measure_sets (prod_measure m1 m2) /\
        (!x. x IN measure_carrier m1 ==> measure_null m2 {y | (x,y) IN e})
        ==> measure_null (prod_measure m1 m2) e`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:A. x IN measure_carrier m1
            ==> measure_real_integrable m2
                 (\y:B. if (x,y) IN e then &1 else &0) /\
                measure_real_integral m2
                 (\y:B. if (x,y) IN e then &1 else &0) = &0`
     (LABEL_TAC "s") THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`m2:B measure_space`; `\y:B. (&0:real)`;
                     `\y:B. if (x:A,y) IN e then &1 else (&0:real)`;
                     `{y:B | (x:A,y) IN e}`]
        MEASURE_REAL_INTEGRAL_EQ_OFF_NULL) THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_ZERO; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable m1
       (\x:A. measure_real_integral m2
               (\y:B. if (x,y) IN e then &1 else &0)) /\
      measure_real_integral m1
       (\x:A. measure_real_integral m2
               (\y:B. if (x,y) IN e then &1 else &0)) = &0`
     STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m1:A measure_space`; `\x:A. (&0:real)`;
                     `\x:A. measure_real_integral m2
                             (\y:B. if (x,y) IN e then &1 else &0)`;
                     `{}:A->bool`] MEASURE_REAL_INTEGRAL_EQ_OFF_NULL) THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_ZERO; MEASURE_NULL_EMPTY;
                   NOT_IN_EMPTY];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_measurable (prod_measure (m1:A measure_space) (m2:B
       measure_space))
       (lift o (\w:A#B. if w IN e then &1 else &0))`
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
                     `e:A#B->bool`; `\w:A#B. (&1:real)`]
                       MEASURE_MEASURABLE_REAL_CASES_ZERO) THEN
      ASM_REWRITE_TAC[o_DEF; MEASURE_MEASURABLE_CONST];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `\w:A#B. if w IN e then &1 else (&0:real)`]
                     PROD_TONELLI) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
        REWRITE_TAC[measure_ae] THEN EXISTS_TAC `{}:A->bool` THEN
        ASM_SIMP_TAC[MEASURE_NULL_EMPTY; NOT_IN_EMPTY]];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `\w:A#B. if w IN e then &1 else (&0:real)`]
                     PROD_FUBINI_POS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
                   `\w:A#B. if w IN e then &1 else (&0:real)`]
      MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[measure_ae] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:A#B->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `n:A#B->bool` THEN
    ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `w:A#B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(w:A#B) IN measure_carrier (prod_measure (m1:A measure_space)
                                                 (m2:B measure_space))`
     ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER; SUBSET]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:A#B`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN MESON_TAC[]) in
  let mul_measurable = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
    (mh:A measure_space) (f:A->real).
        haar_measure G top m /\ second_countable top /\ h subgroup_of G /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        measure_measurable m (lift o f)
        ==> measure_measurable (prod_measure mh m)
             (lift o (\w. f(group_mul G (FST w) (SND w))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `sigma_finite_measure (m:A measure_space) /\
                  sigma_finite_measure (mh:A measure_space)`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
        MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`];
        MATCH_MP_TAC haar_sub_sigma_finite THEN
        MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`; `h:A->bool`]] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [haar_measure])) THEN
    MP_TAC(GEN_REWRITE_RULE I [topological_group]
      (ASSUME `topological_group G (top:A topology)`)) THEN STRIP_TAC THEN
    MP_TAC(GEN_REWRITE_RULE I [radon_measure]
      (ASSUME `radon_measure top (m:A measure_space)`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "r3" o CONJUNCT1))) THEN
    MP_TAC(GEN_REWRITE_RULE I [radon_measure]
      (ASSUME `radon_measure (subtopology top h) (mh:A measure_space)`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    SUBGOAL_THEN
     `continuous_map (prod_topology (subtopology top h) top,top)
                     (\w:A#A. group_mul G (FST w) (SND w))`
     ASSUME_TAC THENL
     [REWRITE_TAC[PROD_TOPOLOGY_SUBTOPOLOGY] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!e. borel_in (prod_topology (subtopology top h) top) e
          ==> e IN measure_sets (prod_measure (mh:A measure_space)
                                              (m:A measure_space))`
     (LABEL_TAC "pb") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
      MAP_EVERY EXISTS_TAC [`subtopology top (h:A->bool)`; `top:A
        topology`] THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; OPEN_IMP_BOREL_IN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `topspace (prod_topology (subtopology top h) top) =
      (h:A->bool) CROSS group_carrier G`
     (LABEL_TAC "tp") THENL
     [ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_SUBTOPOLOGY] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_REWRITE_TAC[SET_RULE `(s:A->bool) INTER t = t <=> t SUBSET s`];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G /\
                  measure_carrier (mh:A measure_space) = h`
     STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY;
                      SET_RULE `(s:A->bool) INTER t = t <=> t SUBSET s`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!d. borel_in top d
          ==> {w:A#A | w IN h CROSS group_carrier G /\
                       group_mul G (FST w) (SND w) IN d} IN
              measure_sets (prod_measure (mh:A measure_space)
                                         (m:A measure_space))`
     (LABEL_TAC "bd") THENL
     [REPEAT STRIP_TAC THEN USE_THEN "pb" MATCH_MP_TAC THEN
      USE_THEN "tp" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC BOREL_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `topspace (subtopology top (h:A->bool)) = h` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY;
                      SET_RULE `(s:A->bool) INTER t = t <=> t SUBSET s`];
      ALL_TAC] THEN
    REWRITE_TAC[MEASURE_MEASURABLE_REAL; PROD_MEASURE_CARRIER] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o
      GEN_REWRITE_RULE I [MEASURE_MEASURABLE_REAL]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "r3" (MP_TAC o C MATCH_MP (ASSUME
     `{x:A | x IN group_carrier G /\ t < (f:A->real) x} IN
      measure_sets (m:A measure_space)`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`;
     `({x:A | x IN group_carrier G /\ t < (f:A->real) x} DIFF c) UNION
      (c DIFF {x:A | x IN group_carrier G /\ t < (f:A->real) x})`]
     RADON_MEASURE_NULL_BOREL_HULL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "hull") ASSUME_TAC))) THEN
    MATCH_MP_TAC sets_symdiff THEN
    MAP_EVERY EXISTS_TAC
     [`{w:A#A | w IN h CROSS group_carrier G /\
                group_mul G (FST w) (SND w) IN c}`;
      `{w:A#A | w IN h CROSS group_carrier G /\
                group_mul G (FST w) (SND w) IN b}`] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC prod_null_from_sections THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_CROSS; FST; SND] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`x:A`; `b:A->bool`] (CONJUNCT2
       (GEN_REWRITE_RULE I [LEFT_INVARIANT_MEASURE_PREIMAGE]
         (ASSUME `left_invariant_measure G (m:A measure_space)`)))) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(ASSUME `(h:A->bool) SUBSET group_carrier G`) THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
          ASM_REWRITE_TAC[];
          MP_TAC(ISPECL [`top:A topology`; `b:A->bool`]
            BOREL_IN_SUBSET_TOPSPACE) THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      STRIP_TAC THEN REWRITE_TAC[measure_null] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ASSUME `measure_null (m:A measure_space) (b:A->bool)`) THEN
      REWRITE_TAC[measure_null];
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_UNION; IN_DIFF; IN_ELIM_THM;
                  IN_CROSS; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `z:A`] THEN
      SUBGOAL_THEN `(x:A) IN h /\ (z:A) IN group_carrier G
                    ==> group_mul G x z IN group_carrier G`
       MP_TAC THENL
       [STRIP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ASSUME `(h:A->bool) SUBSET group_carrier G`) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "hull" (MP_TAC o SPEC `group_mul G (x:A) z` o
        GEN_REWRITE_RULE I [SUBSET]) THEN
      REWRITE_TAC[IN_UNION; IN_DIFF; IN_ELIM_THM] THEN CONV_TAC TAUT]) in
  let iterated_sections = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
    (mh:A measure_space) (f:A->real).
        haar_measure G top m /\ second_countable top /\ h subgroup_of G /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        measure_measurable m (lift o f) /\
        (!x. x IN group_carrier G ==> &0 <= f x)
        ==> measure_measurable (prod_measure m mh)
             (lift o (\w. f(group_mul G (SND w) (FST w)))) /\
            measure_measurable m
             (lift o (\z. measure_real_integral mh (\x. f(group_mul G x z)))) /\
            {z | z IN group_carrier G /\
                 measure_real_integrable mh (\x. f(group_mul G x z))}
            IN measure_sets m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `sigma_finite_measure (m:A measure_space) /\
                  sigma_finite_measure (mh:A measure_space)`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
        MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`];
        MATCH_MP_TAC haar_sub_sigma_finite THEN
        MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`; `h:A->bool`]] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G /\
                  measure_carrier (mh:A measure_space) = h`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ASM_SMT_TAC[haar_measure; left_invariant_measure;
                                  CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_measurable (prod_measure (m:A measure_space) (mh:A measure_space))
       (lift o (\w:A#A. (f:A->real)(group_mul G (SND w) (FST w))))`
     ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM PROD_MEASURE_SWAP] THEN
      MP_TAC(ISPECL
       [`\z:A#A. SND z,FST z`;
        `measure_carrier (m:A measure_space) CROSS
         measure_carrier (mh:A measure_space)`;
        `prod_measure (mh:A measure_space) (m:A measure_space)`;
        `lift o (\w:A#A. (f:A->real)(group_mul G (SND w) (FST w)))`]
       MEASURE_MEASURABLE_PUSHFORWARD) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS;
                    FST; SND] THEN MESON_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                     `h:A->bool`; `mh:A measure_space`; `f:A->real`]
        mul_measurable) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[o_DEF; FST; SND];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `mh:A measure_space`;
                   `\w:A#A. (f:A->real)(group_mul G (SND w) (FST w))`]
      PROD_SECTION_INTEGRAL_MEASURABLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS;
                      FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`z:A`; `x:A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      ASM_REWRITE_TAC[FST; SND]]) in
  let iterated_quotient = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
    (mh:A measure_space) (f:A->real).
        haar_measure G top m /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh /\
        measure_measurable m (lift o f) /\
        (!x. x IN group_carrier G ==> &0 <= f x)
        ==> (measure_real_integrable (haar_quotient_measure G top m h mh)
              (\q. measure_real_integral mh
                    (\x. f(group_mul G x (CHOICE q)))) <=>
             measure_real_integrable m
              (\z. measure_real_integral mh (\x. f(group_mul G x z)) *
                   haar_quotient_density G top h mh z)) /\
            measure_real_integral (haar_quotient_measure G top m h mh)
             (\q. measure_real_integral mh
                   (\x. f(group_mul G x (CHOICE q)))) =
            measure_real_integral m
             (\z. measure_real_integral mh (\x. f(group_mul G x z)) *
                  haar_quotient_density G top h mh z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier G
          ==> measure_real_integral mh
               (\x. (f:A->real)(group_mul G x (CHOICE(right_coset G h z)))) =
              measure_real_integral mh (\x. f(group_mul G x z))`
     (LABEL_TAC "cs") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `mh:A measure_space`;
                     `f:A->real`; `z:A`]
                       RIGHT_INVARIANT_MEASURE_REAL_INTEGRAL_COSET) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G /\
                  measure_carrier (mh:A measure_space) = h`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ASM_SMT_TAC[haar_measure; left_invariant_measure;
                                  CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`; `f:A->real`]
      iterated_sections) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`;
                   `\q. measure_real_integral mh
                         (\x. (f:A->real)(group_mul G x (CHOICE q)))`]
      HAAR_QUOTIENT_MEASURE_INTEGRAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
        EXISTS_TAC `lift o (\z. measure_real_integral mh
                                 (\x. (f:A->real)(group_mul G x z)))` THEN
        ASM_SIMP_TAC[o_DEF];
        X_GEN_TAC `z:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        ASM_CASES_TAC
         `measure_real_integrable mh (\x. (f:A->real)(group_mul G x z))` THENL
         [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `x:A` THEN DISCH_TAC THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
          ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
          ASM_REWRITE_TAC[measure_real_integral; REAL_LE_REFL]]];
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[]]) in
  let measurable_fst = prove
   (`!(m1:A measure_space) (m2:B measure_space) (f:A->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable m1 (lift o f)
        ==> measure_measurable (prod_measure m1 m2)
             (lift o (\w. f(FST w)))`,
    REWRITE_TAC[MEASURE_MEASURABLE_REAL; PROD_MEASURE_CARRIER] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{w | w IN measure_carrier (m1:A measure_space) CROSS
                measure_carrier (m2:B measure_space) /\
           t < (f:A->real)(FST w)} =
      {x | x IN measure_carrier m1 /\ t < f x} CROSS measure_carrier m2`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST] THEN
      MESON_TAC[];
      MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
      ASM_REWRITE_TAC[MEASURE_SETS_CARRIER]]) in
  let measurable_snd = prove
   (`!(m1:A measure_space) (m2:B measure_space) (f:B->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable m2 (lift o f)
        ==> measure_measurable (prod_measure m1 m2)
             (lift o (\w. f(SND w)))`,
    REWRITE_TAC[MEASURE_MEASURABLE_REAL; PROD_MEASURE_CARRIER] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{w | w IN measure_carrier (m1:A measure_space) CROSS
                measure_carrier (m2:B measure_space) /\
           t < (f:B->real)(SND w)} =
      measure_carrier m1 CROSS {y | y IN measure_carrier m2 /\ t < f y}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; SND] THEN
      MESON_TAC[];
      MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
      ASM_REWRITE_TAC[MEASURE_SETS_CARRIER]]) in
  let ae_eq_on = prove
   (`!(m:A measure_space) P Q.
        (!x. x IN measure_carrier m ==> (P x <=> Q x))
        ==> (measure_ae m P <=> measure_ae m Q)`,
    MESON_TAC[MEASURE_AE_MONO]) in
  let integral_rmul = prove
   (`!(m:A measure_space) (f:A->real) c.
        measure_real_integrable m f
        ==> measure_real_integrable m (\x. f x * c) /\
            measure_real_integral m (\x. f x * c) =
            measure_real_integral m f * c`,
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    REWRITE_TAC[MEASURE_REAL_INTEGRAL_LMUL]) in
  let integral_rmul_eq = prove
   (`!(m:A measure_space) (f:A->real) c.
        ~(c = &0)
        ==> (measure_real_integrable m (\x. f x * c) <=>
             measure_real_integrable m f) /\
            measure_real_integral m (\x. f x * c) =
            measure_real_integral m f * c`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_CASES_TAC `measure_real_integrable (m:A measure_space) (f:A->real)` THEN
    ASM_SIMP_TAC[integral_rmul] THEN
    SUBGOAL_THEN `~measure_real_integrable (m:A measure_space)
                    (\x. (f:A->real) x * c)` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `inv c:real` o MATCH_MP integral_rmul) THEN
      ASM_SIMP_TAC[GSYM REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_RID; ETA_AX];
      ASM_REWRITE_TAC[measure_real_integral; REAL_MUL_LZERO]]) in
  let ae_pushforward = prove
   (`!(f:A->B) u (m:A measure_space) (P:B->bool).
        (!x. x IN measure_carrier m ==> f x IN u) /\
        measure_ae (pushforward_measure f u m) P
        ==> measure_ae m (\x. P(f x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A->B`; `u:B->bool`; `m:A measure_space`; `P:B->bool`]
      MEASURE_AE_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[]) in
  let haar_inv_ae = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (P:A->bool).
        haar_measure G top m /\ second_countable top /\
        right_invariant_measure G m
        ==> (measure_ae m (\x. P(group_inv G x)) <=> measure_ae m P)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`]
      HAAR_MEASURE_PUSHFORWARD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!Q. measure_ae (m:A measure_space) Q
          ==> measure_ae m (\x. Q(group_inv (G:A group) x))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`group_inv (G:A group)`; `group_carrier (G:A group)`;
                     `m:A measure_space`; `Q:A->bool`] ae_pushforward) THEN
      ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    EQ_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC `\x:A. (P:A->bool)(group_inv G (group_inv G x))` THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. (P:A->bool)(group_inv G x)`) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
        UNDISCH_TAC `(P:A->bool)(group_inv G (group_inv G (x:A)))` THEN
        ASM_SIMP_TAC[GROUP_INV_INV]];
      FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[]]) in
  let chain = prove
   (`!p0 p1 p2 a1 a2 a3 a4 j1 j2 j3 j4 b1 k1
    (r0:real) ra rp1 rb rc rp2 re r4.
        (a1 /\ (j1 <=> p0) /\ ra = r0)
        ==> ((b1 <=> a2) /\ (k1 <=> j2) /\ rb = rc)
        ==> ((a3 <=> a4) /\ (j3 <=> j4) /\ re = r4)
        ==> (((p1 <=> a1 /\ j1) /\ (p1 <=> b1 /\ k1)) /\
             (p1 ==> rp1 = ra /\ rp1 = rb))
        ==> (((p2 <=> a2 /\ j2) /\ (p2 <=> a3 /\ j3)) /\
             (p2 ==> rp2 = rc /\ rp2 = re))
        ==> (p0 <=> a4 /\ j4) /\ (p0 ==> r0 = r4)`,
    SMT_TAC[]) in
  let weil_chain = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
    (mh:A measure_space) (f:A->real) (d:A->real).
        haar_measure G top m /\ second_countable top /\ h subgroup_of G /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh /\
        measure_measurable m (lift o f) /\ measure_measurable m (lift o d) /\
        (!x. x IN group_carrier G ==> &0 <= f x) /\
        (!x. x IN group_carrier G ==> &0 < d x) /\
        (!z. z IN group_carrier G
             ==> measure_real_integrable mh (\x. d(group_mul G x z)) /\
                 measure_real_integral mh (\x. d(group_mul G x z)) = &1)
        ==> (measure_real_integrable m f <=>
             measure_ae m (\z. measure_real_integrable mh
                                (\x. f(group_mul G x z))) /\
             measure_real_integrable m
              (\z. measure_real_integral mh (\x. f(group_mul G x z)) * d z)) /\
            (measure_real_integrable m f
             ==> measure_real_integral m f =
                 measure_real_integral m
                  (\z. measure_real_integral mh (\x. f(group_mul G x z)) *
                       d z))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier (m:A measure_space) = group_carrier G /\
      measure_carrier (mh:A measure_space) = h /\
      (!x:A. x IN h ==> x IN group_carrier G) /\
      left_invariant_measure G m /\
      sigma_finite_measure m /\ sigma_finite_measure mh /\
      (!x:A. x IN group_carrier G ==> &0 <= (d:A->real) x) /\
      (!x y:A. x IN h /\ y IN group_carrier G
               ==> group_mul G x y IN group_carrier G)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[haar_measure; left_invariant_measure];
        ASM_SMT_TAC[haar_measure; left_invariant_measure;
                      CARRIER_SUBGROUP_GENERATED_SUBGROUP];
        ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
        ASM_MESON_TAC[haar_measure];
        ASM_MESON_TAC[HAAR_MEASURE_SIGMA_FINITE];
        ASM_MESON_TAC[haar_sub_sigma_finite];
        ASM_MESON_TAC[REAL_LT_IMP_LE];
        ASM_MESON_TAC[GROUP_MUL; SUBGROUP_OF_IMP_SUBSET; SUBSET]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. measure_ae (mh:A measure_space) (\x. P(group_inv G x)) <=>
          measure_ae mh P`
    (LABEL_TAC "iae") THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`subgroup_generated (G:A group) h`;
                     `subtopology (top:A topology) h`; `mh:A measure_space`;
                     `P:A->bool`] haar_inv_ae) THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; SUBGROUP_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u. (measure_real_integrable (mh:A measure_space)
            (\x. u(group_inv G x)) <=> measure_real_integrable mh u) /\
          measure_real_integral mh (\x. u(group_inv (G:A group) x)) =
          measure_real_integral mh u`
    (LABEL_TAC "iint") THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`subgroup_generated (G:A group) h`;
                     `subtopology (top:A topology) h`; `mh:A measure_space`;
                     `u:A->real`] HAAR_MEASURE_REAL_INTEGRAL_INV) THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; SUBGROUP_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_measurable (prod_measure (m:A measure_space) (mh:A measure_space))
       (lift o (\w. (f:A->real)(FST w) * d(group_mul G (SND w) (FST w)))) /\
      measure_measurable (prod_measure mh m)
       (lift o (\w. f(group_mul G (FST w) (SND w)) * d(SND w)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC measurable_real_mul THEN CONJ_TAC THENL
       [MATCH_MP_TAC measurable_fst THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                       `h:A->bool`; `mh:A measure_space`; `d:A->real`]
          iterated_sections) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                       `h:A->bool`; `mh:A measure_space`; `f:A->real`]
          mul_measurable) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC measurable_snd THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!w. w IN measure_carrier (prod_measure (m:A measure_space)
                                   (mh:A measure_space))
           ==> &0 <= (f:A->real)(FST w) * d(group_mul G (SND w) (FST w))) /\
      (!w. w IN measure_carrier (prod_measure mh m)
           ==> &0 <= f(group_mul G (FST w) (SND w)) * d(SND w))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS;
                      FST; SND] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:A. z IN group_carrier G
            ==> measure_real_integrable mh
                 (\x. (f:A->real) z * d(group_mul G x z)) /\
                measure_real_integral mh (\x. f z * d(group_mul G x z)) = f z`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`mh:A measure_space`; `\x. (d:A->real)(group_mul G x z)`;
                     `(f:A->real) z`] MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN h
            ==> (measure_real_integrable m
                  (\z. (f:A->real) z * d(group_mul G x z)) <=>
                 measure_real_integrable m
                  (\w. f(group_mul G (group_inv G x) w) * d w)) /\
                measure_real_integral m (\z. f z * d(group_mul G x z)) =
                measure_real_integral m
                 (\w. f(group_mul G (group_inv G x) w) * d w)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `x:A`;
                     `\w. (f:A->real)(group_mul G (group_inv G x) w) * d w`]
        LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w:A. w IN group_carrier G
            ==> (measure_real_integrable mh
                  (\x. (f:A->real)(group_mul G x w) * d w) <=>
                 measure_real_integrable mh (\x. f(group_mul G x w))) /\
                measure_real_integral mh (\x. f(group_mul G x w) * d w) =
                measure_real_integral mh (\x. f(group_mul G x w)) * d w`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`mh:A measure_space`; `\x. (f:A->real)(group_mul G x w)`;
                     `(d:A->real) w`] integral_rmul_eq) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`mh:A measure_space`; `m:A measure_space`;
                   `\w:A#A. (f:A->real)(group_mul G (FST w) (SND w)) *
                            d(SND w)`] PROD_TONELLI_IFF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[FST; SND] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `mh:A measure_space`;
                   `\w:A#A. (f:A->real)(FST w) *
                            d(group_mul G (SND w) (FST w))`]
                              PROD_TONELLI_IFF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[FST; SND] THEN
    SUBGOAL_THEN
     `(measure_ae m (\y. measure_real_integrable mh
                          (\x. (f:A->real)(group_mul G x y) * d y)) <=>
       measure_ae m (\z. measure_real_integrable mh
                          (\x. f(group_mul G x z)))) /\
      (measure_real_integrable m
        (\y. measure_real_integral mh (\x. f(group_mul G x y) * d y)) <=>
       measure_real_integrable m
        (\z. measure_real_integral mh (\x. f(group_mul G x z)) * d z)) /\
      measure_real_integral m
       (\y. measure_real_integral mh (\x. f(group_mul G x y) * d y)) =
      measure_real_integral m
       (\z. measure_real_integral mh (\x. f(group_mul G x z)) * d z)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC ae_eq_on THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(measure_ae mh (\y. measure_real_integrable m
                           (\x. (f:A->real) x * d(group_mul G y x))) <=>
       measure_ae mh (\x. measure_real_integrable m
                           (\y. f(group_mul G x y) * d y))) /\
      (measure_real_integrable mh
        (\y. measure_real_integral m (\x. f x * d(group_mul G y x))) <=>
       measure_real_integrable mh
        (\x. measure_real_integral m (\y. f(group_mul G x y) * d y))) /\
      measure_real_integral mh
       (\y. measure_real_integral m (\x. f x * d(group_mul G y x))) =
      measure_real_integral mh
       (\x. measure_real_integral m (\y. f(group_mul G x y) * d y))`
    MP_TAC THENL
     [SUBGOAL_THEN
       `measure_ae mh (\y. measure_real_integrable m
                            (\x. (f:A->real) x * d(group_mul G y x))) <=>
        measure_ae mh (\y. measure_real_integrable m
                            (\w. f(group_mul G (group_inv G y) w) * d w))`
      MP_TAC THENL [MATCH_MP_TAC ae_eq_on THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(measure_real_integrable mh
          (\y. measure_real_integral m
                (\x. (f:A->real) x * d(group_mul G y x))) <=>
         measure_real_integrable mh
          (\y. measure_real_integral m
                (\w. f(group_mul G (group_inv G y) w) * d w))) /\
        measure_real_integral mh
         (\y. measure_real_integral m (\x. f x * d(group_mul G y x))) =
        measure_real_integral mh
         (\y. measure_real_integral m
               (\w. f(group_mul G (group_inv G y) w) * d w))`
      MP_TAC THENL
       [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      USE_THEN "iae" (MP_TAC o SPEC
       `\x:A. measure_real_integrable m
               (\y. (f:A->real)(group_mul G x y) * d y)`) THEN
      USE_THEN "iint" (MP_TAC o SPEC
       `\x:A. measure_real_integral m
               (\y. (f:A->real)(group_mul G x y) * d y)`) THEN
      REWRITE_TAC[] THEN
      DISCH_THEN(fun t1 -> DISCH_THEN(fun t2 -> DISCH_THEN(fun t3 ->
        DISCH_THEN(fun t4 -> REWRITE_TAC[t1; t2; t3; t4]))));
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_ae m (\x. measure_real_integrable mh
                         (\y. (f:A->real) x * d(group_mul G y x))) /\
      (measure_real_integrable m
        (\x. measure_real_integral mh (\y. f x * d(group_mul G y x))) <=>
       measure_real_integrable m f) /\
      measure_real_integral m
       (\x. measure_real_integral mh (\y. f x * d(group_mul G y x))) =
      measure_real_integral m f`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_ACCEPT_TAC chain) in
  let iterated_ae = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
    (mh:A measure_space) (f:A->real).
        haar_measure G top m /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh
        ==> (measure_ae (haar_quotient_measure G top m h mh)
              (\q. measure_real_integrable mh
                    (\x. f(group_mul G x (CHOICE q)))) <=>
             measure_ae m
              (\z. measure_real_integrable mh (\x. f(group_mul G x z))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `topological_group (G:A group) (top:A topology) /\
      locally_compact_space top /\ hausdorff_space top /\
      radon_measure top (m:A measure_space)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                   `mh:A measure_space`] HAAR_QUOTIENT_DENSITY_POS_BOREL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `measure_measurable (m:A measure_space)
       (lift o haar_quotient_density (G:A group) (top:A topology) (h:A->bool)
                 (mh:A measure_space))`
    ASSUME_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN X_GEN_TAC `t:real` THEN
      SUBGOAL_THEN
       `measure_carrier (m:A measure_space) = topspace (top:A topology) /\
        (!s:A->bool. borel_in top s ==> s IN measure_sets m)`
      (CONJUNCTS_THEN2 SUBST1_TAC MATCH_MP_TAC) THENL
       [ASM_SMT_TAC[radon_measure]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_carrier (m:A measure_space) = group_carrier (G:A group)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN measure_carrier (m:A measure_space)
            ==> &0 < haar_quotient_density (G:A group) (top:A topology)
                       (h:A->bool) (mh:A measure_space) x`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[haar_quotient_measure] THEN
    MP_TAC(ISPECL
     [`right_coset (G:A group) (h:A->bool)`;
      `IMAGE (right_coset (G:A group) (h:A->bool)) (group_carrier G)`;
      `density_measure (m:A measure_space)
        (haar_quotient_density (G:A group) (top:A topology) (h:A->bool)
           (mh:A measure_space))`;
      `\q. measure_real_integrable (mh:A measure_space)
            (\x. (f:A->real)(group_mul (G:A group) x (CHOICE q)))`]
     MEASURE_AE_PUSHFORWARD) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`;
                     `haar_quotient_density (G:A group) (top:A topology)
                        (h:A->bool) (mh:A measure_space)`]
        DENSITY_MEASURE_POS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])] THEN
      ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `!P:A->bool.
        measure_ae (density_measure (m:A measure_space)
                     (haar_quotient_density (G:A group) (top:A topology)
                        (h:A->bool) (mh:A measure_space))) P <=>
        measure_ae m P`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC MEASURE_AE_DENSITY_POS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC ae_eq_on THEN
    X_GEN_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `mh:A measure_space`;
                   `f:A->real`; `z:A`]
                     RIGHT_INVARIANT_MEASURE_REAL_INTEGRAL_COSET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]) in
  let iterated_chain = prove
   (`!a p q i j (r1:real) r2 r3.
        (p <=> q)
        ==> ((a <=> q /\ i) /\ (a ==> r1 = r2))
        ==> ((j <=> i) /\ r3 = r2)
        ==> (a <=> p /\ j) /\ (a ==> r1 = r3)`,
    MESON_TAC[]) in
  prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
   (mh:A measure_space) (f:A->real).
        haar_measure G top m /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh /\
        measure_measurable m (lift o f) /\
        (!x. x IN group_carrier G ==> &0 <= f x)
        ==> (measure_real_integrable m f <=>
             measure_ae (haar_quotient_measure G top m h mh)
              (\q. measure_real_integrable mh
                    (\x. f(group_mul G x (CHOICE q)))) /\
             measure_real_integrable (haar_quotient_measure G top m h mh)
              (\q. measure_real_integral mh
                    (\x. f(group_mul G x (CHOICE q))))) /\
            (measure_real_integrable m f
             ==> measure_real_integral m f =
                 measure_real_integral (haar_quotient_measure G top m h mh)
                  (\q. measure_real_integral mh
                        (\x. f(group_mul G x (CHOICE q)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `topological_group (G:A group) (top:A topology) /\
      locally_compact_space top /\ hausdorff_space top /\
      radon_measure top (m:A measure_space)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                   `mh:A measure_space`] HAAR_QUOTIENT_DENSITY_POS_BOREL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `measure_measurable (m:A measure_space)
       (lift o haar_quotient_density (G:A group) (top:A topology) (h:A->bool)
                 (mh:A measure_space))`
    ASSUME_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN X_GEN_TAC `t:real` THEN
      SUBGOAL_THEN
       `measure_carrier (m:A measure_space) = topspace (top:A topology) /\
        (!s:A->bool. borel_in top s ==> s IN measure_sets m)`
      (CONJUNCTS_THEN2 SUBST1_TAC MATCH_MP_TAC) THENL
       [ASM_SMT_TAC[radon_measure]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`; `f:A->real`]
      iterated_quotient) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`; `f:A->real`;
                   `haar_quotient_density (G:A group) (top:A topology)
                      (h:A->bool) (mh:A measure_space)`]
      weil_chain) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAAR_QUOTIENT_DENSITY_INTEGRAL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`; `f:A->real`]
      iterated_ae) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_ACCEPT_TAC iterated_chain);;

(* HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE: two Haar measures m, m' on a second
   countable group agree up to one positive factor a: same carrier, the same
   finite sets among the sets measurable for both, and measure_value m' s = a *
   measure_value m s there. Named form of the local hq_haarcommon of
   HAAR_QUOTIENT_DENSITY_INTEGRAL_HAAR_SCALE below. *)
let HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (m':A measure_space).
     haar_measure G top m /\ haar_measure G top m' /\ second_countable top
     ==> ?a. &0 < a /\ measure_carrier m' = measure_carrier m /\
             !s. s IN measure_sets m /\ s IN measure_sets m'
                 ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                     measure_value m' s = a * measure_value m s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `radon_measure top (m:A measure_space) /\
    radon_measure top (m':A measure_space) /\
    left_invariant_measure G (m':A measure_space) /\
    ~measure_null m' (group_carrier G) /\ topological_group G top`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[haar_measure]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `m':A measure_space`]
    LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `radon_measure top (m':A measure_space)` THEN
        SIMP_TAC[radon_measure];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bor"))) THEN
  EXISTS_TAC `a:real` THEN
  SUBGOAL_THEN
   `measure_carrier (m':A measure_space) = topspace top /\
    measure_carrier (m:A measure_space) = topspace top /\
    group_carrier G = topspace (top:A topology)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `radon_measure top (m':A measure_space)` THEN
         SIMP_TAC[radon_measure];
      UNDISCH_TAC `radon_measure top (m:A measure_space)` THEN
          SIMP_TAC[radon_measure];
      UNDISCH_TAC `topological_group (G:A group) (top:A topology)` THEN
          SIMP_TAC[topological_group]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (a:real)` ASSUME_TAC THENL
   [ASM_CASES_TAC `a:real = &0` THENL
     [ALL_TAC;
      UNDISCH_TAC `~(a:real = &0)` THEN UNDISCH_TAC `&0 <= (a:real)` THEN
      REAL_ARITH_TAC] THEN
    UNDISCH_TAC `~measure_null (m':A measure_space) (group_carrier G)` THEN
    ASM_REWRITE_TAC[measure_null; REAL_LT_REFL] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "bor" (MP_TAC o SPEC `topspace (top:A topology)`) THEN
    REWRITE_TAC[BOREL_IN_TOPSPACE; REAL_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a:real = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < (a:real)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n. measure_null m n /\ n IN measure_sets m'
        ==> measure_null m' (n:A->bool)`
  (LABEL_TAC "nt") THENL
   [X_GEN_TAC `n:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!e. &0 < e
          ==> (n:A->bool) IN measure_finite (m':A measure_space) /\
              measure_value m' n <= a * e`
    ASSUME_TAC THENL
     [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `?u:A->bool. open_in (top:A topology) u /\ (n:A->bool) SUBSET u /\
            u IN measure_finite (m:A measure_space) /\
            measure_value m u < measure_value m n + e`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ASSUME `radon_measure top (m:A measure_space)`) THEN
        REWRITE_TAC[radon_measure] THEN
        DISCH_THEN(MP_TAC o SPECL [`n:A->bool`; `e:real`] o el 4 o CONJUNCTS)
            THEN
        ANTS_TAC THENL [ASM_MESON_TAC[measure_null]; MESON_TAC[]];
        ALL_TAC] THEN
      USE_THEN "bor" (MP_TAC o SPEC `u:A->bool`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]; ALL_TAC] THEN STRIP_TAC
          THEN
      CONJ_TAC THENL [ASM_SMT_TAC[MEASURE_FINITE_SUBSET]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `measure_value m' (u:A->bool)` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[MEASURE_VALUE_MONO]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      UNDISCH_TAC
       `measure_value (m:A measure_space) u <
        measure_value m (n:A->bool) + e` THEN
      UNDISCH_TAC `measure_null m (n:A->bool)` THEN
      SIMP_TAC[measure_null] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[measure_null] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[REAL_LT_01]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_LE_ANTISYM; MEASURE_VALUE_POS] THEN
    ASM_CASES_TAC `&0 < measure_value m' (n:A->bool)` THENL
     [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `measure_value m' (n:A->bool) / (&2 * a)`) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH] THEN
    SUBGOAL_THEN
     `a * measure_value m' n / (&2 * a) = measure_value m' (n:A->bool) / &2`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~(a:real = &0)` THEN CONV_TAC REAL_FIELD;
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      UNDISCH_TAC `&0 < measure_value m' (n:A->bool)` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?t. borel_in top t /\
        measure_null m ((s DIFF t) UNION (t DIFF s:A->bool))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `radon_measure top (m:A measure_space)`) THEN
    REWRITE_TAC[radon_measure] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->bool` o el 2 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `n = (s DIFF t) UNION (t DIFF s:A->bool)` THEN
  SUBGOAL_THEN `(t:A->bool) IN measure_sets m /\ t IN measure_sets m'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ASSUME `radon_measure top (m:A measure_space)`) THEN
      REWRITE_TAC[radon_measure] THEN
      DISCH_THEN(MATCH_MP_TAC o el 1 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      MP_TAC(ASSUME `radon_measure top (m':A measure_space)`) THEN
      REWRITE_TAC[radon_measure] THEN
      DISCH_THEN(MATCH_MP_TAC o el 1 o CONJUNCTS) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_null m' (n:A->bool)` ASSUME_TAC THENL
   [USE_THEN "nt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "n" THEN ASM_SIMP_TAC[MEASURE_SETS_UNION; MEASURE_SETS_DIFF];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->bool) DIFF n = s DIFF n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `t:A->bool`; `s:A->bool`; `n:A->bool`]
    MEASURE_NULL_DIFF_EQ) THEN
  MP_TAC(ISPECL [`m':A measure_space`; `t:A->bool`; `s:A->bool`; `n:A->bool`]
    MEASURE_NULL_DIFF_EQ) THEN
  ASM_SIMP_TAC[MEASURE_SETS_SUBSET_CARRIER] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "bor" (MP_TAC o SPEC `t:A->bool`) THEN ASM_REWRITE_TAC[]);;

let HAAR_QUOTIENT_NULL_FIBRE =
  let intpos0 = prove
   (`!(m:A measure_space) (f:A->real).
        (!x. x IN measure_carrier m ==> &0 <= f x)
        ==> &0 <= measure_real_integral m f`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `measure_real_integrable (m:A measure_space)
      (f:A->real)` THENL
     [ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS_LE];
      ASM_REWRITE_TAC[measure_real_integral; REAL_LE_REFL]]) in
  prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
   (mh:A measure_space) (n:A->bool).
        haar_measure G top m /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh /\
        measure_null m n
        ==> measure_ae (haar_quotient_measure G top m h mh)
             (\q. measure_null mh
                   {x | x IN h /\ group_mul G x (CHOICE q) IN n})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (mh:A measure_space) = h` ASSUME_TAC THENL
     [ASM_MESON_TAC[haar_measure; left_invariant_measure;
                    CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [measure_null]) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `n:A->bool`; `&1:real`]
           MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`;
                   `\x:A. if x IN n then &1 else (&0:real)`]
           HAAR_QUOTIENT_INTEGRAL_ITERATED) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (ASSUME_TAC o SYM)) THEN
    SUBGOAL_THEN
     `measure_ae (haar_quotient_measure G top m h mh)
       (\q:A->bool. measure_real_integral mh
         (\x:A. if group_mul G x (CHOICE q) IN n then &1 else &0) = &0)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`haar_quotient_measure G top m h (mh:A measure_space)`;
        `\q:A->bool. measure_real_integral mh
          (\x:A. if group_mul G x (CHOICE q) IN n then &1 else &0)`]
       MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC intpos0 THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\q:A->bool.
        measure_real_integrable mh
         (\x:A. if group_mul G x (CHOICE q) IN n then &1 else &0) /\
        measure_real_integral mh
         (\x:A. if group_mul G x (CHOICE q) IN n then &1 else &0) = &0` THEN
    ASM_REWRITE_TAC[MEASURE_AE_AND] THEN
    X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`mh:A measure_space`;
      `\x:A. if group_mul G x (CHOICE q) IN n then &1 else (&0:real)`]
     MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[measure_ae] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `k:A->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN MESON_TAC[]);;

let HAAR_QUOTIENT_MEASURABLE_FIBRE =
  let ltind = prove
   (`!P. (&0:real) < (if P then &1 else &0) <=> P`,
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC) in
  prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
   (mh:A measure_space) (e:A->bool).
        haar_measure G top m /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh /\
        e IN measure_sets m
        ==> measure_ae (haar_quotient_measure G top m h mh)
             (\q. {x | x IN h /\ group_mul G x (CHOICE q) IN e} IN
                  measure_sets mh)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (mh:A measure_space) = h` ASSUME_TAC THENL
     [ASM_MESON_TAC[haar_measure; left_invariant_measure;
                    CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?k:num->A->bool. (!i. k i IN measure_finite m) /\
                       (!y. y IN e ==> ?i. y IN k i)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`]
         HAAR_MEASURE_SIGMA_FINITE) THEN
      ASM_REWRITE_TAC[sigma_finite_measure] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPEC `({}:A->bool) INSERT c` COUNTABLE_AS_IMAGE) THEN
      ASM_REWRITE_TAC[COUNTABLE_INSERT; NOT_INSERT_EMPTY] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num->A->bool` ASSUME_TAC) THEN
      EXISTS_TAC `k:num->A->bool` THEN CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN
        SUBGOAL_THEN `(k:num->A->bool) i IN {} INSERT c` MP_TAC THENL
         [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
          REWRITE_TAC[IN_UNIV];
          REWRITE_TAC[IN_INSERT] THEN
          ASM_MESON_TAC[MEASURE_NULL_EMPTY; measure_null; SUBSET]];
        X_GEN_TAC `y:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(y:A) IN UNIONS({} INSERT c)` MP_TAC THENL
         [REWRITE_TAC[UNIONS_INSERT; UNION_EMPTY] THEN ASM_REWRITE_TAC[] THEN
          ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER; SUBSET];
          ASM_REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_UNIV] THEN
          MESON_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. measure_ae (haar_quotient_measure G top m h mh)
           (\q. measure_real_integrable mh
                 (\x:A. if group_mul G x (CHOICE q) IN e INTER
                   (k:num->A->bool) i
                        then &1 else &0))`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN
      SUBGOAL_THEN `(e:A->bool) INTER (k:num->A->bool) i IN measure_finite m`
      ASSUME_TAC THENL
       [ASM_MESON_TAC[MEASURE_FINITE_INTER]; ALL_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`;
                     `(e:A->bool) INTER (k:num->A->bool) i`; `&1:real`]
             MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                     `h:A->bool`; `mh:A measure_space`;
                     `\y:A. if y IN e INTER (k:num->A->bool) i then &1 else
                       (&0:real)`]
             HAAR_QUOTIENT_INTEGRAL_ITERATED) THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE] THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
        SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\q:A->bool. !i. measure_real_integrable mh
         (\x:A. if group_mul G x (CHOICE q) IN e INTER (k:num->A->bool) i
                then &1 else &0)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[MEASURE_AE_COUNTABLE]; ALL_TAC] THEN
    X_GEN_TAC `q:A->bool` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{x:A | x IN h /\ group_mul G x (CHOICE q) IN e} =
      UNIONS (IMAGE (\i. {x:A | x IN measure_carrier mh /\
                         (&0:real) < (if group_mul G x (CHOICE q) IN
                                  e INTER (k:num->A->bool) i
                               then &1 else &0)}) (:num))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[ltind; EXTENSION; UNIONS_IMAGE;
                      IN_ELIM_THM; IN_UNIV; IN_INTER] THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
      SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE; SUBSET; FORALL_IN_IMAGE;
               IN_UNIV] THEN
      X_GEN_TAC `i:num` THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE o
                    SPEC `i:num`) THEN
      REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
      DISCH_THEN(ACCEPT_TAC o SPEC `&0:real`)]);;

let HAAR_QUOTIENT_MEASURABLE_SECTION =
  let ratenum = prove
   (`?ra:num->real. !t y. t < y ==> ?i. t < ra i /\ ra i < y`,
    MP_TAC(ISPEC `rational` COUNTABLE_AS_IMAGE) THEN
    REWRITE_TAC[COUNTABLE_RATIONAL; GSYM MEMBER_NOT_EMPTY] THEN
    ANTS_TAC THENL
     [EXISTS_TAC `&0:real` THEN REWRITE_TAC[IN; RATIONAL_NUM];
      MATCH_MP_TAC MONO_EXISTS THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN REWRITE_TAC[IN] THEN
      X_GEN_TAC `ra:num->real` THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP RATIONAL_BETWEEN) THEN
      ASM_MESON_TAC[]]) in
  prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
   (mh:A measure_space) (f:A->real).
        haar_measure G top m /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh /\
        measure_measurable m (lift o f)
        ==> measure_ae (haar_quotient_measure G top m h mh)
             (\q. measure_measurable mh
                   (lift o (\x. f(group_mul G x (CHOICE q)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_CHOOSE_TAC `ra:num->real` ratenum THEN
    SUBGOAL_THEN
     `!i. measure_ae (haar_quotient_measure G top m h mh)
       (\q. {x:A | x IN h /\
                   group_mul G x (CHOICE q) IN
                   {y | y IN measure_carrier m /\ (ra:num->real) i < f y}}
            IN measure_sets mh)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC HAAR_QUOTIENT_MEASURABLE_FIBRE THEN
       ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MEASURE_MEASURABLE_REAL]) THEN
      DISCH_THEN(ACCEPT_TAC o SPEC `(ra:num->real) i`);
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\q:A->bool. !i. {x:A | x IN h /\
                   group_mul G x (CHOICE q) IN
                   {y | y IN measure_carrier m /\ (ra:num->real) i < f y}}
            IN measure_sets mh` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[MEASURE_AE_COUNTABLE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`]
                     HAAR_QUOTIENT_MEASURE_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `measure_carrier (mh:A measure_space) = h /\
      (!y:A. y IN group_carrier G ==> y IN measure_carrier m) /\
      h SUBSET group_carrier G`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[haar_measure; left_invariant_measure;
                      CARRIER_SUBGROUP_GENERATED_SUBGROUP];
        ASM_SMT_TAC[haar_measure; left_invariant_measure];
        ASM_SMT_TAC[subgroup_of]];
      ALL_TAC] THEN
    X_GEN_TAC `q:A->bool` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `CHOICE q IN group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RIGHT_COSET_CHOICE_IMAGE]; ALL_TAC] THEN
    REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN X_GEN_TAC `t:real` THEN
    SUBGOAL_THEN
     `{x:A | x IN measure_carrier mh /\ t < f(group_mul G x (CHOICE q))} =
      UNIONS (IMAGE (\i. {x:A | x IN h /\
                   group_mul G x (CHOICE q) IN
                   {y | y IN measure_carrier m /\ (ra:num->real) i < f y}})
                    {i | t < ra i})`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; UNIONS_IMAGE; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN h` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `group_mul G (x:A) (CHOICE q) IN measure_carrier m`
       (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[GROUP_MUL; SUBSET]; ASM_SMT_TAC[REAL_LT_TRANS]];
      MATCH_MP_TAC MEASURE_SETS_UNIONS THEN CONJ_TAC THENL
       [MATCH_MP_TAC COUNTABLE_IMAGE THEN MATCH_MP_TAC COUNTABLE_SUBSET THEN
        EXISTS_TAC `(:num)` THEN REWRITE_TAC[NUM_COUNTABLE; SUBSET_UNIV];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Unit-integral weights for closed subgroup translates. *)
(* ------------------------------------------------------------------------- *)

(* Helper OPEN_IN_SUBGROUP_RIGHT_SECTION: in a topological group, the right
   section {x | x IN h /\ x z IN u} of an open u is open in the subspace h. *)
let OPEN_IN_SUBGROUP_RIGHT_SECTION = prove
 (`!(G:A group) (top:A topology) (h:A->bool) u z.
      topological_group G top /\ h SUBSET group_carrier G /\
      open_in top u /\ z IN group_carrier G
      ==> open_in (subtopology top h) {x | x IN h /\ group_mul G x z IN u}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:A. group_mul G x z`; `subtopology top (h:A->bool)`;
                 `top:A topology`; `u:A->bool`]
    OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
  SUBGOAL_THEN `group_carrier G INTER h = (h:A->bool)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST]);;

(* Helper MEASURE_FINITE_SUBGROUP_RIGHT_SECTION: for a Radon measure mh on a
   closed h, the right section of an open u inside a compact k has finite
   measure. *)
let MEASURE_FINITE_SUBGROUP_RIGHT_SECTION = prove
 (`!(G:A group) (top:A topology) (h:A->bool) (mh:A measure_space) k u z.
      topological_group G top /\ h SUBSET group_carrier G /\
      closed_in top h /\ radon_measure (subtopology top h) mh /\
      compact_in top k /\ open_in top u /\ u SUBSET k /\
      z IN group_carrier G
      ==> {x | x IN h /\ group_mul G x z IN u} IN measure_finite mh`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
  EXISTS_TAC
   `h INTER {y | y IN group_carrier G /\ group_mul G y (z:A) IN k}` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    MATCH_MP_TAC OPEN_IN_SUBGROUP_RIGHT_SECTION THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; INTER_SUBSET] THEN
    MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `k:A->bool`; `z:A`]
      COMPACT_IN_TOPOLOGICAL_GROUP_RIGHT_SECTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_MESON_TAC[SUBSET]]);;

(* Helper MEASURE_REAL_INTEGRAL_CMUL_INDICATOR: c times the indicator of a set
   of finite measure is integrable, with integral c times its measure. *)
let MEASURE_REAL_INTEGRAL_CMUL_INDICATOR = prove
 (`!(m:A measure_space) (P:A->bool) (c:real).
      {x | x IN measure_carrier m /\ P x} IN measure_finite m
      ==> measure_real_integrable m (\x. c * (if P x then &1 else &0)) /\
          measure_real_integral m (\x. c * (if P x then &1 else &0)) =
          c * measure_value m {x | x IN measure_carrier m /\ P x}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\i:num. {x:A | x IN measure_carrier m /\ P x}`;
                 `\i:num. (&1:real)`; `{0:num}`]
    MEASURE_REAL_INTEGRAL_STEPS) THEN
  ASM_REWRITE_TAC[FINITE_SING; IN_SING; SUM_SING; FORALL_UNWIND_THM2;
                  REAL_POS; REAL_MUL_LID] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\x:A. if x IN {x | x IN measure_carrier m /\ P x}
                        then (&1:real) else &0`; `c:real`]
    MEASURE_REAL_INTEGRAL_LMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\x:A. (c:real) * (if (P:A->bool) x then &1 else &0)`;
                 `\x:A. (c:real) *
                        (if x IN {x | x IN measure_carrier m /\ P x}
                         then &1 else &0)`]
    MEASURE_REAL_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]]);;

(* Helper HAAR_SUBGROUP_TRANSLATE_UNIT_WEIGHT, the common step of
   EXISTS_IS_LOCALLY_CONSTANT_INTEGRAL_SUBGROUP_MUL_EQ_ONE and
   EXISTS_HAS_COMPACT_SUPPORT_INTEGRAL_SUBGROUP_TRANSLATE_EQ_ONE_OF_SUBSET_MUL:
   for an open u inside a compact k, the weight w = 1 / (Haar measure of the
   right section) on u is nonnegative, vanishes off u, and has unit integral
   over every subgroup orbit meeting u, given invariance of the sections. *)
let HAAR_SUBGROUP_TRANSLATE_UNIT_WEIGHT =
  prove
   (`!(G:A group) (top:A topology) (h:A->bool) (nu:A measure_space)
      (u:A->bool) (k:A->bool) (w:A->real).
          topological_group G top /\ h subgroup_of G /\ closed_in top h /\
          haar_measure (subgroup_generated G h) (subtopology top h) nu /\
          open_in top u /\ compact_in top k /\ u SUBSET k /\
          (!a z. a IN h /\ z IN group_carrier G
                 ==> measure_real_integral nu
                      (\t. if group_mul G t (group_mul G a z) IN u
                           then &1 else &0) =
                     measure_real_integral nu
                      (\t. if group_mul G t z IN u then &1 else &0)) /\
          (!z. w z = if z IN u
                     then inv(measure_real_integral nu
                               (\t. if group_mul G t z IN u then &1 else &0))
                     else &0)
          ==> (!z. &0 <= w z) /\ (!z. ~(z IN u) ==> w z = &0) /\
              (!x a. x IN group_carrier G /\ a IN h /\ group_mul G a x IN u
                     ==> measure_real_integral nu (\t. w(group_mul G t x)) =
                         &1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_SMT_TAC[topological_group]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `radon_measure (subtopology top (h:A->bool)) (nu:A measure_space)`
    ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (nu:A measure_space) = (h:A->bool)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
       [radon_measure]) THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier G
          ==> {t | t IN (h:A->bool) /\ group_mul G t z IN u} IN
              measure_finite nu /\
              measure_real_integral nu
               (\t. if group_mul G t z IN u then &1 else &0) =
              measure_value nu
                {t | t IN (h:A->bool) /\ group_mul G t (z:A) IN u}`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_FINITE_SUBGROUP_RIGHT_SECTION THEN
        MAP_EVERY EXISTS_TAC [`top:A topology`; `k:A->bool`] THEN
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        MP_TAC(ISPECL [`nu:A measure_space`;
                       `\t. group_mul G t (z:A) IN u`; `(&1:real)`]
          MEASURE_REAL_INTEGRAL_CMUL_INDICATOR) THEN
        ASM_REWRITE_TAC[REAL_MUL_LID] THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
      MATCH_MP_TAC REAL_LE_INV THEN
      SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_VALUE_POS];
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `a:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `~(measure_value nu
       {t | t IN (h:A->bool) /\ group_mul G t (x:A) IN u} = &0)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subgroup_generated G (h:A->bool)`;
                     `subtopology top (h:A->bool)`; `nu:A measure_space`;
                     `{t | t IN (h:A->bool) /\ group_mul G t (x:A) IN u}`]
        HAAR_MEASURE_OPEN_POS) THEN
      ASM_SIMP_TAC[measure_null] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_IN_SUBGROUP_RIGHT_SECTION THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
        EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `measure_real_integral nu
       (\t. inv(measure_value nu
                  {t | t IN (h:A->bool) /\ group_mul G t (x:A) IN u}) *
            (if group_mul G t x IN u then &1 else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
       `!(m:A measure_space) (f:A->real) g.
          (!x. x IN measure_carrier m ==> f x = g x)
          ==> measure_real_integral m f = measure_real_integral m g`) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_RID] THEN
      SUBGOAL_THEN `group_mul G (t:A) x IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[GROUP_MUL; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`t:A`; `x:A`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`nu:A measure_space`;
                   `\t. group_mul G t (x:A) IN u`;
                   `inv(measure_value nu
                         {t | t IN (h:A->bool) /\ group_mul G t (x:A) IN u})`]
      MEASURE_REAL_INTEGRAL_CMUL_INDICATOR) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REWRITE_TAC[]);;

let EXISTS_IS_LOCALLY_CONSTANT_INTEGRAL_SUBGROUP_MUL_EQ_ONE = prove
 (`!(G:A group) (top:A topology) (k0:A->bool) (T:A->bool)
   (nu:A measure_space) (d:A->bool).
        topological_group G top /\
        k0 subgroup_of G /\ compact_in top k0 /\ open_in top k0 /\
        T subgroup_of G /\ closed_in top T /\
        (!s t. s IN T /\ t IN T ==> group_mul G s t = group_mul G t s) /\
        haar_measure (subgroup_generated G T) (subtopology top T) nu /\
        compact_in top d
        ==> ?w:A->real.
              (!x. &0 <= w x) /\
              (!x. x IN topspace top
                   ==> ?u. open_in top u /\ x IN u /\
                           !y. y IN u ==> w y = w x) /\
              (?k. compact_in top k /\ !x. ~(x IN k) ==> w x = &0) /\
              (!x. (?t z. t IN T /\ z IN d /\ x = group_mul G t z)
                   ==> measure_real_integral nu (\t. w (group_mul G t x)) =
                       &1)`,
  MAP_EVERY X_GEN_TAC
   [`G:A group`; `top:A topology`; `k0:A->bool`; `h:A->bool`;
    `nu:A measure_space`; `d:A->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->bool) SUBSET group_carrier G /\ k0 SUBSET group_carrier G /\
    (d:A->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id G IN k0 /\ (!x. x IN k0 ==> group_inv G x IN k0) /\
    (!x y. x IN k0 /\ y IN k0 ==> group_mul G x y IN k0) /\
    (!x:A. x IN h ==> group_inv G x IN h)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `(k0:A->bool) subgroup_of G`) THEN
    MP_TAC(ASSUME `(h:A->bool) subgroup_of G`) THEN
    REWRITE_TAC[subgroup_of] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (nu:A measure_space) = (h:A->bool)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
     GEN_REWRITE_RULE I [haar_measure]) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [radon_measure]) THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `u = group_setmul G d (k0:A->bool)` THEN
  SUBGOAL_THEN
   `!y c. y IN group_carrier G /\ c IN k0
          ==> (group_mul G y c IN u <=> (y:A) IN u)`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `b:A`
      STRIP_ASSUME_TAC)) THEN
    (SUBGOAL_THEN `(x:A) IN group_carrier G /\ b IN group_carrier G /\
                   c IN group_carrier G` STRIP_ASSUME_TAC THENL
      [ASM SET_TAC[]; ALL_TAC]) THENL
     [MAP_EVERY EXISTS_TAC [`x:A`; `group_mul G b (group_inv G c):A`] THEN
      ASM_SIMP_TAC[GROUP_INV] THEN
      SUBGOAL_THEN
       `group_mul G x (group_mul G b (group_inv G c)) =
        group_mul G (group_mul G y c) (group_inv G (c:A))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV];
        SIMP_TAC[ASSUME `(y:A) IN group_carrier G`;
                 ASSUME `(c:A) IN group_carrier G`; GSYM GROUP_MUL_ASSOC;
                 GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_RID]];
      MAP_EVERY EXISTS_TAC [`x:A`; `group_mul G b c:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z c. z IN group_carrier G /\ c IN k0
          ==> measure_real_integral nu
               (\t. if group_mul G t (group_mul G z c) IN u
                    then &1 else &0) =
              measure_real_integral nu
               (\t. if group_mul G t (z:A) IN u then &1 else &0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
     `!(m:A measure_space) (f:A->real) g.
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> measure_real_integral m f = measure_real_integral m g`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:A) IN group_carrier G /\ c IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `open_in top (u:A->bool) /\ compact_in top u`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `u = UNIONS (IMAGE (\z. left_coset G z (k0:A->bool)) d)`
      SUBST1_TAC THENL
       [EXPAND_TAC "u" THEN
        REWRITE_TAC[left_coset; group_setmul; EXTENSION; IN_UNIONS;
                    EXISTS_IN_IMAGE; IN_ELIM_THM; IN_SING] THEN
        MESON_TAC[];
        MATCH_MP_TAC OPEN_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
        X_GEN_TAC `z:A` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`G:A group`; `top:A topology`; `z:A`; `k0:A->bool`]
          OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
        ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]]];
      SUBGOAL_THEN
       `u = IMAGE (\w:A#A. group_mul G (FST w) (SND w)) (d CROSS k0)`
      SUBST1_TAC THENL
       [EXPAND_TAC "u" THEN
        REWRITE_TAC[group_setmul; EXTENSION; IN_IMAGE; IN_CROSS;
                    EXISTS_PAIR_THM; IN_ELIM_THM; FST; SND] THEN MESON_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `prod_topology (top:A topology) top` THEN
      ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`;
                     `prod_topology (top:A topology) top`; `FST:A#A->A`;
                     `SND:A#A->A`] CONTINUOUS_MAP_GROUP_MUL) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; ETA_AX]];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = \z:A. if z IN u
            then inv(measure_real_integral nu
                      (\t. if group_mul G t z IN u then &1 else &0))
            else &0` THEN
  EXISTS_TAC `w:A->real` THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                 `nu:A measure_space`; `u:A->bool`; `u:A->bool`;
                 `w:A->real`] HAAR_SUBGROUP_TRANSLATE_UNIT_WEIGHT) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "w" THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `z:A`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `measure_real_integral nu
       (\t. (\y. if group_mul G y (z:A) IN u then &1 else &0)
            (group_mul G a t))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
       `!(m:A measure_space) (f:A->real) g.
          (!x. x IN measure_carrier m ==> f x = g x)
          ==> measure_real_integral m f = measure_real_integral m g`) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(t:A) IN group_carrier G /\ a IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC];
      MP_TAC(ISPECL [`subgroup_generated G (h:A->bool)`;
                     `nu:A measure_space`; `a:A`;
                     `\y. if group_mul G y (z:A) IN u then (&1:real) else &0`]
        LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
        ASM_SMT_TAC[haar_measure];
        REWRITE_TAC[SUBGROUP_GENERATED] THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXISTS_TAC `left_coset G x (k0:A->bool)` THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `x:A`; `k0:A->bool`]
        OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]];
      REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
      MAP_EVERY EXISTS_TAC [`x:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `y:A` THEN
      DISCH_THEN(X_CHOOSE_THEN `x':A` (X_CHOOSE_THEN `c:A`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "w" THEN ASM_SIMP_TAC[]];
    EXISTS_TAC `u:A->bool` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A` (X_CHOOSE_THEN `z:A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(t:A) IN group_carrier G /\ z IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `group_inv G t:A` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_LID] THEN
    EXPAND_TAC "u" THEN REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`z:A`; `group_id G:A`] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL_RINV; GROUP_MUL_LID]]);;

(* Helper OPEN_IN_SUBGROUP_RIGHT_SECTION_MEASURE_GT: for a Radon measure mh on
   a closed h, the points z where the right section of an open u inside a
   compact k has measure > t form an open set (lower semicontinuity). *)
let OPEN_IN_SUBGROUP_RIGHT_SECTION_MEASURE_GT = prove
 (`!(G:A group) (top:A topology) (h:A->bool) (mh:A measure_space)
  (k:A->bool) (u:A->bool) (t:real).
      topological_group G top /\ h SUBSET group_carrier G /\
      closed_in top h /\ radon_measure (subtopology top h) mh /\
      compact_in top k /\ open_in top u /\ u SUBSET k
      ==> open_in top
           {z | z IN topspace top /\
                t < measure_value mh {x | x IN h /\ group_mul G x z IN u}}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  GEN_REWRITE_TAC I [OPEN_IN_SUBOPEN] THEN
  X_GEN_TAC `z0:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z0:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`{x | x IN h /\ group_mul G x (z0:A) IN u}`; `t:real`] o
    el 5 o CONJUNCTS o GEN_REWRITE_RULE I [radon_measure]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC OPEN_IN_SUBGROUP_RIGHT_SECTION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `compact_in top (c:A->bool) /\ c SUBSET h` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[COMPACT_IN_SUBTOPOLOGY]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:A->bool) IN measure_finite mh` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `c:A->bool`; `z0:A`;
    `{p | p IN topspace(prod_topology top top) /\
          group_mul G (FST p) (SND p) IN (u:A->bool)}`]
    TUBE_LEMMA_LEFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_SING; IN_ELIM_THM;
                  TOPSPACE_PROD_TOPOLOGY; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`p:A`; `q:A`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->bool`
   (X_CHOOSE_THEN `v:A->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(v:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `v:A->bool`] OPEN_IN_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC `measure_value mh (c:A->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_VALUE_MONO THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_IMP_SETS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MEASURE_FINITE_SUBGROUP_RIGHT_SECTION THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `k:A->bool`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(x,z):A#A` o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[IN_CROSS; IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; FST; SND] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM SET_TAC[]]);;

(* Helper BOREL_MEASURABLE_MAP_REAL_LT: a real function is Borel measurable
   when all its strict sublevel sets are Borel. *)
let BOREL_MEASURABLE_MAP_REAL_LT = prove
 (`!(top:A topology) (f:A->real).
      (!a. borel_in top {x | x IN topspace top /\ f x < a})
      ==> borel_measurable_map (top,euclideanreal) f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN; TOPSPACE_EUCLIDEANREAL;
              IN_UNIV] THEN
  X_GEN_TAC `c:real->bool` THEN REWRITE_TAC[GSYM REAL_OPEN_IN; real_open] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `{x | x IN topspace top /\ (f:A->real) x IN c} =
    UNIONS (IMAGE (\p:real#real.
                     {x | x IN topspace top /\ f x < SND p} DIFF
                     {x | x IN topspace top /\ f x < FST p})
                  {p:real#real | p IN rational CROSS rational /\
                                 !y. FST p <= y /\ y < SND p ==> y IN c})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE; EXISTS_PAIR_THM;
                IN_CROSS; IN_ELIM_THM; IN_DIFF; FST; SND] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(f:A->real) x`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`(f:A->real) x - d / &2`; `d / &2`]
        RATIONAL_APPROXIMATION) THEN
      MP_TAC(ISPECL [`(f:A->real) x + d / &2`; `d / &2`]
        RATIONAL_APPROXIMATION) THEN
      ASM_REWRITE_TAC[REAL_HALF] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `q:real` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`q:real`; `r:real`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[IN];
        ASM_REWRITE_TAC[IN];
        X_GEN_TAC `y:real` THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`q:real`; `r:real`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_MESON_TAC[REAL_NOT_LT]];
    MATCH_MP_TAC BOREL_IN_UNIONS THEN CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_IMAGE THEN MATCH_MP_TAC COUNTABLE_RESTRICT THEN
      SIMP_TAC[COUNTABLE_CROSS; COUNTABLE_RATIONAL];
      REWRITE_TAC[FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC BOREL_IN_DIFF THEN ASM_REWRITE_TAC[]]]);;

(* Helper BOREL_MEASURABLE_HAAR_SUBGROUP_TRANSLATE_UNIT_WEIGHT: the unit weight
   of HAAR_SUBGROUP_TRANSLATE_UNIT_WEIGHT is Borel measurable. *)
let BOREL_MEASURABLE_HAAR_SUBGROUP_TRANSLATE_UNIT_WEIGHT = prove
 (`!(G:A group) (top:A topology) (h:A->bool) (nu:A measure_space)
    (u:A->bool) (k:A->bool).
      topological_group G top /\ h subgroup_of G /\ closed_in top h /\
      haar_measure (subgroup_generated G h) (subtopology top h) nu /\
      open_in top u /\ compact_in top k /\ u SUBSET k
      ==> borel_measurable_map (top,euclideanreal)
           (\z. if z IN u
                then inv(measure_real_integral nu
                          (\t. if group_mul G t z IN u then &1 else &0))
                else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `radon_measure (subtopology top (h:A->bool)) (nu:A measure_space)`
  ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (nu:A measure_space) = (h:A->bool)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [radon_measure]) THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier G
        ==> {t | t IN (h:A->bool) /\ group_mul G t z IN u} IN
            measure_finite nu /\
            measure_real_integral nu
             (\t. if group_mul G t z IN u then &1 else &0) =
            measure_value nu
              {t | t IN (h:A->bool) /\ group_mul G t (z:A) IN u}`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_SUBGROUP_RIGHT_SECTION THEN
      MAP_EVERY EXISTS_TAC [`top:A topology`; `k:A->bool`] THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`nu:A measure_space`;
                     `\t. group_mul G t (z:A) IN u`; `(&1:real)`]
        MEASURE_REAL_INTEGRAL_CMUL_INDICATOR) THEN
      ASM_REWRITE_TAC[REAL_MUL_LID] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN topspace top ==> z IN group_carrier G`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_THEN `topspace top = group_carrier (G:A group)` (K ALL_TAC) THEN
  MATCH_MP_TAC BOREL_MEASURABLE_MAP_EQ THEN
  EXISTS_TAC `\z:A. if z IN u
                    then inv(measure_value nu
                              {t | t IN (h:A->bool) /\ group_mul G t z IN u})
                    else &0` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:A->real.
      (!z. &0 <= f z) /\
      (!t. open_in top {z | z IN topspace top /\ t < f z})
      ==> borel_measurable_map (top,euclideanreal)
           (\z. if z IN u then inv(f z) else &0)`
  MP_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_LT THEN
    X_GEN_TAC `a:real` THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `&0 < (a:real)` THENL
     [SUBGOAL_THEN
       `{x | x IN topspace top /\
             (if x IN u then inv((f:A->real) x) else &0) < a} =
        (topspace top DIFF u) UNION
        (u DIFF {z | z IN topspace top /\ &0 < f z}) UNION
        (u INTER {z | z IN topspace top /\ inv a < f z})`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION; IN_DIFF; IN_INTER] THEN
        X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN u` THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(x:A) IN topspace top` ASSUME_TAC THENL
         [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ASM_REWRITE_TAC[]] THEN
        ASM_CASES_TAC `(f:A->real) x = &0` THEN
        ASM_REWRITE_TAC[REAL_INV_0; REAL_LT_REFL] THEN
        SUBGOAL_THEN `&0 < (f:A->real) x` ASSUME_TAC THENL
         [ASM_SMT_TAC[REAL_LT_LE]; ASM_REWRITE_TAC[]] THEN
        EQ_TAC THEN DISCH_TAC THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
        MATCH_MP_TAC REAL_LT_INV2 THEN ASM_SIMP_TAC[REAL_LT_INV];
        REPEAT((MATCH_MP_TAC BOREL_IN_UNION ORELSE
                MATCH_MP_TAC BOREL_IN_DIFF ORELSE
                MATCH_MP_TAC BOREL_IN_INTER) THEN CONJ_TAC) THEN
        MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
        ASM_REWRITE_TAC[OPEN_IN_TOPSPACE]];
      SUBGOAL_THEN
       `{x | x IN topspace top /\
             (if x IN u then inv((f:A->real) x) else &0) < a} = {}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
        X_GEN_TAC `x:A` THEN
        MATCH_MP_TAC(TAUT `~q ==> ~(p /\ q)`) THEN
        REWRITE_TAC[REAL_NOT_LT] THEN
        COND_CASES_TAC THENL
         [TRANS_TAC REAL_LE_TRANS `(&0:real)` THEN
          ASM_SIMP_TAC[REAL_LE_INV] THEN
          ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        REWRITE_TAC[BOREL_IN_EMPTY]]];
    DISCH_THEN(MP_TAC o SPEC
     `\z:A. measure_value nu
            {t | t IN (h:A->bool) /\ group_mul G t z IN u}`) THEN
    REWRITE_TAC[MEASURE_VALUE_POS] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `s:real` THEN
    MATCH_MP_TAC OPEN_IN_SUBGROUP_RIGHT_SECTION_MEASURE_GT THEN
    EXISTS_TAC `k:A->bool` THEN ASM_REWRITE_TAC[]]);;

let EXISTS_HAS_COMPACT_SUPPORT_INTEGRAL_SUBGROUP_TRANSLATE_EQ_ONE_OF_SUBSET_MUL =
  prove
   (`!(G:A group) (top:A topology) (T:A->bool) (nu:A measure_space)
     (c:A->bool) (e:A->bool).
          topological_group G top /\ locally_compact_space top /\
          hausdorff_space top /\ second_countable top /\
          T subgroup_of G /\ closed_in top T /\
          haar_measure (subgroup_generated G T) (subtopology top T) nu /\
          right_invariant_measure (subgroup_generated G T) nu /\
          compact_in top c /\ e SUBSET group_setmul G T c
          ==> ?w:A->real.
                (!x. &0 <= w x) /\
                borel_measurable_map (top,euclideanreal) w /\
                (?k. compact_in top k /\ !x. ~(x IN k) ==> w x = &0) /\
                (!x. x IN e
                     ==> measure_real_integral nu (\t. w (group_mul G t x)) =
                         &1)`,
    MAP_EVERY X_GEN_TAC
     [`G:A group`; `top:A topology`; `h:A->bool`; `nu:A measure_space`;
      `c:A->bool`; `e:A->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->bool) SUBSET group_carrier G /\ (c:A->bool) SUBSET group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of; COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
    MP_TAC(ISPEC `top:A topology`
      LOCALLY_COMPACT_SPACE_COMPACT_CLOSED_COMPACT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `c:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool` (X_CHOOSE_THEN `k:A->bool`
      STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC
     `w = \z:A. if z IN u
              then inv(measure_real_integral nu
                        (\t. if group_mul G t z IN u then &1 else &0))
              else &0` THEN
    EXISTS_TAC `w:A->real` THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                   `nu:A measure_space`; `u:A->bool`; `k:A->bool`;
                   `w:A->real`] HAAR_SUBGROUP_TRANSLATE_UNIT_WEIGHT) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "w" THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `z:A`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `nu:A measure_space`;
                     `\y:A. if y IN u then (&1:real) else &0`; `a:A`; `z:A`]
        RIGHT_INVARIANT_MEASURE_REAL_INTEGRAL_SHIFT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
      STRIP_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      EXPAND_TAC "w" THEN
      MATCH_MP_TAC BOREL_MEASURABLE_HAAR_SUBGROUP_TRANSLATE_UNIT_WEIGHT THEN
      MAP_EVERY EXISTS_TAC [`h:A->bool`; `k:A->bool`] THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `k:A->bool` THEN ASM_SMT_TAC[SUBSET];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN group_setmul G h c` MP_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `t0:A` (X_CHOOSE_THEN `c0:A`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(t0:A) IN group_carrier G /\ c0 IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `group_inv G t0:A` THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_LID] THEN
      ASM_SMT_TAC[SUBSET; subgroup_of]]);;

(* CONTINUOUS_MAP_INTEGRAL_SUBGROUP_TRANSLATE (a helper shared by
   EXISTS_CONTINUOUS_INTEGRAL_SUBGROUP_MUL_EQ_ONE_OF_INV_INVARIANT and
   EXISTS_CONTINUOUS_INTEGRAL_SUBGROUP_MUL_EQ_ONE). For a closed subgroup T
   with a Haar measure nu and a continuous phi of compact support, the map x
   |-> integral over T of phi(t x) is continuous (uniform continuity of phi on
   a compact neighbourhood, bounded integrands). *)
let CONTINUOUS_MAP_INTEGRAL_SUBGROUP_TRANSLATE =
  let unif_right = prove
   (`!(G:A group) top (ff:A->real) kt x0 e.
       topological_group G top /\ continuous_map (top,euclideanreal) ff /\
       compact_in top kt /\ x0 IN topspace top /\ &0 < e
       ==> ?u. open_in top u /\ x0 IN u /\
               !x t. x IN u /\ t IN kt
                     ==> abs(ff(group_mul G t x) - ff(group_mul G t x0)) < e`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `continuous_map (prod_topology (top:A topology) top,top)
        (\z:A#A. group_mul (G:A group) (FST z) (SND z)) /\
      continuous_map (prod_topology (top:A topology) top,top)
        (\z:A#A. group_mul (G:A group) (FST z) (x0:A))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_FST;
                      CONTINUOUS_MAP_SND; ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (prod_topology (top:A topology) top,euclideanreal)
        ((ff:A->real) o (\z:A#A. group_mul (G:A group) (FST z) (SND z))) /\
      continuous_map (prod_topology (top:A topology) top,euclideanreal)
        ((ff:A->real) o (\z:A#A. group_mul (G:A group) (FST z) (x0:A)))`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[o_DEF] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (prod_topology (top:A topology) top,euclideanreal)
        (\z:A#A. abs((ff:A->real)(group_mul (G:A group) (FST z) (SND z)) -
                     ff(group_mul G (FST z) (x0:A))))`
    MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LT] THEN
      DISCH_THEN(MP_TAC o SPEC `e:real` o CONJUNCT2) THEN DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`top:A topology`; `top:A topology`; `kt:A->bool`; `x0:A`;
      `{z:A#A | z IN topspace(prod_topology (top:A topology) top) /\
                abs((ff:A->real)(group_mul (G:A group) (FST z) (SND z)) -
                    ff(group_mul G (FST z) (x0:A))) < e}`]
     TUBE_LEMMA_LEFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_SING; IN_ELIM_THM;
                  TOPSPACE_PROD_TOPOLOGY; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_ABS_0] THEN
      ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET];
      DISCH_THEN(X_CHOOSE_THEN `u:A->bool`
       (X_CHOOSE_THEN `v:A->bool` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `t:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(t:A) IN u` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(t:A,x:A)` o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[IN_CROSS; IN_ELIM_THM; FST; SND] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]]) in
  let cont_meas = prove
   (`!(top:A topology) (m:A measure_space) (g:A->real).
       radon_measure top m /\ continuous_map (top,euclideanreal) g
       ==> measure_measurable m (lift o g)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
    X_GEN_TAC `a:real` THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure])
      THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LT]) THEN
    REWRITE_TAC[real_gt] THEN DISCH_THEN(MP_TAC o SPEC `a:real`) THEN
    REWRITE_TAC[]) in
  let bdd_int = prove
   (`!(m:A measure_space) (g:A->real) kt B.
       kt IN measure_finite m /\ kt SUBSET measure_carrier m /\
       measure_measurable m (lift o g) /\
       (!x. x IN measure_carrier m ==> abs(g x) <= B) /\
       (!x. x IN measure_carrier m /\ ~(x IN kt) ==> g x = &0)
       ==> measure_real_integrable m g /\
           abs(measure_real_integral m g) <= B * measure_value m kt`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`; `\x:A. x IN kt`; `B:real`]
      MEASURE_REAL_INTEGRAL_CMUL_INDICATOR)) THEN
    MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`; `\x:A. x IN kt`; `--B:real`]
      MEASURE_REAL_INTEGRAL_CMUL_INDICATOR)) THEN
    SUBGOAL_THEN `{x:A | x IN measure_carrier m /\ x IN kt} = kt`
    SUBST1_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
    STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_real_integrable (m:A measure_space) g` ASSUME_TAC
      THENL
     [ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN ASM_REWRITE_TAC[]
       THEN
      MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((g:A->real) x)`;
                     `\x:A. B * (if x IN kt then &1 else &0)`]
        MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS; REAL_ABS_POS] THEN
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_ABS_0; REAL_LE_REFL];
        SIMP_TAC[]];
      ASM_REWRITE_TAC[REAL_ABS_BOUNDS]] THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `measure_real_integral m (\x:A. --B * (if x IN kt then &1 else &0))` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC];
      TRANS_TAC REAL_LE_TRANS
       `measure_real_integral m (\x:A. B * (if x IN kt then &1 else &0))` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]] THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    BETA_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_LE_REFL] THEN
    ASM_SMT_TAC[REAL_ABS_BOUNDS]) in
  prove
   (`!(G:A group) (top:A topology) (T:A->bool) (nu:A measure_space)
      (f:A->real) (k:A->bool).
        topological_group G top /\ locally_compact_space top /\
        hausdorff_space top /\
        T subgroup_of G /\ closed_in top T /\
        haar_measure (subgroup_generated G T) (subtopology top T) nu /\
        continuous_map (top,euclideanreal) f /\
        compact_in top k /\ (!x. ~(x IN k) ==> f x = &0)
        ==> continuous_map (top,euclideanreal)
             (\x. measure_real_integral nu (\t. f (group_mul G t x)))`,
    MAP_EVERY X_GEN_TAC
     [`G:A group`; `top:A topology`; `h:A->bool`; `nu:A measure_space`;
      `ff:A->real`; `k:A->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `radon_measure (subtopology top h) (nu:A measure_space) /\
      measure_carrier nu = (h:A->bool)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure]) THEN
      ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?B. &0 < B /\ !x. abs((ff:A->real) x) <= B`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`top:A topology`; `euclideanreal`; `ff:A->real`;
                     `k:A->bool`] IMAGE_COMPACT_IN) THEN
      ASM_REWRITE_TAC[GSYM real_compact_def] THEN
      DISCH_THEN(MP_TAC o MATCH_MP REAL_COMPACT_IMP_BOUNDED) THEN
      REWRITE_TAC[REAL_BOUNDED_POS; FORALL_IN_IMAGE] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN k` THEN ASM_SIMP_TAC[REAL_ABS_0] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM MTOPOLOGY_REAL_EUCLIDEAN_METRIC] THEN
    REWRITE_TAC[CONTINUOUS_MAP_TO_METRIC; MBALL_REAL_INTERVAL;
                IN_REAL_INTERVAL] THEN
    X_GEN_TAC `x0:A` THEN DISCH_TAC THEN X_GEN_TAC `eps:real` THEN DISCH_TAC
      THEN
    FIRST_ASSUM(MP_TAC o SPEC `x0:A` o
      GEN_REWRITE_RULE I [locally_compact_space]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u0:A->bool`
     (X_CHOOSE_THEN `V:A->bool` STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC
     `kt = (h:A->bool) INTER
           IMAGE (\z:A#A. group_mul (G:A group) (FST z) (group_inv G (SND z)))
                 (k CROSS V)` THEN
    SUBGOAL_THEN `compact_in top (kt:A->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "kt" THEN MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `prod_topology (top:A topology) top` THEN
      ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; ETA_AX] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_SND; ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN `(kt:A->bool) SUBSET h` ASSUME_TAC THENL
     [EXPAND_TAC "kt" THEN SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(kt:A->bool) IN measure_finite nu` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
        CONJUNCT2 o GEN_REWRITE_RULE I [radon_measure]) THEN
      ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x t. x IN V /\ t IN h /\ ~(t IN kt)
            ==> (ff:A->real)(group_mul (G:A group) t x) = &0`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:A`; `t:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(t:A) IN group_carrier G /\ (x:A) IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET; COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
      ASM_CASES_TAC `group_mul (G:A group) t x IN k` THENL
       [ALL_TAC; ASM_SMT_TAC[]] THEN
      SUBGOAL_THEN `(t:A) IN kt` MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      EXPAND_TAC "kt" THEN
      REWRITE_TAC[IN_INTER; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`group_mul (G:A group) t x`; `x:A`] THEN
      ASM_SIMP_TAC[FST; SND; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN V
          ==> measure_real_integrable nu
                (\t. (ff:A->real)(group_mul (G:A group) t y))`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:A) IN topspace top` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET; COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
      MP_TAC(ISPECL [`nu:A measure_space`;
                     `\t. (ff:A->real)(group_mul (G:A group) t y)`;
                     `kt:A->bool`; `B:real`] bdd_int) THEN
      ASM_SIMP_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      TRY(CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]]) THEN
      MATCH_MP_TAC cont_meas THEN
      EXISTS_TAC `subtopology top (h:A->bool)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      SUBGOAL_THEN
       `(\t. (ff:A->real)(group_mul (G:A group) t y)) =
        ff o (\t. group_mul G t y)` SUBST1_TAC THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < measure_value (nu:A measure_space) kt + &1`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`nu:A measure_space`; `kt:A->bool`] MEASURE_VALUE_POS) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `ff:A->real`; `kt:A->bool`;
                   `x0:A`; `eps / (measure_value (nu:A measure_space) kt + &1)`]
      unif_right) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u INTER u0:A->bool` THEN
    ASM_SIMP_TAC[OPEN_IN_INTER; IN_INTER] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN V /\ (x0:A) IN V` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`nu:A measure_space`;
                   `\t. (ff:A->real)(group_mul (G:A group) t x)`;
                   `\t. (ff:A->real)(group_mul (G:A group) t x0)`]
      MEASURE_REAL_INTEGRAL_SUB) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`nu:A measure_space`;
                   `\t. (ff:A->real)(group_mul (G:A group) t x) -
                        ff(group_mul G t x0)`;
                   `kt:A->bool`;
                   `eps / (measure_value (nu:A measure_space) kt + &1)`]
      bdd_int) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE THEN
        MP_TAC(ISPECL [`nu:A measure_space`;
                       `\t. (ff:A->real)(group_mul (G:A group) t x)`;
                       `\t. (ff:A->real)(group_mul (G:A group) t x0)`]
          MEASURE_REAL_INTEGRAL_SUB) THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `t:A` THEN DISCH_TAC THEN
        ASM_CASES_TAC `(t:A) IN kt` THEN ASM_SIMP_TAC[] THENL
         [MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[];
          ASM_SIMP_TAC[REAL_SUB_REFL; REAL_ABS_0; REAL_LT_IMP_LE;
                       REAL_LT_DIV]];
        ASM_SIMP_TAC[REAL_SUB_REFL]];
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC(REAL_ARITH
     `d < e ==> abs(a - b) <= d ==> b - e < a /\ a < b + e`) THEN
    TRANS_TAC REAL_LTE_TRANS
     `eps / (measure_value (nu:A measure_space) kt + &1) *
      (measure_value nu kt + &1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
      REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_LE_REFL]]);;

(* EXISTS_CONTINUOUS_INTEGRAL_SUBGROUP_MUL_EQ_ONE_OF_SHIFT_INVARIANT (the
   common core of
   EXISTS_CONTINUOUS_INTEGRAL_SUBGROUP_MUL_EQ_ONE_OF_INV_INVARIANT and
   EXISTS_CONTINUOUS_INTEGRAL_SUBGROUP_MUL_EQ_ONE). If the integrals of nu are
   invariant under right translation by T, then for a compact d there is a
   continuous nonnegative w of compact support whose integral over T of w(t x)
   is 1 for every x IN T d: w = phi / max Phi m, with phi an Urysohn bump on d,
   Phi(x) its integral over T of phi(t x) (T-invariant, continuous, > 0 on d)
   and m = min Phi on d. *)
let EXISTS_CONTINUOUS_INTEGRAL_SUBGROUP_MUL_EQ_ONE_OF_SHIFT_INVARIANT =
  let urysohn = prove
   (`!(top:A topology) (d:A->bool).
       locally_compact_space top /\ hausdorff_space top /\ compact_in top d
       ==> ?f. continuous_map (top,euclideanreal) f /\ (!x. &0 <= f x) /\
               (?k. compact_in top k /\ !x. ~(x IN k) ==> f x = &0) /\
               (!x. x IN d ==> f x = &1)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `top:A topology`
      LOCALLY_COMPACT_SPACE_COMPACT_CLOSED_COMPACT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `d:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool`
     (X_CHOOSE_THEN `l:A->bool` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`top:A topology`; `d:A->bool`;
                   `topspace top DIFF u:A->bool`; `&0`; `&1`]
      URYSOHN_COMPLETELY_REGULAR_COMPACT_CLOSED) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_POS;
       LOCALLY_COMPACT_REGULAR_IMP_COMPLETELY_REGULAR_SPACE;
                   CLOSED_IN_DIFF; CLOSED_IN_TOPSPACE] THEN
      ASM SET_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `f:A->real` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `\x:A. if x IN topspace top then (f:A->real) x else &0` THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [CONTINUOUS_MAP_IN_SUBTOPOLOGY]) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `f:A->real` THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:A` THEN BETA_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_LE_REFL] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL])
        THEN
      ASM_SIMP_TAC[];
      EXISTS_TAC `l:A->bool` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `(x:A) IN topspace top` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET]; ASM_SIMP_TAC[]]]) in
  let cont_meas = prove
   (`!(top:A topology) (m:A measure_space) (g:A->real).
       radon_measure top m /\ continuous_map (top,euclideanreal) g
       ==> measure_measurable m (lift o g)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
    X_GEN_TAC `a:real` THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure])
      THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LT]) THEN
    REWRITE_TAC[real_gt] THEN DISCH_THEN(MP_TAC o SPEC `a:real`) THEN
    REWRITE_TAC[]) in
  let bdd_int = prove
   (`!(m:A measure_space) (g:A->real) kt B.
       kt IN measure_finite m /\ kt SUBSET measure_carrier m /\
       measure_measurable m (lift o g) /\
       (!x. x IN measure_carrier m ==> abs(g x) <= B) /\
       (!x. x IN measure_carrier m /\ ~(x IN kt) ==> g x = &0)
       ==> measure_real_integrable m g /\
           abs(measure_real_integral m g) <= B * measure_value m kt`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`; `\x:A. x IN kt`; `B:real`]
      MEASURE_REAL_INTEGRAL_CMUL_INDICATOR)) THEN
    MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`; `\x:A. x IN kt`; `--B:real`]
      MEASURE_REAL_INTEGRAL_CMUL_INDICATOR)) THEN
    SUBGOAL_THEN `{x:A | x IN measure_carrier m /\ x IN kt} = kt`
    SUBST1_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
    STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_real_integrable (m:A measure_space) g` ASSUME_TAC
      THENL
     [ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN ASM_REWRITE_TAC[]
       THEN
      MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((g:A->real) x)`;
                     `\x:A. B * (if x IN kt then &1 else &0)`]
        MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS; REAL_ABS_POS] THEN
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_ABS_0; REAL_LE_REFL];
        SIMP_TAC[]];
      ASM_REWRITE_TAC[REAL_ABS_BOUNDS]] THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `measure_real_integral m (\x:A. --B * (if x IN kt then &1 else &0))` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC];
      TRANS_TAC REAL_LE_TRANS
       `measure_real_integral m (\x:A. B * (if x IN kt then &1 else &0))` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]] THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    BETA_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_LE_REFL] THEN
    ASM_SMT_TAC[REAL_ABS_BOUNDS]) in
  let transl_int = prove
   (`!(G:A group) top h (nu:A measure_space) (ff:A->real) k x.
       topological_group G top /\ h subgroup_of G /\ closed_in top h /\
       haar_measure (subgroup_generated G h) (subtopology top h) nu /\
       continuous_map (top,euclideanreal) ff /\
       compact_in top k /\ (!x. ~(x IN k) ==> ff x = &0) /\
       x IN topspace top
       ==> measure_real_integrable nu (\t. ff(group_mul G t x))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `radon_measure (subtopology top h) (nu:A measure_space) /\
      measure_carrier nu = (h:A->bool)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure]) THEN
      ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?B. &0 < B /\ !x. abs((ff:A->real) x) <= B`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`top:A topology`; `euclideanreal`; `ff:A->real`;
                     `k:A->bool`] IMAGE_COMPACT_IN) THEN
      ASM_REWRITE_TAC[GSYM real_compact_def] THEN
      DISCH_THEN(MP_TAC o MATCH_MP REAL_COMPACT_IMP_BOUNDED) THEN
      REWRITE_TAC[REAL_BOUNDED_POS; FORALL_IN_IMAGE] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN
      ASM_CASES_TAC `(y:A) IN k` THEN ASM_SIMP_TAC[REAL_ABS_0] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ABBREV_TAC
     `kt = (h:A->bool) INTER
           IMAGE (\y. group_mul (G:A group) y (group_inv G x)) k` THEN
    SUBGOAL_THEN `compact_in top (kt:A->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "kt" THEN MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `(kt:A->bool) SUBSET h` ASSUME_TAC THENL
     [EXPAND_TAC "kt" THEN SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(kt:A->bool) IN measure_finite nu` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
        CONJUNCT2 o GEN_REWRITE_RULE I [radon_measure]) THEN
      ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`nu:A measure_space`;
                   `\t. (ff:A->real)(group_mul (G:A group) t x)`;
                   `kt:A->bool`; `B:real`] bdd_int) THEN
    ASM_SIMP_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC cont_meas THEN
      EXISTS_TAC `subtopology top (h:A->bool)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      SUBGOAL_THEN
       `(\t. (ff:A->real)(group_mul (G:A group) t x)) =
        ff o (\t. group_mul G t x)` SUBST1_TAC THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
      ALL_TAC] THEN
    X_GEN_TAC `t:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:A) IN group_carrier G /\ (x:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `group_mul (G:A group) t x IN k` THENL
     [ALL_TAC; ASM_MESON_TAC[]] THEN
    SUBGOAL_THEN `(t:A) IN kt` MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    EXPAND_TAC "kt" THEN REWRITE_TAC[IN_INTER; IN_IMAGE] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `group_mul (G:A group) t x` THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID]) in
  let int_pos = prove
   (`!(m:A measure_space) (g:A->real) u c.
       measure_real_integrable m g /\
       (!x. x IN measure_carrier m ==> &0 <= g x) /\
       u IN measure_finite m /\ u SUBSET measure_carrier m /\
       ~measure_null m u /\ &0 < c /\ (!x. x IN u ==> c <= g x)
       ==> &0 < measure_real_integral m g`,
    REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`; `\x:A. x IN u`; `c:real`]
      MEASURE_REAL_INTEGRAL_CMUL_INDICATOR)) THEN
    SUBGOAL_THEN `{x:A | x IN measure_carrier m /\ x IN u} = u`
    SUBST1_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 < measure_value (m:A measure_space) u` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `u:A->bool`] MEASURE_VALUE_POS) THEN
      UNDISCH_TAC `~measure_null (m:A measure_space) u` THEN
      ASM_REWRITE_TAC[measure_null] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LTE_TRANS `c * measure_value (m:A measure_space) u` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    BETA_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_RID; REAL_MUL_RZERO]) in
  let phi_pos = prove
   (`!(G:A group) top h (nu:A measure_space) (ff:A->real) k z.
       topological_group G top /\ h subgroup_of G /\ closed_in top h /\
       haar_measure (subgroup_generated G h) (subtopology top h) nu /\
       continuous_map (top,euclideanreal) ff /\ (!x. &0 <= ff x) /\
       compact_in top k /\ (!x. ~(x IN k) ==> ff x = &0) /\
       z IN topspace top /\ &0 < ff z
       ==> &0 < measure_real_integral nu (\t. ff(group_mul G t z))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `radon_measure (subtopology top h) (nu:A measure_space) /\
      measure_carrier nu = (h:A->bool)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure]) THEN
      ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (subtopology top h,euclideanreal)
        (\t. (ff:A->real)(group_mul (G:A group) t z))` ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      SUBGOAL_THEN
       `(\t. (ff:A->real)(group_mul (G:A group) t z)) =
        ff o (\t. group_mul G t z)` SUBST1_TAC THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
      ALL_TAC] THEN
    ABBREV_TAC
     `u = {t:A | t IN h /\ ff(z:A) / &2 < ff(group_mul (G:A group) t z)}` THEN
    SUBGOAL_THEN `open_in (subtopology top h) (u:A->bool)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `ff(z:A) / &2` o CONJUNCT1 o
        GEN_REWRITE_RULE I [CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LT]) THEN
      REWRITE_TAC[real_gt] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      EXPAND_TAC "u" THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; EXTENSION; IN_ELIM_THM; IN_INTER] THEN
      BETA_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(u:A->bool = {})` ASSUME_TAC THENL
     [SUBGOAL_THEN `group_id (G:A group) IN u` MP_TAC THENL
       [ALL_TAC; SET_TAC[]] THEN
      EXPAND_TAC "u" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[subgroup_of];
        ASM_SIMP_TAC[GROUP_MUL_LID] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ABBREV_TAC
     `kt = (h:A->bool) INTER
           IMAGE (\y. group_mul (G:A group) y (group_inv G z)) k` THEN
    SUBGOAL_THEN `compact_in top (kt:A->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "kt" THEN MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `(kt:A->bool) IN measure_finite nu` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
        CONJUNCT2 o GEN_REWRITE_RULE I [radon_measure]) THEN
      ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN EXPAND_TAC "kt" THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:A->bool) SUBSET kt` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN EXPAND_TAC "kt" THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INTER; IN_IMAGE] THEN
      X_GEN_TAC `t:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `group_mul (G:A group) t z` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_RID];
        ASM_CASES_TAC `group_mul (G:A group) t z IN k` THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `ff(z:A) / &2 < ff(group_mul (G:A group) t z)` THEN
        ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:A->bool) IN measure_sets nu` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [radon_measure]) THEN
      MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:A->bool) IN measure_finite nu` ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `kt:A->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~measure_null nu (u:A->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[HAAR_MEASURE_OPEN_POS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(u:A->bool) SUBSET h /\
      !t. t IN u ==> ff(z:A) / &2 <= ff(group_mul (G:A group) t z)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN SIMP_TAC[SUBSET; IN_ELIM_THM; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable nu (\t. (ff:A->real)(group_mul (G:A group) t z))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                     `nu:A measure_space`; `ff:A->real`; `k:A->bool`; `z:A`]
        transl_int) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC int_pos THEN
    MAP_EVERY EXISTS_TAC [`u:A->bool`; `ff(z:A) / &2`] THEN
    ASM_SIMP_TAC[REAL_HALF]) in
  let int_eq_on = prove
   (`!m (f:A->real) g.
       (!x. x IN measure_carrier m ==> f x = g x)
       ==> measure_real_integral m f = measure_real_integral m g`,
    MESON_TAC[MEASURE_REAL_INTEGRAL_EQ_ON]) in
  prove
 (`!(G:A group) (top:A topology) (T:A->bool) (nu:A measure_space)
    (d:A->bool).
      topological_group G top /\ locally_compact_space top /\
      hausdorff_space top /\
      T subgroup_of G /\ closed_in top T /\
      haar_measure (subgroup_generated G T) (subtopology top T) nu /\
      (!f s. s IN T
             ==> measure_real_integral nu (\t. f (group_mul G t s)) =
                 measure_real_integral nu f) /\
      compact_in top d
      ==> ?w:A->real.
            continuous_map (top,euclideanreal) w /\
            (!x. &0 <= w x) /\
            (?k. compact_in top k /\ !x. ~(x IN k) ==> w x = &0) /\
            (!x. (?t z. t IN T /\ z IN d /\ x = group_mul G t z)
                 ==> measure_real_integral nu (\t. w (group_mul G t x)) =
                     &1)`,
  MAP_EVERY X_GEN_TAC [`G:A group`; `top:A topology`; `h:A->bool`;
                       `nu:A measure_space`; `d:A->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `(d:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (nu:A measure_space) = h` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `d:A->bool`] urysohn) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ff:A->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `continuous_map (top,euclideanreal)
     (\x. measure_real_integral nu (\t. (ff:A->real)(group_mul G t x)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                   `nu:A measure_space`; `ff:A->real`; `k:A->bool`]
                  CONTINUOUS_MAP_INTEGRAL_SUBGROUP_TRANSLATE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s x. s IN h /\ x IN group_carrier G
          ==> measure_real_integral nu
               (\t. (ff:A->real)(group_mul G t (group_mul G s x))) =
              measure_real_integral nu (\t. ff(group_mul G t x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `measure_real_integral nu
       (\t. (\y. (ff:A->real)(group_mul G y x)) (group_mul G t s))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC int_eq_on THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      AP_TERM_TAC THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM SET_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`\y. (ff:A->real)(group_mul G y x)`; `s:A`]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o SPECL [`f:A->real`; `s:A`]) THEN
  SUBGOAL_THEN
   `?m. &0 < m /\
        !z. z IN d
            ==> m <= measure_real_integral nu
                      (\t. (ff:A->real)(group_mul G t z))`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `d:A->bool = {}` THENL
     [EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPEC
     `IMAGE (\x. measure_real_integral nu (\t. (ff:A->real)(group_mul G t x)))
            d` REAL_COMPACT_ATTAINS_INF) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; real_compact_def] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_IN_IMAGE; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(z0:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC
     `measure_real_integral nu (\t. (ff:A->real)(group_mul G t z0))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                   `nu:A measure_space`; `ff:A->real`; `k:A->bool`; `z0:A`]
                  phi_pos) THEN
    ASM_SIMP_TAC[REAL_LT_01];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x. (ff:A->real) x /
        max (measure_real_integral nu (\t. ff(group_mul G t x))) m` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV];
      REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC];
    GEN_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    EXISTS_TAC `k:A->bool` THEN ASM_SIMP_TAC[real_div; REAL_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `t0:A`; `z:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `(t0:A) IN group_carrier G /\ (z:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `m <= measure_real_integral nu (\t. (ff:A->real)(group_mul G t z))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `max (measure_real_integral nu (\t. (ff:A->real)(group_mul G t z))) m =
    measure_real_integral nu (\t. ff(group_mul G t z))`
  ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `measure_real_integral nu
     (\t. inv(measure_real_integral nu (\t. ff(group_mul G t z))) *
          (ff:A->real)(group_mul G t (group_mul G t0 z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC int_eq_on THEN ASM_SIMP_TAC[GROUP_MUL] THEN
    REWRITE_TAC[real_div; REAL_MUL_AC];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`nu:A measure_space`;
    `\t. (ff:A->real)(group_mul G t (group_mul G t0 z))`;
    `inv(measure_real_integral nu (\t. (ff:A->real)(group_mul G t z)))`]
   MEASURE_REAL_INTEGRAL_LMUL)) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                   `nu:A measure_space`; `ff:A->real`; `k:A->bool`;
                   `group_mul G t0 (z:A)`] transl_int) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REAL_ARITH_TAC);;

(* EXISTS_CONTINUOUS_COMPACT_SUPPORT_INTEGRAL_COMP_MUL_EQ_ONE. If nu is a right
   invariant Haar measure on the closed subgroup T of a locally compact
   Hausdorff topological group G and d is compact, some continuous nonnegative
   w of compact support has integral over T of w(t a z) equal to 1 for all a IN
   T and z IN d (the shift invariant form above, with the shift hypothesis from
   right invariance). *)
let EXISTS_CONTINUOUS_COMPACT_SUPPORT_INTEGRAL_COMP_MUL_EQ_ONE = prove
 (`!(G:A group) (top:A topology) (T:A->bool) (nu:A measure_space)
    (d:A->bool).
         topological_group G top /\ locally_compact_space top /\
         hausdorff_space top /\
         T subgroup_of G /\ closed_in top T /\
         haar_measure (subgroup_generated G T) (subtopology top T) nu /\
         right_invariant_measure (subgroup_generated G T) nu /\
         compact_in top d
         ==> ?w:A->real.
               continuous_map (top,euclideanreal) w /\
               (?k. compact_in top k /\ !x. ~(x IN k) ==> w x = &0) /\
               (!x. &0 <= w x) /\
               (!a z. a IN T /\ z IN d
                      ==> measure_real_integral nu
                           (\t. w (group_mul G t (group_mul G a z))) =
                          &1)`,
  MAP_EVERY X_GEN_TAC [`G:A group`; `top:A topology`; `h:A->bool`;
                       `nu:A measure_space`; `d:A->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `h:A->bool`;
                 `nu:A measure_space`; `d:A->bool`]
    EXISTS_CONTINUOUS_INTEGRAL_SUBGROUP_MUL_EQ_ONE_OF_SHIFT_INVARIANT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`f:A->real`; `s:A`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated G (h:A->bool)`; `nu:A measure_space`;
                   `s:A`; `f:A->real`]
      RIGHT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:A->real` THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    EXISTS_TAC `k:A->bool` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `z:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `z:A`] THEN ASM_REWRITE_TAC[]]);;

(* MEASURE_SUBGROUP_EQ_REL_INDEX_MUL_OF_LEFT_INVARIANT. For a left invariant
   measure m on G and subgroups h SUBSET k with h measurable and finitely many
   left cosets of h in k, k is measurable, of finite measure iff h is, and then
   its measure is the number of those cosets (the relative index) times the
   measure of h. *)
let MEASURE_SUBGROUP_EQ_REL_INDEX_MUL_OF_LEFT_INVARIANT = prove
 (`!(G:A group) (m:A measure_space) (h:A->bool) (k:A->bool).
         left_invariant_measure G m /\
         h subgroup_of G /\ k subgroup_of G /\ h SUBSET k /\
         h IN measure_sets m /\
         FINITE {left_coset G x h |x| x IN k}
         ==> k IN measure_sets m /\
             (k IN measure_finite m <=> h IN measure_finite m) /\
             (h IN measure_finite m
              ==> measure_value m k =
                  &(CARD {left_coset G x h |x| x IN k}) * measure_value m h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G /\
                (k:A->bool) SUBSET group_carrier G` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN k ==> left_coset G x h SUBSET k` ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[left_coset; group_setmul; SUBSET; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `z:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `x':A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC))
    THEN ASM_SMT_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `UNIONS {left_coset G x h |x| (x:A) IN k} = k` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `x:A` THEN
    ASM_MESON_TAC[IN_LEFT_COSET_SELF; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN k
          ==> left_coset G x h IN measure_sets m /\
              (left_coset G x h IN measure_finite m <=>
               h IN measure_finite m) /\
              measure_value m (left_coset G x h) = measure_value m h`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `x:A`; `h:A->bool`]
      LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(k:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [SUBGOAL_THEN `UNIONS {left_coset G x h |x| (x:A) IN k} IN measure_sets m`
     MP_TAC THENL
     [MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
      ASM_SIMP_TAC[FINITE_IMP_COUNTABLE] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(h:A->bool) IN measure_finite m` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; ASM_MESON_TAC[MEASURE_FINITE_SUBSET]] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\s:A->bool. s`;
                 `{left_coset G x h |x| (x:A) IN k}`]
         MEASURE_VALUE_FINITE_DISJOINT_UNIONS) THEN
  REWRITE_TAC[IMAGE_ID] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_MESON_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      ASM_SMT_TAC[LEFT_COSETS_EQ; SUBSET]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM SUM_CONST] THEN MATCH_MP_TAC SUM_EQ THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN BETA_TAC THEN ASM_MESON_TAC[]);;

(* SECOND_COUNTABLE_LOCALLY_COMPACT_OPEN_EXHAUSTION: a second countable,
   locally compact space is the union of open sets u n, each inside a
   compact set v n, with the v n increasing. *)
let SECOND_COUNTABLE_LOCALLY_COMPACT_OPEN_EXHAUSTION = prove
 (`!top:A topology.
     second_countable top /\ locally_compact_space top
     ==> ?u v:num->A->bool.
           (!n. open_in top (u n) /\ compact_in top (v n) /\ u n SUBSET v n) /\
           (!n. v n SUBSET v (SUC n)) /\
           UNIONS {u n | n IN (:num)} = topspace top`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `topspace top:A->bool = {}` THENL
   [MAP_EVERY EXISTS_TAC
     [`(\n. {}):num->A->bool`; `(\n. {}):num->A->bool`] THEN
    ASM_REWRITE_TAC[OPEN_IN_EMPTY; COMPACT_IN_EMPTY; SUBSET_REFL] THEN
    SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [locally_compact_space]) THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
   [RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`U:A->A->bool`; `V:A->A->bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (U:A->A->bool) (topspace top)` o
    GEN_REWRITE_RULE I [lindelof_space] o
    MATCH_MP SECOND_COUNTABLE_IMP_LINDELOF_SPACE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; UNIONS_SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[OPEN_IN_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`U:A->A->bool`; `topspace top:A->bool`; `C:(A->bool)->bool`]
                COUNTABLE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPEC `P:A->bool` COUNTABLE_AS_IMAGE) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(topspace top:A->bool = {})` THEN
    UNDISCH_TAC `UNIONS (IMAGE (U:A->A->bool) P) = topspace top` THEN
    ASM_REWRITE_TAC[IMAGE_CLAUSES; UNIONS_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->A` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `!n. (g:num->A) n IN topspace top` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(U:A->A->bool) o (g:num->A)`;
    `\n. UNIONS (IMAGE ((V:A->A->bool) o (g:num->A)) {i | i <= n})`] THEN
  REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      MATCH_MP_TAC COMPACT_IN_UNIONS THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LE; FORALL_IN_IMAGE; o_THM] THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[SUBSET; IN_UNIONS; IN_IMAGE; o_THM; IN_ELIM_THM] THEN
      ASM_MESON_TAC[LE_REFL; SUBSET]];
    GEN_TAC THEN MATCH_MP_TAC SUBSET_UNIONS THEN MATCH_MP_TAC IMAGE_SUBSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    UNDISCH_TAC
     `UNIONS (IMAGE (U:A->A->bool) (IMAGE (g:num->A) (:num))) = topspace top`
         THEN
    SET_TAC[]]);;

(* GROUP_HOMOMORPHISM_OPEN_MAP_ONTO_OPEN_IMAGE: a continuous homomorphism
   of locally compact Hausdorff groups with second countable source and
   open image is a continuous open map onto the image (by
   OPEN_MAP_SIGMA_COMPACT_GROUP_HOMOMORPHISM_OPEN_IMAGE). *)
let GROUP_HOMOMORPHISM_OPEN_MAP_ONTO_OPEN_IMAGE = prove
 (`!(G:A group) (H:B group) (top:A topology) (top':B topology) (f:A->B).
     topological_group G top /\ topological_group H top' /\
     locally_compact_space top /\ hausdorff_space top /\
     second_countable top /\
     locally_compact_space top' /\ hausdorff_space top' /\
     group_homomorphism (G,H) f /\ continuous_map (top,top') f /\
     open_in top' (IMAGE f (group_carrier G))
     ==> continuous_map (top,subtopology top' (IMAGE f (group_carrier G))) f /\
         open_map (top,subtopology top' (IMAGE f (group_carrier G))) f /\
         IMAGE f (topspace top) =
         topspace (subtopology top' (IMAGE f (group_carrier G)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topspace top = group_carrier (G:A group) /\
    topspace top' = group_carrier (H:B group)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:A->B) (group_carrier G) SUBSET topspace top'`
  ASSUME_TAC THENL [ASM_MESON_TAC[OPEN_IN_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[TOPSPACE_SUBTOPOLOGY_SUBSET] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_INTO_SUBTOPOLOGY THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_MAP_INTO_SUBTOPOLOGY THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  MATCH_MP_TAC OPEN_MAP_SIGMA_COMPACT_GROUP_HOMOMORPHISM_OPEN_IMAGE THEN
  EXISTS_TAC `G:A group` THEN EXISTS_TAC `H:B group` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `top:A topology`
      SECOND_COUNTABLE_LOCALLY_COMPACT_OPEN_EXHAUSTION) THEN ASM_REWRITE_TAC[]
      THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->A->bool`
   (X_CHOOSE_THEN `v:num->A->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `IMAGE (v:num->A->bool) (:num)` THEN
  SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE; FORALL_IN_IMAGE; IN_UNIV] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n. (v:num->A->bool) n SUBSET group_carrier G` ASSUME_TAC
  THENL [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
  MAP_EVERY (MP_TAC o ASSUME)
   [`!n. (v:num->A->bool) n SUBSET group_carrier G`;
    `UNIONS {(u:num->A->bool) n | n IN (:num)} = group_carrier G`;
    `!n. open_in top ((u:num->A->bool) n) /\ compact_in top (v n) /\
         u n SUBSET v n`] THEN
  SET_TAC[]);;

let HAAR_QUOTIENT_FUNDAMENTAL_DOMAIN_FIBRE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
   (mh:A measure_space) (gam:A->bool) (s:A->bool).
        haar_measure G top m /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh /\
        gam subgroup_of G /\ gam SUBSET h /\ COUNTABLE gam /\
        fundamental_domain gam (group_mul G) m s
        ==> measure_ae (haar_quotient_measure G top m h mh)
             (\q. fundamental_domain gam (group_mul G) mh
                   {x | x IN h /\ group_mul G x (CHOICE q) IN s})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `h:A->bool`; `mh:A measure_space`]
                   HAAR_QUOTIENT_MEASURE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_carrier (mh:A measure_space) = h /\
    (!y:A. y IN group_carrier G ==> y IN measure_carrier m) /\
    h SUBSET group_carrier G /\ gam SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[haar_measure; left_invariant_measure;
                    CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ASM_MESON_TAC[haar_measure; left_invariant_measure];
      ASM_MESON_TAC[subgroup_of];
      ASM_MESON_TAC[subgroup_of]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[measure_ae] o
              GEN_REWRITE_RULE I [fundamental_domain]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `n0:A->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fdae")))
   (LABEL_TAC "fddisj"))) THEN
  SUBGOAL_THEN
   `?en:num->A. (!i. en i IN gam) /\ (!z. z IN gam ==> ?i. en i = z)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `gam:A->bool` COUNTABLE_AS_IMAGE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[SUBGROUP_OF_IMP_NONEMPTY]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `en:num->A` THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae (haar_quotient_measure G top m h mh)
     (\q. {x:A | x IN h /\ group_mul G x (CHOICE q) IN s} IN
          measure_sets mh /\
          measure_null mh {x:A | x IN h /\ group_mul G x (CHOICE q) IN n0} /\
          !i j. ~((en:num->A) i = en j)
                ==> measure_null mh
                     {x:A | x IN h /\ group_mul G x (CHOICE q) IN
                            IMAGE (group_mul G (en i)) s INTER
                            IMAGE (group_mul G (en j)) s})`
  MP_TAC THENL
   [REWRITE_TAC[MEASURE_AE_AND; MEASURE_AE_COUNTABLE] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HAAR_QUOTIENT_MEASURABLE_FIBRE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HAAR_QUOTIENT_NULL_FIBRE THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
      ASM_CASES_TAC `(en:num->A) i = en j` THENL
       [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HAAR_QUOTIENT_NULL_FIBRE THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "fddisj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
  X_GEN_TAC `q:A->bool` THEN REWRITE_TAC[IMP_CONJ] THEN
  MAP_EVERY (fun l -> DISCH_THEN(LABEL_TAC l)) ["qc"; "a1"; "a2"; "a3"] THEN
  SUBGOAL_THEN `CHOICE q IN group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RIGHT_COSET_CHOICE_IMAGE]; ALL_TAC] THEN
  REWRITE_TAC[fundamental_domain] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[measure_ae] THEN
    EXISTS_TAC `{x:A | x IN h /\ group_mul G x (CHOICE q) IN n0}` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    REMOVE_THEN "fdae" (MP_TAC o SPEC `group_mul G (x:A) (CHOICE q)`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(z:A) IN h /\ z IN group_carrier G` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; IN_SUBGROUP_MUL];
    MAP_EVERY X_GEN_TAC [`z:A`; `w:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?i j. (en:num->A) i = z /\ en j = w`
     (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
       (CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)))) THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC
     `{x:A | x IN h /\ group_mul G x (CHOICE q) IN
             IMAGE (group_mul G ((en:num->A) i)) s INTER
             IMAGE (group_mul G (en j)) s}` THEN
    CONJ_TAC THENL
     [USE_THEN "a3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x1:A` (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `x2:A` (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(en:num->A) i IN h /\ en j IN h /\ en i IN group_carrier G /\
      en j IN group_carrier G /\ x1 IN group_carrier G /\
      x2 IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBGROUP_MUL];
      EXISTS_TAC `group_mul G (x1:A) (CHOICE q)` THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC];
      EXISTS_TAC `group_mul G (x2:A) (CHOICE q)` THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC]]]);;

let HAAR_QUOTIENT_INTEGRAL_ITERATED_DOMAINS =
  let c6pre = prove
   (`!(G:A group) (h:A->bool) (gam:A->bool) (f:A->real) (c:A).
        h SUBSET group_carrier G /\ gam SUBSET h /\ c IN group_carrier G /\
        (!x. x IN group_carrier G ==> &0 <= f x) /\
        (!y x. y IN gam /\ x IN group_carrier G
               ==> f(group_mul G y x) = f x)
        ==> (!x. x IN h ==> &0 <= f(group_mul G x c)) /\
            (!z x. z IN gam /\ x IN h
                   ==> f(group_mul G (group_mul G z x) c) =
                       f(group_mul G x c))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [ASM_MESON_TAC[GROUP_MUL; SUBSET];
      SUBGOAL_THEN `(z:A) IN group_carrier G /\ (x:A) IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL]]) in
  let c6fib = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
    (mh:A measure_space) (gam:A->bool) (f:A->real) (s:A->bool) (t:A->bool).
        haar_measure G top m /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh /\
        gam subgroup_of G /\ gam SUBSET h /\ COUNTABLE gam /\
        measure_measurable m (lift o f) /\
        (!x. x IN group_carrier G ==> &0 <= f x) /\
        (!y x. y IN gam /\ x IN group_carrier G
               ==> f(group_mul G y x) = f x) /\
        fundamental_domain gam (group_mul G) m s /\
        fundamental_domain gam (group_mul G) mh t
        ==> measure_ae (haar_quotient_measure G top m h mh)
             (\q. (measure_real_integrable mh
                    (\x. if group_mul G x (CHOICE q) IN s
                         then f(group_mul G x (CHOICE q)) else &0) <=>
                   measure_real_integrable (restrict_measure mh t)
                    (\x. f(group_mul G x (CHOICE q)))) /\
                  measure_real_integral mh
                    (\x. if group_mul G x (CHOICE q) IN s
                         then f(group_mul G x (CHOICE q)) else &0) =
                  measure_real_integral (restrict_measure mh t)
                    (\x. f(group_mul G x (CHOICE q))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_carrier mh = (h:A->bool) /\
      (!a. a IN h ==> pushforward_measure (group_mul G a) h mh = mh)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `haar_measure (subgroup_generated G h) (subtopology top h)
                     (mh:A measure_space)` THEN
      ASM_SIMP_TAC[haar_measure; left_invariant_measure;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   CONJUNCT2 SUBGROUP_GENERATED] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_action (subgroup_generated G gam) (h:A->bool) (group_mul G)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_ACTION_SUBGROUP_TRANSLATION_SUBGROUP THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`]
                     HAAR_QUOTIENT_MEASURE_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`; `gam:A->bool`;
                   `s:A->bool`] HAAR_QUOTIENT_FUNDAMENTAL_DOMAIN_FIBRE) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`; `f:A->real`]
      HAAR_QUOTIENT_MEASURABLE_SECTION) THEN
    ASM_REWRITE_TAC[IMP_IMP; GSYM MEASURE_AE_AND] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO)) THEN
    X_GEN_TAC `q:A->bool` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `CHOICE(q:A->bool) IN group_carrier G` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `q:A->bool`]
       RIGHT_COSET_CHOICE_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`mh:A measure_space`;
      `\x:A. if group_mul G x (CHOICE q) IN s
             then (f:A->real)(group_mul G x (CHOICE q)) else &0`;
      `\x:A. if x IN {x | x IN h /\ group_mul G x (CHOICE q) IN s}
             then (f:A->real)(group_mul G x (CHOICE q)) else &0`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_ELIM_THM]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`mh:A measure_space`; `{x:A | x IN h /\ group_mul G x (CHOICE q) IN s}`;
      `\x:A. (f:A->real)(group_mul G x (CHOICE q))`]
     MEASURE_REAL_INTEGRAL_RESTRICT)) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC
       `fundamental_domain gam (group_mul G) mh
         {x:A | x IN h /\ group_mul G x (CHOICE q) IN s}` THEN
      SIMP_TAC[fundamental_domain];
      DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM))] THEN
    SUBGOAL_THEN
     `(!x:A. x IN h ==> &0 <= (f:A->real)(group_mul G x (CHOICE q))) /\
      (!z x:A. z IN gam /\ x IN h
               ==> f(group_mul G (group_mul G z x) (CHOICE q)) =
                   f(group_mul G x (CHOICE q)))`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC c6pre THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:A. z IN gam ==> pushforward_measure (group_mul G z) h mh = mh`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subgroup_generated G (gam:A->bool)`; `group_mul G:A->A->A`;
      `mh:A measure_space`; `{x:A | x IN h /\ group_mul G x (CHOICE q) IN s}`;
      `t:A->bool`; `\x:A. (f:A->real)(group_mul G x (CHOICE q))`]
     FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; SIMP_TAC[]]) in
  prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
   (mh:A measure_space) (gam:A->bool) (f:A->real) (s:A->bool) (t:A->bool).
        haar_measure G top m /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh /\
        gam subgroup_of G /\ gam SUBSET h /\ COUNTABLE gam /\
        measure_measurable m (lift o f) /\
        (!x. x IN group_carrier G ==> &0 <= f x) /\
        (!y x. y IN gam /\ x IN group_carrier G
               ==> f(group_mul G y x) = f x) /\
        fundamental_domain gam (group_mul G) m s /\
        fundamental_domain gam (group_mul G) mh t
        ==> (measure_real_integrable (restrict_measure m s) f <=>
             measure_ae (haar_quotient_measure G top m h mh)
              (\q. measure_real_integrable (restrict_measure mh t)
                    (\x. f(group_mul G x (CHOICE q)))) /\
             measure_real_integrable (haar_quotient_measure G top m h mh)
              (\q. measure_real_integral (restrict_measure mh t)
                    (\x. f(group_mul G x (CHOICE q))))) /\
            (measure_real_integrable (restrict_measure m s) f
             ==> measure_real_integral (restrict_measure m s) f =
                 measure_real_integral (haar_quotient_measure G top m h mh)
                  (\q. measure_real_integral (restrict_measure mh t)
                        (\x. f(group_mul G x (CHOICE q)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`;
                   `\x:A. if x IN s then (f:A->real) x else &0`]
      HAAR_QUOTIENT_INTEGRAL_ITERATED) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CASES_ZERO] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL];
      REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`; `gam:A->bool`;
                   `f:A->real`; `s:A->bool`; `t:A->bool`] c6fib) THEN
    ASM_REWRITE_TAC[MEASURE_AE_AND] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o MATCH_MP MEASURE_AE_IFF)
      (CONJUNCTS_THEN SUBST1_TAC o MATCH_MP
        MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ)) THEN
    SIMP_TAC[]);;

let HAAR_QUOTIENT_INTEGRAL_ITERATED_DOMAINS_COMPLEX =
  let maxid = REAL_ARITH `!a:real. max a (&0) - max (--a) (&0) = a` in
  let c7real = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
    (mh:A measure_space) (gam:A->bool) (u:A->real) (s:A->bool) (t:A->bool).
        haar_measure G top m /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh /\
        gam subgroup_of G /\ gam SUBSET h /\ COUNTABLE gam /\
        measure_measurable m (lift o u) /\
        (!y x. y IN gam /\ x IN group_carrier G
               ==> u(group_mul G y x) = u x) /\
        fundamental_domain gam (group_mul G) m s /\
        fundamental_domain gam (group_mul G) mh t /\
        measure_real_integrable (restrict_measure m s) u
        ==> measure_ae (haar_quotient_measure G top m h mh)
             (\q. measure_real_integrable (restrict_measure mh t)
                   (\x. u(group_mul G x (CHOICE q)))) /\
            measure_real_integrable (haar_quotient_measure G top m h mh)
             (\q. measure_real_integral (restrict_measure mh t)
                   (\x. u(group_mul G x (CHOICE q)))) /\
            measure_real_integral (restrict_measure m s) u =
            measure_real_integral (haar_quotient_measure G top m h mh)
             (\q. measure_real_integral (restrict_measure mh t)
                   (\x. u(group_mul G x (CHOICE q))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`restrict_measure m (s:A->bool)`; `u:A->real`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_measurable m (lift o (\x:A. --((u:A->real) x)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_NEG]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`; `gam:A->bool`;
                   `\x:A. max ((u:A->real) x) (&0)`; `s:A->bool`; `t:A->bool`]
      HAAR_QUOTIENT_INTEGRAL_ITERATED_DOMAINS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_CONST;
                   REAL_LE_MAX; REAL_LE_REFL; ETA_AX];
      ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`; `gam:A->bool`;
                   `\x:A. max (--((u:A->real) x)) (&0)`; `s:A->bool`;
                     `t:A->bool`]
      HAAR_QUOTIENT_INTEGRAL_ITERATED_DOMAINS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_CONST;
                   REAL_LE_MAX; REAL_LE_REFL; ETA_AX];
      ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `measure_ae (haar_quotient_measure G top m h (mh:A measure_space))
       (\q. measure_real_integrable (restrict_measure mh t)
             (\x. (u:A->real)(group_mul G x (CHOICE q))) /\
            measure_real_integral (restrict_measure mh t)
             (\x. max (u(group_mul G x (CHOICE q))) (&0)) -
            measure_real_integral (restrict_measure mh t)
             (\x. max (--(u(group_mul G x (CHOICE q)))) (&0)) =
            measure_real_integral (restrict_measure mh t)
             (\x. u(group_mul G x (CHOICE q))))`
    (STRIP_ASSUME_TAC o REWRITE_RULE[MEASURE_AE_AND]) THENL
     [MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC
       `\q. measure_real_integrable (restrict_measure mh t)
             (\x. max ((u:A->real)(group_mul G x (CHOICE q))) (&0)) /\
            measure_real_integrable (restrict_measure mh (t:A->bool))
             (\x. max (--((u:A->real)(group_mul G x (CHOICE q)))) (&0))` THEN
      ASM_REWRITE_TAC[MEASURE_AE_AND] THEN
      X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`restrict_measure mh (t:A->bool)`;
        `\x. max ((u:A->real)(group_mul G x (CHOICE q))) (&0)`;
        `\x. max (--((u:A->real)(group_mul G x (CHOICE q)))) (&0)`]
       MEASURE_REAL_INTEGRAL_SUB) THEN
      ASM_REWRITE_TAC[maxid] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`haar_quotient_measure G top m h (mh:A measure_space)`;
      `\q. measure_real_integral (restrict_measure mh t)
            (\x. max ((u:A->real)(group_mul G x (CHOICE q))) (&0))`;
      `\q. measure_real_integral (restrict_measure mh (t:A->bool))
            (\x. max (--((u:A->real)(group_mul G x (CHOICE q)))) (&0))`]
     MEASURE_REAL_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`haar_quotient_measure G top m h (mh:A measure_space)`;
      `\q. measure_real_integral (restrict_measure mh t)
            (\x. max ((u:A->real)(group_mul G x (CHOICE q))) (&0)) -
           measure_real_integral (restrict_measure mh (t:A->bool))
            (\x. max (--((u:A->real)(group_mul G x (CHOICE q)))) (&0))`;
      `\q. measure_real_integral (restrict_measure mh (t:A->bool))
            (\x. (u:A->real)(group_mul G x (CHOICE q)))`]
     MEASURE_REAL_INTEGRAL_AE_EQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[]) in
  let compmeas = prove
   (`!(m:A measure_space) (f:A->real^N) i.
        measure_measurable m f /\ 1 <= i /\ i <= dimindex(:N)
        ==> measure_measurable m (lift o (\x. f x$i))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1] THEN
    STRIP_TAC THEN X_GEN_TAC `j:num` THEN X_GEN_TAC `r:real` THEN
    DISCH_TAC THEN SUBGOAL_THEN `j = 1` SUBST1_TAC THENL
     [UNDISCH_TAC `1 <= j /\ j <= 1` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[o_THM; LIFT_COMPONENT]) in
  prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
   (mh:A measure_space) (gam:A->bool) (f:A->complex) (s:A->bool)
   (t:A->bool).
        haar_measure G top m /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh /\
        gam subgroup_of G /\ gam SUBSET h /\ COUNTABLE gam /\
        measure_measurable m f /\
        (!y x. y IN gam /\ x IN group_carrier G
               ==> f(group_mul G y x) = f x) /\
        fundamental_domain gam (group_mul G) m s /\
        fundamental_domain gam (group_mul G) mh t /\
        measure_real_integrable (restrict_measure m s) (\x. norm(f x))
        ==> measure_ae (haar_quotient_measure G top m h mh)
             (\q. measure_integrable (restrict_measure mh t)
                   (\x. f(group_mul G x (CHOICE q)))) /\
            measure_integrable (haar_quotient_measure G top m h mh)
             (\q. measure_integral (restrict_measure mh t)
                   (\x. f(group_mul G x (CHOICE q)))) /\
            measure_integral (restrict_measure m s) f =
            measure_integral (haar_quotient_measure G top m h mh)
             (\q. measure_integral (restrict_measure mh t)
                   (\x. f(group_mul G x (CHOICE q))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [UNDISCH_TAC `fundamental_domain gam (group_mul G) m (s:A->bool)` THEN
      SIMP_TAC[fundamental_domain];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:2)
          ==> measure_real_integrable (restrict_measure m s)
                (\x. (f:A->complex) x$i) /\
              measure_ae (haar_quotient_measure G top m h mh)
               (\q. measure_real_integrable (restrict_measure mh t)
                     (\x. f(group_mul G x (CHOICE q))$i)) /\
              measure_real_integrable (haar_quotient_measure G top m h mh)
               (\q. measure_real_integral (restrict_measure mh t)
                     (\x. f(group_mul G x (CHOICE q))$i)) /\
              measure_real_integral (restrict_measure m s) (\x. f x$i) =
              measure_real_integral (haar_quotient_measure G top m h mh)
               (\q. measure_real_integral (restrict_measure mh t)
                     (\x. f(group_mul G x (CHOICE q))$i))`
    (STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_2]) THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `measure_measurable m (lift o (\x. (f:A->complex) x$i))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `i:num`]
          compmeas) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_real_integrable (restrict_measure m s) (\x. (f:A->complex) x$i)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`restrict_measure m (s:A->bool)`; `f:A->complex`;
                       `i:num`] MEASURE_REAL_INTEGRABLE_COMPONENT_NORM) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT;
                     MEASURE_MEASURABLE_REAL_CASES_ZERO];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                     `h:A->bool`; `mh:A measure_space`; `gam:A->bool`;
                     `\x:A. (f:A->complex) x$i`; `s:A->bool`; `t:A->bool`]
        c7real) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[] THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_integrable (restrict_measure m s) (f:A->complex)`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_ae (haar_quotient_measure G top m h (mh:A measure_space))
       (\q. measure_integrable (restrict_measure mh t)
             (\x. (f:A->complex)(group_mul G x (CHOICE q))))`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2] THEN
      ASM_REWRITE_TAC[MEASURE_AE_AND];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`haar_quotient_measure G top m h (mh:A measure_space)`;
      `restrict_measure mh (t:A->bool)`;
      `\q x. (f:A->complex)(group_mul G x (CHOICE q))`;
      `measure_integral (restrict_measure m s) (f:A->complex)`]
        MEASURE_INTEGRAL_EQ_COMPONENTS_ITERATED) THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_2] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT; DIMINDEX_2; ARITH];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      ASM_REWRITE_TAC[]]);;

(* HAAR_QUOTIENT_INTEGRAL_ITERATED_COMPLEX.
   HAAR_QUOTIENT_INTEGRAL_ITERATED_DOMAINS_COMPLEX on the whole group: for a
   measurable complex-valued f with integrable norm, the integrals over the
   cosets are almost everywhere defined and integrable on the quotient, and the
   integral of f is the iterated integral. *)
let HAAR_QUOTIENT_INTEGRAL_ITERATED_COMPLEX =
  let maxid = REAL_ARITH `!a:real. max a (&0) - max (--a) (&0) = a` in
  let c5real = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
    (mh:A measure_space) (u:A->real).
        haar_measure G top m /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh /\
        measure_measurable m (lift o u) /\
        measure_real_integrable (m) u
        ==> measure_ae (haar_quotient_measure G top m h mh)
             (\q. measure_real_integrable (mh)
                   (\x. u(group_mul G x (CHOICE q)))) /\
            measure_real_integrable (haar_quotient_measure G top m h mh)
             (\q. measure_real_integral (mh)
                   (\x. u(group_mul G x (CHOICE q)))) /\
            measure_real_integral (m) u =
            measure_real_integral (haar_quotient_measure G top m h mh)
             (\q. measure_real_integral (mh)
                   (\x. u(group_mul G x (CHOICE q))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `u:A->real`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_measurable m (lift o (\x:A. --((u:A->real) x)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_NEG]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`;
                   `\x:A. max ((u:A->real) x) (&0)`]
      HAAR_QUOTIENT_INTEGRAL_ITERATED) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_CONST;
                   REAL_LE_MAX; REAL_LE_REFL; ETA_AX];
      ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`;
                   `\x:A. max (--((u:A->real) x)) (&0)`]
      HAAR_QUOTIENT_INTEGRAL_ITERATED) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_CONST;
                   REAL_LE_MAX; REAL_LE_REFL; ETA_AX];
      ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `measure_ae (haar_quotient_measure G top m h (mh:A measure_space))
       (\q. measure_real_integrable (mh)
             (\x. (u:A->real)(group_mul G x (CHOICE q))) /\
            measure_real_integral (mh)
             (\x. max (u(group_mul G x (CHOICE q))) (&0)) -
            measure_real_integral (mh)
             (\x. max (--(u(group_mul G x (CHOICE q)))) (&0)) =
            measure_real_integral (mh)
             (\x. u(group_mul G x (CHOICE q))))`
    (STRIP_ASSUME_TAC o REWRITE_RULE[MEASURE_AE_AND]) THENL
     [MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC
       `\q. measure_real_integrable (mh)
             (\x. max ((u:A->real)(group_mul G x (CHOICE q))) (&0)) /\
            measure_real_integrable (mh)
             (\x. max (--((u:A->real)(group_mul G x (CHOICE q)))) (&0))` THEN
      ASM_REWRITE_TAC[MEASURE_AE_AND] THEN
      X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`mh:A measure_space`;
        `\x. max ((u:A->real)(group_mul G x (CHOICE q))) (&0)`;
        `\x. max (--((u:A->real)(group_mul G x (CHOICE q)))) (&0)`]
       MEASURE_REAL_INTEGRAL_SUB) THEN
      ASM_REWRITE_TAC[maxid] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`haar_quotient_measure G top m h (mh:A measure_space)`;
      `\q. measure_real_integral (mh)
            (\x. max ((u:A->real)(group_mul G x (CHOICE q))) (&0))`;
      `\q. measure_real_integral (mh)
            (\x. max (--((u:A->real)(group_mul G x (CHOICE q)))) (&0))`]
     MEASURE_REAL_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`haar_quotient_measure G top m h (mh:A measure_space)`;
      `\q. measure_real_integral (mh)
            (\x. max ((u:A->real)(group_mul G x (CHOICE q))) (&0)) -
           measure_real_integral (mh)
            (\x. max (--((u:A->real)(group_mul G x (CHOICE q)))) (&0))`;
      `\q. measure_real_integral (mh)
            (\x. (u:A->real)(group_mul G x (CHOICE q)))`]
     MEASURE_REAL_INTEGRAL_AE_EQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[]) in
  let compmeas = prove
   (`!(m:A measure_space) (f:A->real^N) i.
        measure_measurable m f /\ 1 <= i /\ i <= dimindex(:N)
        ==> measure_measurable m (lift o (\x. f x$i))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1] THEN
    STRIP_TAC THEN X_GEN_TAC `j:num` THEN X_GEN_TAC `r:real` THEN
    DISCH_TAC THEN SUBGOAL_THEN `j = 1` SUBST1_TAC THENL
     [UNDISCH_TAC `1 <= j /\ j <= 1` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[o_THM; LIFT_COMPONENT]) in
  prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool)
   (mh:A measure_space) (f:A->complex).
        haar_measure G top m /\ second_countable top /\
        h subgroup_of G /\ closed_in top h /\
        haar_measure (subgroup_generated G h) (subtopology top h) mh /\
        right_invariant_measure (subgroup_generated G h) mh /\
        measure_measurable m f /\
        measure_real_integrable m (\x. norm(f x))
        ==> measure_ae (haar_quotient_measure G top m h mh)
             (\q. measure_integrable mh (\x. f(group_mul G x (CHOICE q)))) /\
            measure_integrable (haar_quotient_measure G top m h mh)
             (\q. measure_integral mh (\x. f(group_mul G x (CHOICE q)))) /\
            measure_integral m f =
            measure_integral (haar_quotient_measure G top m h mh)
             (\q. measure_integral mh (\x. f(group_mul G x (CHOICE q))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= dimindex(:2)
          ==> measure_real_integrable (m)
                (\x. (f:A->complex) x$i) /\
              measure_ae (haar_quotient_measure G top m h mh)
               (\q. measure_real_integrable (mh)
                     (\x. f(group_mul G x (CHOICE q))$i)) /\
              measure_real_integrable (haar_quotient_measure G top m h mh)
               (\q. measure_real_integral (mh)
                     (\x. f(group_mul G x (CHOICE q))$i)) /\
              measure_real_integral (m) (\x. f x$i) =
              measure_real_integral (haar_quotient_measure G top m h mh)
               (\q. measure_real_integral (mh)
                     (\x. f(group_mul G x (CHOICE q))$i))`
    (STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_2]) THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `measure_measurable m (lift o (\x. (f:A->complex) x$i))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `i:num`]
          compmeas) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_real_integrable (m) (\x. (f:A->complex) x$i)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_COMPONENT_NORM THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                     `h:A->bool`; `mh:A measure_space`;
                     `\x:A. (f:A->complex) x$i`]
        c5real) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[] THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_integrable (m) (f:A->complex)`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_ae (haar_quotient_measure G top m h (mh:A measure_space))
       (\q. measure_integrable (mh)
             (\x. (f:A->complex)(group_mul G x (CHOICE q))))`
    ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2] THEN
      ASM_REWRITE_TAC[MEASURE_AE_AND];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`haar_quotient_measure G top m h (mh:A measure_space)`;
      `mh:A measure_space`;
      `\q x. (f:A->complex)(group_mul G x (CHOICE q))`;
      `measure_integral (m) (f:A->complex)`]
        MEASURE_INTEGRAL_EQ_COMPONENTS_ITERATED) THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_2] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT; DIMINDEX_2; ARITH];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      ASM_REWRITE_TAC[]]);;
