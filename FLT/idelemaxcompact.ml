(* ========================================================================= *)
(* Measurability and finiteness facts for the product of the idelic Haar     *)
(* measure (restricted to d, with density 1/|t|) and the Haar measure of the *)
(* adelic maximal compact subgroup K.                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

type_invention_error := false;;
needs "100/inclusion_exclusion.ml";;
needs "Library/card.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Library/matrix_groups.ml";;
needs "Multivariate/metric.ml";;
needs "Library/ring_groups.ml";;
needs "Library/grouptheory.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "Algebra/completion.ml";;
needs "ANT/integral.ml";;
needs "Library/ringtheory.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/valuation_ring.ml";;
needs "Multivariate/transcendentals.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "Library/floor.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/relative_split.ml";;
needs "Library/rational_field.ml";;
needs "Library/sl2z.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_decomposition.ml";;
needs "Library/galois.ml";;
needs "Library/symmetric_group.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/sunits.ml";;
needs "FLT/adelic_height_compact.ml";;
needs "FLT/idelefundomain.ml";;
type_invention_error := true;;

let idelemaxcompact_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General: a measurable real function bounded by B on a finite measure      *)
(* space is integrable.                                                      *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRABLE_BOUNDED = prove
 (`!(m:A measure_space) (f:A->real) (B:real).
        measure_carrier m IN measure_finite m /\
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> abs(f x) <= B)
        ==> measure_real_integrable m f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!t:real. {x | x IN measure_carrier m /\ t < abs((f:A->real) x)} IN
             measure_sets m`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN
    SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ t < abs((f:A->real) x)} =
      {x | x IN measure_carrier m /\ t < f x} UNION
      {x | x IN measure_carrier m /\ t < (\x. --(f x)) x}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN
      X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN measure_carrier m` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC MEASURE_SETS_UNION THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MEASURE_MEASURABLE_REAL]) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`]
        MEASURE_MEASURABLE_REAL_NEG) THEN
      ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:real. {x | x IN measure_carrier m /\ t < abs((f:A->real) x)} IN
             measure_finite m`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `measure_carrier (m:A measure_space)` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_real_integrable] THEN
  MATCH_MP_TAC(REWRITE_RULE[GSYM IMP_CONJ] REAL_INTEGRABLE_SPIKE_SET) THEN
  EXISTS_TAC `{t:real | &0 <= t}` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{&0:real}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_UNION; IN_DIFF;
                IN_ELIM_THM; IN_SING] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
  EXISTS_TAC
   `\t:real. if t IN real_interval[&0,abs B + &1]
             then measure_value m {x | x IN measure_carrier m /\
                                       t < abs((f:A->real) x)}
             else &0` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ t < abs((f:A->real) x)} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN measure_carrier m` THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[MEASURE_VALUE_EMPTY]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_ON_SUPERSET THEN
  EXISTS_TAC `real_interval[&0,abs B + &1]` THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
  EXISTS_TAC
   `\t:real. measure_value m {x | x IN measure_carrier m /\
                                  t < abs((f:A->real) x)}` THEN
  SIMP_TAC[] THEN MATCH_MP_TAC REAL_INTEGRABLE_DECREASING THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_VALUE_MONO THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `z:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* For a fundamental domain d of the principal ideles and 0 < a, the band    *)
(* {p | a <= |FST p| <= b} has finite measure for the product measure.       *)
(* ------------------------------------------------------------------------- *)

the_interface := idelemaxcompact_saved_interface;;
