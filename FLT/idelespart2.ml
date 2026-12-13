(* ========================================================================= *)
(* Integrals of products of norms at the infinite places for the S-part      *)
(* measure at the empty set: the log-norm map, its pushforward of the        *)
(* idelic Haar measure and a finite Tonelli theorem.                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "100/inclusion_exclusion.ml";;
needs "Library/card.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;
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
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_decomposition.ml";;
needs "Library/floor.ml";;
needs "Library/galois.ml";;
needs "Library/symmetric_group.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/sunits.ml";;
needs "Algebra/algebras.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/unit_theorem.ml";;
needs "Algebra/integral.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "Library/pocklington.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "Library/matrix_groups.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "Multivariate/measure.ml";;
needs "ANT/places.ml";;
needs "Library/rational_field.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/unit_ideles.ml";;
needs "FLT/cft_descent.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/haaropensub.ml";;
needs "FLT/idelespart.ml";;
type_invention_error := true;;

let idelespart2_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General: the substitution t = exp y: for h >= 0 on t > 0, h o exp is      *)
(* integrable on the reals iff h(t)/t is integrable on t > 0, and then       *)
(* the two integrals agree.                                                  *)
(* ------------------------------------------------------------------------- *)

let REAL_INTEGRAL_EXP_SUBSTITUTION = prove
 (`!h:real->real.
        (!t. &0 < t ==> &0 <= h t)
        ==> ((\y. h(exp y)) real_integrable_on (:real) <=>
             (\t. h t * inv t) real_integrable_on {t | &0 < t}) /\
            ((\y. h(exp y)) real_integrable_on (:real)
             ==> real_integral (:real) (\y. h(exp y)) =
                 real_integral {t | &0 < t} (\t. h t * inv t))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\x:real^1. abs(exp(drop x)) %
       (lift o (\t. (h:real->real) t * inv t) o drop) ((lift o exp o drop)
           x)) =
    lift o (\y. h(exp y)) o drop`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP; REAL_ABS_EXP; GSYM LIFT_CMUL;
                LIFT_EQ] THEN
    X_GEN_TAC `x:real^1` THEN MP_TAC(SPEC `drop x` REAL_EXP_POS_LT) THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (lift o exp o drop) (:real^1) = IMAGE lift {t | &0 < t}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `z:real^1` THEN EQ_TAC THEN STRIP_TAC THENL
     [ASM_MESON_TAC[REAL_EXP_POS_LT];
      EXISTS_TAC `lift(log x)` THEN ASM_SIMP_TAC[LIFT_DROP; EXP_LOG]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lift o (\t. (h:real->real) t * inv t) o drop`;
                 `lift o exp o drop`; `exp`; `(:real^1)`]
    HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1_ALT) THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN ANTS_TAC THENL
   [REWRITE_TAC[LEBESGUE_MEASURABLE_UNIV; IN_UNIV; o_THM; LIFT_EQ;
       REAL_EXP_INJ;
                DROP_EQ] THEN
    REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_EXP];
    ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `((\y. (h:real->real)(exp y)) real_integrable_on (:real) <=>
     (lift o (\y. (h:real->real)(exp y)) o drop) absolutely_integrable_on
         (:real^1)) /\
    ((\t. (h:real->real) t * inv t) real_integrable_on {t | &0 < t} <=>
     (lift o (\t. (h:real->real) t * inv t) o drop) absolutely_integrable_on
       IMAGE lift {t | &0 < t})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ABSOLUTELY_REAL_INTEGRABLE_ON; GSYM IMAGE_LIFT_UNIV] THEN
    CONJ_TAC THEN EQ_TAC THEN DISCH_TAC THEN
    TRY(MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE THEN
    ASM_SIMP_TAC[IN_UNIV; IN_ELIM_THM; REAL_EXP_POS_LT; REAL_LE_MUL;
                 REAL_LE_INV; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `integral (:real^1) (lift o (\y. (h:real->real)(exp y)) o
        drop)` th) THEN
    MP_TAC(SPEC `integral (IMAGE lift {t | &0 < t})
                   (lift o (\t. (h:real->real) t * inv t) o drop)` th)) THEN
  REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(lift o (\y. (h:real->real)(exp y)) o drop)
      absolutely_integrable_on (:real^1) <=>
                (lift o (\t. (h:real->real) t * inv t) o drop)
                    absolutely_integrable_on
       IMAGE lift {t | &0 < t}` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `(\y. (h:real->real)(exp y)) real_integrable_on (:real) /\
      (\t. (h:real->real) t * inv t) real_integrable_on {t | &0 < t}`
          STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(MATCH_MP REAL_INTEGRAL
   (ASSUME `(\y. (h:real->real)(exp y)) real_integrable_on (:real)`)) THEN
  MP_TAC(MATCH_MP REAL_INTEGRAL
   (ASSUME `(\t. (h:real->real) t * inv t) real_integrable_on {t | &0 < t}`))
       THEN
  REWRITE_TAC[IMAGE_LIFT_UNIV] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General: Tonelli for a finite product measure: a product over 0..n of     *)
(* nonnegative integrable coordinate functions is integrable for             *)
(* pi_measure n m, with the product of the integrals as its integral         *)
(* (local copies of PROD_MEASURABLE_FST_SND, FLT/torusfe.ml, and             *)
(* MEASURE_MEASURABLE_LIFT_O_MUL, FLT/adele_glhaar.ml).                      *)
(* ------------------------------------------------------------------------- *)

let PI_MEASURE_REAL_INTEGRAL_PRODUCT = prove
 (`!(m:A measure_space) (f:num->A->real) n.
     sigma_finite_measure m /\
     (!j. j <= n
          ==> measure_real_integrable m (f j) /\
              (!x. x IN measure_carrier m ==> &0 <= f j x))
     ==> measure_real_integrable (pi_measure n m)
           (\x:num->A. product (0..n) (\j. f j (x j))) /\
         measure_real_integral (pi_measure n m)
           (\x:num->A. product (0..n) (\j. f j (x j))) =
         product (0..n) (\j. measure_real_integral m (f j))`,
  let fst_snd_meas = prove
   (`!(m1:A measure_space) (m2:B measure_space) (h:A->real^N) (g:B->real^N).
       sigma_finite_measure m1 /\ sigma_finite_measure m2
       ==> (measure_measurable m1 h
            ==> measure_measurable (prod_measure m1 m2) (\p. h(FST p))) /\
           (measure_measurable m2 g
            ==> measure_measurable (prod_measure m1 m2) (\p. g(SND p)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[measure_measurable] THEN
    CONJ_TAC THEN DISCH_TAC THEN X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC
        THENL
     [SUBGOAL_THEN
       `{p | p IN measure_carrier (prod_measure (m1:A measure_space)
                                                  (m2:B measure_space)) /\
             (h:A->real^N)(FST p) IN u} =
        {x | x IN measure_carrier m1 /\ h x IN u} CROSS measure_carrier m2`
      SUBST1_TAC THENL
       [REWRITE_TAC[PROD_MEASURE_CARRIER; EXTENSION; IN_ELIM_THM; IN_CROSS;
                    FORALL_PAIR_THM] THEN MESON_TAC[];
        MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
        ASM_SIMP_TAC[MEASURE_SETS_CARRIER]];
      SUBGOAL_THEN
       `{p | p IN measure_carrier (prod_measure (m1:A measure_space)
                                                  (m2:B measure_space)) /\
             (g:B->real^N)(SND p) IN u} =
        measure_carrier m1 CROSS {x | x IN measure_carrier m2 /\ g x IN u}`
      SUBST1_TAC THENL
       [REWRITE_TAC[PROD_MEASURE_CARRIER; EXTENSION; IN_ELIM_THM; IN_CROSS;
                    FORALL_PAIR_THM] THEN MESON_TAC[];
        MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
        ASM_SIMP_TAC[MEASURE_SETS_CARRIER]]]) in
  let mul_meas = prove
   (`!(m:A measure_space) (f:A->real) (g:A->real).
       measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
       ==> measure_measurable m (lift o (\x. f x * g x))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `lift o (f:A->real)`;
                   `lift o (g:A->real)`] MEASURE_MEASURABLE_PASTECART) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. pastecart ((lift o (f:A->real)) x) ((lift o (g:A->real)) x)`;
      `\v:real^(1,1)finite_sum. lift(drop(fstcart v) * drop(sndcart v))`]
      MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `v:real^(1,1)finite_sum` THEN
      REWRITE_TAC[LIFT_CMUL; LIFT_DROP] THEN
      MATCH_MP_TAC CONTINUOUS_MUL THEN
      REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
      SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART];
      REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]]) in
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [STRIP_TAC THEN
    REWRITE_TAC[CONJUNCT1 pi_measure; PRODUCT_SING_NUMSEG] THEN
    MP_TAC(ISPECL
     [`\a:A. \j:num. if j = 0 then a else (ARB:A)`;
      `cartesian_product (0..0) (\j:num. measure_carrier (m:A measure_space))`;
      `m:A measure_space`; `\x:num->A. (f:num->A->real) 0 (x 0)`]
     MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM; IN_NUMSEG;
                  LE_0; LE] THEN SIMP_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    REWRITE_TAC[o_DEF; ETA_AX] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN SIMP_TAC[LE_REFL];
    ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `j <= n ==> j <= SUC n`]; STRIP_TAC] THEN
  REWRITE_TAC[PI_MEASURE_REAL_INTEGRAL_SUC] THEN
  SUBGOAL_THEN
   `(\p:(num->A)#A. product (0..SUC n)
        (\j. (f:num->A->real) j (if j = SUC n then SND p else FST p j))) =
    (\p. product (0..n) (\j. f j (FST p j)) * f (SUC n) (SND p))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; PRODUCT_CLAUSES_NUMSEG; LE_0] THEN
    X_GEN_TAC `p:(num->A)#A` THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC PRODUCT_EQ_NUMSEG THEN
    SIMP_TAC[ARITH_RULE `i <= n ==> ~(i = SUC n)`];
    REWRITE_TAC[PRODUCT_CLAUSES_NUMSEG; LE_0]] THEN
  SUBGOAL_THEN
   `!x:num->A.
      measure_real_integrable m
        (\y. product (0..n) (\j. (f:num->A->real) j (x j)) * f (SUC n) y) /\
      measure_real_integral m
        (\y. product (0..n) (\j. f j (x j)) * f (SUC n) y) =
      product (0..n) (\j. f j (x j)) * measure_real_integral m (f (SUC n))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->A` THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(f:num->A->real) (SUC n)`;
                   `product (0..n) (\j. (f:num->A->real) j (x j))`]
     MEASURE_REAL_INTEGRAL_LMUL) THEN
    ASM_SIMP_TAC[LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`pi_measure n (m:A measure_space)`; `m:A measure_space`;
    `\p:(num->A)#A. product (0..n) (\j. (f:num->A->real) j (FST p j)) *
                    f (SUC n) (SND p)`] PROD_TONELLI_IFF) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`pi_measure n (m:A measure_space)`; `m:A measure_space`;
        `lift o (\x:num->A. product (0..n) (\j. (f:num->A->real) j (x j)))`;
        `lift o ((f:num->A->real) (SUC n))`] fst_snd_meas) THEN
      ASM_SIMP_TAC[PI_MEASURE_SIGMA_FINITE;
                   MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE; LE_REFL] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`prod_measure (pi_measure n (m:A measure_space)) m`;
        `\p:(num->A)#A. product (0..n) (\j. (f:num->A->real) j (FST p j))`;
        `\p:(num->A)#A. (f:num->A->real) (SUC n) (SND p)`] mul_meas) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN ASM_REWRITE_TAC[o_DEF];
      REWRITE_TAC[FORALL_PAIR_THM; PROD_MEASURE_CARRIER; IN_CROSS;
                  PI_MEASURE_CARRIER; cartesian_product; IN_ELIM_THM;
                  IN_NUMSEG; LE_0] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC PRODUCT_POS_LE_NUMSEG THEN
        ASM_MESON_TAC[ARITH_RULE `j <= n ==> j <= SUC n`];
        ASM_SMT_TAC[LE_REFL]]];
    ALL_TAC] THEN
  REWRITE_TAC[FST; SND] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `measure_ae (pi_measure n (m:A measure_space)) (\x:num->A. T)`
   (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable (pi_measure n m)
      (\x:num->A. product (0..n) (\j. (f:num->A->real) j (x j)) *
                  measure_real_integral m (f (SUC n))) /\
    measure_real_integral (pi_measure n m)
      (\x:num->A. product (0..n) (\j. (f:num->A->real) j (x j)) *
                  measure_real_integral m (f (SUC n))) =
    product (0..n) (\j. measure_real_integral m (f j)) *
    measure_real_integral m (f (SUC n))`
  STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General: the real line is second countable (promoted copy of the          *)
(* local let ADH_SC_REAL of FLT/adelichaar.ml).                              *)
(* ------------------------------------------------------------------------- *)

let SECOND_COUNTABLE_EUCLIDEANREAL = prove
 (`second_countable euclideanreal`,
  MATCH_MP_TAC(ISPEC `drop` SECOND_COUNTABLE_OPEN_MAP_IMAGE) THEN
  EXISTS_TAC `euclidean:(real^1)topology` THEN
  REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN; CONTINUOUS_MAP_DROP;
              TOPSPACE_EUCLIDEAN; TOPSPACE_EUCLIDEANREAL] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOMEOMORPHIC_IMP_OPEN_MAP THEN
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
    REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                CONTINUOUS_MAP_DROP; LIFT_DROP];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[LIFT_DROP]]);;

(* ------------------------------------------------------------------------- *)
(* General: exp is continuous on the real line (promoted copy of a local     *)
(* subgoal, as in FLT/idelecharnorm.ml).                                     *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_REAL_EXP = prove
 (`continuous_map (euclideanreal,euclideanreal) exp`,
  MP_TAC(SPEC `(:real)` REAL_CONTINUOUS_ON_EXP) THEN
  REWRITE_TAC[GSYM MTOPOLOGY_REAL_EUCLIDEAN_METRIC] THEN
  REWRITE_TAC[METRIC_CONTINUOUS_MAP; real_continuous_on] THEN
  REWRITE_TAC[REAL_EUCLIDEAN_METRIC; IN_UNIV] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`a:real`; `d:real`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `a:real`) THEN
  DISCH_THEN(MP_TAC o SPEC `d:real`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  MESON_TAC[REAL_ABS_SUB]);;

(* ------------------------------------------------------------------------- *)
(* General: a product over 0..n of nonnegative real Borel functions is       *)
(* Borel (local copy of BOREL_MEASURABLE_MAP_REAL_MUL_NONNEG,                *)
(* FLT/adele_glhaar.ml).                                                     *)
(* ------------------------------------------------------------------------- *)

let BOREL_MEASURABLE_MAP_REAL_PRODUCT_NONNEG =
  let mul_nonneg = prove
   (`!(top:A topology) (f:A->real) (g:A->real).
       borel_measurable_map (top,euclideanreal) f /\
       borel_measurable_map (top,euclideanreal) g /\
       (!x. x IN topspace top ==> &0 <= f x /\ &0 <= g x)
       ==> borel_measurable_map (top,euclideanreal) (\x. f x * g x)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!(h:A->real) b. borel_measurable_map (top,euclideanreal) h
                    ==> borel_in top {x | x IN topspace top /\ h x < b}`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN] THEN
      DISCH_THEN(MP_TAC o SPEC `{y:real | y < b}` o CONJUNCT2) THEN
      REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_HALFSPACE_LT; IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_REAL_LT THEN X_GEN_TAC `a:real` THEN
    ASM_CASES_TAC `(a:real) <= &0` THENL
     [MATCH_MP_TAC(MESON[BOREL_IN_EMPTY]
       `s = {} ==> borel_in (top:A topology) s`) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN topspace top` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= (p:real) /\ (a:real) <= &0 ==> ~(p < a)`)
          THEN
      ASM_SIMP_TAC[REAL_LE_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN topspace top /\ (\x. f x * g x) x < a} =
      UNIONS (IMAGE (\q. {x | x IN topspace top /\ (f:A->real) x < q} INTER
                         {x | x IN topspace top /\ (g:A->real) x < a / q})
                    {q | rational q /\ &0 < q})`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM;
                  IN_INTER] THEN
      X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN topspace top` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN EQ_TAC THENL
       [DISCH_TAC THEN ASM_CASES_TAC `(g:A->real) x = &0` THENL
         [MP_TAC(SPECL [`(f:A->real) x`; `(f:A->real) x + &1`]
            RATIONAL_BETWEEN) THEN
          ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
          MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:real` THEN STRIP_TAC THEN
          SUBGOAL_THEN `&0 < (q:real)` ASSUME_TAC THENL
           [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
          SUBGOAL_THEN `&0 < (g:A->real) x` ASSUME_TAC THENL
           [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          MP_TAC(SPECL [`(f:A->real) x`; `a / (g:A->real) x`]
            RATIONAL_BETWEEN) THEN
          ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
          MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:real` THEN STRIP_TAC THEN
          SUBGOAL_THEN `&0 < (q:real)` ASSUME_TAC THENL
           [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC];
        DISCH_THEN(X_CHOOSE_THEN `q:real` STRIP_ASSUME_TAC) THEN
        UNDISCH_TAC `(g:A->real) x < a / q` THEN
        ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN DISCH_TAC THEN
        MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `q * (g:A->real) x` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_IN_UNIONS THEN CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_IMAGE THEN MATCH_MP_TAC COUNTABLE_SUBSET THEN
      EXISTS_TAC `rational` THEN
      REWRITE_TAC[COUNTABLE_RATIONAL; SUBSET; IN_ELIM_THM] THEN
      REWRITE_TAC[IN] THEN MESON_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC BOREL_IN_INTER THEN ASM_SIMP_TAC[]]) in
  prove
 (`!(top:A topology) (f:num->A->real) n.
     (!j. j <= n
          ==> borel_measurable_map (top,euclideanreal) (f j) /\
              (!x. x IN topspace top ==> &0 <= f j x))
     ==> borel_measurable_map (top,euclideanreal)
           (\x. product (0..n) (\j. f j x))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[PRODUCT_SING_NUMSEG; ETA_AX] THEN MESON_TAC[LE_REFL];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `j <= n ==> j <= SUC n`]; DISCH_TAC] THEN
  REWRITE_TAC[PRODUCT_CLAUSES_NUMSEG; LE_0] THEN
  MATCH_MP_TAC mul_nonneg THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[ETA_AX] THEN REPEAT STRIP_TAC THEN
  TRY(MATCH_MP_TAC PRODUCT_POS_LE_NUMSEG THEN BETA_TAC) THEN
  ASM_MESON_TAC[ARITH_RULE `j <= n ==> j <= SUC n`; LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* General: Lebesgue measure, pushed to the reals by drop, is a Haar         *)
(* measure of the additive group of the reals.                               *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_REAL_LEBESGUE = prove
 (`haar_measure (ring_additive_group real_ring) euclideanreal
    (pushforward_measure (drop:real^1->real) (:real)
      (lebesgue_measure:(real^1)measure_space))`,
  SUBGOAL_THEN `(:real) = group_carrier(ring_additive_group real_ring)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_ADDITIVE_GROUP; REAL_RING_CLAUSES]; ALL_TAC] THEN
  ABBREV_TAC `G = group((:real^1),vec 0,(\x:real^1. --x),
                        (\x y:real^1. x + y))` THEN
  SUBGOAL_THEN
   `group_carrier G = (:real^1) /\ group_id G = vec 0 /\
    group_inv G = (\x:real^1. --x) /\
    group_mul G = (\x y:real^1. x + y)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(fst(EQ_IMP_RULE(ISPEC
     `((:real^1),(vec 0:real^1),(\x:real^1. --x),(\x y:real^1. x + y))`
     (CONJUNCT2 group_tybij)))) THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN
    ANTS_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[group_carrier; group_id; group_inv; group_mul];
    ALL_TAC] THEN
  MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
  MAP_EVERY EXISTS_TAC [`G:(real^1)group`; `euclidean:(real^1)topology`] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[LEBESGUE_MEASURE_HAAR];
    REWRITE_TAC[group_isomorphism] THEN EXISTS_TAC `lift` THEN
    ASM_REWRITE_TAC[group_isomorphisms; group_homomorphism;
                    RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; SUBSET_UNIV;
                    IN_UNIV; LIFT_DROP; DROP_VEC; DROP_NEG; DROP_ADD;
                    LIFT_NUM; LIFT_NEG; LIFT_ADD];
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
    REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                CONTINUOUS_MAP_DROP; LIFT_DROP]]);;

(* ------------------------------------------------------------------------- *)
(* General: for that measure, integrability is absolute integrability on     *)
(* the reals and the integral is real_integral on (:real).                   *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_REAL_LEBESGUE = prove
 (`!h:real->real.
     (measure_real_integrable
        (pushforward_measure (drop:real^1->real) (:real) lebesgue_measure) h
            <=>
      h absolutely_real_integrable_on (:real)) /\
     (h absolutely_real_integrable_on (:real)
      ==> measure_real_integral
            (pushforward_measure (drop:real^1->real) (:real) lebesgue_measure)
            h =
          real_integral (:real) h)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`drop:real^1->real`; `(:real)`;
                 `lebesgue_measure:(real^1)measure_space`; `h:real->real`]
    MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  REWRITE_TAC[IN_UNIV] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[MEASURE_REAL_INTEGRABLE_LEBESGUE; ABSOLUTELY_REAL_INTEGRABLE_ON;
              IMAGE_LIFT_UNIV] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `(h:real->real) o drop` MEASURE_REAL_INTEGRAL_LEBESGUE) THEN
  ASM_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_LEBESGUE] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(INST [`h:real->real`,`f:real->real`; `(:real)`,`s:real->bool`]
              REAL_INTEGRAL) THEN
  REWRITE_TAC[IMAGE_LIFT_UNIV] THEN ANTS_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
    ASM_REWRITE_TAC[ABSOLUTELY_REAL_INTEGRABLE_ON; IMAGE_LIFT_UNIV];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* General: log of a positive continuous real map is continuous (promoted    *)
(* copy of the local let lemma_log_continuous of                             *)
(* FLT/adelic_height_nhds.ml).                                               *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_REAL_LOG = prove
 (`!(top:A topology) (f:A->real).
        continuous_map (top,euclideanreal) f /\
        (!x. x IN topspace top ==> &0 < f x)
        ==> continuous_map (top,euclideanreal) (\x. log(f x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map (subtopology euclideanreal {x:real | &0 < x},
                    euclideanreal) log`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `{x:real | &0 < x}` REAL_CONTINUOUS_ON_LOG) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM MTOPOLOGY_REAL_EUCLIDEAN_METRIC;
                GSYM MTOPOLOGY_SUBMETRIC] THEN
    REWRITE_TAC[METRIC_CONTINUOUS_MAP; real_continuous_on] THEN
    REWRITE_TAC[SUBMETRIC; REAL_EUCLIDEAN_METRIC; IN_UNIV; IN_INTER;
                IN_ELIM_THM] THEN
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`a:real`; `e:real`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `a:real`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    MESON_TAC[REAL_ABS_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:A. log(f x)) = log o f` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `subtopology euclideanreal {x:real | &0 < x}` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE;
                  IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Helper: for infinite places e 0..n, x -> (log |x at e j|)_j is a          *)
(* homomorphism from the ideles to the additive group of the reals^(0..n).   *)
(* ------------------------------------------------------------------------- *)

let IDELE_LOG_NORMS_HOMOMORPHISM = prove
 (`!(k:A ring) n (e:num->A->real).
     (!j. j <= n ==> e j IN infinite_places k)
     ==> group_homomorphism
          (unit_group(adele_ring k),
           product_group (0..n) (\j:num. ring_additive_group real_ring))
          (\x. RESTRICTION (0..n)
                 (\j. log(norm(FST x (infinite_place_embedding k (e j))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!(z:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) j.
      ring_unit (adele_ring k) z /\ j <= n
      ==> infinite_place_embedding k ((e:num->A->real) j) IN
          complex_embeddings k /\
          ~(FST z (infinite_place_embedding k (e j)) = Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `z:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
      IDELE_FINITE_PART) THEN
    ASM_REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN
    ASM_MESON_TAC[INFINITE_PLACE_EMBEDDING];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; PRODUCT_GROUP;
              RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; SUBSET;
              FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[cartesian_product; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL;
                IN_UNIV] THEN
    MESON_TAC[RESTRICTION_IN_EXTENSIONAL; IN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `y:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  STRIP_TAC THEN REWRITE_TAC[RESTRICTION; FUN_EQ_THM] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `y:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    IDELE_MUL_INV_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    SPEC `infinite_place_embedding k ((e:num->A->real) j)` o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC LOG_MUL THEN
  ASM_SIMP_TAC[COMPLEX_NORM_NZ]);;

(* ------------------------------------------------------------------------- *)
(* Helper: that log-norm map is continuous for the idele topology.           *)
(* ------------------------------------------------------------------------- *)

let IDELE_LOG_NORMS_CONTINUOUS = prove
 (`!(k:A ring) n (e:num->A->real).
     number_field k /\ (!j. j <= n ==> e j IN infinite_places k)
     ==> continuous_map
          (idele_topology k,product_topology (0..n) (\j:num. euclideanreal))
          (\x. RESTRICTION (0..n)
                 (\j. log(norm(FST x (infinite_place_embedding k (e j))))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [MESON_TAC[RESTRICTION_IN_EXTENSIONAL]; ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN
  ABBREV_TAC `g = infinite_place_embedding k ((e:num->A->real) j)` THEN
  SUBGOAL_THEN `(g:A->complex) IN complex_embeddings k` ASSUME_TAC THENL
   [ASM_MESON_TAC[INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_LOG THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
    SUBGOAL_THEN
     `(\x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). FST x g) =
      (\z:(A->complex)->complex. z g) o FST`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `infinite_idele_topology (k:A ring)` THEN
    REWRITE_TAC[idele_topology; CONTINUOUS_MAP_FST] THEN
    REWRITE_TAC[infinite_idele_topology; infinite_adele_topology] THEN
    REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY) THEN
    MP_TAC(ISPECL [`\g:A->complex. (euclidean:(complex)topology)`;
                   `complex_embeddings (k:A ring)`; `g:A->complex`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM; COMPLEX_NORM_NZ] THEN
    X_GEN_TAC `x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
      IDELE_FINITE_PART) THEN
    ASM_REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Helper: if e indexes the infinite places bijectively, the log-norm map    *)
(* has a continuous section into the units outside the empty set of          *)
(* finite primes, sending 0 to 1.                                            *)
(* ------------------------------------------------------------------------- *)

let IDELE_LOG_NORMS_SECTION = prove
 (`!(k:A ring) n (e:num->A->real).
     number_field k /\
     (!j. j <= n ==> e j IN infinite_places k) /\
     (!w. w IN infinite_places k ==> ?j. j <= n /\ e j = w) /\
     (!i j. i <= n /\ j <= n /\ e i = e j ==> i = j)
     ==> ?s. continuous_map
               (product_topology (0..n) (\j:num. euclideanreal),
                idele_topology k) s /\
             s (RESTRICTION (0..n) (\j. &0)) = ring_1 (adele_ring k) /\
             !y. y IN cartesian_product (0..n) (\j:num. (:real))
                 ==> s y IN unit_ideles_outside k {} /\
                     RESTRICTION (0..n)
                       (\j. log(norm(FST (s y)
                                     (infinite_place_embedding k (e j))))) =
                     y`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `idx = \g:A->complex.
            @j. j <= n /\ (e:num->A->real) j = (\x. norm(g x))` THEN
  SUBGOAL_THEN
   `!g:A->complex. g IN complex_embeddings k
        ==> (idx:(A->complex)->num) g <= n /\
            (e:num->A->real) (idx g) = (\x. norm(g x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "idx" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `?j. j <= n /\ (e:num->A->real) j = (\x. norm((g:A->complex) x))`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[infinite_places; IN_IMAGE] THEN ASM_MESON_TAC[];
      DISCH_THEN(ACCEPT_TAC o SELECT_RULE)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j <= n ==> (idx:(A->complex)->num)
                     (infinite_place_embedding k ((e:num->A->real) j)) = j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(e:num->A->real) j`]
      INFINITE_PLACE_EMBEDDING) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `infinite_place_embedding k ((e:num->A->real) j)`) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A->complex. g IN complex_embeddings k
        ==> (idx:(A->complex)->num) (RESTRICTION (ring_carrier k) (cnj o g)) =
            idx g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "idx" THEN
    ASM_SIMP_TAC[NORM_CONJUGATE_EMBEDDING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:num->real.
      ring_unit (infinite_adele_ring k)
        (RESTRICTION (complex_embeddings k)
           (\g. Cx(exp(y((idx:(A->complex)->num) g)))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING] THEN
    REWRITE_TAC[IN_ELIM_THM; cartesian_product; IN_UNIV] THEN
    SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CX_INJ; REAL_EXP_NZ] THEN
    CONJ_TAC THENL
     [MESON_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION; IN];
      ASM_SIMP_TAC[CNJ_CX]];
    ALL_TAC] THEN
  EXISTS_TAC
   `\y:num->real.
      (RESTRICTION (complex_embeddings k)
         (\g. Cx(exp(y((idx:(A->complex)->num) g)))),
       ring_1 (finite_adele_ring (ring_of_integers k)))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ; INFINITE_ADELE_RING] THEN
    REWRITE_TAC[RESTRICTION; FUN_EQ_THM; IN_NUMSEG; LE_0] THEN
    ASM_SIMP_TAC[REAL_EXP_0];
    X_GEN_TAC `y:num->real` THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_UNIV; EXTENSIONAL] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM; adele_ring;
                  RING_UNIT_PROD_RING; RING_UNIT_1] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `{}:(A->bool)->bool`]
        FINITE_UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
      SIMP_TAC[subgroup_of; UNIT_GROUP];
      REWRITE_TAC[RESTRICTION; FUN_EQ_THM; IN_NUMSEG; LE_0] THEN
      X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[INFINITE_PLACE_EMBEDDING; IN_NUMSEG; LE_0;
                    COMPLEX_NORM_CX; REAL_ABS_EXP; LOG_EXP]]] THEN
  REWRITE_TAC[idele_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[infinite_idele_topology; infinite_adele_topology;
                CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[ring_unit]] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[ring_unit]] THEN
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [MESON_TAC[RESTRICTION_IN_EXTENSIONAL]; ALL_TAC] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_CX_EUCLIDEANREAL THEN
    ASSUME_TAC CONTINUOUS_MAP_REAL_EXP THEN
    SUBGOAL_THEN
     `(\y:num->real. exp(y((idx:(A->complex)->num) g))) =
      exp o (\y. y(idx g))` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `euclideanreal` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_PRODUCT_PROJECTION THEN
    ASM_SIMP_TAC[IN_NUMSEG; LE_0];
    REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[TOPSPACE_FINITE_IDELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
                 IN_ELIM_THM; RING_UNIT_1]]);;

(* ------------------------------------------------------------------------- *)
(* Helper: the kernel of the log-norm map on those units lies in a           *)
(* compact set.                                                              *)
(* ------------------------------------------------------------------------- *)

let IDELE_LOG_NORMS_KERNEL_COMPACT = prove
 (`!(k:A ring) n (e:num->A->real).
     number_field k /\
     (!w. w IN infinite_places k ==> ?j. j <= n /\ e j = w)
     ==> ?d. compact_in (idele_topology k) d /\
             d SUBSET unit_ideles_outside k {} /\
             !x. x IN unit_ideles_outside k {} /\
                 RESTRICTION (0..n)
                   (\j. log(norm(FST x (infinite_place_embedding k (e j))))) =
                 RESTRICTION (0..n) (\j. &0)
                 ==> x IN d`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `{z | ring_unit (adele_ring k) z /\
         FST z IN {z | z IN ring_carrier(infinite_adele_ring k) /\
                       !g. g IN complex_embeddings k
                           ==> &1 <= norm(z g) /\ norm(z g) <= &1} /\
         !P. P IN {} ==> SND z P IN (\P:A->bool. {}) P} INTER
    unit_ideles_outside (k:A ring) {}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_IDELE_BOX_UNIT_IDELES_OUTSIDE THEN
    ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY] THEN
    MATCH_MP_TAC COMPACT_IN_INFINITE_IDELE_ANNULUS THEN
    REWRITE_TAC[REAL_LT_01];
    REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  X_GEN_TAC `x:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  SUBGOAL_THEN `ring_unit (adele_ring k)
     (x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` ASSUME_TAC THENL
   [UNDISCH_TAC `x IN unit_ideles_outside (k:A ring) {}` THEN
    REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
      IDELE_FINITE_PART) THEN
  ASM_REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_LE_ANTISYM] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\y:A. norm((g:A->complex) y)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[infinite_places; IN_IMAGE] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `j:num`) THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN
  SUBGOAL_THEN
   `!z. ~(z = Cx(&0)) /\ log(norm z) = &0 ==> &1 = norm z`
  (fun th -> MP_TAC th THEN MP_TAC(ISPECL [`k:A ring`; `g:A->complex`]
    INFINITE_PLACE_EMBEDDING_CASES)) THENL
   [MESON_TAC[EXP_LOG; REAL_EXP_0; COMPLEX_NORM_NZ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[INFINITE_ADELE_CNJ; COMPLEX_NORM_CNJ] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Helper: on Borel sets, the log-norm map pushes the restricted idelic      *)
(* Haar measure forward to c times the product Lebesgue measure, c > 0       *)
(* (local copy of SPM_PI_MEASURE_HAAR, FLT/archsplittheta.ml).               *)
(* ------------------------------------------------------------------------- *)

let IDELE_LOG_NORMS_PUSHFORWARD_SCALE = prove
 (`!(k:A ring) (m:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))measure_space) n (e:num->A->real).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
     (!j. j <= n ==> e j IN infinite_places k) /\
     (!w. w IN infinite_places k ==> ?j. j <= n /\ e j = w) /\
     (!i j. i <= n /\ j <= n /\ e i = e j ==> i = j)
     ==> ?c. &0 < c /\
             !t. borel_in (product_topology (0..n) (\j:num. euclideanreal)) t
                 ==> {x | x IN unit_ideles_outside k {} /\
                          RESTRICTION (0..n)
                           (\j. log(norm(FST x
                                  (infinite_place_embedding k (e j))))) IN t}
                     IN measure_sets
                          (restrict_measure m (unit_ideles_outside k {})) /\
                     ({x | x IN unit_ideles_outside k {} /\
                           RESTRICTION (0..n)
                            (\j. log(norm(FST x
                                   (infinite_place_embedding k (e j))))) IN t}
                      IN measure_finite
                           (restrict_measure m (unit_ideles_outside k {})) <=>
                      t IN measure_finite
                           (pi_measure n (pushforward_measure
                    (drop:real^1->real)
                              (:real) lebesgue_measure))) /\
                     measure_value
                       (restrict_measure m (unit_ideles_outside k {}))
                       {x | x IN unit_ideles_outside k {} /\
                            RESTRICTION (0..n)
                             (\j. log(norm(FST x
                                    (infinite_place_embedding k (e j))))) IN
                    t} =
                     c * measure_value
                           (pi_measure n (pushforward_measure
                    (drop:real^1->real)
                              (:real) lebesgue_measure)) t`,
  let pi_haar =
    (* local copy of GROUP_ISOMORPHISM_PRODUCT_GROUP_SING
        (FLT/finflat.ml) *)
    let gsing = prove
   (`!(G:K->A group) c.
          group_isomorphism (G c,product_group {c} G)
                            (\y. RESTRICTION {c} (\i. y))`,
    (* Library/grouptheory.ml *)
    ACCEPT_TAC GROUP_ISOMORPHISM_PRODUCT_GROUP_SING) in
    prove
   (`!(G:A group) (top:A topology) (m:A measure_space) n.
       haar_measure G top m /\ second_countable top
       ==> haar_measure (product_group (0..n) (\j:num. G))
                        (product_topology (0..n) (\j:num. top))
                        (pi_measure n m)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier (G:A
        group)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
      SIMP_TAC[radon_measure; topological_group];
      ALL_TAC] THEN
    SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
     [REWRITE_TAC[pi_measure] THEN
      SUBGOAL_THEN `cartesian_product (0..0) (\j:num. measure_carrier (m:A
          measure_space)) =
                    group_carrier (product_group (0..0) (\j:num. (G:A group)))`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[PRODUCT_GROUP]; ALL_TAC] THEN
      MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
      ASM_REWRITE_TAC[NUMSEG_SING] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_ISOMORPHISM_EQ THEN
        EXISTS_TAC `\y:A. RESTRICTION {0} (\i:num. y)` THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`(\j:num. G):num->A group`; `0`]
            gsing) THEN REWRITE_TAC[];
          REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_SING] THEN MESON_TAC[]];
        REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
        EXISTS_TAC `\x:num->A. x 0` THEN
        REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_COMPONENTWISE;
                    TOPSPACE_PRODUCT_TOPOLOGY; IN_SING] THEN
        REPEAT CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_EXTENSIONAL; IN_SING] THEN
          MESON_TAC[];
          SIMP_TAC[COND_CLAUSES; CONTINUOUS_MAP_ID; ETA_AX];
          MP_TAC(ISPECL [`(\j:num. top):num->A topology`; `{0}`; `0`]
            CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN REWRITE_TAC[IN_SING];
          REWRITE_TAC[cartesian_product; IN_ELIM_THM; extensional_arb_lemma;
              IN_SING;
                      FUN_EQ_THM] THEN MESON_TAC[]]];
      REWRITE_TAC[pi_measure] THEN
      SUBGOAL_THEN `cartesian_product (0..SUC n) (\j:num. measure_carrier (m:A
          measure_space)) =
                    group_carrier (product_group (0..SUC n) (\j:num. (G:A
                        group)))`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[PRODUCT_GROUP]; ALL_TAC] THEN
      MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
      MAP_EVERY EXISTS_TAC
       [`prod_group (product_group (0..n) (\j:num. G)) (G:A group)`;
        `prod_topology (product_topology (0..n) (\j:num. top)) (top:A
            topology)`]
            THEN
      MP_TAC(ISPECL [`(\j:num. G):num->A group`; `(\j:num. top):num->A
          topology`;
                     `SUC n`; `0..n`] product_group_insert_lemma) THEN
      ANTS_TAC THENL [REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM(REWRITE_RULE[LE_0] (SPEC `0` (CONJUNCT2
          NUMSEG_CLAUSES)))]
          THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISMS_IMP_ISOMORPHISM)
       (ASSUME_TAC o MATCH_MP HOMEOMORPHIC_MAPS_IMP_MAP)) THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
        ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; FINITE_NUMSEG];
        MATCH_MP_TAC GROUP_ISOMORPHISM_EQ THEN
        EXISTS_TAC `(\p:A#(num->A). RESTRICTION (0..SUC n)
                       (\i. if i = SUC n then FST p else SND p i)) o
                    (\(x:num->A,y:A). y,x)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_ISOMORPHISM_COMPOSE THEN
          EXISTS_TAC `prod_group (G:A group) (product_group (0..n) (\j:num.
              G))`
              THEN
          ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`product_group (0..n) (\j:num. (G:A group))`; `G:A
              group`]
            GROUP_ISOMORPHISMS_PROD_GROUP_SWAP) THEN
          SMT_TAC[GROUP_ISOMORPHISMS_IMP_ISOMORPHISM];
          REWRITE_TAC[CONJUNCT1 PROD_GROUP; CONJUNCT1 PRODUCT_GROUP;
                      FORALL_PAIR_THM; IN_CROSS; o_THM; cartesian_product;
                      IN_ELIM_THM; extensional_arb_lemma; FUN_EQ_THM;
                          RESTRICTION] THEN
          CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[IN_NUMSEG; LE_0]
              THEN
          MAP_EVERY X_GEN_TAC [`t:num->A`; `y:A`] THEN STRIP_TAC THEN
          X_GEN_TAC `j:num` THEN ASM_CASES_TAC `j = SUC n` THEN
          ASM_REWRITE_TAC[LE_REFL] THEN ASM_CASES_TAC `j <= SUC n` THEN
          ASM_REWRITE_TAC[] THEN
          (FIRST_X_ASSUM MATCH_MP_TAC ORELSE
           (CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC)) THEN
          ASM_ARITH_TAC];
        MATCH_MP_TAC HOMEOMORPHIC_MAP_EQ THEN
        EXISTS_TAC `(\p:A#(num->A). RESTRICTION (0..SUC n)
                       (\i. if i = SUC n then FST p else SND p i)) o
                    (\(x:num->A,y:A). y,x)` THEN CONJ_TAC THENL
         [REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_PRODUCT_TOPOLOGY;
                      FORALL_PAIR_THM; IN_CROSS; o_THM; cartesian_product;
                      IN_ELIM_THM; extensional_arb_lemma; FUN_EQ_THM;
                          RESTRICTION] THEN
          CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[IN_NUMSEG; LE_0]
              THEN
          MAP_EVERY X_GEN_TAC [`t:num->A`; `y:A`] THEN STRIP_TAC THEN
          X_GEN_TAC `j:num` THEN ASM_CASES_TAC `j = SUC n` THEN
          ASM_REWRITE_TAC[LE_REFL] THEN ASM_CASES_TAC `j <= SUC n` THEN
          ASM_REWRITE_TAC[] THEN
          (FIRST_X_ASSUM MATCH_MP_TAC ORELSE
           (CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC)) THEN
          ASM_ARITH_TAC;
          MATCH_MP_TAC HOMEOMORPHIC_MAP_COMPOSE THEN
          EXISTS_TAC `prod_topology (top:A topology)
                        (product_topology (0..n) (\j:num. top))` THEN
          ASM_REWRITE_TAC[HOMEOMORPHIC_MAP_SWAP]]]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `e:num->A->real`]
    IDELE_LOG_NORMS_SECTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(num->real)->((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `e:num->A->real`]
    IDELE_LOG_NORMS_KERNEL_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)# (num->A->bool)->bool)->bool`
          STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `e:num->A->real`]
    IDELE_LOG_NORMS_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `e:num->A->real`]
    IDELE_LOG_NORMS_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`]
    UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`]
    OPEN_IN_UNIT_IDELES_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `U0 = unit_ideles_outside (k:A ring) {}` THEN
  ABBREV_TAC `L = \x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
      (num->A->bool)->bool). RESTRICTION (0..n)
     (\j. log(norm(FST x (infinite_place_embedding k ((e:num->A->real)
         j)))))` THEN
  SUBGOAL_THEN `!x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
      (num->A->bool)->bool). RESTRICTION (0..n)
     (\j. log(norm(FST x (infinite_place_embedding k ((e:num->A->real) j))))) =
     (L:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)->num->real) x` (fun th ->
             RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                                     REWRITE_TAC[th]) THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN
  SUBGOAL_THEN `!x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
      (num->A->bool)->bool). x IN U0 ==> ring_unit (adele_ring k) x`
          ASSUME_TAC THENL
   [EXPAND_TAC "U0" THEN SIMP_TAC[unit_ideles_outside; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (unit_group(adele_ring k)) U0) = U0 /\
    group_mul(subgroup_generated (unit_group(adele_ring k)) U0) =
    ring_mul (adele_ring k) /\
    group_id(subgroup_generated (unit_group(adele_ring k)) U0) =
    ring_1 (adele_ring (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(product_group (0..n) (\j:num. ring_additive_group real_ring))
    = cartesian_product (0..n) (\j. (:real)) /\
    group_id(product_group (0..n) (\j:num. ring_additive_group real_ring))
    = RESTRICTION (0..n) (\j. &0) /\
    group_mul(product_group (0..n) (\j:num. ring_additive_group real_ring))
    = (\x y. RESTRICTION (0..n) (\j. x j + y j))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; REAL_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
       (num->A->bool)->bool). ring_unit (adele_ring k) x /\ ring_unit
           (adele_ring k) y
            ==> (L:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
                (num->A->bool)->bool)->num->real) (ring_mul (adele_ring k) x
                    y) =
                RESTRICTION (0..n) (\j. L x j + L y j)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism")) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `open_map (subtopology (idele_topology k) U0,
              product_topology (0..n) (\j:num. euclideanreal))
             (L:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool)->num->real)`
  ASSUME_TAC THENL
   [REWRITE_TAC[open_map; OPEN_IN_SUBTOPOLOGY] THEN
    X_GEN_TAC `u:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `v:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool)->bool`
            STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_INTER] THEN
    X_GEN_TAC `x0:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)` THEN STRIP_TAC THEN
    EXISTS_TAC
     `{y | y IN topspace(product_topology (0..n) (\j:num. euclideanreal)) /\
           ring_mul (adele_ring k) (x0:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)# (num->A->bool)->bool))
             ((s:(num->real)->((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)# (num->A->bool)->bool))
                    (RESTRICTION (0..n)
                (\j. y j - (L:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)->num->real) x0 j))) IN v}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`;
        `idele_topology (k:A ring)`;
        `product_topology (0..n) (\j:num. euclideanreal)`;
        `(\y. x0):(num->real)->((A->complex)->complex)#
            ((A->bool)->(num->A->bool)# (num->A->bool)->bool)`;
        `\y. (s:(num->real)->((A->complex)->complex)#
            ((A->bool)->(num->A->bool)# (num->A->bool)->bool)) (RESTRICTION
                (0..n)
                (\j. y j - (L:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)->num->real) x0 j))`]
        CONTINUOUS_MAP_GROUP_MUL) THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; UNIT_GROUP] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_IDELE_TOPOLOGY;
                     IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(\y. (s:(num->real)->((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool)) (RESTRICTION
               (0..n)
                (\j. y j - (L:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)->num->real) x0 j))) =
        s o (\y. RESTRICTION (0..n) (\j. y j - L x0 j))` SUBST1_TAC THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `product_topology (0..n) (\j:num. euclideanreal)` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE] THEN
      CONJ_TAC THENL [MESON_TAC[RESTRICTION_IN_EXTENSIONAL]; ALL_TAC] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
      REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_PRODUCT_PROJECTION THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                  TOPSPACE_EUCLIDEANREAL; REAL_SUB_REFL] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
          fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism"))
              THEN
        REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                    IN_ELIM_THM] THEN
        ASM_SIMP_TAC[];
        SUBGOAL_THEN `ring_unit (adele_ring k) (x0:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)# (num->A->bool)->bool))` MP_TAC THENL
         [ASM_SIMP_TAC[]; SIMP_TAC[ring_unit] THEN STRIP_TAC] THEN
        ASM_SIMP_TAC[RING_MUL_RID]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; IN_INTER;
                  TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEANREAL]
                    THEN
      X_GEN_TAC `y:num->real` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `RESTRICTION (0..n) (\j. y j - (L:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool)->num->real) x0
               j) IN
        cartesian_product (0..n) (\j:num. (:real))`
      ASSUME_TAC THENL
       [REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_UNIV] THEN
        MESON_TAC[RESTRICTION_IN_EXTENSIONAL; IN];
        ALL_TAC] THEN
      EXISTS_TAC
       `ring_mul (adele_ring k) (x0:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))
          ((s:(num->real)->((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool)) (RESTRICTION
                  (0..n)
             (\j. y j - (L:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)->num->real) x0 j)))` THEN
      SUBGOAL_THEN
       `ring_mul (adele_ring k) (x0:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))
          ((s:(num->real)->((A->complex)->complex)#
              ((A->bool)->(num->A->bool)# (num->A->bool)->bool)) (RESTRICTION
                  (0..n)
             (\j. y j - (L:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)->num->real) x0 j))) IN U0`
      ASSUME_TAC THENL
       [MP_TAC(ASSUME `(U0:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool)->bool) subgroup_of
                         unit_group(adele_ring (k:A ring))`) THEN
        REWRITE_TAC[subgroup_of; UNIT_GROUP; IN_ELIM_THM] THEN
        DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `y IN cartesian_product (0..n) (\j:num. (:real))` THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_UNIV;
                  RESTRICTION; FUN_EQ_THM] THEN
      MESON_TAC[REAL_ARITH `a + (b - a) = b:real`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(U0:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)->bool) IN measure_sets m` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [radon_measure] o CONJUNCT1 o CONJUNCT2 o
      CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [haar_measure]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ASSUME `open_in (idele_topology k) (U0:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool)->bool)`) THEN
    MESON_TAC[borel_in_RULES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (unit_group(adele_ring k))
       (U0:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)->bool)`;
    `subtopology (idele_topology k) (U0:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool)->bool)`;
    `product_group (0..n) (\j:num. ring_additive_group real_ring)`;
    `product_topology (0..n) (\j:num. euclideanreal)`;
    `restrict_measure m (U0:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool)->bool)`;
    `pi_measure n (pushforward_measure (drop:real^1->real) (:real)
                    lebesgue_measure)`;
    `L:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)->num->real`;
    `{group_id(subgroup_generated (unit_group(adele_ring k))
        (U0:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->bool))}`;
    `d:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)->bool`; `U0:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)# (num->A->bool)->bool)->bool`]
   HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF; COUNTABLE_SING; IN_SING] THEN
  ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED; ABELIAN_UNIT_GROUP;
               ABELIAN_PRODUCT_GROUP; ABELIAN_RING_ADDITIVE_GROUP;
               HAAR_MEASURE_RESTRICT_OPEN_SUBGROUP;
               SECOND_COUNTABLE_SUBTOPOLOGY; SECOND_COUNTABLE_IDELE_TOPOLOGY;
               GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
               CONTINUOUS_MAP_FROM_SUBTOPOLOGY; COMPACT_IN_SUBTOPOLOGY;
               GROUP_SETMUL_LID] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC pi_haar THEN REWRITE_TAC[HAAR_MEASURE_REAL_LEBESGUE;
       SECOND_COUNTABLE_EUCLIDEANREAL];
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:num->real` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)# (num->A->bool)->bool)` STRIP_ASSUME_TAC)
             THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism"))
            THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      DISCH_TAC THEN EXISTS_TAC `(s:(num->real)->((A->complex)->complex)#
          ((A->bool)->(num->A->bool)# (num->A->bool)->bool)) y` THEN
              ASM_SIMP_TAC[]];
    FIRST_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism")) THEN
    REWRITE_TAC[group_homomorphism; UNIT_GROUP] THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL
      [`subgroup_generated (unit_group(adele_ring k))
          (U0:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)->bool)`;
       `d:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)->bool`] GROUP_SETMUL_LID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[fundamental_domain; IN_SING] THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
    X_GEN_TAC `x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    EXISTS_TAC `ring_1 (adele_ring (k:A ring)):((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool)` THEN REWRITE_TAC[]
            THEN
    SUBGOAL_THEN `ring_unit (adele_ring k) (x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool))` MP_TAC THENL
     [ASM_SIMP_TAC[]; SIMP_TAC[ring_unit] THEN STRIP_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* There is C > 0 such that for nonnegative Borel h w with each              *)
(* h w t / t integrable on t > 0, a -> product over the infinite places      *)
(* of h w |a at w| is integrable for the S-part measure at the empty set     *)
(* with integral C times the product of those integrals (the form with       *)
(* integrable factors; local copy of                                         *)
(* MEASURE_REAL_INTEGRAL_BOREL_SCALED_MEASURE, FLT/adele_glhaar.ml).         *)
(* ------------------------------------------------------------------------- *)

let S_PART_MEASURE_EMPTY_INTEGRAL_PRODUCT_NORM =
  let borel_scaled =
    let lemma_bor_sup = prove
     (`!(top:A topology) (g:A->real) (t:real).
         borel_measurable_map (top,euclidean) (lift o g)
         ==> borel_in top {x | x IN topspace top /\ t < g x}`,
      REPEAT GEN_TAC THEN REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN] THEN
      DISCH_THEN(MP_TAC o SPEC `{y:real^1 | t < drop y}` o CONJUNCT2) THEN
      REWRITE_TAC[o_THM; IN_ELIM_THM; LIFT_DROP; GSYM OPEN_IN] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]) in
        let RIC = prove
         (`!(g:real->real) (s:real->bool) (c:real).
             ~(c = &0)
             ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on
                 s)`,
          REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
           [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o
              MATCH_MP REAL_INTEGRABLE_LMUL) THEN
            ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
            ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]) in
        prove
       (`!(top:A topology) (m:A measure_space) (m':A measure_space) (a:real)
          (g:A->real).
           &0 < a /\ measure_carrier m = topspace top /\
           measure_carrier m' = topspace top /\
           (!s. borel_in top s
                ==> s IN measure_sets m /\ s IN measure_sets m' /\
                    (s IN measure_finite m' <=> s IN measure_finite m) /\
                    measure_value m' s = a * measure_value m s) /\
           borel_measurable_map (top,euclidean) (lift o g) /\
           (!x. x IN topspace top ==> &0 <= g x)
           ==> (measure_real_integrable m' g <=> measure_real_integrable m g)
               /\
               measure_real_integral m' g = a * measure_real_integral m g`,
        REPEAT GEN_TAC THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rel")
          STRIP_ASSUME_TAC)))) THEN
        SUBGOAL_THEN `~((a:real) = &0)` ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
         `!t. {x | x IN topspace top /\ t < (g:A->real) x} IN measure_sets m /\
              {x | x IN topspace top /\ t < g x} IN measure_sets m' /\
              ({x | x IN topspace top /\ t < g x} IN measure_finite m' <=>
               {x | x IN topspace top /\ t < g x} IN measure_finite m) /\
              measure_value m' {x | x IN topspace top /\ t < g x} =
              a * measure_value m {x | x IN topspace top /\ t < g x}`
        ASSUME_TAC THENL
         [GEN_TAC THEN USE_THEN "rel" MATCH_MP_TAC THEN
          ASM_SIMP_TAC[lemma_bor_sup];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `measure_measurable m (lift o (g:A->real)) /\
          measure_measurable m' (lift o g) /\
          (!x. x IN measure_carrier m ==> &0 <= g x) /\
          (!x. x IN measure_carrier m' ==> &0 <= g x)`
        STRIP_ASSUME_TAC THENL
         [ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL]; ALL_TAC] THEN
        SUBGOAL_THEN
         `measure_real_integrable m' (g:A->real) <=> measure_real_integrable
             m g`
        ASSUME_TAC THENL
         [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_POS] THEN ASM_REWRITE_TAC[] THEN
          ASM_SIMP_TAC[RIC];
          ASM_REWRITE_TAC[]] THEN
        ASM_CASES_TAC `measure_real_integrable m (g:A->real)` THENL
         [ALL_TAC;
          ONCE_REWRITE_TAC[measure_real_integral] THEN
          ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
        SUBGOAL_THEN `measure_real_integrable m' (g:A->real)` ASSUME_TAC THENL
         [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
        MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
          MEASURE_REAL_INTEGRABLE_POS) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  prove
 (`!(k:A ring) (m:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))measure_space).
    number_field k /\
    haar_measure (unit_group(adele_ring k)) (idele_topology k) m
    ==> ?C. &0 < C /\
            !h:(A->real)->real->real.
              (!w. w IN infinite_places k
                   ==> borel_measurable_map (euclideanreal,euclideanreal)
                         (h w) /\
                       (!t. &0 < t ==> &0 <= h w t) /\
                       (\t. h w t * inv t) real_integrable_on {t | &0 < t})
              ==> measure_real_integrable (s_part_measure k {} m)
                    (\a. product (infinite_places k)
                           (\w. h w (norm(FST a
                                   (infinite_place_embedding k w))))) /\
                  measure_real_integral (s_part_measure k {} m)
                    (\a. product (infinite_places k)
                           (\w. h w (norm(FST a
                                   (infinite_place_embedding k w))))) =
                  C * product (infinite_places k)
                        (\w. real_integral {t | &0 < t}
                               (\t. h w t * inv t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(infinite_places (k:A ring) = {})` ASSUME_TAC THENL
   [REWRITE_TAC[infinite_places; IMAGE_EQ_EMPTY] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n (e:num->A->real).
      (!j. j <= n ==> e j IN infinite_places k) /\
      (!w. w IN infinite_places k ==> ?j. j <= n /\ e j = w) /\
      (!i j. i <= n /\ j <= n /\ e i = e j ==> i = j)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `infinite_places (k:A ring)` FINITE_INDEX_NUMSEG) THEN
    ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN
    ABBREV_TAC `N = CARD(infinite_places (k:A ring))` THEN
    SUBGOAL_THEN `1 <= (N:num)` ASSUME_TAC THENL
     [EXPAND_TAC "N" THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`; CARD_EQ_0;
                   FINITE_INFINITE_PLACES];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:num->A->real` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`(N:num) - 1`; `\j. (f:num->A->real)(j + 1)`] THEN
    ASM_REWRITE_TAC[IN_IMAGE; FORALL_IN_IMAGE; IN_NUMSEG] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN EXISTS_TAC `(j:num) + 1` THEN
      REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`w:A->real`; `i:num`] THEN STRIP_TAC THEN
      EXISTS_TAC `(i:num) - 1` THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= (i:num) ==> i - 1 + 1 = i`] THEN
      ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ARITH_RULE `(i:num) + 1 = j + 1 ==> i = j`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_NUMSEG] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
MP_TAC(ISPECL [`k:A ring`; `m:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))measure_space`; `n:num`;
                 `e:num->A->real`] IDELE_LOG_NORMS_PUSHFORWARD_SCALE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `h:(A->real)->real->real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!g:(A->real)->real. product (infinite_places k) g =
                        product (0..n) (\j. g ((e:num->A->real) j))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `infinite_places (k:A ring) = IMAGE (e:num->A->real) (0..n)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_NUMSEG; LE_0] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`e:num->A->real`; `g:(A->real)->real`; `0..n`]
      PRODUCT_IMAGE) THEN
    REWRITE_TAC[IN_NUMSEG; LE_0; o_DEF] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
      (num->A->bool)->bool). x IN (unit_ideles_outside (k:A ring) {}) ==>
          ring_unit (adele_ring k) x`
  ASSUME_TAC THENL
   [SIMP_TAC[unit_ideles_outside; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(unit_ideles_outside (k:A ring) {}) IN measure_sets
      (m:(((A->complex)->complex)# ((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))measure_space)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [radon_measure] o CONJUNCT1 o CONJUNCT2 o
      CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [haar_measure]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`]
      OPEN_IN_UNIT_IDELES_OUTSIDE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[borel_in_RULES];
    ALL_TAC] THEN
  REWRITE_TAC[s_part_measure] THEN
  MP_TAC(ISPECL [`idele_part_at (k:A ring) {}`;
                 `{x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool) | ring_unit (adele_ring k) x}`;
                 `restrict_measure (m:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))measure_space) (unit_ideles_outside
                    (k:A ring) {})`; `(\a:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)# (num->A->bool)->bool).
                    product (infinite_places k) (\w.
                    (h:(A->real)->real->real) w (norm(FST a
                    (infinite_place_embedding k w)))))`]
    MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; IDELE_PART_AT_UNIT];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `(\a:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
      (num->A->bool)->bool). product (infinite_places k) (\w.
          (h:(A->real)->real->real) w (norm(FST a (infinite_place_embedding k
              w))))) o idele_part_at (k:A ring) {} =
                  (\a:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool). product (infinite_places k) (\w.
                    (h:(A->real)->real->real) w (norm(FST a
                    (infinite_place_embedding k w)))))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; idele_part_at; FST]; ALL_TAC] THEN
MP_TAC(ISPECL [`restrict_measure (m:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)# (num->A->bool)->bool))measure_space)
        (unit_ideles_outside (k:A ring) {})`; `(\a:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)# (num->A->bool)->bool). product
                (infinite_places k) (\w. (h:(A->real)->real->real) w
                    (norm(FST a (infinite_place_embedding k w)))))`;
                 `(\y:num->real. product (0..n) (\j.
                    (h:(A->real)->real->real) ((e:num->A->real) j) (exp (y
                    j)))) o (\x:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)# (num->A->bool)->bool).
                    RESTRICTION (0..n) (\j. log(norm(FST x
                    (infinite_place_embedding k ((e:num->A->real) j))))))`]
                    MEASURE_REAL_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool)` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PRODUCT_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION; IN_NUMSEG] THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC EXP_LOG THEN
    REWRITE_TAC[COMPLEX_NORM_NZ] THEN
    MP_TAC(ISPECL [`k:A ring`; `(e:num->A->real) j`]
      INFINITE_PLACE_EMBEDDING) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool)`]
            IDELE_FINITE_PART) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`(\x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
      (num->A->bool)->bool). RESTRICTION (0..n) (\j. log(norm(FST x
          (infinite_place_embedding k ((e:num->A->real) j))))))`;
              `(cartesian_product (0..n) (\j:num. (:real)))`;
                 `restrict_measure (m:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))measure_space) (unit_ideles_outside
                    (k:A ring) {})`; `(\y:num->real. product (0..n) (\j.
                    (h:(A->real)->real->real) ((e:num->A->real) j) (exp (y
                    j))))`]
    MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
SUBGOAL_THEN
   `sigma_finite_measure (pushforward_measure (drop:real^1->real) (:real)
       (lebesgue_measure:(real^1)measure_space)) /\ measure_carrier
           (pushforward_measure (drop:real^1->real) (:real)
               (lebesgue_measure:(real^1)measure_space)) = (:real) /\
    (!u. borel_in euclideanreal u ==> u IN measure_sets (pushforward_measure
        (drop:real^1->real) (:real) (lebesgue_measure:(real^1)measure_space)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC HAAR_MEASURE_REAL_LEBESGUE THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
      MAP_EVERY EXISTS_TAC [`ring_additive_group real_ring`; `euclideanreal`]
          THEN
      ASM_REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEANREAL];
      MP_TAC(ISPECL [`drop:real^1->real`; `(:real)`;
                     `lebesgue_measure:(real^1)measure_space`]
        PUSHFORWARD_MEASURE) THEN
      REWRITE_TAC[IN_UNIV] THEN SIMP_TAC[];
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [radon_measure] o CONJUNCT1 o CONJUNCT2 o
        CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [haar_measure]) THEN
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `topspace (product_topology (0..n) (\j:num. euclideanreal)) =
      (cartesian_product (0..n) (\j:num. (:real)))` ASSUME_TAC THENL
   [REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEANREAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (restrict_measure (m:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)# (num->A->bool)->bool))measure_space)
           (unit_ideles_outside (k:A ring) {})) = (unit_ideles_outside (k:A
               ring) {})`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(\x:((A->complex)->complex)# ((A->bool)->(num->A->bool)#
      (num->A->bool)->bool). RESTRICTION (0..n) (\j. log(norm(FST x
          (infinite_place_embedding k ((e:num->A->real) j))))))`;
              `(cartesian_product (0..n) (\j:num. (:real)))`;
                 `restrict_measure (m:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))measure_space) (unit_ideles_outside
                    (k:A ring) {})`]
    PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!s. borel_in (product_topology (0..n) (\j:num. euclideanreal)) s ==> s IN
       measure_sets (pi_measure n (pushforward_measure (drop:real^1->real)
           (:real) (lebesgue_measure:(real^1)measure_space)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BOREL_IN_PI_MEASURE_SETS THEN
    EXISTS_TAC `euclideanreal` THEN
    ASM_REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEANREAL; TOPSPACE_EUCLIDEANREAL]
        THEN
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `open_in euclideanreal (u:real->bool)` THEN
    MESON_TAC[borel_in_RULES];
    ALL_TAC] THEN
SUBGOAL_THEN `!j. j <= n ==> borel_measurable_map
    (euclideanreal,euclideanreal) ((h:(A->real)->real->real)
        ((e:num->A->real) j)) /\ (!t. &0 < t ==> &0 <= h (e j) t) /\ (\t. h
            (e j) t * inv t) real_integrable_on {t | &0 < t}` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN topspace (product_topology (0..n) (\j:num.
      euclideanreal)) ==> &0 <= (\y:num->real. product (0..n) (\j.
          (h:(A->real)->real->real) ((e:num->A->real) j) (exp (y j)))) x`
              ASSUME_TAC THENL
   [X_GEN_TAC `x:num->real` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC PRODUCT_POS_LE_NUMSEG THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(MP (SPEC `p:num` (ASSUME `!j. j <= n ==> borel_measurable_map
        (euclideanreal,euclideanreal) ((h:(A->real)->real->real)
            ((e:num->A->real) j)) /\ (!t. &0 < t ==> &0 <= h (e j) t) /\ (\t.
                h (e j) t * inv t) real_integrable_on {t | &0 < t}`)) (ASSUME
                    `(p:num) <= n`)) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `borel_measurable_map ((product_topology (0..n) (\j:num.
      euclideanreal)),euclidean) (lift o (\y:num->real. product (0..n) (\j.
          (h:(A->real)->real->real) ((e:num->A->real) j) (exp (y j)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `euclideanreal` THEN
    SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP; CONTINUOUS_MAP_LIFT] THEN
    MP_TAC(ISPECL [`(product_topology (0..n) (\j:num. euclideanreal))`;
      `\j:num y:num->real. (h:(A->real)->real->real) ((e:num->A->real) j)
                             (exp (y j))`; `n:num`]
      BOREL_MEASURABLE_MAP_REAL_PRODUCT_NONNEG) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(MP (SPEC `j:num` (ASSUME `!j. j <= n ==> borel_measurable_map
        (euclideanreal,euclideanreal) ((h:(A->real)->real->real)
            ((e:num->A->real) j)) /\ (!t. &0 < t ==> &0 <= h (e j) t) /\ (\t.
                h (e j) t * inv t) real_integrable_on {t | &0 < t}`)) (ASSUME
                    `(j:num) <= n`)) THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\y:num->real. (h:(A->real)->real->real) ((e:num->A->real) j)
                         (exp (y j))) =
        h (e j) o exp o (\y. y j)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
      EXISTS_TAC `euclideanreal` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclideanreal` THEN
      REWRITE_TAC[CONTINUOUS_MAP_REAL_EXP] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_PRODUCT_PROJECTION THEN
      ASM_REWRITE_TAC[IN_NUMSEG; LE_0];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[REAL_EXP_POS_LT]];
    ALL_TAC] THEN
MP_TAC(ISPECL [`(product_topology (0..n) (\j:num. euclideanreal))`;
    `pi_measure n (pushforward_measure (drop:real^1->real) (:real)
        (lebesgue_measure:(real^1)measure_space))`;
    `pushforward_measure (\x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)# (num->A->bool)->bool). RESTRICTION (0..n)
            (\j. log(norm(FST x (infinite_place_embedding k ((e:num->A->real)
                j)))))) (cartesian_product (0..n) (\j:num. (:real)))
       (restrict_measure (m:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)# (num->A->bool)->bool))measure_space)
               (unit_ideles_outside (k:A ring) {}))`;
    `c:real`; `(\y:num->real. product (0..n) (\j. (h:(A->real)->real->real)
        ((e:num->A->real) j) (exp (y j))))`] borel_scaled) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[PI_MEASURE_CARRIER] THEN
    X_GEN_TAC `s:(num->real)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:(num->real)->bool) SUBSET (cartesian_product (0..n)
        (\j:num. (:real)))` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:(num->real)->bool) IN measure_sets (pi_measure n
        (pushforward_measure (drop:real^1->real) (:real)
            (lebesgue_measure:(real^1)measure_space)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ASSUME `!s. borel_in (product_topology (0..n) (\j:num.
         euclideanreal)) s ==> s IN measure_sets (pi_measure n
             (pushforward_measure (drop:real^1->real) (:real)
                 (lebesgue_measure:(real^1)measure_space)))`) THEN
                    ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "measure_finite")) (concl th))) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
SUBGOAL_THEN
   `!j. j <= n
        ==> measure_real_integrable (pushforward_measure (drop:real^1->real)
            (:real) (lebesgue_measure:(real^1)measure_space))
              (\y. (h:(A->real)->real->real) ((e:num->A->real) j) (exp y)) /\
            (!y. &0 <= h (e j) (exp y)) /\
            measure_real_integral (pushforward_measure (drop:real^1->real)
                (:real) (lebesgue_measure:(real^1)measure_space)) (\y. h (e
                    j) (exp y)) =
            real_integral {t | &0 < t} (\t. h (e j) t * inv t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(MP (SPEC `j:num` (ASSUME `!j. j <= n ==> borel_measurable_map
        (euclideanreal,euclideanreal) ((h:(A->real)->real->real)
            ((e:num->A->real) j)) /\ (!t. &0 < t ==> &0 <= h (e j) t) /\ (\t.
                h (e j) t * inv t) real_integrable_on {t | &0 < t}`)) (ASSUME
                    `(j:num) <= n`)) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!y. &0 <= (h:(A->real)->real->real) ((e:num->A->real) j)
                               (exp y)`
    ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[REAL_EXP_POS_LT];
      ALL_TAC] THEN
    MP_TAC(ISPEC `(h:(A->real)->real->real) ((e:num->A->real) j)`
      REAL_INTEGRAL_EXP_SUBSTITUTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(\y. (h:(A->real)->real->real) ((e:num->A->real) j) (exp y))
      absolutely_real_integrable_on (:real)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE THEN
      ASM_REWRITE_TAC[IN_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPEC `\y. (h:(A->real)->real->real) ((e:num->A->real) j)
                        (exp y)` MEASURE_REAL_INTEGRAL_REAL_LEBESGUE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(pushforward_measure (drop:real^1->real) (:real)
      (lebesgue_measure:(real^1)measure_space))`;
    `\j:num y:real. (h:(A->real)->real->real) ((e:num->A->real) j) (exp y)`;
    `n:num`] PI_MEASURE_REAL_INTEGRAL_PRODUCT) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_UNIV]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC PRODUCT_EQ_NUMSEG THEN ASM_SIMP_TAC[]);;

the_interface := idelespart2_saved_interface;;
