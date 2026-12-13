(* ========================================================================= *)
(* Unfolding of the unipotent periodization against a cuspidal function on   *)
(* adelic GL2: weighted unfolding of group integrals, family_sums over       *)
(* finite supports, box periodization of adelic Haar integrals, the box      *)
(* average of a cuspidal function against a translate (zero), the integral   *)
(* of a cuspidal function times a translate as the integral against a weight *)
(* times the tsum minus the box average, the counting weight of a compact    *)
(* set, and the resulting norm bound.                                        *)
(* General lemmas are top-level theorems.                                    *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: the             *)
(* interface is saved right after the needs block, the real priority         *)
(* is pinned, and the saved interface is restored at the end.                *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 41 theorems of this file are kept.  *)

needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_field.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/classgroup_group.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/integrality.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "Library/rstc.ml";;
needs "Library/dickson.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/minkowski_theory.ml";;
needs "Library/rational_field.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/sl2z.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/sunits.ml";;
needs "Library/representations.ml";;
needs "ANT/absolute_values.ml";;
needs "ANT/places.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/measureintegral.ml";;
needs "FLT/haarmeasure.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/measurel2hilbert.ml";;
needs "FLT/mf_analysis.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/adelic_box.ml";;
needs "FLT/adele_gltopology.ml";;
needs "FLT/adele_glhaar.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/twistedorbital.ml";;
needs "FLT/cuspcyclic.ml";;
needs "FLT/adelicpoisson.ml";;
needs "FLT/spectralcuspintegral.ml";;
needs "FLT/spectralcuspliftconv.ml";;
needs "FLT/spectralcuspadj.ml";;

let cuspunfold_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* An unordered sum with finite support is the finite sum over it.           *)
(* ------------------------------------------------------------------------- *)

let USUM_FINITE_SUPPORT = prove
 (`!(s:B->bool) (f:B->real^N).
     FINITE {x | x IN s /\ ~(f x = vec 0)}
     ==> (f family_sums (vsum {x | x IN s /\ ~(f x = vec 0)} f)) s /\
         family_sum s f = vsum {x | x IN s /\ ~(f x = vec 0)} f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `((f:B->real^N)
                 family_sums (vsum {x | x IN s /\ ~(f x = vec 0)} f))
                 (s:B->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B->bool`; `{x | x IN s /\ ~((f:B->real^N) x = vec 0)}`;
                   `f:B->real^N`;
                   `vsum {x | x IN s /\ ~((f:B->real^N) x = vec 0)} f`]
      FAMILY_SUMS_SUPERSET) THEN
    ANTS_TAC THENL [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
        ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[FAMILY_SUMS_FINITE];
    ASM_REWRITE_TAC[family_sum] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    ASM_MESON_TAC[FAMILY_SUMS_UNIQUE]]);;

(* ------------------------------------------------------------------------- *)
(* A number field has an injective enumeration by the naturals.              *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_INJECTIVE_ENUMERATION = prove
 (`!k:A ring.
     number_field k
     ==> ?R:num->A. IMAGE R (:num) = ring_carrier k /\
                    (!i j. R i = R j ==> i = j)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ring_carrier (k:A ring)` COUNTABLE_AS_INJECTIVE_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
        COUNTABLE_FIELD_OF_FRACTIONS) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; COUNTABLE_RING_OF_INTEGERS];
      MATCH_MP_TAC RING_CHAR_INFINITE THEN ASM_MESON_TAC[number_field]];
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The integral over a restricted measure is the integral of the             *)
(* function cut off outside the set.                                         *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_RESTRICT_MEASURE_IF = prove
 (`!(m:A measure_space) (e:A->bool) (g:A->real^N).
        e IN measure_sets m
        ==> (measure_integrable (restrict_measure m e) g <=>
             measure_integrable m (\x. if x IN e then g x else vec 0)) /\
            measure_integral (restrict_measure m e) g =
            measure_integral m (\x. if x IN e then g x else vec 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[measure_integrable; measure_integral] THEN
  ASM_SIMP_TAC[COND_COMPONENT; VEC_COMPONENT; MEASURE_REAL_INTEGRAL_RESTRICT]);;

(* ------------------------------------------------------------------------- *)
(* An integrable function is measurable.                                     *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRABLE_IMP_MEASURABLE = prove
 (`!m (f:A->real^N). measure_integrable m f ==> measure_measurable m f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[measure_integrable; MEASURE_MEASURABLE_COMPONENTWISE] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN
  REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1] THEN
  DISCH_THEN(MP_TAC o SPECL [`1`; `t:real`]) THEN
  REWRITE_TAC[LE_REFL; LIFT_COMPONENT; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* For ph integrable on compacts with zero averages over a continuous        *)
(* family u, ph times the average of a translated continuous compactly       *)
(* supported f is integrable with integral zero.                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_HAAR_INTEGRAL_MUL_PARAMETRIC_TRANSLATE_ZERO = prove
 (`!(G:A group) (top:A topology) (mG:A measure_space) (topB:B topology)
    (mB:B measure_space) (u:B->A) (kb:A->bool) (ph:A->complex)
    (f:A->complex) (x:A).
     haar_measure G top mG /\ second_countable top /\
     second_countable topB /\ measure_carrier mB = topspace topB /\
     (!v. open_in topB v ==> v IN measure_sets mB) /\
     measure_carrier mB IN measure_finite mB /\
     continuous_map (topB,top) u /\
     compact_in top kb /\ (!b. b IN topspace topB ==> u b IN kb) /\
     (!c. compact_in top c ==> measure_integrable (restrict_measure mG c) ph) /\
     continuous_map (top,euclidean) f /\
     compact_in top
       (top closure_of {g | g IN group_carrier G /\ ~(f g = Cx(&0))}) /\
     x IN group_carrier G /\
     (!z. z IN group_carrier G
          ==> measure_integral mB (\b. ph(group_mul G (u b) z)) = Cx(&0))
     ==> measure_integrable mG
           (\z. ph z * measure_integral mB
                  (\b. f(group_mul G (group_inv G x)
                          (group_mul G (group_inv G (u b)) z)))) /\
         measure_integral mG
           (\z. ph z * measure_integral mB
                  (\b. f(group_mul G (group_inv G x)
                          (group_mul G (group_inv G (u b)) z)))) =
         Cx(&0)`,
  let lc = prove
   (`!G a w:A. a IN group_carrier G /\ w IN group_carrier G
               ==> group_mul G a (group_mul G (group_inv G a) w) = w /\
                   group_mul G (group_inv G a) (group_mul G a w) = w`,
    SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LINV; GROUP_MUL_LID;
             GROUP_INV]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [topological_group]) THEN
  ABBREV_TAC `S = (top:A topology) closure_of
                    {g | g IN group_carrier G /\ ~((f:A->complex) g =
                        Cx(&0))}` THEN
  SUBGOAL_THEN `S SUBSET group_carrier (G:A group)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SMT_TAC[CLOSURE_OF_SUBSET_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN `!g:A. g IN group_carrier G /\ ~(f g = Cx(&0)) ==> g IN S`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "S" THEN
    MP_TAC(ISPECL [`top:A topology`;
      `{g | g IN group_carrier G /\ ~((f:A->complex) g = Cx(&0))}`]
      CLOSURE_OF_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `R = IMAGE (\p:A#A. group_mul G (FST p) (group_mul G (x:A) (SND
      p)))
                        (kb CROSS S)` THEN
  SUBGOAL_THEN `compact_in (top:A topology) R` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_SND; CONTINUOUS_MAP_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `R SUBSET group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN `R IN measure_sets (mG:A measure_space)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CLOSED_IMP_BOREL_IN; COMPACT_IN_IMP_CLOSED_IN]; ALL_TAC] THEN
  ABBREV_TAC `phR = \z:A. if z IN R then (ph:A->complex) z else Cx(&0)` THEN
  SUBGOAL_THEN `measure_integrable (mG:A measure_space) (phR:A->complex)`
      ASSUME_TAC THENL
   [MP_TAC(ISPECL [`mG:A measure_space`; `R:A->bool`; `ph:A->complex`]
      MEASURE_INTEGRAL_RESTRICT_MEASURE_IF) THEN
    ASM_SIMP_TAC[COMPLEX_VEC_0] THEN EXPAND_TAC "phR" THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Th = \p:B#A. (phR:A->complex)(SND p) *
     f(group_mul G (group_inv G (x:A))
        (group_mul G (group_inv G ((u:B->A)(FST p))) (SND p)))` THEN
  SUBGOAL_THEN
   `!b z. b IN topspace topB /\ z IN group_carrier G
          ==> (Th:B#A->complex)(b,z) =
              ph z * f(group_mul G (group_inv G (x:A))
                        (group_mul G (group_inv G ((u:B->A) b)) z))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "Th" THEN EXPAND_TAC "phR" THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:B->A) b IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
    ASM_CASES_TAC
     `(f:A->complex)(group_mul G (group_inv G (x:A))
        (group_mul G (group_inv G ((u:B->A) b)) z)) = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    SUBGOAL_THEN `(z:A) IN R` (fun th -> ASM_SMT_TAC[th]) THEN
    EXPAND_TAC "R" THEN REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY EXISTS_TAC
     [`(u:B->A) b`;
      `group_mul G (group_inv G (x:A)) (group_mul G (group_inv G ((u:B->A) b))
          z)`] THEN
    ASM_SIMP_TAC[lc; GROUP_INV; GROUP_MUL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `sigma_finite_measure (mG:A measure_space)` ASSUME_TAC THENL
   [ASM_SMT_TAC[HAAR_MEASURE_SIGMA_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN `sigma_finite_measure (mB:B measure_space)` ASSUME_TAC THENL
   [REWRITE_TAC[sigma_finite_measure] THEN
    EXISTS_TAC `{measure_carrier (mB:B measure_space)}` THEN
    ASM_REWRITE_TAC[COUNTABLE_SING; UNIONS_1; SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b. b IN topspace topB ==> (u:B->A) b IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN `!v. open_in top v ==> v IN measure_sets (mG:A measure_space)`
  ASSUME_TAC THENL [ASM_SMT_TAC[OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?C. &0 < C /\ !g:A. g IN group_carrier G ==> norm((f:A->complex) g) <= C`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `compact_in euclidean (IMAGE (f:A->complex) S)` MP_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A` THEN
    DISCH_TAC THEN ASM_CASES_TAC `(f:A->complex) g = Cx(&0)` THEN
    ASM_SMT_TAC[COMPLEX_NORM_0; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (prod_topology (topB:B topology) (top:A topology),top)
      (\p. group_mul G (group_inv G (x:A))
             (group_mul G (group_inv G ((u:B->A)(FST p))) (SND p)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; GROUP_INV]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_SND] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\p:B#A. (u:B->A)(FST p)) = u o FST` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `topB:B topology` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure (mB:B measure_space) (mG:A measure_space))
      (\p. (f:A->complex)(group_mul G (group_inv G (x:A))
             (group_mul G (group_inv G ((u:B->A)(FST p))) (SND p))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROD_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    MAP_EVERY EXISTS_TAC [`topB:B topology`; `top:A topology`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\p. (f:A->complex)(group_mul G (group_inv G (x:A))
             (group_mul G (group_inv G ((u:B->A)(FST p))) (SND p)))) =
      f o (\p. group_mul G (group_inv G x)
             (group_mul G (group_inv G (u(FST p))) (SND p)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure (mB:B measure_space) (mG:A measure_space))
      (\p. (phR:A->complex)(SND p))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`mB:B measure_space`; `mG:A measure_space`;
      `\b:B. Cx(&0)`; `phR:A->complex`] MEASURE_MEASURABLE_PROD_FST_SND) THEN
    ASM_SIMP_TAC[MEASURE_INTEGRABLE_IMP_MEASURABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure (mB:B measure_space) (mG:A measure_space))
      (Th:B#A->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Th" THEN
    MATCH_MP_TAC(GEN_ALL(CONJUNCT1(SPEC_ALL
        MEASURE_MEASURABLE_COMPLEX_MUL_CNJ)))
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable (mG:A measure_space)
      (\z. C * norm((phR:A->complex) z))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`mG:A measure_space`; `\z. norm((phR:A->complex) z)`;
      `C:real`] MEASURE_REAL_INTEGRAL_LMUL) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable
      (prod_measure (mB:B measure_space) (mG:A measure_space))
      (\p. C * norm((phR:A->complex)(SND p)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROD_TONELLI_SWAP THEN ASM_REWRITE_TAC[SND] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `lift o (\p:B#A. C * norm((phR:A->complex)(SND p))) =
        (\y:complex. C % lift(norm y)) o (\p. phR(SND p))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_CMUL THEN
      MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_AT_ID];
      ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE; REAL_LT_IMP_LE];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_CONST];
      SUBGOAL_THEN
       `!c. measure_real_integrable (mG:A measure_space)
              (\y. (C * norm((phR:A->complex) y)) * c)`
      ASSUME_TAC THENL
       [GEN_TAC THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
        MP_TAC(ISPECL [`mG:A measure_space`;
          `\z. C * norm((phR:A->complex) z)`; `c:real`]
          MEASURE_REAL_INTEGRAL_LMUL) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable
      (prod_measure (mB:B measure_space) (mG:A measure_space))
      (Th:B#A->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRABLE_OF_NORM_INTEGRABLE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_DOMINATED THEN
    EXISTS_TAC `\p:B#A. C * norm((phR:A->complex)(SND p))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `lift o (\p. norm((Th:B#A->complex) p)) =
        (\y:complex. lift(norm y)) o Th`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN
      MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_AT_ID];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM; PROD_MEASURE_CARRIER; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`b:B`; `z:A`] THEN STRIP_TAC THEN
    EXPAND_TAC "Th" THEN REWRITE_TAC[NORM_POS_LE; COMPLEX_NORM_MUL; SND; FST]
        THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `(u:B->A) b IN group_carrier G /\ (z:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mB:B measure_space`; `mG:A measure_space`;
    `Th:B#A->complex`] PROD_FUBINI_VECTOR_SWAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier G
        ==> measure_integral mB (\b. (Th:B#A->complex)(b,z)) =
            ph z * measure_integral mB
              (\b. f(group_mul G (group_inv G (x:A))
                      (group_mul G (group_inv G ((u:B->A) b)) z)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]
       THEN
    MP_TAC(ISPECL [`mB:B measure_space`; `\b. (Th:B#A->complex)(b,z)`;
      `\b. (ph:A->complex) z * f(group_mul G (group_inv G (x:A))
                      (group_mul G (group_inv G ((u:B->A) b)) z))`]
      MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mG:A measure_space`;
    `\y. measure_integral mB (\b. (Th:B#A->complex)(b,y))`;
    `\z. (ph:A->complex) z * measure_integral mB
              (\b. f(group_mul G (group_inv G (x:A))
                      (group_mul G (group_inv G ((u:B->A) b)) z)))`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `pushforward_measure (\p:B#A. FST p,group_mul G ((u:B->A)(FST p)) (SND p))
      (measure_carrier mB CROSS group_carrier G) (prod_measure mB mG) =
    prod_measure (mB:B measure_space) (mG:A measure_space)`
  (LABEL_TAC "sh") THENL
   [MATCH_MP_TAC PROD_MEASURE_SHEAR THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mG:A measure_space`;
        `topB:B topology`; `mB:B measure_space`; `u:B->A`]
        HAAR_PROD_MEASURE_SHEAR_SETS) THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mG:A measure_space`;
        `topB:B topology`; `mB:B measure_space`;
        `\b:B. group_inv G ((u:B->A) b)`] HAAR_PROD_MEASURE_SHEAR_SETS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  USE_THEN "sh" (fun sh -> MP_TAC(REWRITE_RULE[sh] (ISPECL
    [`\p:B#A. FST p,group_mul G ((u:B->A)(FST p)) (SND p)`;
     `measure_carrier (mB:B measure_space) CROSS group_carrier (G:A group)`;
     `prod_measure (mB:B measure_space) (mG:A measure_space)`;
     `Th:B#A->complex`] MEASURE_INTEGRAL_PUSHFORWARD))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PROD_MEASURE_CARRIER; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`b:B`; `z:A`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`mB:B measure_space`; `mG:A measure_space`;
    `(Th:B#A->complex) o
     (\p:B#A. FST p,group_mul G ((u:B->A)(FST p)) (SND p))`]
    PROD_FUBINI_VECTOR_SWAP) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[o_THM; FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier G
        ==> measure_integral mB
              (\b. (Th:B#A->complex)(b,group_mul G ((u:B->A) b) y)) =
            Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `f(group_mul G (group_inv G (x:A)) y) *
      measure_integral mB (\b. (ph:A->complex)(group_mul G ((u:B->A) b) y))`
          THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[COMPLEX_MUL_RZERO]] THEN
    REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    MP_TAC(ISPECL [`mB:B measure_space`;
      `\b. (Th:B#A->complex)(b,group_mul G ((u:B->A) b) y)`;
      `\b. (f:A->complex)(group_mul G (group_inv G (x:A)) y) *
           (ph:A->complex)(group_mul G ((u:B->A) b) y)`]
      MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:B->A) b IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "Th" THEN EXPAND_TAC "phR" THEN REWRITE_TAC[FST; SND] THEN
    ASM_SIMP_TAC[lc; GROUP_INV; GROUP_MUL] THEN
    ASM_CASES_TAC `(f:A->complex)(group_mul G (group_inv G (x:A)) y) = Cx(&0)`
        THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
    SUBGOAL_THEN `group_mul G ((u:B->A) b) y IN R` (fun th ->
      REWRITE_TAC[th; COMPLEX_MUL_SYM]) THEN
    EXPAND_TAC "R" THEN REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY EXISTS_TAC
     [`(u:B->A) b`; `group_mul G (group_inv G (x:A)) y`] THEN
    ASM_SIMP_TAC[lc; GROUP_INV; GROUP_MUL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV; GROUP_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mG:A measure_space`;
    `\y. measure_integral mB
           (\b. (Th:B#A->complex)(b,group_mul G ((u:B->A) b) y))`]
    MEASURE_INTEGRAL_ZERO_ON) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[COMPLEX_VEC_0]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication by a nonzero constant preserves integrability.             *)
(* ------------------------------------------------------------------------- *)

let REAL_INTEGRABLE_ON_LMUL_EQ = prove
 (`!(g:real->real) (s:real->bool) (c:real).
     ~(c = &0)
     ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on s)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o
      MATCH_MP REAL_INTEGRABLE_LMUL) THEN
    ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
    ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]);;

(* ------------------------------------------------------------------------- *)
(* Real integrability for a positively scaled measure.                       *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRABLE_MEASURE_SCALE = prove
 (`!(m:A measure_space) (c:real) (g:A->real).
     &0 < c
     ==> (measure_real_integrable (measure_scale c m) g <=>
          measure_real_integrable m g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((c:real) = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[measure_real_integrable; measure_measurable;
               MEASURE_SCALE_COMPONENTS; REAL_INTEGRABLE_ON_LMUL_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The integral for a positively scaled measure is the scaled integral.      *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_MEASURE_SCALE = prove
 (`!(m:A measure_space) (c:real) (f:A->real^N).
     &0 < c
     ==> (measure_integrable (measure_scale c m) f <=>
          measure_integrable m f) /\
         measure_integral (measure_scale c m) f = c % measure_integral m f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_integrable (measure_scale c m) (f:A->real^N) <=>
    measure_integrable m f`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[measure_integrable; MEASURE_REAL_INTEGRABLE_MEASURE_SCALE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_integral] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT; VEC_COMPONENT;
               REAL_MUL_RZERO; MEASURE_REAL_INTEGRAL_MEASURE_SCALE]);;

(* ------------------------------------------------------------------------- *)
(* On adelic GL2: a cuspidal ph times the box average of a translated        *)
(* continuous compactly supported f has integral zero.                       *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_INTEGRAL_MUL_BOX_AVERAGE_EQ_ZERO = prove
 (`!(k:A ring)
    (mG:((((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)
        measure_space)
    (mA:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))
        measure_space) (w0:num->A)
    (ph:((((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)
        ->complex)
    (f:((((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)
        ->complex)
    (x:((((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)).
     number_field k /\
     haar_measure (general_linear_group(adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k)) mG /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) mA /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w0 /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     (!c. compact_in (general_linear_topology (adele_ring k) (adele_topology
         k)) c
          ==> measure_integrable (restrict_measure mG c) ph) /\
     cuspidal_fn (general_linear_group(adele_ring k))
       (measure_scale (inv(measure_value mA (adelic_box k w0)))
          (restrict_measure mA (adelic_box k w0)))
       (\t. ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                      (ring_1(adele_ring k))) ph /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean) f
           /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
       (general_linear_topology (adele_ring k) (adele_topology k) closure_of
        {g | g IN group_carrier(general_linear_group(adele_ring k)) /\
             ~(f g = Cx(&0))})
     ==> measure_integrable mG
           (\z. ph z *
                measure_integral
                  (measure_scale (inv(measure_value mA (adelic_box k w0)))
                     (restrict_measure mA (adelic_box k w0)))
                  (\t. f(group_mul (general_linear_group(adele_ring k))
                          (group_inv (general_linear_group(adele_ring k)) x)
                          (group_mul (general_linear_group(adele_ring k))
                            (group_inv (general_linear_group(adele_ring k))
                              (ring_mat2 (ring_1(adele_ring k)) t
                                 (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                            z)))) /\
         measure_integral mG
           (\z. ph z *
                measure_integral
                  (measure_scale (inv(measure_value mA (adelic_box k w0)))
                     (restrict_measure mA (adelic_box k w0)))
                  (\t. f(group_mul (general_linear_group(adele_ring k))
                          (group_inv (general_linear_group(adele_ring k)) x)
                          (group_mul (general_linear_group(adele_ring k))
                            (group_inv (general_linear_group(adele_ring k))
                              (ring_mat2 (ring_1(adele_ring k)) t
                                 (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                            z)))) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w0:num->A`;
    `mA:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))
        measure_space`;
    `measure_scale (inv(measure_value mA (adelic_box (k:A ring) w0)))
       (restrict_measure (mA:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)) measure_space) (adelic_box k w0))`]
    ADELIC_BOX_HAAR_MEASURE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `K:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))
       ->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CONTINUOUS_MAP_ADELE_UNIPOTENT_GL2) THEN
  ABBREV_TAC `nu = measure_scale (inv(measure_value mA (adelic_box (k:A ring)
      w0)))
       (restrict_measure (mA:(((A->real^2)->real^2)#((A->bool)->(num->A->
           bool)#(num->A->bool)->bool)) measure_space) (adelic_box k w0))` THEN
  SUBGOAL_THEN `measure_carrier (nu:(((A->real^2)->real^2)#((A->bool)->(num->
      A->bool)#(num->A->bool)->bool)) measure_space) =
                topspace(subtopology (adele_topology(k:A ring)) (adelic_box k
                    w0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!v. open_in (subtopology (adele_topology(k:A ring))
      (adelic_box k w0)) v ==> v IN measure_sets (nu:(((A->real^2)->real^2)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) measure_space)`
  ASSUME_TAC THENL
   [REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[INTER_COMM];
    ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map (subtopology (adele_topology(k:A ring))
      (adelic_box k w0), general_linear_topology (adele_ring(k:A ring))
          (adele_topology k):
     ((((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2)topology) (\t. ring_mat2 (ring_1(adele_ring(k:A ring))) t
             (ring_0(adele_ring k))
                  (ring_1(adele_ring k)))` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `compact_in (general_linear_topology (adele_ring(k:A ring))
      (adele_topology k):
     ((((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2)topology) (IMAGE (\t. ring_mat2 (ring_1(adele_ring(k:A
             ring))) t (ring_0(adele_ring k))
                  (ring_1(adele_ring k))) (K:(((A->real^2)->real^2)#((A->
                      bool)->(num->A->bool)#(num->A->bool)->bool))->bool))`
                          ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `adele_topology(k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b. b IN topspace(subtopology (adele_topology(k:A ring))
      (adelic_box k w0))
       ==> ring_mat2 (ring_1(adele_ring k)) b (ring_0(adele_ring k))
             (ring_1(adele_ring k)) IN IMAGE (\t. ring_mat2
                 (ring_1(adele_ring(k:A ring))) t (ring_0(adele_ring k))
                  (ring_1(adele_ring k))) (K:(((A->real^2)->real^2)#((A->
                      bool)->(num->A->bool)#(num->A->bool)->bool))->bool)`
                          ASSUME_TAC THENL
   [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `b:(((A->real^2)->real^2)#((A->
        bool)->(num->A->bool)#(num->A->bool)->bool))` THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN group_carrier(general_linear_group(adele_ring k))
       ==> measure_integral (nu:(((A->real^2)->real^2)#((A->bool)->(num->A->
           bool)#(num->A->bool)->bool)) measure_space)
             (\b. (ph:((((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))^2^2)->complex)(group_mul
                     (general_linear_group(adele_ring k))
                    (ring_mat2 (ring_1(adele_ring k)) b (ring_0(adele_ring k))
                       (ring_1(adele_ring k))) z)) = Cx(&0)` ASSUME_TAC THENL
   [UNDISCH_TAC `cuspidal_fn (general_linear_group(adele_ring(k:A ring)))
                  (nu:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->
                      A->bool)->bool)) measure_space) (\t. ring_mat2
                          (ring_1(adele_ring(k:A ring))) t (ring_0(adele_ring
                              k))
                  (ring_1(adele_ring k))) (ph:((((A->real^2)->real^2)#((A->
                      bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->
                          complex)` THEN
    REWRITE_TAC[cuspidal_fn; constant_term];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`general_linear_group(adele_ring(k:A ring)):((((A->real^2)->
      real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
    `general_linear_topology (adele_ring(k:A ring)) (adele_topology k):
     ((((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2)topology`; `mG:((((A->real^2)->real^2)#((A->bool)->(num->
             A->bool)#(num->A->bool)->bool))^2^2) measure_space`; `subtopology
                 (adele_topology(k:A ring)) (adelic_box k w0)`; `nu:(((A->
                     real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
                         bool)->bool)) measure_space`;
    `(\t. ring_mat2 (ring_1(adele_ring(k:A ring))) t (ring_0(adele_ring k))
                  (ring_1(adele_ring k)))`; `IMAGE (\t. ring_mat2
                      (ring_1(adele_ring(k:A ring))) t (ring_0(adele_ring k))
                  (ring_1(adele_ring k))) (K:(((A->real^2)->real^2)#((A->
                      bool)->(num->A->bool)#(num->A->bool)->bool))->bool)`;
                          `ph:((((A->real^2)->real^2)#((A->bool)->(num->A->
                              bool)#(num->A->bool)->bool))^2^2)->complex`;
    `f:((((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)->complex`; `x:((((A->real^2)->real^2)#((A->bool)->(num->
            A->bool)#(num->A->bool)->bool))^2^2)`]
    GROUP_HAAR_INTEGRAL_MUL_PARAMETRIC_TRANSLATE_ZERO) THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY;
    SECOND_COUNTABLE_SUBTOPOLOGY; SECOND_COUNTABLE_ADELE_TOPOLOGY] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM SET_TAC[]; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Only finitely many translates of a compact set by elements of k meet      *)
(* another compact set.                                                      *)
(* ------------------------------------------------------------------------- *)

let ADELE_MAP_ENUMERATION_TRANSLATE_COMPACT_FINITE = prove
 (`!(k:A ring) (E:num->A) (K:(((A->real^2)->real^2)#((A->bool)->(num->A->
     bool)#(num->A->bool)->bool))->bool) (C:(((A->real^2)->real^2)#((A->
         bool)->(num->A->bool)#(num->A->bool)->bool))->bool).
     number_field k /\ (!i j. E i = E j ==> i = j) /\
     (!n. E n IN ring_carrier k) /\
     compact_in (adele_topology k) K /\ compact_in (adele_topology k) C
     ==> FINITE {n | ?t. t IN K /\
                         ring_add (adele_ring k) t (adele_map k (E n)) IN C}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring] o
    MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  ABBREV_TAC `D = IMAGE (\p:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))#(((A->real^2)->real^2)#((A->bool)->(num->A->
          bool)#(num->A->bool)->bool)).
      ring_add (adele_ring(k:A ring)) (ring_neg (adele_ring k) (FST p)) (SND p))
      (K CROSS C)` THEN
  SUBGOAL_THEN `compact_in (adele_topology(k:A ring)) D` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (adele_topology(k:A ring)) (adele_topology k)`
        THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
    SUBGOAL_THEN
     `(\p:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))#(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool)).
        ring_add (adele_ring(k:A ring)) (ring_neg (adele_ring k) (FST p)) (SND
            p)) =
      (\z. ring_add (adele_ring k) (FST z) (SND z)) o
      (\p. ring_neg (adele_ring k) (FST p),SND p)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (adele_topology(k:A ring)) (adele_topology k)`
        THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; ETA_AX] THEN
    REWRITE_TAC[CONTINUOUS_MAP_SND] THEN
    SUBGOAL_THEN
     `(\p:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))#(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool)). ring_neg (adele_ring(k:A ring)) (FST p)) =
      ring_neg (adele_ring k) o FST`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology(k:A ring)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{n | (E:num->A) n IN
                   {b | b IN ring_carrier k /\ adele_map k b IN D}}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE_INJ THEN
       ASM_SIMP_TAC[ADELE_MAP_FINITE_IN_COMPACT] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(((A->real^2)->real^2)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "D" THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `(t:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))),ring_add (adele_ring k) (t:(((A->real^2)->real^2)#((A->bool)->
           (num->A->bool)#(num->A->bool)->bool))) (adele_map k ((E:num->A)
               n))` THEN
  ASM_REWRITE_TAC[IN_CROSS; FST; SND] THEN
  SUBGOAL_THEN `(t:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))) IN ring_carrier(adele_ring(k:A ring)) /\
                adele_map k ((E:num->A) n) IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET];
       ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET; FORALL_IN_IMAGE]
        THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_ASSOC; RING_NEG; RING_ADD_LNEG; RING_ADD_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* On an abelian group a left invariant measure is right invariant.          *)
(* ------------------------------------------------------------------------- *)

let LEFT_INVARIANT_ABELIAN_IMP_RIGHT_INVARIANT_MEASURE = prove
 (`!(G:A group) (m:A measure_space).
        abelian_group G /\ left_invariant_measure G m
        ==> right_invariant_measure G m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[left_invariant_measure; right_invariant_measure] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MP_TAC(ISPECL [`\x:A. x`; `\x. group_mul G x (a:A)`; `group_mul G (a:A)`;
                 `group_carrier G:A->bool`; `group_carrier G:A->bool`;
                 `m:A measure_space`] PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL] THEN ASM_MESON_TAC[abelian_group]; ALL_TAC] THEN
  MP_TAC(ISPEC `m:A measure_space` PUSHFORWARD_MEASURE_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The adelic Haar integral is invariant under negation.                     *)
(* ------------------------------------------------------------------------- *)

let ADELE_HAAR_INTEGRAL_NEG = prove
 (`!(k:A ring) (mA:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool)) measure_space) (h:(((A->real^2)->real^2)#((A->bool)->(num->
         A->bool)#(num->A->bool)->bool))->real^N).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) mA
     ==> (measure_integrable mA (\t. h(ring_neg (adele_ring k) t)) <=>
          measure_integrable mA h) /\
         measure_integral mA (\t. h(ring_neg (adele_ring k) t)) =
         measure_integral mA h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_additive_group(adele_ring(k:A ring))`;
    `adele_topology(k:A ring)`; `mA:(((A->real^2)->real^2)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool)) measure_space`]
    HAAR_MEASURE_PUSHFORWARD_INV) THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_ADELE_TOPOLOGY] THEN ANTS_TAC THENL
   [MATCH_MP_TAC LEFT_INVARIANT_ABELIAN_IMP_RIGHT_INVARIANT_MEASURE THEN
    REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP] THEN ASM_MESON_TAC[haar_measure];
    ALL_TAC] THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_neg (adele_ring(k:A ring))`;
    `ring_carrier(adele_ring(k:A ring))`; `mA:(((A->real^2)->real^2)#((A->
        bool)->(num->A->bool)#(num->A->bool)->bool)) measure_space`;
    `h:(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))->real^N`] MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; RING_NEG];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An integrable function is integrable on a measurable subset.              *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRABLE_RESTRICT_MEASURE_OF_INTEGRABLE = prove
 (`!(m:A measure_space) (e:A->bool) (g:A->real^N).
        e IN measure_sets m /\ measure_integrable m g
        ==> measure_integrable (restrict_measure m e) g`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_RESTRICT_MEASURE_IF] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[measure_integrable; COND_COMPONENT; VEC_COMPONENT] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o BETA_RULE o
    GEN_REWRITE_RULE I [MEASURE_REAL_INTEGRABLE_ABS_EQ]) THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CASES_ZERO] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. abs(if x IN e then (g:A->real^N) x$i else &0)`;
    `\x:A. abs((g:A->real^N) x$i)`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_ABS THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CASES_ZERO];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A translate of a continuous compactly supported function on a             *)
(* topological ring is continuous, compactly supported and integrable.       *)
(* ------------------------------------------------------------------------- *)

let TOPOLOGICAL_RING_HAAR_TRANSLATE_COMPACT_SUPPORT = prove
 (`!(r:A ring) top (m:A measure_space) (h:A->complex) (C:A->bool) a.
     topological_ring r top /\
     haar_measure (ring_additive_group r) top m /\
     continuous_map (top,euclidean) h /\ compact_in top C /\
     (!x. x IN topspace top /\ ~(x IN C) ==> h x = Cx(&0)) /\
     a IN ring_carrier r
     ==> continuous_map (top,euclidean) (\t. h(ring_add r t a)) /\
         compact_in top (IMAGE (\x. ring_add r x (ring_neg r a)) C) /\
         (!x. x IN topspace top /\
              ~(x IN IMAGE (\x. ring_add r x (ring_neg r a)) C)
              ==> h(ring_add r x a) = Cx(&0)) /\
         measure_integrable m (\t. h(ring_add r t a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
  SUBGOAL_THEN
   `!b:A. b IN ring_carrier r
          ==> continuous_map (top,top) (\t. ring_add r t b)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\t:A. ring_add r t b) =
                  (\z. ring_add r (FST z) (SND z)) o (\t. t,b)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map (top,euclidean) (\t:A. (h:A->complex)(ring_add
      r t a))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\t:A. (h:A->complex)(ring_add r t a)) = h o (\t. ring_add r
       t a)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `top:A topology` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `compact_in top (IMAGE (\x:A. ring_add r x (ring_neg r a)) C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
    ASM_SIMP_TAC[RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN topspace top /\
          ~(x IN IMAGE (\x. ring_add r x (ring_neg r a)) C)
          ==> (h:A->complex)(ring_add r x a) = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    UNDISCH_TAC `~((x:A) IN IMAGE (\x. ring_add r x (ring_neg r a)) C)` THEN
    REWRITE_TAC[IN_IMAGE; CONTRAPOS_THM] THEN DISCH_TAC THEN
    EXISTS_TAC `ring_add r (x:A) a` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM RING_ADD_ASSOC; RING_NEG; RING_ADD_RNEG;
                 RING_ADD_RZERO; RING_ADD] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
  MAP_EVERY EXISTS_TAC
   [`ring_additive_group (r:A ring)`; `top:A topology`;
    `IMAGE (\x:A. ring_add r x (ring_neg r a)) C`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A compactly supported adelic integral is a finite sum of the box          *)
(* integrals of the translates by elements of k.                             *)
(* ------------------------------------------------------------------------- *)

let ADELE_HAAR_INTEGRAL_BOX_PERIODIZATION_VSUM = prove
 (`!(k:A ring) (mA:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool)) measure_space) (w:num->A) (R:num->A)
    (h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))->complex) (C:(((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool))->bool).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) mA /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w /\
     IMAGE R (:num) = ring_carrier k /\ (!i j. R i = R j ==> i = j) /\
     continuous_map (adele_topology k,euclidean) h /\
     compact_in (adele_topology k) C /\
     (!x. x IN topspace(adele_topology k) /\ ~(x IN C) ==> h x = Cx(&0))
     ==> FINITE {n | ?t. t IN adelic_box k w /\
                         ring_add (adele_ring k) t (adele_map k (R n)) IN C} /\
         measure_integral mA h =
         vsum {n | ?t. t IN adelic_box k w /\
                       ring_add (adele_ring k) t (adele_map k (R n)) IN C}
              (\n. measure_integral (restrict_measure mA (adelic_box k w))
                     (\t. h(ring_add (adele_ring k) t (adele_map k (R n)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = {n | ?t. t IN adelic_box (k:A ring) w /\
       ring_add (adele_ring k) t (adele_map k ((R:num->A) n)) IN C}` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  SUBGOAL_THEN `!n. (R:num->A) n IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (R:num->A) (:num) = ring_carrier k` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. adele_map k ((R:num->A) n) IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:num->A`] ADELIC_BOX_COMPACT_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE (S:num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{n | ?t. t IN K /\
      ring_add (adele_ring(k:A ring)) t (adele_map k ((R:num->A) n)) IN C}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ADELE_MAP_ENUMERATION_TRANSLATE_COMPACT_FINITE THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_SMT_TAC[SUBSET]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `adelic_box (k:A ring) w IN measure_sets mA` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
      MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. measure_integrable mA
          (\t. (h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
              A->bool)->bool))->complex)
               (ring_add (adele_ring k) t (adele_map k ((R:num->A) n))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`adele_ring(k:A ring)`; `adele_topology(k:A ring)`;
      `mA:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)) measure_space`; `h:(((A->complex)->complex)#((A->bool)->
              (num->A->bool)#(num->A->bool)->bool))->complex`; `C:(((A->
                  complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                      bool)->bool))->bool`;
      `adele_map k ((R:num->A) n)`]
      TOPOLOGICAL_RING_HAAR_TRANSLATE_COMPACT_SUPPORT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_integrable mA (h:(((A->complex)->complex)#((A->bool)->
      (num->A->bool)#(num->A->bool)->bool))->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
    MAP_EVERY EXISTS_TAC
     [`ring_additive_group(adele_ring(k:A ring))`; `adele_topology(k:A ring)`;
      `C:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))->bool`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(adele_ring k) /\ ~(x IN C)
        ==> (h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))->complex) x = Cx(&0)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[topological_ring]) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `adelic_box (k:A ring) w SUBSET ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[topological_ring]) THEN
    ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET_TRANS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `mA:(((A->complex)->complex)#((A->bool)->(num->
      A->bool)#(num->A->bool)->bool)) measure_space`; `w:num->A`;
    `R:num->A`; `h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
        A->bool)->bool))->complex`] ADELIC_BOX_INTEGRAL_PERIODIZATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL [`restrict_measure mA (adelic_box (k:A ring) w)`;
    `\n t. (h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))->complex)
             (ring_add (adele_ring k) t (adele_map k ((R:num->A) n)))`;
    `S:num->bool`] MEASURE_INTEGRAL_VSUM) THEN
  ASM_SIMP_TAC[MEASURE_INTEGRABLE_RESTRICT_MEASURE_OF_INTEGRABLE] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC(GEN_ALL(MATCH_MP (TAUT `(p ==> q /\ r) ==> (p ==> r)`)
    (SPEC_ALL MEASURE_INTEGRAL_EQ_ON))) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `t:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. ~(n IN S)
        ==> (h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))->complex)
              (ring_add (adele_ring k) t (adele_map k ((R:num->A) n))) =
            Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `t:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_ADD; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. (h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))->complex)
            (ring_add (adele_ring k) t (adele_map k ((R:num->A) n)))) sums
     vsum S (\n. h(ring_add (adele_ring k) t (adele_map k (R n))))) (from 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FROM_0] THEN
    MP_TAC(ISPECL [`\n. (h:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))->complex)
            (ring_add (adele_ring k) t (adele_map k ((R:num->A) n)))`;
      `S:num->bool`; `(:num)`] SERIES_FINITE_SUPPORT) THEN
    REWRITE_TAC[INTER_UNIV; IN_UNIV; COMPLEX_VEC_0] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_summable (from 0)
     (\n. norm((h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
         A->bool)->bool))->complex)
            (ring_add (adele_ring k) t (adele_map k ((R:num->A) n)))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[real_summable; FROM_0] THEN
    EXISTS_TAC `sum S (\n. norm((h:(((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))->complex)
            (ring_add (adele_ring k) t (adele_map k ((R:num->A) n)))))` THEN
    MP_TAC(ISPECL [`\n. norm((h:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))->complex)
            (ring_add (adele_ring k) t (adele_map k ((R:num->A) n))))`;
      `S:num->bool`; `(:num)`] REAL_SERIES_FINITE_SUPPORT) THEN
    REWRITE_TAC[INTER_UNIV; IN_UNIV] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[COMPLEX_NORM_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* N(s) * N(t) = N(s + t) for the unipotent matrices of GL2.                 *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_GROUP_UNIPOTENT_MUL = prove
 (`!(r:A ring) s t.
     s IN ring_carrier r /\ t IN ring_carrier r
     ==> group_mul (general_linear_group r)
           (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r))
           (ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r)):A^2^2 =
         ring_mat2 (ring_1 r) (ring_add r s t) (ring_0 r) (ring_1 r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
               RING_ADD_LZERO; RING_ADD_RZERO; RING_0; RING_1] THEN
  ASM_MESON_TAC[RING_ADD_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of N(t) is N(--t).                                            *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_GROUP_UNIPOTENT_INV = prove
 (`!(r:A ring) t.
     t IN ring_carrier r
     ==> group_inv (general_linear_group r)
           (ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r)):A^2^2 =
         ring_mat2 (ring_1 r) (ring_neg r t) (ring_0 r) (ring_1 r)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_LINV_EQ; RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP;
               RING_NEG; GENERAL_LINEAR_GROUP_UNIPOTENT_MUL; RING_ADD_RNEG] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2]);;

(* ------------------------------------------------------------------------- *)
(* The set of y with a * (y * b) in a compact set is compact.                *)
(* ------------------------------------------------------------------------- *)

let TOPOLOGICAL_GROUP_TWO_SIDED_SECTION_COMPACT = prove
 (`!(G:A group) top k a b.
     topological_group G top /\ compact_in top k /\
     a IN group_carrier G /\ b IN group_carrier G
     ==> compact_in top
           {y | y IN group_carrier G /\ group_mul G a (group_mul G y b) IN k}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN
   `!c:A. c IN group_carrier G
          ==> continuous_map (top,top) (\z. group_mul G c z) /\
              continuous_map (top,top) (\z. group_mul G z c)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `(\z:A. group_mul G c z) =
                    (\z. group_mul G (FST z) (SND z)) o (\z. c,z)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC];
      SUBGOAL_THEN `(\z:A. group_mul G z c) =
                    (\z. group_mul G (FST z) (SND z)) o (\z. z,c)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC]] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(k:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier G /\ group_mul G a (group_mul G y b) IN k} =
    IMAGE ((\z. group_mul G z (group_inv G b)) o
           (\z:A. group_mul G (group_inv G a) z)) k`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; o_THM] THEN
    X_GEN_TAC `y:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `group_mul G a (group_mul G y b):A` THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_MUL;
                   GROUP_INV] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID;
                   GROUP_INV];
      DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID;
                   GROUP_INV; GROUP_MUL] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID;
                   GROUP_INV; GROUP_MUL]];
    ALL_TAC] THEN
  MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `top:A topology` THEN ASM_SIMP_TAC[GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* The t with a * (N(t) * y) in a compact set lie in a compact set.          *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_UNIPOTENT_SECTION_COMPACT = prove
 (`!(k:A ring) (c:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2)->bool) (a:(((A->complex)->complex)#((A->bool)->
         (num->A->bool)#(num->A->bool)->bool))^2^2) (y:(((A->complex)->
             complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     number_field k /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c /\
     a IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> ?C. compact_in (adele_topology k) C /\
             !s. s IN ring_carrier(adele_ring k) /\
                 group_mul (general_linear_group(adele_ring k)) a
                   (group_mul (general_linear_group(adele_ring k))
                     (ring_mat2 (ring_1(adele_ring k)) s
                        (ring_0(adele_ring k)) (ring_1(adele_ring k))) y) IN c
                 ==> s IN C`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (\g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2. g$1$2)
    {z | z IN group_carrier(general_linear_group(adele_ring(k:A ring))) /\
         group_mul (general_linear_group(adele_ring k)) a
           (group_mul (general_linear_group(adele_ring k)) z y) IN c}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `general_linear_topology (adele_ring(k:A ring)) (adele_topology
        k):
       ((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2)topology` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_GROUP_TWO_SIDED_SECTION_COMPACT THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING];
      MP_TAC(ISPECL [`adele_ring(k:A ring)`; `adele_topology(k:A ring)`;
                     `1`; `2`]
        (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
      ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; DIMINDEX_2; ARITH]];
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `s:(((A->complex)->
        complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
    STRIP_TAC THEN
    EXISTS_TAC `ring_mat2 (ring_1(adele_ring k)) (s:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))
                  (ring_0(adele_ring(k:A ring))) (ring_1(adele_ring k))` THEN
    ASM_SIMP_TAC[RING_MAT2_COMPONENT;
                 RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* Two-sided translation is continuous on a topological group.               *)
(* ------------------------------------------------------------------------- *)

let TOPOLOGICAL_GROUP_TWO_SIDED_TRANSLATE_CONTINUOUS = prove
 (`!(G:A group) top a b.
     topological_group G top /\ a IN group_carrier G /\ b IN group_carrier G
     ==> continuous_map (top,top) (\z. group_mul G a (group_mul G z b))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN
   `(\z:A. group_mul G a (group_mul G z b)) =
    ((\z. group_mul G (FST z) (SND z)) o (\z. a,z)) o
    ((\z. group_mul G (FST z) (SND z)) o (\z. z,b))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology` THEN
  CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `prod_topology (top:A topology) top` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The box averages along an enumeration of k sum to the scaled              *)
(* integral over the adeles, with finitely many nonzero terms.               *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_BOX_AVERAGE_PERIODIZATION = prove
 (`!(k:A ring) (mA:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool)) measure_space) (w0:num->A) (R:num->A)
    (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)->complex) (x:(((A->complex)->complex)#((A->bool)->(num->
            A->bool)#(num->A->bool)->bool))^2^2) (y:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) mA /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w0 /\
     IMAGE R (:num) = ring_carrier k /\ (!i j. R i = R j ==> i = j) /\
     continuous_map ((general_linear_topology (adele_ring k) (adele_topology
         k)),euclidean) f /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
         ((general_linear_topology (adele_ring k) (adele_topology k))
             closure_of {g | g IN group_carrier
                 (general_linear_group(adele_ring k)) /\ ~(f g = Cx(&0))}) /\
     x IN group_carrier (general_linear_group(adele_ring k)) /\ y IN
         group_carrier (general_linear_group(adele_ring k))
     ==> ?S. FINITE S /\
             (!n. ~(n IN S)
                  ==> measure_integral (measure_scale (inv(measure_value mA
                      (adelic_box k w0))) (restrict_measure mA (adelic_box k
                          w0)))
                        (\t. f(group_mul (general_linear_group(adele_ring k))
                            (group_inv (general_linear_group(adele_ring k)) x)
                                (group_mul (general_linear_group(adele_ring
                                    k)) (group_inv
                                        (general_linear_group(adele_ring k))
                                        (ring_mat2 (ring_1(adele_ring k)) (t)
                                        (ring_0(adele_ring k))
                                        (ring_1(adele_ring k))))
                                  (group_mul (general_linear_group(adele_ring
                                      k))
                                    (group_inv
                                        (general_linear_group(adele_ring k))
                                        (ring_mat2 (ring_1(adele_ring k))
                                        (adele_map k (R n)) (ring_0(adele_ring
                                        k)) (ring_1(adele_ring k)))) y)))) =
                      Cx(&0)) /\
             vsum S
               (\n. measure_integral (measure_scale (inv(measure_value mA
                   (adelic_box k w0))) (restrict_measure mA (adelic_box k w0)))
                      (\t. f(group_mul (general_linear_group(adele_ring k))
                          (group_inv (general_linear_group(adele_ring k)) x)
                              (group_mul (general_linear_group(adele_ring k))
                                  (group_inv (general_linear_group(adele_ring
                                      k)) (ring_mat2 (ring_1(adele_ring k))
                                        (t) (ring_0(adele_ring k))
                                        (ring_1(adele_ring k))))
                                (group_mul (general_linear_group(adele_ring k))
                                  (group_inv (general_linear_group(adele_ring
                                      k)) (ring_mat2 (ring_1(adele_ring k))
                                        (adele_map k (R n)) (ring_0(adele_ring
                                        k)) (ring_1(adele_ring k)))) y))))) =
             Cx(inv(measure_value mA (adelic_box k w0))) *
             measure_integral mA
               (\t. f(group_mul (general_linear_group(adele_ring k))
                   (group_inv (general_linear_group(adele_ring k)) x)
                       (group_mul (general_linear_group(adele_ring k))
                           (ring_mat2 (ring_1(adele_ring k)) (t)
                               (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                                   y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_GROUP_GL2_ADELE_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  SUBGOAL_THEN `!n. (R:num->A) n IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (R:num->A) (:num) = ring_carrier k` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. adele_map k ((R:num->A) n) IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `(general_linear_topology (adele_ring k) (adele_topology k)) closure_of {g
        | g IN group_carrier (general_linear_group(adele_ring k)) /\
            ~((f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2)->complex) g = Cx(&0))}`;
    `group_inv (general_linear_group(adele_ring k)) (x:(((A->complex)->
        complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
            `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                bool)->bool))^2^2`]
    ADELE_GL2_UNIPOTENT_SECTION_COMPACT) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `h = \s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)). (f:((((A->complex)->complex)#((A->bool)->(num->
          A->bool)#(num->A->bool)->bool))^2^2)->complex)
     (group_mul (general_linear_group(adele_ring k)) (group_inv
         (general_linear_group(adele_ring k)) x)
        (group_mul (general_linear_group(adele_ring k)) (ring_mat2
            (ring_1(adele_ring k)) (ring_neg (adele_ring k) s)
                (ring_0(adele_ring k)) (ring_1(adele_ring k))) y))` THEN
  SUBGOAL_THEN `continuous_map (adele_topology k,euclidean) (h:(((A->
      complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))->
          complex)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))->complex) =
       f o (\z. group_mul (general_linear_group(adele_ring k)) (group_inv
           (general_linear_group(adele_ring k)) x) (group_mul
               (general_linear_group(adele_ring k)) z y)) o
       (\s. (ring_mat2 (ring_1(adele_ring k)) (s) (ring_0(adele_ring k))
           (ring_1(adele_ring k)))) o ring_neg (adele_ring k)`
    SUBST1_TAC THENL
     [EXPAND_TAC "h" THEN REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC
        `general_linear_topology (adele_ring(k:A ring)) (adele_topology
            k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                bool)->bool))^2^2)topology` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC
        `general_linear_topology (adele_ring(k:A ring)) (adele_topology
            k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                bool)->bool))^2^2)topology` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC TOPOLOGICAL_GROUP_TWO_SIDED_TRANSLATE_CONTINUOUS THEN
      ASM_SIMP_TAC[GROUP_INV]] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology(k:A ring)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_ADELE_UNIPOTENT_GL2] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[topological_ring]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN ring_carrier(adele_ring k) /\
        ~(s IN IMAGE (ring_neg (adele_ring k)) (C0:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool))
        ==> (h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))->complex) s = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))` THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(?x. s = ring_neg (adele_ring k) x /\ x IN (C0:(((A->complex)->
         complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool))`
             THEN
    REWRITE_TAC[] THEN EXISTS_TAC `ring_neg (adele_ring k) (s:(((A->complex)->
        complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)))` THEN
    ASM_SIMP_TAC[RING_NEG_NEG] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_NEG] THEN
    SUBGOAL_THEN
     `{g | g IN group_carrier (general_linear_group(adele_ring k)) /\
         ~((f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^2^2)->complex) g = Cx(&0))} SUBSET
      (general_linear_topology (adele_ring k) (adele_topology k)) closure_of
          {g | g IN group_carrier (general_linear_group(adele_ring k)) /\ ~(f
              g = Cx(&0))}`
    MP_TAC THENL
     [MATCH_MP_TAC CLOSURE_OF_SUBSET THEN
      RULE_ASSUM_TAC(REWRITE_RULE[topological_group]) THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    UNDISCH_TAC `~((h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))->complex) s = Cx(&0))` THEN EXPAND_TAC "h" THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[GROUP_INV] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP THEN
    ASM_SIMP_TAC[RING_NEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `mA:(((A->complex)->complex)#((A->bool)->(num->
      A->bool)#(num->A->bool)->bool)) measure_space`; `w0:num->A`;
    `R:num->A`; `h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
        A->bool)->bool))->complex`;
    `IMAGE (ring_neg (adele_ring k)) (C0:(((A->complex)->complex)#((A->bool)->
        (num->A->bool)#(num->A->bool)->bool))->bool)`]
    ADELE_HAAR_INTEGRAL_BOX_PERIODIZATION_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `adele_topology(k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[topological_ring]) THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `topspace(adele_topology k) = ring_carrier(adele_ring(k:A ring))`
      SUBST1_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[topological_ring]) THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `S = {n | ?t. t IN adelic_box (k:A ring) w0 /\
       ring_add (adele_ring k) t (adele_map k ((R:num->A) n)) IN
       IMAGE (ring_neg (adele_ring k)) (C0:(((A->complex)->complex)#((A->
           bool)->(num->A->bool)#(num->A->bool)->bool))->bool)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  EXISTS_TAC `S:num->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `adelic_box (k:A ring) w0 IN measure_sets mA` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
      MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < measure_value mA (adelic_box (k:A ring) w0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ADELIC_BOX_HAAR_MEASURE_POS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `adelic_box (k:A ring) w0 SUBSET ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `w0:num->A`] ADELIC_BOX_COMPACT_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[topological_ring]) THEN
    ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. measure_integral (measure_scale (inv(measure_value mA (adelic_box k
       w0))) (restrict_measure mA (adelic_box k w0)))
          (\t. f(group_mul (general_linear_group(adele_ring k)) (group_inv
              (general_linear_group(adele_ring k)) x)
                  (group_mul (general_linear_group(adele_ring k)) (group_inv
                      (general_linear_group(adele_ring k)) (ring_mat2
                          (ring_1(adele_ring k)) (t) (ring_0(adele_ring k))
                              (ring_1(adele_ring k))))
                    (group_mul (general_linear_group(adele_ring k))
                      (group_inv (general_linear_group(adele_ring k))
                          (ring_mat2 (ring_1(adele_ring k)) (adele_map k
                              ((R:num->A) n)) (ring_0(adele_ring k))
                                  (ring_1(adele_ring k)))) y)))) =
        Cx(inv(measure_value mA (adelic_box k w0))) *
        measure_integral (restrict_measure mA (adelic_box k w0))
          (\t. (h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
              A->bool)->bool))->complex)
                 (ring_add (adele_ring k) t (adele_map k (R n))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[MEASURE_INTEGRAL_MEASURE_SCALE; REAL_LT_INV_EQ;
                 COMPLEX_CMUL] THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC(GEN_ALL(MATCH_MP (TAUT `(p ==> q /\ r) ==> (p ==> r)`)
      (SPEC_ALL MEASURE_INTEGRAL_EQ_ON))) THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `t:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))) IN ring_carrier(adele_ring k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_UNIPOTENT_INV] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP;
                 RING_NEG] THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_UNIPOTENT_MUL; RING_NEG; RING_NEG_ADD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(COMPLEX_RING `z = Cx(&0) ==> c * z = Cx(&0)`) THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `measure_integral (restrict_measure mA (adelic_box k w0))
                  (\t:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool)). vec 0:complex)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[MEASURE_INTEGRAL_0; COMPLEX_VEC_0]]
        THEN
    MATCH_MP_TAC(GEN_ALL(MATCH_MP (TAUT `(p ==> q /\ r) ==> (p ==> r)`)
      (SPEC_ALL MEASURE_INTEGRAL_EQ_ON))) THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `t:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    UNDISCH_TAC `~(n IN (S:num->bool))` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `t:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_ADD THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN AP_TERM_TAC THEN
  EXPAND_TAC "h" THEN
  MP_TAC(ISPECL [`k:A ring`; `mA:(((A->complex)->complex)#((A->bool)->(num->
      A->bool)#(num->A->bool)->bool)) measure_space`;
    `\t. (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)->complex)
           (group_mul (general_linear_group(adele_ring k)) (group_inv
               (general_linear_group(adele_ring k)) x) (group_mul
                   (general_linear_group(adele_ring k)) (ring_mat2
                       (ring_1(adele_ring k)) (t) (ring_0(adele_ring k))
                           (ring_1(adele_ring k))) y))`]
    ADELE_HAAR_INTEGRAL_NEG) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An integrable function times a bounded measurable one is integrable.      *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRABLE_COMPLEX_MUL_BOUNDED = prove
 (`!(m:A measure_space) (f:A->complex) (g:A->complex) B.
     measure_integrable m f /\ measure_measurable m g /\
     (!x. x IN measure_carrier m ==> norm(g x) <= B)
     ==> measure_integrable m (\x. f x * g x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_measurable m (\x. (f:A->complex) x * g x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1(SPEC_ALL MEASURE_MEASURABLE_COMPLEX_MUL_CNJ)) THEN
    ASM_SIMP_TAC[MEASURE_INTEGRABLE_IMP_MEASURABLE];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_OF_NORM_INTEGRABLE THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_DOMINATED THEN
  EXISTS_TAC `\x:A. B * norm((f:A->complex) x)` THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `lift o (\x. norm((f:A->complex) x * g x)) =
      (\y:complex. lift(norm y)) o (\x. f x * g x)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
    REWRITE_TAC[CONTINUOUS_AT_ID];
    MATCH_MP_TAC(GEN_ALL(MATCH_MP (TAUT `(p ==> q /\ r) ==> (p ==> q)`)
      (SPEC_ALL MEASURE_REAL_INTEGRAL_LMUL))) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[NORM_POS_LE] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The family_sum of the box averages is the scaled integral over the        *)
(* adeles.                                                                   *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_BOX_AVERAGE_USUM = prove
 (`!(k:A ring) (mA:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool)) measure_space) (w0:num->A)
    (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)->complex) (x:(((A->complex)->complex)#((A->bool)->(num->
            A->bool)#(num->A->bool)->bool))^2^2) (y:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) mA /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w0 /\
     continuous_map ((general_linear_topology (adele_ring k) (adele_topology
         k)),euclidean) f /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
         ((general_linear_topology (adele_ring k) (adele_topology k))
             closure_of {g | g IN group_carrier
                 (general_linear_group(adele_ring k)) /\ ~(f g = Cx(&0))}) /\
     x IN group_carrier (general_linear_group(adele_ring k)) /\ y IN
         group_carrier (general_linear_group(adele_ring k))
     ==> FINITE {b | b IN ring_carrier k /\
                     ~(measure_integral (measure_scale (inv(measure_value mA
                         (adelic_box k w0))) (restrict_measure mA (adelic_box
                             k w0)))
                        (\t. f(group_mul (general_linear_group(adele_ring k))
                            (group_inv (general_linear_group(adele_ring k)) x)
                                (group_mul (general_linear_group(adele_ring
                                    k)) (group_inv
                                        (general_linear_group(adele_ring k))
                                        (ring_mat2 (ring_1(adele_ring k)) (t)
                                        (ring_0(adele_ring k))
                                        (ring_1(adele_ring k))))
                                  (group_mul (general_linear_group(adele_ring
                                      k)) (ring_mat2 (ring_1(adele_ring k))
                                        (adele_map k b) (ring_0(adele_ring k))
                                        (ring_1(adele_ring k))) y)))) =
                       Cx(&0))} /\
         family_sum (ring_carrier k)
           (\b. measure_integral (measure_scale (inv(measure_value mA
               (adelic_box k w0))) (restrict_measure mA (adelic_box k w0)))
                  (\t. f(group_mul (general_linear_group(adele_ring k))
                      (group_inv (general_linear_group(adele_ring k)) x)
                          (group_mul (general_linear_group(adele_ring k))
                              (group_inv (general_linear_group(adele_ring k))
                                  (ring_mat2 (ring_1(adele_ring k)) (t)
                                      (ring_0(adele_ring k))
                                        (ring_1(adele_ring k))))
                            (group_mul (general_linear_group(adele_ring k))
                                (ring_mat2 (ring_1(adele_ring k)) (adele_map k
                                    b) (ring_0(adele_ring k))
                                        (ring_1(adele_ring k))) y))))) =
         Cx(inv(measure_value mA (adelic_box k w0))) *
         measure_integral mA
           (\t. f(group_mul (general_linear_group(adele_ring k)) (group_inv
               (general_linear_group(adele_ring k)) x) (group_mul
                   (general_linear_group(adele_ring k)) (ring_mat2
                       (ring_1(adele_ring k)) (t) (ring_0(adele_ring k))
                           (ring_1(adele_ring k))) y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_INJECTIVE_ENUMERATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!n. (R:num->A) n IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (R:num->A) (:num) = ring_carrier k` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier k
        ==> adele_map k b IN ring_carrier(adele_ring k) /\
            adele_map k (ring_neg k b) =
            ring_neg (adele_ring k) (adele_map k (b:A))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `ring_monomorphism(k,adele_ring k) (adele_map(k:A ring))` THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_NEG
       (CONJUNCT1(REWRITE_RULE[ring_monomorphism]
         (ASSUME `ring_monomorphism(k,adele_ring k) (adele_map(k:A ring))`))))
             THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_inv (general_linear_group(adele_ring k)) (ring_mat2
       (ring_1(adele_ring k)) (adele_map k ((R:num->A) n)) (ring_0(adele_ring
           k)) (ring_1(adele_ring k))) =
        (ring_mat2 (ring_1(adele_ring k)) (adele_map k (ring_neg k (R n)))
            (ring_0(adele_ring k)) (ring_1(adele_ring k)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_UNIPOTENT_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `mA:(((A->complex)->complex)#((A->bool)->(num->
      A->bool)#(num->A->bool)->bool)) measure_space`; `w0:num->A`; `R:num->A`;
    `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)->complex`; `x:(((A->complex)->complex)#((A->bool)->(num->
            A->bool)#(num->A->bool)->bool))^2^2`; `y:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
    ADELE_GL2_BOX_AVERAGE_PERIODIZATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:num->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `IMAGE (\n. ring_neg k ((R:num->A) n)) (:num) = ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `b:A` THEN
    EQ_TAC THENL [ASM_SMT_TAC[RING_NEG]; DISCH_TAC] THEN
    UNDISCH_TAC `IMAGE (R:num->A) (:num) = ring_carrier k` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_neg k (b:A)`) THEN
    ASM_SIMP_TAC[RING_NEG] THEN MATCH_MP_TAC MONO_EXISTS THEN
    GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_NEG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. ring_neg k ((R:num->A) i) = ring_neg k (R j) ==> i = j`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[RING_NEG_NEG];
    ALL_TAC] THEN
  ABBREV_TAC `F0 = \b:A. measure_integral (measure_scale (inv(measure_value mA
      (adelic_box k w0))) (restrict_measure mA (adelic_box k w0)))
                  (\t. (f:((((A->complex)->complex)#((A->bool)->(num->A->
                      bool)#(num->A->bool)->bool))^2^2)->complex)(group_mul
                          (general_linear_group(adele_ring k)) (group_inv
                              (general_linear_group(adele_ring k)) x)
                          (group_mul (general_linear_group(adele_ring k))
                              (group_inv (general_linear_group(adele_ring k))
                                  (ring_mat2 (ring_1(adele_ring k)) (t)
                                      (ring_0(adele_ring k))
                                        (ring_1(adele_ring k))))
                            (group_mul (general_linear_group(adele_ring k))
                                (ring_mat2 (ring_1(adele_ring k)) (adele_map k
                                    b) (ring_0(adele_ring k))
                                        (ring_1(adele_ring k))) y))))` THEN
  SUBGOAL_THEN
   `!n. ~(n IN S) ==> (F0:A->complex) (ring_neg k ((R:num->A) n)) = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN EXPAND_TAC "F0" THEN
    REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{b | b IN ring_carrier k /\ ~((F0:A->complex) b = Cx(&0))} SUBSET
    IMAGE (\n. ring_neg k ((R:num->A) n)) S`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `b:A` THEN
    STRIP_TAC THEN
    UNDISCH_TAC `IMAGE (\n. ring_neg k ((R:num->A) n)) (:num) = ring_carrier
        k` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN
    DISCH_THEN(MP_TAC o SPEC `b:A`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\n. ring_neg k ((R:num->A) n)) S` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "SUBSET"
      with Failure _ -> false)) THEN
    EXPAND_TAC "F0" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBST1_TAC(SYM(ASSUME
    `IMAGE (\n. ring_neg k ((R:num->A) n)) (:num) = ring_carrier k`)) THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`\n. ring_neg k ((R:num->A) n)`; `(:num)`;
    rand(lhand w)] FAMILY_SUM_REINDEX)) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_UNIV] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    try fst(dest_const(fst(strip_comb(lhand(concl th))))) = "vsum"
    with Failure _ -> false)) THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`(:num)`; `S:num->bool`;
    `(F0:A->complex) o (\n. ring_neg k ((R:num->A) n))`; rand(rator w)]
    FAMILY_SUMS_SUPERSET)) THEN
  REWRITE_TAC[SUBSET_UNIV; IN_UNIV; o_THM; COMPLEX_VEC_0] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  SUBGOAL_THEN
   `vsum S (\n. measure_integral (measure_scale (inv(measure_value mA
       (adelic_box k w0))) (restrict_measure mA (adelic_box k w0)))
       (\t. (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2)->complex)(group_mul
               (general_linear_group(adele_ring k)) (group_inv
                   (general_linear_group(adele_ring k)) x)
               (group_mul (general_linear_group(adele_ring k)) (group_inv
                   (general_linear_group(adele_ring k)) (ring_mat2
                       (ring_1(adele_ring k)) (t) (ring_0(adele_ring k))
                           (ring_1(adele_ring k))))
                 (group_mul (general_linear_group(adele_ring k)) (ring_mat2
                     (ring_1(adele_ring k)) (adele_map k (ring_neg k ((R:num->
                         A) n))) (ring_0(adele_ring k)) (ring_1(adele_ring
                             k))) y))))) =
    vsum S ((F0:A->complex) o (\n. ring_neg k (R n)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    EXPAND_TAC "F0" THEN REWRITE_TAC[o_THM];
    MATCH_MP_TAC FAMILY_SUMS_FINITE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Unordered sums of functions equal on the index set are equal.             *)
(* ------------------------------------------------------------------------- *)

let USUM_CONG_ON_SET = prove
 (`!s f g:A->real^N. (!x. x IN s ==> f x = g x) ==> family_sum s f =
  family_sum s g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_sum] THEN AP_TERM_TAC THEN
  ABS_TAC THEN
  EQ_TAC THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The set of N(t) * x * c with t and c in compact sets is compact.          *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_UNIPOTENT_TRANSLATES_COMPACT = prove
 (`!(k:A ring) (sa:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))->bool) (tc:((((A->complex)->complex)#((A->bool)->(num->
         A->bool)#(num->A->bool)->bool))^2^2)->bool) (x:(((A->complex)->
             complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     number_field k /\ compact_in (adele_topology k) sa /\ compact_in
         (general_linear_topology (adele_ring k) (adele_topology k)) tc /\
     x IN group_carrier (general_linear_group(adele_ring k))
     ==> compact_in (general_linear_topology (adele_ring k) (adele_topology k))
          {y | ?t c. t IN sa /\ c IN tc /\
                     y = group_mul (general_linear_group(adele_ring k))
                         (group_mul (general_linear_group(adele_ring k))
                             (ring_mat2 (ring_1(adele_ring k)) (t)
                                 (ring_0(adele_ring k)) (ring_1(adele_ring
                                     k))) x) c}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{y | ?t c. t IN sa /\ c IN tc /\
               y = group_mul (general_linear_group(adele_ring k)) (group_mul
                   (general_linear_group(adele_ring k)) (ring_mat2
                       (ring_1(adele_ring k)) (t) (ring_0(adele_ring k))
                           (ring_1(adele_ring k))) x) c} =
    IMAGE (\z:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))#((((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2). group_mul
                (general_linear_group(adele_ring k)) (group_mul
                    (general_linear_group(adele_ring k)) (ring_mat2
                        (ring_1(adele_ring k)) (FST z) (ring_0(adele_ring k))
                            (ring_1(adele_ring k))) x) (SND z))
          (sa CROSS tc)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS]
       THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC `prod_topology (adele_topology(k:A ring))
      ((general_linear_topology (adele_ring k) (adele_topology k)):((((A->
          complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
              bool))^2^2)topology)` THEN
  ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING; CONTINUOUS_MAP_SND] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\z:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))#((((A->complex)->complex)#((A->bool)->(num->A->
           bool)#(num->A->bool)->bool))^2^2). (ring_mat2 (ring_1(adele_ring
               k)) (FST z) (ring_0(adele_ring k)) (ring_1(adele_ring k)))) =
                   (\t. (ring_mat2 (ring_1(adele_ring k)) (t)
                       (ring_0(adele_ring k)) (ring_1(adele_ring k)))) o FST`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology(k:A ring)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_ADELE_UNIPOTENT_GL2];
    REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TOPOLOGICAL_GROUP_GL2_ADELE_RING) THEN
    REWRITE_TAC[topological_group] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* If the tsum of the translates of f differs from its box average by        *)
(* at most eps, the integral of a cuspidal ph times the translate of f       *)
(* is bounded by eps times the integral of the norm of ph over the           *)
(* translates of the box closure and the support of f.                       *)
(* ------------------------------------------------------------------------- *)

the_interface := cuspunfold_saved_interface;;
