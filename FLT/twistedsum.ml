(* ========================================================================= *)
(* Twisted orbital integrals on GL_2 of a semilocal ring as finite sums: for *)
(* a field extension l/k with Galois group G, a prime fibre and sigma in G,  *)
(* the sigma-twisted orbital integral of a bi-invariant function on          *)
(* GL_2(l_v) is a finite sum over double coset representatives divided by    *)
(* section measures. Helpers: the sigma-twisted tensor maps on the semilocal *)
(* completion, Galois group orders dividing extension degrees, twisted       *)
(* centralizers. Twisted conjugation of a coupled Haar measure on a twisted  *)
(* centralizer.                                                              *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 28 of the 30 theorems of this file are kept.  *)

needs "Multivariate/measure.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Library/binomial.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/symmetric_group.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Library/ring_det.ml";;
needs "ANT/ideal_arith.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "ANT/algmisc.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/classgroup_group.ml";;
needs "Library/matrix_groups.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/integrality.ml";;
needs "ANT/fingen_group.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/relative_degree.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/sunits.ml";;
needs "Library/rstc.ml";;
needs "Library/dickson.ml";;
needs "Library/vectorspaces.ml";;
needs "Multivariate/gamma.ml";;
needs "ANT/different.ml";;
needs "Library/rational_field.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/sl2z.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Algebra/integral.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "FLT/adele_galois.ml";;
needs "FLT/adele_basechange.ml";;
needs "FLT/semilocalcomp.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/lattice_twisted_count.ml";;
needs "FLT/twistedorbital.ml";;
needs "FLT/orbscalar.ml";;
needs "FLT/localhaar.ml";;
needs "FLT/orbitalcover.ml";;

let twistedsum_saved_interface = !the_interface;;
prioritize_num();;

(* Generic lemmas, here top-level theorems: section measures of a closed     *)
(* abelian subgroup under a Haar measure, and the coset-section weight w     *)
(* of a finite set of left cosets.                                           *)

let HAAR_SECTION_MEASURE_TRANSLATE = prove
 (`!G (top:A topology) (nu:A measure_space) H U t x.
     H subgroup_of G /\
     (!x y. x IN H /\ y IN H ==> group_mul G x y = group_mul G y x) /\
     haar_measure (subgroup_generated G H) (subtopology top H) nu /\
     t IN H /\ x IN group_carrier G
     ==> ({s | s IN H /\ group_mul G s (group_mul G t x) IN U} IN
         measure_finite nu <=>
          {s | s IN H /\ group_mul G s x IN U} IN measure_finite nu) /\
         measure_value nu {s | s IN H /\ group_mul G s (group_mul G t x) IN
             U} =
         measure_value nu {s | s IN H /\ group_mul G s x IN U}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `H SUBSET group_carrier G /\ group_inv G t IN H /\
                (t:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `{s | s IN H /\ group_mul G s (group_mul G t x) IN U} =
                left_coset (subgroup_generated G H) (group_inv G t)
                  {s | s IN H /\ group_mul G s (x:A) IN U}`
  SUBST1_TAC THENL
   [REWRITE_TAC[LEFT_COSET_AS_IMAGE; el 3 (CONJUNCTS SUBGROUP_GENERATED)]
     THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `s:A` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `(s:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `group_mul G t s:A` THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
           GROUP_INV];
        ASM_MESON_TAC[subgroup_of];
        SUBGOAL_THEN `group_mul G (group_mul G t s) x = group_mul G s
            (group_mul G t x):A`
         (fun th -> ASM_REWRITE_TAC[th]) THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        ASM_MESON_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
      SUBGOAL_THEN `group_mul G (group_inv G t) y = group_mul G y (group_inv
          G t):A`
       SUBST1_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `group_mul G (group_mul G y (group_inv G t)) (group_mul G
          t x) =
                    group_mul G y x:A` (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
          GROUP_INV; GROUP_MUL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`; `nu:A measure_space`;
                 `group_inv G t:A`; `{s | s IN H /\ group_mul G s (x:A) IN
                     U}`]
    LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[haar_measure]; SET_TAC[]];
    SIMP_TAC[]]);;

let HAAR_SECTION_MEASURE_POS = prove
 (`!G (top:A topology) (nu:A measure_space) H U a.
     topological_group G top /\ H subgroup_of G /\ closed_in top H /\
     haar_measure (subgroup_generated G H) (subtopology top H) nu /\
     compact_in top U /\ open_in top U /\ a IN U
     ==> {s | s IN H /\ group_mul G s a IN U} IN measure_finite nu /\
         &0 < measure_value nu {s | s IN H /\ group_mul G s a IN U}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [topological_group]) THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G /\ H SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET; subgroup_of]; ALL_TAC]
       THEN
  SUBGOAL_THEN
   `open_in top {s | s IN group_carrier G /\ group_mul G s (a:A) IN U} /\
    compact_in top {s | s IN group_carrier G /\ group_mul G s (a:A) IN U}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`\s. group_mul G s (a:A)`; `top:A topology`; `top:A
         topology`;
                     `U:A->bool`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_MESON_TAC[TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS;
          HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
      ASM_MESON_TAC[COMPACT_IN_TOPOLOGICAL_GROUP_RIGHT_SECTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | z IN H /\ group_mul G z (group_id G) IN
         H INTER {s | s IN group_carrier G /\ group_mul G s (a:A) IN U}} =
    {s | s IN H /\ group_mul G s a IN U}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN X_GEN_TAC `z:A` THEN
    ASM_CASES_TAC `(z:A) IN H` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[GROUP_MUL_RID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`; `subtopology top
      (H:A->bool)`;
                 `nu:A measure_space`;
                 `H INTER {s | s IN group_carrier G /\ group_mul G s (a:A)
                   IN
                     U}`;
                 `H INTER {s | s IN group_carrier G /\ group_mul G s (a:A)
                   IN
                     U}`;
                 `group_id G:A`] HAAR_MEASURE_RIGHT_SECTION_POS) THEN
  REWRITE_TAC[el 1 (CONJUNCTS SUBGROUP_GENERATED); el 3 (CONJUNCTS
      SUBGROUP_GENERATED)] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN ANTS_TAC THENL
   [REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; INTER_SUBSET; SUBSET_REFL; IN_INTER;
       IN_ELIM_THM] THEN
    ASM_SIMP_TAC[CLOSED_INTER_COMPACT_IN; OPEN_IN_SUBTOPOLOGY_INTER_OPEN;
        GROUP_MUL_LID;
                 GROUP_ID] THEN
    ASM_SMT_TAC[subgroup_of];
    ASM_REWRITE_TAC[]]);;

let CONTINUOUS_MAP_OPEN_SUBGROUP_INVARIANT = prove
 (`!G (top:A topology) K0 (w:A->real).
     topological_group G top /\ K0 subgroup_of G /\ open_in top K0 /\
     (!x k. x IN group_carrier G /\ k IN K0 ==> w(group_mul G x k) = w x)
     ==> continuous_map (top,euclideanreal) w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [topological_group]) THEN
  REWRITE_TAC[continuous_map; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
  X_GEN_TAC `u:real->bool` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  EXISTS_TAC `left_coset G (x:A) K0` THEN
  ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES] THEN
  REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE; IN_IMAGE;
      IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `group_id G:A` THEN ASM_SMT_TAC[GROUP_MUL_RID;
     subgroup_of];
    X_GEN_TAC `k:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[GROUP_MUL; subgroup_of; SUBSET]]);;

let SUBGROUP_MUL_IN_RCANCEL = prove
 (`!G (U:A->bool) z k.
     U subgroup_of G /\ z IN group_carrier G /\ k IN U
     ==> (group_mul G z k IN U <=> z IN U)`,
  REWRITE_TAC[subgroup_of] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(k:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `z = group_mul G (group_mul G z k) (group_inv G k):A`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID];
      ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[]]);;

let COSET_SECTION_WEIGHT_BOREL_COMPACT = prove
 (`!(G:A group) (top:A topology) (nu:A measure_space) (H:A->bool)
    (U:A->bool) (S:A->bool) (w:A->real).
    topological_group G top /\ hausdorff_space top /\
    U subgroup_of G /\ open_in top U /\ compact_in top U /\
    FINITE S /\ S SUBSET group_carrier G /\
    w = (\x. sum S (\y. if x IN left_coset G y U
                        then inv(measure_value nu
                               {t | t IN H /\
                                    group_mul G t y IN left_coset G y U})
                        else &0))
    ==> (!x. &0 <= w x) /\
        borel_measurable_map (top,euclideanreal) w /\
        compact_in top (top closure_of {x | ~(w x = &0)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try fst(dest_var(lhs(concl th))) = "w" with Failure _ -> false)) THEN
  SUBGOAL_THEN `!g:A. g IN group_carrier G
                      ==> open_in top (left_coset G g U) /\
                          compact_in top (left_coset G g U)`
  (LABEL_TAC "hc") THENL
   [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES];
                    ALL_TAC] THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
    ASM_MESON_TAC[TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS;
                  HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN MATCH_MP_TAC SUM_POS_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[MEASURE_VALUE_POS];
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_OPEN_SUBGROUP_INVARIANT THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `U:A->bool`] THEN ASM_REWRITE_TAC[]
      THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `k:A`] THEN STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `(k:A) IN group_carrier G /\ (y:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_LEFT_COSET; SUBGROUP_OF_IMP_SUBSET; GROUP_MUL; GROUP_INV;
      GROUP_MUL_ASSOC;
                 SUBGROUP_MUL_IN_RCANCEL];
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `UNIONS (IMAGE (\y. left_coset G (y:A) U) S)` THEN
    REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    SUBGOAL_THEN `compact_in top (UNIONS (IMAGE (\y. left_coset G (y:A) U)
      S))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_UNIONS THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[SUBSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; UNIONS_IMAGE] THEN BETA_TAC THEN
    X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `?y:A. y IN S /\ x IN left_coset G y U` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    BETA_TAC THEN COND_CASES_TAC THEN ASM_SMT_TAC[]]);;

let SUM_SING_SUPPORT = prove
 (`!f (s:A->bool) a.
     a IN s /\ (!y. y IN s /\ ~(y = a) ==> f y = &0) ==> sum s f = f a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->real`; `{a:A}`; `s:A->bool`] SUM_SUPERSET) THEN
  ASM_REWRITE_TAC[SING_SUBSET; IN_SING; SUM_SING] THEN ASM_MESON_TAC[]);;

let COSET_SECTION_WEIGHT_FIBRE_INTEGRAL = prove
 (`!(G:A group) (top:A topology) (nu:A measure_space) (H:A->bool)
    (U:A->bool) (S:A->bool) (w:A->real) (y0:A) (t0:A) (v0:A).
    topological_group G top /\
    H subgroup_of G /\ closed_in top H /\
    (!x y. x IN H /\ y IN H ==> group_mul G x y = group_mul G y x) /\
    haar_measure (subgroup_generated G H) (subtopology top H) nu /\
    U subgroup_of G /\ open_in top U /\ compact_in top U /\
    S SUBSET group_carrier G /\
    (!x y t v. x IN S /\ y IN S /\ t IN H /\ v IN U /\
               y = group_mul G (group_mul G t x) v ==> y = x) /\
    w = (\x. sum S (\y. if x IN left_coset G y U
                        then inv(measure_value nu
                               {t | t IN H /\
                                    group_mul G t y IN left_coset G y U})
                        else &0)) /\
    y0 IN S /\ t0 IN H /\ v0 IN U
    ==> measure_real_integral nu
          (\t. w(group_mul G t (group_mul G (group_mul G t0 y0) v0))) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM IN_SING] o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 4)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try fst(dest_var(lhs(concl th))) = "w" with Failure _ -> false)) THEN
  BETA_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                 `H:A->bool`; `left_coset G (y0:A) U`; `t0:A`; `y0:A`]
    HAAR_SECTION_MEASURE_TRANSLATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `!s t (x:A). x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `S:A->bool` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 2)) THEN
    SUBGOAL_THEN `H SUBSET group_carrier G /\ U SUBSET group_carrier G /\
                (y0:A) IN group_carrier G /\ (t0:A) IN group_carrier G /\
                (v0:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (nu:A measure_space) = H` ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (subgroup_generated G H) (subtopology top H)
                   (nu:A measure_space)` THEN
    ASM_SIMP_TAC[haar_measure; left_invariant_measure;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `compact_in top (left_coset G (y0:A) U) /\
                open_in top (left_coset G (y0:A) U) /\
                (y0:A) IN left_coset G y0 U`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_SMT_TAC[TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS;
                    HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
      ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES];
      ASM_SIMP_TAC[IN_LEFT_COSET; SUBGROUP_OF_IMP_SUBSET; GROUP_MUL_LINV] THEN
      ASM_SMT_TAC[subgroup_of]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                 `H:A->bool`; `left_coset G (y0:A) U`; `y0:A`]
    HAAR_SECTION_MEASURE_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    TRANS_TAC EQ_TRANS
   `measure_real_integral nu
     (\t:A. if t IN {s | s IN H /\
                         group_mul G s (group_mul G t0 y0) IN
                         left_coset G y0 U}
            then inv(measure_value nu
                   {t | t IN H /\ group_mul G t y0 IN left_coset G y0 U})
            else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
     `(!x. x IN measure_carrier m ==> f x = g x)
      ==> measure_real_integral m f =
          measure_real_integral (m:A measure_space) g`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE `!s t (x:A). x IN s /\ s SUBSET t ==> x IN t`)
       THEN
      EXISTS_TAC `H:A->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\y:A. if group_mul G t (group_mul G (group_mul G t0 y0) v0) IN
                left_coset G y U
             then inv(measure_value nu
                    {t | t IN H /\ group_mul G t y IN left_coset G y U})
             else &0`; `S:A->bool`; `y0:A`] SUM_SING_SUPPORT) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN       FIRST_X_ASSUM(MP_TAC o
        REWRITE_RULE[LEFT_COSET_AS_IMAGE; IN_IMAGE] o
        check (fun th -> try rand(concl th) = `left_coset G (y:A) U`
                         with Failure _ -> false)) THEN
      DISCH_THEN(X_CHOOSE_THEN `k:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(y:A) IN group_carrier G /\ (k:A) IN group_carrier G /\
                    group_mul G t t0 IN H /\
                    group_mul G v0 (group_inv G k) IN U`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN
       `y = group_mul G (group_mul G (group_mul G t t0) y0)
              (group_mul G v0 (group_inv G k)):A`
      MP_TAC THENL
       [MP_TAC(ISPECL
         [`G:A group`; `y:A`;
          `group_mul G (group_mul G (group_mul G t t0) y0)
              (group_mul G v0 (group_inv G k)):A`; `k:A`]
          GROUP_MUL_RCANCEL) THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
                DISCH_THEN(SUBST1_TAC o SYM) THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          try rand(concl th) = `group_mul G y k:A` with Failure _ -> false))
        THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                     GROUP_MUL_LINV; GROUP_MUL_RID];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`y0:A`; `y:A`; `group_mul G t t0:A`;
        `group_mul G v0 (group_inv G k):A`]) THEN
      ASM_REWRITE_TAC[IN_SING] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN       ASM_SIMP_TAC[IN_LEFT_COSET;
        SUBGROUP_OF_IMP_SUBSET; GROUP_MUL;
        GROUP_INV; GROUP_MUL_ASSOC;
                   SUBGROUP_MUL_IN_RCANCEL] THEN
      MP_TAC(ISPECL [`G:A group`; `U:A->bool`;
        `group_mul G (group_mul G (group_mul G t t0) y0) v0:A`; `y0:A`]
        IN_LEFT_COSET) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; SUBGROUP_OF_IMP_SUBSET];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC;
        SUBGROUP_MUL_IN_RCANCEL] THEN
      MP_TAC(ISPECL [`G:A group`; `U:A->bool`;
        `group_mul G (group_mul G (group_mul G (group_inv G y0) t) t0) y0:A`;
        `v0:A`] SUBGROUP_MUL_IN_RCANCEL) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[GROUP_MUL; GROUP_INV];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[]];
    MP_TAC(ISPECL
     [`nu:A measure_space`;
      `{s | s IN H /\ group_mul G s (group_mul G t0 y0) IN
                      left_coset G (y0:A) U}`;
      `inv(measure_value nu
         {t | t IN H /\ group_mul G t y0 IN left_coset G (y0:A) U})`]
      MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)]
      THEN
    ASM_REWRITE_TAC[] THEN     ASM_SIMP_TAC[REAL_MUL_LINV; REAL_MUL_RINV;
      REAL_LT_IMP_NZ]]);;

let COSET_SECTION_WEIGHT_INTEGRAL = prove
 (`!(G:A group) (top:A topology) (mu:A measure_space) (U:A->bool)
    (S:A->bool) (c:A->real) (w:A->real) (ff:A->real^N).
    haar_measure G top mu /\
    U subgroup_of G /\ open_in top U /\ compact_in top U /\
    FINITE S /\ S SUBSET group_carrier G /\
    (!x v. x IN group_carrier G /\ v IN U ==> ff(group_mul G x v) = ff x) /\
    w = (\x. sum S (\y. if x IN left_coset G y U then inv(c y) else &0))
    ==> measure_integral mu (\x. w x % ff x) =
        vsum S (\y. (inv(c y) * measure_value mu U) % ff y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try fst(dest_var(lhs(concl th))) = "w" with Failure _ -> false)) THEN
  SUBGOAL_THEN `topological_group G (top:A topology) /\
                radon_measure top (mu:A measure_space) /\
                measure_carrier mu = group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top (mu:A measure_space)` THEN
    SIMP_TAC[haar_measure; left_invariant_measure] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN S
          ==> left_coset G y U IN measure_finite mu /\
              measure_value mu (left_coset G y U) = measure_value mu U`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE `!s t (x:A). x IN s /\ s SUBSET t ==> x IN t`)
       THEN
      EXISTS_TAC `S:A->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `compact_in top (left_coset G (y:A) U)` MP_TAC THENL
       [REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
        MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
        ASM_MESON_TAC[TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS;
                      HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
        UNDISCH_TAC `radon_measure top (mu:A measure_space)` THEN
        REWRITE_TAC[radon_measure] THEN MESON_TAC[]];
      ASM_MESON_TAC[HAAR_MEASURE_LEFT_COSET]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral mu
     (\x. vsum S (\y. if x IN left_coset G y U
                      then inv(c y) % (ff:A->real^N) y else vec 0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `(!x. x IN measure_carrier m ==> f x = g x)
      ==> measure_integral m f =
          measure_integral (m:A measure_space) (g:A->real^N)`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM VSUM_RMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_LZERO] THEN
    AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[LEFT_COSET_AS_IMAGE; IN_IMAGE] o
      check (fun th -> try rand(concl th) = `left_coset G (y:A) U`
                       with Failure _ -> false)) THEN
    DISCH_THEN(X_CHOOSE_THEN `k:A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `!s t (x:A). x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `S:A->bool` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`mu:A measure_space`;
      `\y x. if x IN left_coset G y U then inv(c y) % (ff:A->real^N) y
             else vec 0`; `S:A->bool`] MEASURE_INTEGRAL_VSUM) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`mu:A measure_space`; `left_coset G (y:A) U`;
                     `inv(c y) % (ff:A->real^N) y`]
        MEASURE_INTEGRAL_INDICATOR_CONST) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`mu:A measure_space`; `left_coset G (y:A) U`;
                   `inv(c y) % (ff:A->real^N) y`]
      MEASURE_INTEGRAL_INDICATOR_CONST) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_SYM]]);;

(* Galois groups and extension degrees; the sigma-twisted tensor maps.       *)

let CARD_GALOIS_GROUP_DIVIDES_EXTENSION_DEGREE = prove
 (`!(h:A->B) k l.
     finite_extension(k,l) h
     ==> CARD(group_carrier(galois_group(k,l) h)) divides
         extension_degree(k,l) h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `group_carrier(galois_group(k:A ring,l:B ring) h)`]
    FIXED_FIELD_GALOIS_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`;
                 `group_carrier(galois_group(k:A ring,l:B ring) h)`]
    ARTIN_FIXED_FIELD) THEN
  ANTS_TAC THENL
   [MP_TAC(GEN_REWRITE_RULE I [SUBGROUP_OF_GALOIS_GROUP]
     (ISPEC `galois_group(k:A ring,l:B ring) h` CARRIER_SUBGROUP_OF)) THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
    MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`;
                 `subfield_generated l (fixed_field l
                    (group_carrier(galois_group(k:A ring,l:B ring) h)))`;
                 `l:B ring`]
    EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_SIMP_TAC[I_O_ID; FIELD_EXTENSION_INTO_SUBFIELD_GENERATED;
               FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE);;

let GALOIS_GROUP_ITER_EXTENSION_DEGREE = prove
 (`!(h:A->B) k l sg.
     finite_extension(k,l) h /\ sg IN group_carrier(galois_group(k,l) h)
     ==> ITER (extension_degree(k,l) h) sg = I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    (CONJUNCT1(CONJUNCT2 GALOIS_GROUP))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM(BETA_RULE(AP_THM (ISPECL [`h:A->B`; `k:A ring`;
    `l:B ring`; `sg:B->B`] GALOIS_GROUP_POW_EQ_ITER)
    `extension_degree(k,l) (h:A->B)`))] THEN
  ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
  MATCH_MP_TAC DIVIDES_TRANS THEN
  EXISTS_TAC `CARD(group_carrier(galois_group(k,l) (h:A->B)))` THEN
  ASM_SIMP_TAC[CARD_GALOIS_GROUP_DIVIDES_EXTENSION_DEGREE] THEN
  MATCH_MP_TAC GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP]);;

let GALOIS_PRIME_FIBRE_PREIMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) v w.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0(ring_of_integers k)}) /\ w IN prime_fibre (k,l) h v
     ==> {a | a IN ring_carrier(ring_of_integers l) /\ sg a IN w} IN
         prime_fibre (k,l) h v /\
         IMAGE sg {a | a IN ring_carrier(ring_of_integers l) /\ sg a IN w} =
         w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM) THEN
  MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `ring_of_integers(l:B ring)`;
                 `sg:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:B->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(w:B->bool) IN prime_fibre (k:A ring,l:B ring) (h:A->B)
    (v:A->bool)` THEN
  REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(sg:B->B) IN group_carrier(galois_group(k:A ring,l:B ring)
    (h:A->B))` THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier(ring_of_integers k)`
      MP_TAC THENL
     [ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET]; ALL_TAC]
      THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) x IN w` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(w:B->bool) SUBSET ring_carrier(ring_of_integers l)` MP_TAC
  THENL [ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET];
         ASM SET_TAC[]]);;

let SIGMA_TENSOR_COMPOSE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (sg1:B->B) (sg2:B->B) x.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg1 IN group_carrier(galois_group(k,l) h) /\
     sg2 IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0(ring_of_integers k)}) /\
     x IN ring_carrier(completion_fibre (k,l) h v)
     ==> sigma_tensor (k,l) h v sg1 (sigma_tensor (k,l) h v sg2 x) =
         sigma_tensor (k,l) h v (sg1 o sg2) x`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `R:B->bool` THEN
  REWRITE_TAC[sigma_tensor; RESTRICTION] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `R:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg1:B->B`; `v:A->bool`;
                 `R:B->bool`] GALOIS_PRIME_FIBRE_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Q = {a | a IN ring_carrier(ring_of_integers l) /\
                       (sg1:B->B) a IN R}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `Q:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg2:B->B`; `v:A->bool`;
                 `Q:B->bool`] GALOIS_PRIME_FIBRE_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `P = {a | a IN ring_carrier(ring_of_integers l) /\
                       (sg2:B->B) a IN Q}` THEN
  STRIP_TAC THEN
  REWRITE_TAC[finite_adele_transport; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_ELIM_THM; RING_OF_INTEGERS] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier(ring_of_integers l) /\
         ((sg1:B->B) o (sg2:B->B)) a IN R} = P`
  SUBST1_TAC THENL
   [UNDISCH_TAC `{a | a IN ring_carrier(ring_of_integers(l:B ring)) /\
                      (sg2:B->B) a IN Q} = P` THEN
    UNDISCH_TAC `{a | a IN ring_carrier(ring_of_integers(l:B ring)) /\
                      (sg1:B->B) a IN R} = Q` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[o_THM; EXTENSION; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `sg2:B->B`]
      GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P IN
    ring_carrier(fraction_ring(adic_completion_ring
      (ring_of_integers(l:B ring)) P))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
     ring_carrier(completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))`
    THEN
    REWRITE_TAC[completion_fibre; PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `(P:B->bool) IN prime_fibre (k:A ring,l:B ring) (h:A->B)
                   (v:A->bool)` THEN
    REWRITE_TAC[prime_fibre];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `P:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `sg1:B->B`]
    GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `sg2:B->B`]
    GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_COMPOSE THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

let SIGMA_TENSOR_I = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) x.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0(ring_of_integers k)}) /\
     x IN ring_carrier(completion_fibre (k,l) h v)
     ==> sigma_tensor (k,l) h v I x = x`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `R:B->bool` THEN
  UNDISCH_TAC `(x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
    ring_carrier(completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool))`
  THEN
  REWRITE_TAC[completion_fibre; PRODUCT_RING; IN_CARTESIAN_PRODUCT;
              EXTENSIONAL; IN_ELIM_THM; GSYM prime_fibre] THEN
  STRIP_TAC THEN REWRITE_TAC[sigma_tensor; RESTRICTION] THEN
  COND_CASES_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `R:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier(ring_of_integers l) /\ (I:B->B) a IN R} = R`
  ASSUME_TAC THENL
   [REWRITE_TAC[I_THM] THEN
    SUBGOAL_THEN `(R:B->bool) SUBSET ring_carrier(ring_of_integers l)`
    MP_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET]; SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[finite_adele_transport; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_ELIM_THM; RING_OF_INTEGERS] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_I THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

let SIGMA_GL_ITER_EXTENSION_DEGREE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (sg:B->B) g.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0(ring_of_integers k)}) /\
     g IN group_carrier(general_linear_group(completion_fibre (k,l) h v))
     ==> ITER (extension_degree(k,l) h) (sigma_gl (k,l) h v sg) g = g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n x. x IN ring_carrier(completion_fibre (k,l) h v)
          ==> ITER n (sigma_tensor (k,l) h v sg) x =
              sigma_tensor (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                (ITER n sg) x`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `ITER 0 (sg:B->B) = I` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; ITER; I_THM]; ALL_TAC] THEN
      REWRITE_TAC[ITER] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC SIGMA_TENSOR_I THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ITER] THEN
    SUBGOAL_THEN `ITER (SUC n) (sg:B->B) = sg o ITER n sg` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ITER; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SIGMA_TENSOR_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM(BETA_RULE(AP_THM (ISPECL [`h:A->B`; `k:A ring`;
      `l:B ring`; `sg:B->B`] GALOIS_GROUP_POW_EQ_ITER) `n:num`))] THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (f:((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))
      (d:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
      ITER n (ring_matrix_map f) d = ring_matrix_map (ITER n f) d`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ITER; CART_EQ; ring_matrix_map; LAMBDA_BETA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_gl (k:A ring,l:B ring) (h:A->B) (v:A->bool) sg =
    ring_matrix_map (sigma_tensor (k,l) h v sg)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; sigma_gl]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(g:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) IN
    group_carrier(general_linear_group(completion_fibre
    (k:A ring,l:B ring) (h:A->B) (v:A->bool)))` THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
  STRIP_TAC THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
  ASM_SIMP_TAC[GALOIS_GROUP_ITER_EXTENSION_DEGREE; SIGMA_TENSOR_I]);;

(* The twisted orbital integral of a U-bi-invariant function as a finite     *)
(* sum over double coset representatives (any topological group).            *)

let BI_INVARIANT_TWISTED_CONJUGATE_COSET = prove
 (`!(G:A group) (U:A->bool) (d:A) (s:A->A) (psi:A->real^N) x v.
    U subgroup_of G /\ group_homomorphism(G,G) s /\ IMAGE s U SUBSET U /\
    d IN group_carrier G /\ x IN group_carrier G /\ v IN U /\
    (!g u1 u2. g IN group_carrier G /\ u1 IN U /\ u2 IN U
               ==> psi(group_mul G (group_mul G u1 g) u2) = psi g)
    ==> psi(group_mul G (group_inv G (group_mul G x v))
              (group_mul G d (s(group_mul G x v)))) =
        psi(group_mul G (group_inv G x) (group_mul G d (s x)))`,
  REWRITE_TAC[subgroup_of; group_homomorphism] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(v:A) IN group_carrier G /\ group_inv G v IN U /\
                (s:A->A) v IN U /\ s x IN group_carrier G /\
                s v IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET; IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G (group_mul G x v))
      (group_mul G d (s(group_mul G x v))) =
    group_mul G (group_mul G (group_inv G v)
      (group_mul G (group_inv G x) (group_mul G d (s x)))) ((s:A->A) v)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV] THEN
    MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_MESON_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

let SUBGROUP_LEFT_COSET_SECTION_EQ = prove
 (`!(G:A group) (H:A->bool) (U:A->bool) (y:A).
    H subgroup_of G /\ U subgroup_of G /\ y IN group_carrier G
    ==> {t | t IN H /\ group_mul G t y IN left_coset G y U} =
        {t | t IN H /\
             group_mul G (group_inv G y) (group_mul G t y) IN U}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `t:A` THEN ASM_CASES_TAC `(t:A) IN H` THEN ASM_REWRITE_TAC[]
    THEN
  MATCH_MP_TAC IN_LEFT_COSET THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN
  MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[subgroup_of; SUBSET]);;

let IS_TWISTED_ORBITAL_INTEGRAL_ON_COSET_SUM = prove
(`!(G:A group) (top:A topology) (s:A->A) (mu:A measure_space)
  (nu:A measure_space)
  (H:A->bool) (U:A->bool) (S:A->bool) (d:A) (psi:A->real^N).
  topological_group G top /\ hausdorff_space top /\ haar_measure G top mu /\
  H subgroup_of G /\ closed_in top H /\
  (!x y. x IN H /\ y IN H ==> group_mul G x y = group_mul G y x) /\
  haar_measure (subgroup_generated G H) (subtopology top H) nu /\
  U subgroup_of G /\ open_in top U /\ compact_in top U /\
  measure_value mu U = &1 /\ d IN group_carrier G /\
  group_homomorphism(G,G) s /\ IMAGE s U SUBSET U /\
  (!g u1 u2. g IN group_carrier G /\ u1 IN U /\ u2 IN U
             ==> psi(group_mul G (group_mul G u1 g) u2) = psi g) /\
  FINITE S /\ S SUBSET group_carrier G /\
  (!x y t v. x IN S /\ y IN S /\ t IN H /\ v IN U /\
             y = group_mul G (group_mul G t x) v ==> y = x) /\
  (!x. x IN group_carrier G /\
       ~(psi(group_mul G (group_inv G x) (group_mul G d (s x))) = vec 0)
       ==> ?y t v. y IN S /\ t IN H /\ v IN U /\
                   x = group_mul G (group_mul G t y) v)
  ==> is_twisted_orbital_integral_on G top s d mu nu psi
        (vsum S (\y. inv(measure_value nu
                      {t | t IN H /\
                           group_mul G (group_inv G y) (group_mul G t y)
                           IN U}) %
                     psi(group_mul G (group_inv G y)
                       (group_mul G d (s y)))))`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
REWRITE_TAC[is_twisted_orbital_integral_on; twisted_section_fn_on] THEN
X_CHOOSE_TAC `w:A->real`
 (SMT[] `?w:A->real. w = (\x. sum S (\y. if x IN left_coset G y U
                      then inv(measure_value nu
                             {t | t IN H /\
                                  group_mul G t y IN left_coset G y U})
                      else &0))`) THEN
EXISTS_TAC `w:A->real` THEN
MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
               `H:A->bool`; `U:A->bool`; `S:A->bool`; `w:A->real`]
  COSET_SECTION_WEIGHT_BOREL_COMPACT) THEN
ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])]
  THEN
CONJ_TAC THENL
 [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 1)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:A` (X_CHOOSE_THEN `t0:A`
    (X_CHOOSE_THEN `v0:A` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `x:A`)) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                 `H:A->bool`; `U:A->bool`; `S:A->bool`; `w:A->real`;
                 `y0:A`; `t0:A`; `v0:A`] COSET_SECTION_WEIGHT_FIBRE_INTEGRAL)
                   THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
  ALL_TAC] THEN
FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
  is_forall(concl th) && length(fst(strip_forall(concl th))) = 4)) THEN
FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
  is_forall(concl th) && length(fst(strip_forall(concl th))) = 2)) THEN
FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
  is_forall(concl th) && length(fst(strip_forall(concl th))) = 1)) THEN
MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`;
               `U:A->bool`; `S:A->bool`;
               `\y:A. measure_value nu
                        {t | t IN H /\ group_mul G t y IN left_coset G y
                          U}`;
               `w:A->real`;
               `\x:A. psi(group_mul G (group_inv G x) (group_mul G d
                 ((s:A->A) x))):real^N`]
  COSET_SECTION_WEIGHT_INTEGRAL) THEN
ANTS_TAC THENL
 [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC
   BI_INVARIANT_TWISTED_CONJUGATE_COSET THEN
  EXISTS_TAC `U:A->bool` THEN ASM_REWRITE_TAC[];
  ALL_TAC] THEN
ASM_REWRITE_TAC[REAL_MUL_RID] THEN DISCH_THEN SUBST1_TAC THEN
MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
REWRITE_TAC[] THEN
MP_TAC(ISPECL [`G:A group`; `H:A->bool`; `U:A->bool`; `y:A`]
  SUBGROUP_LEFT_COSET_SECTION_EQ) THEN
ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; DISCH_THEN SUBST1_TAC THEN
  REFL_TAC]);;

(* Semilocal integers and the sigma-twisted GL_2 integral sets.              *)

let SEMILOCAL_INTEGERS_EQ_IMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool).
     semilocal_integers (k,l) h v =
     cartesian_product (prime_fibre (k,l) h v)
       (\P. IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers l)
         P)
                    {a | ring_regular (adic_completion_ring
                           (ring_of_integers l) P) a})
              (ring_carrier(adic_completion_ring (ring_of_integers l) P))) /\
     semilocal_integers (k,l) h v subring_of completion_fibre (k,l) h v`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!P. IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers l) P)
                {a | ring_regular (adic_completion_ring
                       (ring_of_integers(l:B ring)) P) a})
          (ring_carrier(adic_completion_ring (ring_of_integers l) P))
        subring_of
        fraction_ring(adic_completion_ring (ring_of_integers l) P)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPEC `adic_completion_ring (ring_of_integers(l:B ring)) P`
      RING_MONOMORPHISM_FRACTIONATE) THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    MP_TAC(ISPECL [`adic_completion_ring (ring_of_integers(l:B ring)) P`;
      `fraction_ring (adic_completion_ring (ring_of_integers(l:B ring)) P)`;
      `ring_fractionate (adic_completion_ring (ring_of_integers(l:B ring)) P)
        {a | ring_regular (adic_completion_ring (ring_of_integers l) P) a}`;
      `ring_carrier (adic_completion_ring (ring_of_integers(l:B ring)) P)`]
      SUBRING_OF_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(p /\ (p ==> q)) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[semilocal_integers] THEN AP_TERM_TAC THEN
    ABS_TAC THEN
    MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[completion_fibre; GSYM prime_fibre;
                CARTESIAN_PRODUCT_SUBRING_OF_PRODUCT_RING] THEN
    ASM_REWRITE_TAC[]]);;

let SIGMA_TENSOR_SEMILOCAL_INTEGERS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (sg:B->B) x.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0(ring_of_integers k)}) /\
     x IN semilocal_integers (k,l) h v
     ==> sigma_tensor (k,l) h v sg x IN semilocal_integers (k,l) h v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SEMILOCAL_INTEGERS_EQ_IMAGE] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  REWRITE_TAC[sigma_tensor] THEN CONJ_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]; ALL_TAC] THEN
  X_GEN_TAC `R:B->bool` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `R:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `R:B->bool`] GALOIS_PRIME_FIBRE_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Q = {a | a IN ring_carrier(ring_of_integers l) /\
                       (sg:B->B) a IN R}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `Q:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[finite_adele_transport; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_ELIM_THM; RING_OF_INTEGERS] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `ring_of_integers(l:B ring)`;
                 `sg:B->B`; `Q:B->bool`; `R:B->bool`]
    ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN
   `(x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) Q IN
    IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
            {a | ring_regular (adic_completion_ring (ring_of_integers l) Q) a})
      (ring_carrier(adic_completion_ring (ring_of_integers l) Q))`
  MP_TAC THENL [ASM_SMT_TAC[]; SET_TAC[]]);;

let SIGMA_GL_SEMILOCAL_INTEGRAL_SET = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (sg:B->B).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0(ring_of_integers k)})
     ==> group_homomorphism
           (general_linear_group(completion_fibre (k,l) h v),
            general_linear_group(completion_fibre (k,l) h v))
           (sigma_gl (k,l) h v sg) /\
         semilocal_integral_set (k,l) h v subgroup_of
           general_linear_group(completion_fibre (k,l) h v) /\
         IMAGE (sigma_gl (k,l) h v sg) (semilocal_integral_set (k,l) h v)
           SUBSET semilocal_integral_set (k,l) h v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sigma_gl (k:A ring,l:B ring) (h:A->B) (v:A->bool) sg =
    ring_matrix_map (sigma_tensor (k,l) h v sg)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; sigma_gl]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
    SIGMA_TENSOR_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    SEMILOCAL_INTEGERS_EQ_IMAGE) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (p ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[semilocal_integral_set] THEN
    MATCH_MP_TAC INTEGRAL_UNITS_SET_SUBGROUP THEN
    ASM_SMT_TAC[subring_of; IN_SUBRING_0];
    DISCH_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `g:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
    REWRITE_TAC[semilocal_integral_set; integral_units_set; IN_ELIM_THM;
                integral_matrix_set] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_inv (general_linear_group(completion_fibre (k,l) h v))
        (ring_matrix_map (sigma_tensor (k,l) h v sg)
         (g:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)) =
      ring_matrix_map (sigma_tensor (k:A ring,l:B ring) (h:A->B) (v:A->bool)
        sg) (group_inv (general_linear_group(completion_fibre (k,l) h v))
             (g:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix_map] THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
    MATCH_MP_TAC SIGMA_TENSOR_SEMILOCAL_INTEGERS THEN
    ASM_SIMP_TAC[]]);;

(* Twisted centralizers: closed subgroups, abelian for GL_2.                 *)

let TWISTED_CENTRALIZER_SUBGROUP_CLOSED = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d:A).
     topological_group G top /\ hausdorff_space top /\
     group_homomorphism(G,G) s /\ continuous_map (top,top) s /\
     d IN group_carrier G
     ==> {x | x IN group_carrier G /\
              group_mul G (group_mul G x d) (group_inv G (s x)) = d}
         subgroup_of G /\
         closed_in top
          {x | x IN group_carrier G /\
               group_mul G (group_mul G x d) (group_inv G (s x)) = d}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      REWRITE_TAC[GROUP_ID];
      ASM_REWRITE_TAC[] THEN GROUP_TAC;
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(s:A->A) x IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_INV] THEN
      UNDISCH_TAC
       `group_mul G (group_mul G x d) (group_inv G ((s:A->A) x)) = d` THEN
      GROUP_TAC;
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(s:A->A) x IN group_carrier G /\ s y IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN
      TRANS_TAC EQ_TRANS
       `group_mul G (group_mul G x (group_mul G (group_mul G y d)
          (group_inv G ((s:A->A) y)))) (group_inv G (s x))` THEN
      CONJ_TAC THENL [GROUP_TAC; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN
   `continuous_map (top,top)
      (\x. group_mul G (group_mul G x d) (group_inv G ((s:A->A) x)))`
  MP_TAC THENL
   [REPEAT(FIRST [CONJ_TAC; MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL;
                  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV]) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST; ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `{d:A}` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] CLOSED_IN_CONTINUOUS_MAP_PREIMAGE)) THEN
  ASM_SIMP_TAC[IN_SING] THEN
  MATCH_MP_TAC(TAUT `p ==> (p ==> q) ==> q`) THEN
  ASM_MESON_TAC[T1_SPACE_CLOSED_IN_SING; HAUSDORFF_IMP_T1_SPACE]);;

let SIGMA_TENSOR_CONTINUOUS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (sg:B->B).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0(ring_of_integers k)})
     ==> continuous_map
           (product_topology (prime_fibre (k,l) h v)
              (\P. adic_completion_field_topology (ring_of_integers l) P),
            product_topology (prime_fibre (k,l) h v)
              (\P. adic_completion_field_topology (ring_of_integers l) P))
           (sigma_tensor (k,l) h v sg)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; sigma_tensor;
                RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `R:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[sigma_tensor; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `R:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `R:B->bool`] GALOIS_PRIME_FIBRE_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Q = {a | a IN ring_carrier(ring_of_integers l) /\
                       (sg:B->B) a IN R}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `Q:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[finite_adele_transport; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_ELIM_THM; RING_OF_INTEGERS] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
       adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
         (sg:B->B) Q R (x Q)) =
    adic_completion_field_hom (ring_of_integers l,ring_of_integers l) sg Q R o
    (\x. x Q)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `adic_completion_field_topology (ring_of_integers(l:B ring)) Q`
    THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [
      `\P. adic_completion_field_topology (ring_of_integers(l:B ring)) P`;
      `prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)`;
      `Q:B->bool`] CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`; `Q:B->bool`;
                   `R:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    ASM SET_TAC[]]);;

let TWISTED_CENTRALIZER_GL2_ABELIAN = prove
 (`!(r:A ring) (s:A^2^2->A^2^2) n (d:A^2^2) x y.
     group_homomorphism(general_linear_group r,general_linear_group r) s /\
     (!g. g IN group_carrier(general_linear_group r) ==> ITER n s g = g) /\
     d IN group_carrier(general_linear_group r) /\
     gl2_regular_semisimple r
       (sigma_norm_pow (general_linear_group r) s n d) /\
     x IN {t | t IN group_carrier(general_linear_group r) /\
               group_mul (general_linear_group r)
                 (group_mul (general_linear_group r) t d)
                 (group_inv (general_linear_group r) (s t)) = d} /\
     y IN {t | t IN group_carrier(general_linear_group r) /\
               group_mul (general_linear_group r)
                 (group_mul (general_linear_group r) t d)
                 (group_inv (general_linear_group r) (s t)) = d}
     ==> group_mul (general_linear_group r) x y =
         group_mul (general_linear_group r) y x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `!t:A^2^2. t IN group_carrier(general_linear_group r) /\
        group_mul (general_linear_group r)
          (group_mul (general_linear_group r) t d)
          (group_inv (general_linear_group r) ((s:A^2^2->A^2^2) t)) = d
        ==> t IN group_centralizer (general_linear_group(r:A ring))
                 {sigma_norm_pow (general_linear_group r) s n (d:A^2^2)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:A^2^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:A^2^2->A^2^2) t IN group_carrier(general_linear_group r)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group r) (group_inv (general_linear_group r) t)
        (group_mul (general_linear_group r) d ((s:A^2^2->A^2^2) t)) = d`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_mul (general_linear_group r)
          (group_mul (general_linear_group r) t d)
          (group_inv (general_linear_group r) ((s:A^2^2->A^2^2) t)) = d` THEN
      ASM_SIMP_TAC[] THEN GROUP_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`general_linear_group(r:A ring):(A^2^2)group`;
      `s:A^2^2->A^2^2`;
                   `n:num`; `t:A^2^2`; `d:A^2^2`] SIGMA_NORM_POW_SIGMA_CONJ)
                     THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`general_linear_group(r:A ring):(A^2^2)group`;
      `s:A^2^2->A^2^2`;
                   `n:num`; `d:A^2^2`] SIGMA_NORM_POW_IN_CARRIER) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`sigma_norm_pow (general_linear_group r) (s:A^2^2->A^2^2) n
                (d:A^2^2)`, `m:A^2^2`) THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING] THEN
    ASM_REWRITE_TAC[SUBSET; IN_SING] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `m:A^2^2 =
      group_mul (general_linear_group r) (group_inv (general_linear_group r) t)
        (group_mul (general_linear_group r) m t)` THEN
    GROUP_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
    `sigma_norm_pow (general_linear_group r) (s:A^2^2->A^2^2) n (d:A^2^2)`;
    `x:A^2^2`; `y:A^2^2`] REGULAR_SEMISIMPLE_GL2_CENTRALIZER_MUL_COMM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[gl2_regular_semisimple]) THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group r) (s:A^2^2->A^2^2) n (d:A^2^2) IN
    group_carrier(general_linear_group r)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN SIMP_TAC[GENERAL_LINEAR_GROUP]);;

(* Twisted conjugation by x carries the coupled Haar measure on the twisted  *)
(* centralizer of d to one on that of x^-1 d s(x), coupled at 1, and         *)
(* transports twisted orbital integrals (any topological group).             *)

let TWISTED_CENTRALIZER_CONJUGATION_IMAGE = prove
 (`!(G:A group) (s:A->A) d x.
     group_homomorphism(G,G) s /\ d IN group_carrier G /\ x IN group_carrier G
     ==> IMAGE (group_conjugation G (group_inv G x))
           {t | t IN group_carrier G /\
                group_mul G (group_mul G t d) (group_inv G (s t)) = d} =
         {t | t IN group_carrier G /\
              group_mul G
                (group_mul G t
                   (group_mul G (group_mul G (group_inv G x) d) (s x)))
                (group_inv G (s t)) =
              group_mul G (group_mul G (group_inv G x) d) (s x)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `(s:A->A) x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; group_conjugation] THEN
  ASM_SIMP_TAC[GROUP_INV_INV] THEN
  X_GEN_TAC `u:A` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(s:A->A) t IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    UNDISCH_TAC
     `group_mul G (group_mul G t d) (group_inv G ((s:A->A) t)) = d` THEN
    GROUP_TAC;
    STRIP_TAC THEN
    EXISTS_TAC `group_mul G x (group_mul G u (group_inv G x)):A` THEN
    SUBGOAL_THEN `(s:A->A) u IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    UNDISCH_TAC
     `group_mul G
        (group_mul G u (group_mul G (group_mul G (group_inv G x) d)
           ((s:A->A) x)))
        (group_inv G (s u)) =
      group_mul G (group_mul G (group_inv G x) d) (s x)` THEN
    GROUP_TAC]);;

let HOMEOMORPHIC_MAP_GROUP_CONJUGATION = prove
 (`!(G:A group) (top:A topology) a.
     topological_group G top /\ a IN group_carrier G
     ==> homeomorphic_map (top,top) (group_conjugation G a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_conjugation G (a:A) =
                group_mul G a o (\x. group_mul G x (group_inv G a))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; group_conjugation]; ALL_TAC] THEN
  MATCH_MP_TAC HOMEOMORPHIC_MAP_COMPOSE THEN
  EXISTS_TAC `top:A topology` THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS; GROUP_INV]);;

let IS_TWISTED_ORBITAL_INTEGRAL_ON_CONJUGATE_PUSHFORWARD = prove
 (`!(G:A group) (top:A topology) (s:A->A) (mu:A measure_space)
    (nu:A measure_space) (u:A->bool) (d:A) (x:A) (psi:A->real^N) z.
     topological_group G top /\ group_homomorphism(G,G) s /\
     measure_carrier mu = group_carrier G /\
     pushforward_measure (\y. group_mul G x y) (group_carrier G) mu = mu /\
     measure_carrier nu SUBSET group_carrier G /\
     (!t. t IN measure_carrier nu
          ==> group_conjugation G (group_inv G x) t IN u) /\
     d IN group_carrier G /\ x IN group_carrier G /\
     is_twisted_orbital_integral_on G top s
       (group_mul G (group_mul G (group_inv G x) d) (s x)) mu
       (pushforward_measure (group_conjugation G (group_inv G x)) u nu) psi z
     ==> is_twisted_orbital_integral_on G top s d mu nu psi z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_twisted_orbital_integral_on; twisted_section_fn_on] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [topological_group]) THEN
  SUBGOAL_THEN `(s:A->A) x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `\y. (w:A->real) (group_mul G (group_inv G x) y)` THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(\y. (w:A->real) (group_mul G (group_inv G x) y)) =
                  w o group_mul G (group_inv G x)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    ASM_SMT_TAC[TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS; GROUP_INV;
                  HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
    SUBGOAL_THEN
     `top closure_of
        {y | ~((w:A->real) (group_mul G (group_inv G x) y) = &0)} =
      IMAGE (group_mul G x) (top closure_of {y | ~(w y = &0)})`
    SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[CLOSURE_OF_RESTRICT] THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `top closure_of (IMAGE (group_mul G (x:A))
        (topspace top INTER {y | ~((w:A->real) y = &0)}))` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `y:A` THEN EQ_TAC THEN STRIP_TAC THENL
         [EXISTS_TAC `group_mul G (group_inv G x) y:A` THEN
          ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                       GROUP_MUL_LID];
          ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                       GROUP_MUL_LID]];
        MATCH_MP_TAC HOMEOMORPHIC_MAP_CLOSURE_OF THEN
        ASM_SIMP_TAC[TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS; INTER_SUBSET]];
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS;
                    HOMEOMORPHIC_IMP_CONTINUOUS_MAP]];
    X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:A->A) y IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G (group_inv G x) y:A` o
      check (fun th -> can (find_term (fun t -> try fst(dest_const t) =
        "measure_real_integral" with Failure _ -> false)) (concl th))) THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G (group_mul G (group_inv G x) y))
        (group_mul G (group_mul G (group_mul G (group_inv G x) d)
          ((s:A->A) x)) (s (group_mul G (group_inv G x) y))) =
      group_mul G (group_inv G y) (group_mul G d (s y))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_INV] THEN GROUP_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_PUSHFORWARD; GROUP_MUL; GROUP_INV] THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) = b ==> b = &1 ==> a = &1`) THEN
    MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
     `!m (f:A->real) g. (!x. x IN measure_carrier m ==> f x = g x)
      ==> measure_real_integral m f = measure_real_integral m g`) THEN
    X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[o_THM; group_conjugation] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_INV_INV] THEN GROUP_TAC;
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\y. group_mul G (x:A) y`; `group_carrier G:A->bool`;
      `mu:A measure_space`;
      `\y:A. (w:A->real) (group_mul G (group_inv G x) y) %
             (psi:A->real^N) (group_mul G (group_inv G y)
               (group_mul G d ((s:A->A) y)))`]
     MEASURE_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:A->real^N) g. (!x. x IN measure_carrier m ==> f x = g x)
      ==> measure_integral m f = measure_integral m g`) THEN
    X_GEN_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:A->A) y IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[o_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                 GROUP_MUL_LID] THEN
    REPEAT AP_TERM_TAC THEN GROUP_TAC]);;

let TWISTED_COUPLED_CONJUGATE_HAAR = prove
 (`!(G:A group) (top:A topology) (s:A->A) (j:C->A) (mu:A measure_space)
    (nu:C measure_space) (nu2:A measure_space) (H1:A->bool) (H2:A->bool)
    (d:A) (x:A).
     topological_group G top /\ group_homomorphism(G,G) s /\
     measure_carrier mu = group_carrier G /\
     (!g. g IN group_carrier G
          ==> pushforward_measure (\z. group_mul G g z) (group_carrier G) mu =
              mu) /\
     d IN group_carrier G /\ x IN group_carrier G /\
     H1 SUBSET group_carrier G /\
     IMAGE (group_conjugation G (group_inv G x)) H1 = H2 /\
     haar_measure (subgroup_generated G H1) (subtopology top H1) nu2 /\
     twisted_coupled G j x nu nu2
     ==> ?nu1. haar_measure (subgroup_generated G H2) (subtopology top H2) nu1
       /\
               twisted_coupled G j (group_id G) nu nu1 /\
               !(psi:A->real^N) z.
                 is_twisted_orbital_integral_on G top s
                   (group_mul G (group_mul G (group_inv G x) d) (s x))
                   mu nu1 psi z
                 ==> is_twisted_orbital_integral_on G top s d mu nu2 psi z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [topological_group]) THEN
  SUBGOAL_THEN `measure_carrier (nu2:A measure_space) = H1` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [haar_measure]) THEN
    REWRITE_TAC[radon_measure] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(H2:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `H2:A->bool`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[GROUP_CONJUGATION; GROUP_INV; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN measure_carrier nu2
        ==> group_conjugation G (group_inv G x) t IN
            group_carrier (subgroup_generated G (H2:A->bool))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(SET_RULE `!a b c. a INTER b SUBSET c /\ (y:A) IN a /\
      y IN b ==> y IN c`) THEN
    EXISTS_TAC `group_carrier G:A->bool` THEN
    EXISTS_TAC `H2:A->bool` THEN
    REWRITE_TAC[SUBGROUP_GENERATED_SUBSET_CARRIER] THEN
    ASM_SMT_TAC[GROUP_CONJUGATION; GROUP_INV; SUBSET; IN_IMAGE];
    ALL_TAC] THEN
  EXISTS_TAC `pushforward_measure (group_conjugation G (group_inv G x))
    (group_carrier (subgroup_generated G (H2:A->bool))) (nu2:A measure_space)`
  THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC
     [`subgroup_generated G (H1:A->bool)`; `subtopology top (H1:A->bool)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ISOMORPHISM_BETWEEN_SUBGROUPS THEN
      ASM_SIMP_TAC[GROUP_ISOMORPHISM_CONJUGATION; GROUP_INV];
      MATCH_MP_TAC HOMEOMORPHIC_MAP_SUBTOPOLOGIES THEN
      ASM_SIMP_TAC[HOMEOMORPHIC_MAP_GROUP_CONJUGATION; GROUP_INV] THEN
      ASM_SIMP_TAC[SET_RULE `(s:A->bool) SUBSET u ==> u INTER s = s`]];
    REWRITE_TAC[twisted_coupled] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o GEN_REWRITE_RULE I [twisted_coupled]) THEN
    MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_ID]];
      X_GEN_TAC `t:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[group_conjugation; GROUP_INV_INV; GROUP_INV_ID; GROUP_MUL;
                   GROUP_INV; GROUP_MUL_LID; GROUP_MUL_RID]];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IS_TWISTED_ORBITAL_INTEGRAL_ON_CONJUGATE_PUSHFORWARD THEN
    MAP_EVERY EXISTS_TAC
     [`group_carrier (subgroup_generated G (H2:A->bool))`; `x:A`] THEN
    ASM_SIMP_TAC[]]);;

let TWISTED_CENTRALIZER_COUPLED_CONJUGATE_HAAR = prove
 (`!(G:A group) (top:A topology) (s:A->A) (j:C->A) (mu:A measure_space)
    (nu:C measure_space) (nu2:A measure_space) (d:A) (x:A).
     topological_group G top /\ group_homomorphism(G,G) s /\
     measure_carrier mu = group_carrier G /\
     (!g. g IN group_carrier G
          ==> pushforward_measure (\z. group_mul G g z) (group_carrier G) mu =
              mu) /\
     d IN group_carrier G /\ x IN group_carrier G /\
     haar_measure
       (subgroup_generated G
          {t | t IN group_carrier G /\
               group_mul G (group_mul G t d) (group_inv G (s t)) = d})
       (subtopology top
          {t | t IN group_carrier G /\
               group_mul G (group_mul G t d) (group_inv G (s t)) = d}) nu2 /\
     twisted_coupled G j x nu nu2
     ==> ?nu1. haar_measure
                 (subgroup_generated G
                    {t | t IN group_carrier G /\
                         group_mul G
                           (group_mul G t
                              (group_mul G (group_mul G (group_inv G x) d)
                                 (s x)))
                           (group_inv G (s t)) =
                         group_mul G (group_mul G (group_inv G x) d) (s x)})
                 (subtopology top
                    {t | t IN group_carrier G /\
                         group_mul G
                           (group_mul G t
                              (group_mul G (group_mul G (group_inv G x) d)
                                 (s x)))
                           (group_inv G (s t)) =
                         group_mul G (group_mul G (group_inv G x) d) (s x)})
                 nu1 /\
               twisted_coupled G j (group_id G) nu nu1 /\
               !(psi:A->real^N) z.
                 is_twisted_orbital_integral_on G top s
                   (group_mul G (group_mul G (group_inv G x) d) (s x))
                   mu nu1 psi z
                 ==> is_twisted_orbital_integral_on G top s d mu nu2 psi z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TWISTED_COUPLED_CONJUGATE_HAAR THEN
  EXISTS_TAC `{t | t IN group_carrier G /\
                   group_mul G (group_mul G t d) (group_inv G ((s:A->A) t)) =
                   d}` THEN
  ASM_SIMP_TAC[TWISTED_CENTRALIZER_CONJUGATION_IMAGE] THEN SET_TAC[]);;

the_interface := twistedsum_saved_interface;;
