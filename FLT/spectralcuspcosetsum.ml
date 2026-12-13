(* ========================================================================= *)
(* Hecke coset sums on the cuspidal subcarrier: for a level spherical        *)
(* factorizable test function f and a double coset U g U with g in the       *)
(* finite adelic subgroup, the coset sum of right translates lifts to a      *)
(* bounded map on the cuspidal subcarrier, linear almost everywhere,         *)
(* that commutes almost everywhere with every lift of right convolution      *)
(* by f; on the way, the                                                     *)
(* orthogonal projection onto the L2 closure of the right U-invariant        *)
(* cuspidal members is the orbit average. General lemmas used here are       *)
(* top-level theorems.                                                       *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: the             *)
(* interface is saved right after the needs block, the real priority is      *)
(* pinned, and the saved interface is restored at the end.                   *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Multivariate/complexes.ml";;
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
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/finite_fields.ml";;
needs "Library/rational_field.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/sl2z.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/rstc.ml";;
needs "Library/dickson.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "ANT/absolute_values.ml";;
needs "ANT/places.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/sunits.ml";;
needs "FLT/adelicgl2.ml";;
needs "FLT/gltopology.ml";;
needs "FLT/siegelsets.ml";;
needs "FLT/spectralsmooth.ml";;
needs "FLT/spectralcuspliftconv.ml";;

let spectralcuspcosetsum_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* An adelic GL2 element with trivial finite component commutes with         *)
(* every element of the finite adelic subgroup.                              *)
(* ------------------------------------------------------------------------- *)

let GL2_ADELE_ARCH_FIN_MUL_COMM = prove
 (`!(k:A ring)
   (a:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2)
   (r:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2).
     a IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
     ring_matrix_map SND a = ring_matrix_1 (finite_adele_ring(ring_of_integers
       k)) /\
     r IN finite_adelic_gl_subgroup k
     ==> ring_matrix_mul (adele_ring k) a r = ring_matrix_mul (adele_ring k) r
       a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix (adele_ring k)
    (a:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2) /\
                ring_matrix (adele_ring k)
                  (r:(((A->complex)->complex)#((A->bool)->(num->A->
                  bool)#(num->A->bool)->bool))^2^2)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(r:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2) IN finite_adelic_gl_subgroup k` THEN
    UNDISCH_TAC
      `(a:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2) IN group_carrier(general_linear_group(adele_ring (k:A
      ring)))` THEN
    SIMP_TAC[finite_adelic_gl_subgroup; GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_map FST
    (r:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2) = ring_matrix_1 (infinite_adele_ring k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(r:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2) IN finite_adelic_gl_subgroup k` THEN
    REWRITE_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM] THEN STRIP_TAC THEN
    SIMP_TAC[CART_EQ; ring_matrix_map; ring_matrix_1; LAMBDA_BETA] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (infinite_adele_ring k) (ring_matrix_map FST
    (a:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) /\
                ring_matrix (finite_adele_ring(ring_of_integers k))
                  (ring_matrix_map SND
                    (r:(((A->complex)->complex)#((A->bool)->(num->A->
                    bool)#(num->A->bool)->bool))^2^2))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
    EXISTS_TAC `adele_ring (k:A ring)` THEN
    ASM_REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST;
      RING_HOMOMORPHISM_SND] THEN
    ASM_MESON_TAC[adele_ring];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
  ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX; RING_MATRIX_MUL_LID;
    RING_MATRIX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* A factorizable test function is continuous with compact support. Copy of  *)
(* the theorem of cuspcyclic.ml (not in the needs closure of this file).     *)
(* ------------------------------------------------------------------------- *)

let FACTORIZABLE_TEST_FN_IS_CONTINUOUS_COMPACT_SUPPORT =
  let topinf = prove
   (`!(l:B ring). topspace(infinite_adele_topology l) =
                  ring_carrier(infinite_adele_ring l)`,
    GEN_TAC THEN REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY]
        THEN
    MATCH_MP_TAC(SET_RULE
     `(t:((B->complex)->complex)->bool) SUBSET s ==> s INTER t = t`) THEN
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN;
                INFINITE_ADELE_RING] THEN
    SET_TAC[]) in
  let supp = prove
   (`!top s (h:B->complex).
        hausdorff_space top /\ topspace top = s /\
        (?c. compact_in top c /\
             !g. g IN s /\ ~(g IN c) ==> h g = Cx(&0))
        ==> compact_in top
             (top closure_of {g | g IN s /\ ~(h g = Cx(&0))})`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `c:B->bool` THEN ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN ASM SET_TAC[]) in
  let lcopen = prove
   (`!top s (h:B->complex).
        topspace top = s /\
        (!g. g IN s
             ==> ?v. open_in top v /\ g IN v /\ !x. x IN v ==> h x = h g)
        ==> !t. open_in top {g | g IN s /\ h g IN t}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:complex->bool` THEN
    ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `g:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[OPEN_IN_SUBSET; SUBSET]) in
  prove
 (`!(k:A ring) (f:(((A->complex)->complex)#
  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
     number_field k /\ is_factorizable_test_fn k f
     ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean)
          f /\
         ?K. compact_in
              (general_linear_topology (adele_ring k) (adele_topology k)) K /\
             !z. z IN group_carrier(general_linear_group(adele_ring k)) /\
                 ~(z IN K) ==> f z = Cx(&0)`,
  REWRITE_TAC[is_factorizable_test_fn; is_arch_test_factor;
              is_fin_test_factor; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:(((A->complex)->complex)#
  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
                 `fa:((A->complex)->complex)^2^2->complex`;
                     `ff:((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)^2^2->complex`]
    ADELE_GL2_FACTORIZABLE_CONTINUOUS_COMPACT_SUPPORT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_SMT_TAC[];
      MATCH_MP_TAC supp THEN REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]
          THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
        REWRITE_TAC[topinf; HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY];
        ASM_SMT_TAC[]];
      MATCH_MP_TAC lcopen THEN REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]
          THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC supp THEN REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]
          THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_FINITE_ADELE_TOPOLOGY THEN
        ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS];
        ASM_SMT_TAC[]];
      ASM_REWRITE_TAC[ring_matrix_map]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `general_linear_topology (adele_ring k) (adele_topology k) closure_of
    {g:(((A->complex)->complex)#
  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 | g IN
      group_carrier(general_linear_group(adele_ring k)) /\
                 ~(f g = Cx(&0))}` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring k) (adele_topology k)
       :((((A->complex)->complex)#
  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `{g:(((A->complex)->complex)#
  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 | g IN
      group_carrier(general_linear_group(adele_ring k)) /\
                  ~(f g = Cx(&0))}`] CLOSURE_OF_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integrand of the right convolution of a continuous function by a      *)
(* factorizable test function is integrable for the Haar measure.            *)
(* ------------------------------------------------------------------------- *)

let CONV_OP_INTEGRAND_INTEGRABLE = prove
 (`!(k:A ring)
   (w:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2)->complex)
   (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2)->complex)
   (x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2)).
     number_field k /\ continuous_map (general_linear_topology (adele_ring
       (k:A ring)) (adele_topology k),euclidean) w /\
     is_factorizable_test_fn k f /\ x IN
       group_carrier(general_linear_group(adele_ring (k:A ring)))
     ==> measure_integrable (@m. haar_measure (general_linear_group(adele_ring
       (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
       (adele_topology k)) m)
           (\y. w(group_mul (general_linear_group(adele_ring (k:A ring))) x y)
             * f y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->complex`]
    FACTORIZABLE_TEST_FN_IS_CONTINUOUS_COMPACT_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN
      `K:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `compact_in (general_linear_topology (adele_ring (k:A ring))
     (adele_topology k)) ((general_linear_topology (adele_ring (k:A ring))
     (adele_topology k)) closure_of
      {z | z IN topspace(general_linear_topology (adele_ring (k:A ring))
        (adele_topology k)) /\
        ~((f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)->complex) z = Cx(&0))})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_COMPACT_IN THEN
     EXISTS_TAC
     `K:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)->bool` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN;
                 HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (general_linear_topology (adele_ring (k:A ring))
     (adele_topology k),euclidean) (\y.
     (w:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)->complex) (group_mul (general_linear_group(adele_ring (k:A
     ring))) x y))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\y. (w:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)->complex) (group_mul
       (general_linear_group(adele_ring (k:A ring))) x y)) =
      w o (\y. group_mul (general_linear_group(adele_ring (k:A ring))) x y)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `general_linear_topology (adele_ring (k:A ring))
      (adele_topology
      k):(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING; CONTINUOUS_MAP_ID;
                 CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_OF_NORM_INTEGRABLE THEN CONJ_TAC THENL
   [MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    EXISTS_TAC `general_linear_topology (adele_ring (k:A ring))
      (adele_topology
      k):(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))topology` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`;
       `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)->complex`;
       `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)->complex`;
                     `group_id(general_linear_group(adele_ring (k:A
                       ring))):((((A->complex)->complex)#((A->bool)->(num->A->
                       bool)#(num->A->bool)->bool))^2^2)`; `&0:real`]
        HAAR_GL2_MEASURABLE_RIGHT_TRANSLATE_WEIGHTED) THEN
      ASM_SIMP_TAC[GROUP_ID];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)->complex`;
                   `\y. (w:((((A->complex)->complex)#((A->bool)->(num->A->
                     bool)#(num->A->bool)->bool))^2^2)->complex) (group_mul
                     (general_linear_group(adele_ring (k:A ring))) x y)`]
      MEASURE_REAL_INTEGRABLE_NORM_MUL_COMPACT_SUPPORT_GL2) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Vector-valued integrals for a right-invariant measure are invariant       *)
(* under right translation.                                                  *)
(* ------------------------------------------------------------------------- *)

let RIGHT_INVARIANT_MEASURE_INTEGRAL = prove
 (`!G (m:A measure_space) a (f:A->real^N).
     right_invariant_measure G m /\ a IN group_carrier G
     ==> measure_integral m (\x. f(group_mul G x a)) = measure_integral m f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_INTEGRAL_EQ_OF_COMPONENTS THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                 `\x. (f:A->real^N) x$i`]
                   RIGHT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
  ASM_REWRITE_TAC[]);;

the_interface := spectralcuspcosetsum_saved_interface;;
