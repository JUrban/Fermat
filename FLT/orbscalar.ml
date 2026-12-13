(* ========================================================================= *)
(* Orbital integrals and central scalars (local GL_2 statements): twisted    *)
(* conjugation by a central element (the twisted centralizer of c d and the  *)
(* twisted orbital integrals of psi composed with left multiplication by c   *)
(* and psi), Haar normalization and transfer of section functions between    *)
(* Haar measures normalized on the same set, uniqueness of local orbital     *)
(* integrals at regular semisimple elements on GL_2(K_p), and the semi-local *)
(* twisted orbital integral of a central scalar multiple.                    *)
(* Hypothesis: the statements on GL_2(K_p) and on GL_2 of the semi-local     *)
(* fibre ring take the existence of a Haar measure there as an antecedent,   *)
(* since local_haar and semilocal_haar are choices.                          *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 23 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/permutations.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Library/frag.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Multivariate/misc.ml";;
needs "Library/iter.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Library/binomial.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "Library/fieldtheory.ml";;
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
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Probability/measure.ml";;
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
needs "Multivariate/lpspaces.ml";;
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
needs "FLT/unitfactor.ml";;
needs "FLT/localbasechange.ml";;
type_invention_error := true;;

let orbscalar_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Twisted conjugation by a central element.                                 *)
(* ------------------------------------------------------------------------- *)

(* For c central in G and s mapping G into G, conjugating c d by x is c      *)
(* times conjugating d: x^-1 ((c d) s(x)) = c (x^-1 (d s(x))).               *)

let GROUP_TWISTED_CONJ_CENTRAL_MUL = prove
 (`!(G:A group) (s:A->A) (c:A) (d:A) (x:A).
     c IN group_carrier G /\ d IN group_carrier G /\
     x IN group_carrier G /\ s x IN group_carrier G /\
     (!y. y IN group_carrier G ==> group_mul G c y = group_mul G y c)
     ==> group_mul G (group_inv G x) (group_mul G (group_mul G c d) (s x)) =
         group_mul G c (group_mul G (group_inv G x) (group_mul G d (s x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_inv G (x:A)`) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL]);;

(* For a central c, psi composed with left multiplication by c has the       *)
(* twisted orbital integral v at d iff psi has the twisted orbital integral  *)
(* v at c d, for any mu supported in G.                                      *)

let IS_TWISTED_ORBITAL_INTEGRAL_ON_CENTRAL_MUL = prove
 (`!(G:A group) (top:A topology) (s:A->A) (c:A) (d:A)
    (mu:A measure_space) (nu:A measure_space) (psi:A->real^N) (v:real^N).
     c IN group_carrier G /\ d IN group_carrier G /\
     (!x. x IN group_carrier G ==> s x IN group_carrier G) /\
     (!x. x IN group_carrier G ==> group_mul G c x = group_mul G x c) /\
     measure_carrier mu SUBSET group_carrier G
     ==> (is_twisted_orbital_integral_on G top s d mu nu
            (\g. psi(group_mul G c g)) v <=>
          is_twisted_orbital_integral_on G top s (group_mul G c d) mu nu psi
            v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> group_mul G (group_inv G x)
              (group_mul G (group_mul G c d) ((s:A->A) x)) =
            group_mul G c (group_mul G (group_inv G x) (group_mul G d (s x)))`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_TWISTED_CONJ_CENTRAL_MUL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:A->real.
      measure_integral mu
        (\x. w x % (psi:A->real^N)
                    (group_mul G (group_inv G x)
                      (group_mul G (group_mul G c d) ((s:A->A) x)))) =
      measure_integral mu
        (\x. w x % psi(group_mul G c
                        (group_mul G (group_inv G x) (group_mul G d (s x)))))`
  (LABEL_TAC "int") THENL
   [GEN_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:A->real^N) g. (!x. x IN measure_carrier m ==> f x = g x)
        ==> measure_integral m f = measure_integral m g`) THEN
    BETA_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN USE_THEN "key" MATCH_MP_TAC THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[is_twisted_orbital_integral_on; twisted_section_fn_on] THEN
  BETA_TAC THEN USE_THEN "int" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "key" (fun th -> SIMP_TAC[th; IMP_CONJ]));;

(* ------------------------------------------------------------------------- *)
(* Haar measures normalized on a set and section functions.                  *)
(* ------------------------------------------------------------------------- *)

(* A locally constant function with compact support on a Hausdorff space is  *)
(* continuous, Borel measurable and bounded, and the closure of its support  *)
(* is compact.                                                               *)

let LOCALLY_CONSTANT_COMPACT_SUPPORT_TEST_FN = prove
 (`!(top:A topology) (f:A->real^N) (c:A->bool).
     hausdorff_space top /\
     (!g. g IN topspace top
          ==> ?v. open_in top v /\ g IN v /\ !g'. g' IN v ==> f g' = f g) /\
     compact_in top c /\
     (!g. g IN topspace top /\ ~(g IN c) ==> f g = vec 0)
     ==> continuous_map (top,euclidean) f /\
         borel_measurable_map (top,euclidean) f /\
         compact_in top (top closure_of {x | ~(f x = vec 0)}) /\
         (?C. !x. x IN topspace top ==> norm(f x) <= C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `continuous_map (top,euclidean) (f:A->real^N)` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
    REWRITE_TAC[TOPSPACE_EUCLIDEAN; IN_UNIV] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `c:A->bool` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    ONCE_REWRITE_TAC[CLOSURE_OF_RESTRICT] THEN
    MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN ASM SET_TAC[];
    MP_TAC(ISPECL [`top:A topology`; `euclidean:(real^N)topology`;
                   `f:A->real^N`; `c:A->bool`] IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `B:real` THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(x:A) IN c` THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[NORM_0; REAL_LT_IMP_LE]]);;

(* Open sets are measurable for a Haar measure.                              *)

let HAAR_MEASURE_OPEN_IN_MEASURE_SETS = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (s:A->bool).
     haar_measure G top m /\ open_in top s ==> s IN measure_sets m`,
  REWRITE_TAC[haar_measure; radon_measure] THEN SMT_TAC[borel_in_RULES]);;

(* A Haar measure with 0 < measure_value m s < infinity can be scaled to     *)
(* give s the measure 1 (the scaling lemma is a local copy of                *)
(* HAAR_MEASURE_SCALE of FLT/adelicpoisson.ml).                              *)

let HAAR_MEASURE_NORMALIZE_EXISTS =
  let HAAR_MEASURE_SCALE = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (c:real).
       haar_measure G top m /\ &0 < c
       ==> haar_measure G top (measure_scale c m)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((c:real) = &0)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "O") (LABEL_TAC "I")))))) THEN
    SUBGOAL_THEN
     `!s. measure_null (measure_scale c m) s <=>
          measure_null (m:A measure_space) s`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[measure_null; MEASURE_SCALE_COMPONENTS; REAL_ENTIRE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(f:A->A) u.
        (!x. x IN measure_carrier m ==> f x IN u)
        ==> pushforward_measure f u (measure_scale c m) =
            measure_scale c (pushforward_measure f u m)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
      ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; PUSHFORWARD_MEASURE] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_MUL_RZERO];
      ALL_TAC] THEN
    REWRITE_TAC[haar_measure] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[radon_measure] THEN
       ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        USE_THEN "O" (MP_TAC o SPECL [`s:A->bool`; `(e:real) / c`]) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
        MATCH_MP_TAC MONO_EXISTS THEN
        X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LTE_TRANS THEN
        EXISTS_TAC `c * (measure_value (m:A measure_space) s + e / c)` THEN
        ASM_SIMP_TAC[REAL_LT_LMUL; REAL_LE_REFL;
                     REAL_FIELD `~((c:real) = &0) ==> c * (a + e / c) = c * a +
                       e`];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        USE_THEN "I" (MP_TAC o SPECL [`u:A->bool`; `(b:real) / c`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
           ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
          ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[];
          MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:A->bool` THEN
          STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `b / c < measure_value (m:A measure_space) k` THEN
          ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC]];
      REWRITE_TAC[left_invariant_measure] THEN
      ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; GROUP_MUL]]) in
  prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (s:A->bool).
      haar_measure G top m /\ measure_finite m s /\ &0 < measure_value m s
      ==> ?m':A measure_space.
            haar_measure G top m' /\ measure_finite m' s /\
            measure_value m' s = &1`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `measure_scale (inv(measure_value m (s:A->bool))) m` THEN
  SUBGOAL_THEN `&0 < inv(measure_value m (s:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[HAAR_MEASURE_SCALE; MEASURE_SCALE_COMPONENTS] THEN
  MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Local orbital integrals on GL_2(K_p).                                     *)
(* ------------------------------------------------------------------------- *)

(* The integral units of GL_2 over the image of a monomorphism (promoted     *)
(* from a local let of FLT/splitmatching.ml).                                *)

let INTEGRAL_UNITS_SET_IMAGE_EQ = prove
 (`!(R:A ring) (K:B ring) (h:A->B).
     ring_monomorphism(R,K) h
     ==> integral_units_set K
           (ring_carrier(subring_generated K (IMAGE h (ring_carrier R)))) =
         IMAGE (ring_matrix_map h) (group_carrier(general_linear_group R))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`R:A ring`; `K:B ring`; `h:A->B`; `ring_carrier R:A->bool`]
    SUBRING_OF_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[CARRIER_SUBRING_OF] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]) THEN
  REWRITE_TAC[EXTENSION; integral_units_set; integral_matrix_set;
              IN_ELIM_THM] THEN
  X_GEN_TAC `g:B^2^2` THEN
  ASM_CASES_TAC `(g:B^2^2) IN group_carrier(general_linear_group K)` THEN
  ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`R:A ring`; `K:B ring`; `h:A->B`; `g:B^2^2`]
      RING_MATRIX_MAP_GL_IMAGE_ENTRIES) THEN
    ASM_REWRITE_TAC[DIMINDEX_2] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN MESON_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN
    ASM_MESON_TAC[RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP]]);;

(* The local integral set is the image of GL_2 of the completed integers     *)
(* (promoted from a local let of FLT/splitmatching.ml).                      *)

let LOCAL_INTEGRAL_SET_EQ_IMAGE = prove
 (`!(k:A ring) (p:A->bool).
     local_integral_set k p =
     IMAGE (ring_matrix_map
             (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
               {a | ring_regular
                      (adic_completion_ring (ring_of_integers k) p) a}))
           (group_carrier(general_linear_group
              (adic_completion_ring (ring_of_integers k) p)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[local_integral_set] THEN
  MATCH_MP_TAC INTEGRAL_UNITS_SET_IMAGE_EQ THEN
  REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE]);;

(* The local integral set is compact and open (promoted from a local let of  *)
(* FLT/splitmatching.ml).                                                    *)

let COMPACT_OPEN_LOCAL_INTEGRAL_SET = prove
 (`!(k:A ring) (p:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) p /\
     ~(p = {ring_0(ring_of_integers k)})
     ==> compact_in
           (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (adic_completion_field_topology (ring_of_integers k) p))
           (local_integral_set k p) /\
         open_in
           (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (adic_completion_field_topology (ring_of_integers k) p))
           (local_integral_set k p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(p = {ring_0(ring_of_integers(k:A ring))})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `p:A->bool`;
                 `ring_carrier(ring_of_integers(k:A ring))`]
    LOCAL_LEVEL_ONE_COPRIME) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_IDEAL_CARRIER] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[proper_ideal; PSUBSET] THEN SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC COMPACT_OPEN_LOCAL_LEVEL_ONE THEN
  ASM_REWRITE_TAC[RING_IDEAL_CARRIER] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP IN_RING_IDEAL_0) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN ASM SET_TAC[]);;

(* If GL_2(K_p) has a Haar measure, local_haar is a Haar measure giving the  *)
(* local integral set the measure 1 (promoted from the local let             *)
(* FLS_LOCAL_HAAR of FLT/splitmatching.ml).                                  *)

let LOCAL_HAAR_OF_EXISTENCE = prove
 (`!(k:A ring) (p:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) p /\
     ~(p = {ring_0(ring_of_integers k)}) /\
     (?m:(((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space.
        haar_measure
          (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
          (general_linear_topology
            (fraction_ring(adic_completion_ring (ring_of_integers k) p))
            (adic_completion_field_topology (ring_of_integers k) p)) m)
     ==> haar_measure
           (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
           (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (adic_completion_field_topology (ring_of_integers k) p))
           (local_haar k p) /\
         measure_finite (local_haar k p) (local_integral_set k p) /\
         measure_value (local_haar k p) (local_integral_set k p) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[local_haar] THEN CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC HAAR_MEASURE_NORMALIZE_EXISTS THEN
  EXISTS_TAC
   `m:(((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] COMPACT_OPEN_LOCAL_INTEGRAL_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(local_integral_set (k:A ring) p = {})` ASSUME_TAC THENL
   [REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE; IMAGE_EQ_EMPTY;
                GSYM MEMBER_NOT_EMPTY] THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `local_integral_set (k:A ring) p IN
                measure_finite
                 (m:(((num->A->bool)#(num->A->bool)->bool)^2^2)
                    measure_space)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [haar_measure]) THEN
    REWRITE_TAC[radon_measure] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(el 3 (CONJUNCTS th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
     :(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `general_linear_topology
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
      (adic_completion_field_topology (ring_of_integers k) p)
     :(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
    `m:(((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space`;
    `local_integral_set (k:A ring) p`] HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[measure_null] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN]) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`m:(((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space`;
    `local_integral_set (k:A ring) p`] MEASURE_VALUE_POS) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The semi-local fibre ring and twisted orbital integrals of scalar         *)
(* multiples.                                                                *)
(* ------------------------------------------------------------------------- *)

(* Primes in the fibre are nonzero primes (promoted from a local let of      *)
(* FLT/twistedcutshift.ml).                                                  *)

let PRIME_FIBRE_NONZERO = prove
 (`!(k:A ring) (l:B ring) h v P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)}) /\ P IN prime_fibre (k,l) h v
        ==> prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `?b:A. b IN v /\ ~(b = ring_0 k)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `v:A->bool`]
      PRIME_IMP_RING_IDEAL) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP IN_RING_IDEAL_0) THEN
    UNDISCH_TAC `~(v = {ring_0(ring_of_integers(k:A ring))})` THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `v:A->bool`]
      PRIME_IMP_RING_IDEAL) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
  REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`b:A`; `ring_0 k:A`]) THEN
  ASM_SIMP_TAC[RING_0] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  ASM SET_TAC[]);;

(* The semi-local topology: topological ring, Hausdorff, semi-local integers *)
(* compact and open (promoted from a local let of FLT/twistedcutshift.ml).   *)

let SEMILOCAL_TOPOLOGY = prove
 (`!(k:A ring) (l:B ring) h v.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)})
        ==> topological_ring (completion_fibre (k,l) h v)
             (product_topology (prime_fibre (k,l) h v)
               (\P. adic_completion_field_topology (ring_of_integers l) P)) /\
            hausdorff_space
             (product_topology (prime_fibre (k,l) h v)
               (\P. adic_completion_field_topology (ring_of_integers l) P)) /\
            compact_in
             (product_topology (prime_fibre (k,l) h v)
               (\P. adic_completion_field_topology (ring_of_integers l) P))
             (semilocal_integers (k,l) h v) /\
            open_in
             (product_topology (prime_fibre (k,l) h v)
               (\P. adic_completion_field_topology (ring_of_integers l) P))
             (semilocal_integers (k,l) h v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN prime_fibre (k,l) (h:A->B) v
        ==> topological_ring
              (fraction_ring (adic_completion_ring (ring_of_integers l) P))
              (adic_completion_field_topology (ring_of_integers l) P) /\
            hausdorff_space
              (adic_completion_field_topology (ring_of_integers l) P) /\
            open_in (adic_completion_field_topology (ring_of_integers l) P)
              (IMAGE (ring_fractionate
                       (adic_completion_ring (ring_of_integers l) P)
                       {a | ring_regular
                             (adic_completion_ring (ring_of_integers l) P) a})
                     (ring_carrier
                       (adic_completion_ring (ring_of_integers l) P))) /\
            compact_in (adic_completion_field_topology (ring_of_integers l) P)
              (IMAGE (ring_fractionate
                       (adic_completion_ring (ring_of_integers l) P)
                       {a | ring_regular
                             (adic_completion_ring (ring_of_integers l) P) a})
                     (ring_carrier
                       (adic_completion_ring (ring_of_integers l) P))) /\
            ring_carrier
             (subring_generated
               (fraction_ring (adic_completion_ring (ring_of_integers l) P))
               (IMAGE (ring_fractionate
                        (adic_completion_ring (ring_of_integers l) P)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers l) P)
                                a})
                      (ring_carrier
                        (adic_completion_ring (ring_of_integers l) P)))) =
            IMAGE (ring_fractionate
                    (adic_completion_ring (ring_of_integers l) P)
                    {a | ring_regular
                          (adic_completion_ring (ring_of_integers l) P) a})
                  (ring_carrier (adic_completion_ring (ring_of_integers l)
                    P))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `P:B->bool`]
      PRIME_FIBRE_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `P:B->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
      RING_OF_INTEGERS_FINITE_QUOTIENT; PRIME_IMP_RING_IDEAL] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `adic_completion_ring (ring_of_integers(l:B ring)) P`
      RING_MONOMORPHISM_FRACTIONATE) THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    MP_TAC(ISPECL [`adic_completion_ring (ring_of_integers(l:B ring)) P`;
      `fraction_ring (adic_completion_ring (ring_of_integers(l:B ring)) P)`;
      `ring_fractionate (adic_completion_ring (ring_of_integers(l:B ring)) P)
        {a | ring_regular (adic_completion_ring (ring_of_integers l) P) a}`;
      `ring_carrier (adic_completion_ring (ring_of_integers(l:B ring)) P)`]
      SUBRING_OF_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[CARRIER_SUBRING_OF] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]);
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_RING_PRODUCT_RING THEN ASM_SIMP_TAC[];
    REWRITE_TAC[HAUSDORFF_SPACE_PRODUCT_TOPOLOGY] THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[semilocal_integers; COMPACT_IN_CARTESIAN_PRODUCT] THEN
    DISJ2_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[semilocal_integers; OPEN_IN_CARTESIAN_PRODUCT_GEN] THEN
    DISJ2_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `prime_fibre (k,l) (h:A->B) v` THEN
    ASM_SIMP_TAC[FINITE_PRIME_FIBRE] THEN SET_TAC[]]);;

(* GL_2 of the fibre ring is a Hausdorff topological group and the           *)
(* semi-local integral set is compact and open (promoted from a local let of *)
(* FLT/twistedcutshift.ml).                                                  *)

let COMPACT_OPEN_SEMILOCAL_INTEGRAL_SET = prove
 (`!(k:A ring) (l:B ring) h v.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)})
        ==> topological_group
             (general_linear_group (completion_fibre (k,l) (h:A->B) v):(((B->
               bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group)
             (general_linear_topology (completion_fibre (k,l) (h:A->B) v)
             (product_topology (prime_fibre (k,l) (h:A->B) v)
               (\P. adic_completion_field_topology (ring_of_integers l)
                 P)):(((B->bool)->(num->B->bool)#(num->B->bool)->
                 bool)^2^2)topology) /\
            hausdorff_space (general_linear_topology (completion_fibre (k,l)
              (h:A->B) v)
             (product_topology (prime_fibre (k,l) (h:A->B) v)
               (\P. adic_completion_field_topology (ring_of_integers l)
                 P)):(((B->bool)->(num->B->bool)#(num->B->bool)->
                 bool)^2^2)topology) /\
            compact_in (general_linear_topology (completion_fibre (k,l) (h:A->
              B) v)
             (product_topology (prime_fibre (k,l) (h:A->B) v)
               (\P. adic_completion_field_topology (ring_of_integers l)
                 P)):(((B->bool)->(num->B->bool)#(num->B->bool)->
                 bool)^2^2)topology) (semilocal_integral_set (k,l) h v) /\
            open_in (general_linear_topology (completion_fibre (k,l) (h:A->B)
              v)
             (product_topology (prime_fibre (k,l) (h:A->B) v)
               (\P. adic_completion_field_topology (ring_of_integers l)
                 P)):(((B->bool)->(num->B->bool)#(num->B->bool)->
                 bool)^2^2)topology) (semilocal_integral_set (k,l) h v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SEMILOCAL_TOPOLOGY) THEN
  SUBGOAL_THEN
   `semilocal_integral_set (k,l) h v =
    {g | g IN group_carrier(general_linear_group (completion_fibre (k,l)
      (h:A->B) v)) /\
         !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
               ==> (g:((B->bool)->(num->B->bool)#(num->B->bool)->
                 bool)^2^2)$i$j IN semilocal_integers (k,l) h v /\
                   (ring_matrix_inv (completion_fibre (k,l) (h:A->B) v) g)$i$j
                     IN
                   semilocal_integers (k,l) h v}`
  SUBST1_TAC THENL
   [REWRITE_TAC[semilocal_integral_set; integral_units_set;
      integral_matrix_set; EXTENSION; IN_ELIM_THM; DIMINDEX_2;
      GENERAL_LINEAR_GROUP] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    UNDISCH_TAC `topological_ring (completion_fibre (k,l) (h:A->B) v)
      (product_topology (prime_fibre (k,l) (h:A->B) v)
               (\P. adic_completion_field_topology (ring_of_integers l) P))`
                 THEN
    REWRITE_TAC[topological_ring] THEN SIMP_TAC[];
    MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `topological_ring (completion_fibre (k,l) (h:A->B) v)
      (product_topology (prime_fibre (k,l) (h:A->B) v)
               (\P. adic_completion_field_topology (ring_of_integers l) P))`
                 THEN
    SIMP_TAC[topological_ring];
    MATCH_MP_TAC COMPACT_IN_GENERAL_LINEAR_ENTRIES_IN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC OPEN_IN_GENERAL_LINEAR_ENTRIES_IN THEN
    EXISTS_TAC `\i:num j:num. semilocal_integers (k,l) (h:A->B) v` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* The identity is in the semi-local integral set.                           *)

let GROUP_ID_IN_SEMILOCAL_INTEGRAL_SET = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool).
     group_id(general_linear_group (completion_fibre (k,l) h v)) IN
     semilocal_integral_set (k,l) h v`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[semilocal_integral_set; integral_units_set; integral_matrix_set;
              IN_ELIM_THM; GROUP_ID; GROUP_INV_ID] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  REWRITE_TAC[semilocal_integers; completion_fibre] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ring_matrix_1; LAMBDA_BETA; DIMINDEX_2]
    THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT; RESTRICTION; prime_fibre;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  SIMP_TAC[] THEN SMT_TAC[RING_0; RING_1; SUBRING_GENERATED]);;

(* If GL_2 of the fibre ring has a Haar measure, semilocal_haar is a Haar    *)
(* measure giving the semi-local integral set the measure 1.                 *)

let SEMILOCAL_HAAR_OF_EXISTENCE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0(ring_of_integers k)}) /\
     (?m:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)measure_space.
        haar_measure (general_linear_group (completion_fibre (k,l) h v))
          (general_linear_topology (completion_fibre (k,l) h v)
            (product_topology (prime_fibre (k,l) h v)
              (\P. adic_completion_field_topology (ring_of_integers l) P))) m)
     ==> haar_measure (general_linear_group (completion_fibre (k,l) h v))
           (general_linear_topology (completion_fibre (k,l) h v)
             (product_topology (prime_fibre (k,l) h v)
               (\P. adic_completion_field_topology (ring_of_integers l) P)))
           (semilocal_haar (k,l) h v) /\
         measure_finite (semilocal_haar (k,l) h v)
           (semilocal_integral_set (k,l) h v) /\
         measure_value (semilocal_haar (k,l) h v)
           (semilocal_integral_set (k,l) h v) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[semilocal_haar] THEN CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC HAAR_MEASURE_NORMALIZE_EXISTS THEN
  EXISTS_TAC
   `m:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)measure_space` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPACT_OPEN_SEMILOCAL_INTEGRAL_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(semilocal_integral_set (k,l) (h:A->B) v = {})`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    MESON_TAC[GROUP_ID_IN_SEMILOCAL_INTEGRAL_SET];
    ALL_TAC] THEN
  SUBGOAL_THEN `semilocal_integral_set (k,l) (h:A->B) v IN
                measure_finite
                 (m:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
                    measure_space)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [haar_measure]) THEN
    REWRITE_TAC[radon_measure] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(el 3 (CONJUNCTS th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group (completion_fibre (k,l) (h:A->B) v)
     :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group`;
    `general_linear_topology (completion_fibre (k,l) (h:A->B) v)
      (product_topology (prime_fibre (k,l) h v)
        (\P. adic_completion_field_topology (ring_of_integers l) P))
     :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)topology`;
    `m:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)measure_space`;
    `semilocal_integral_set (k,l) (h:A->B) v`] HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[measure_null] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN]) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`m:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)measure_space`;
    `semilocal_integral_set (k,l) (h:A->B) v`] MEASURE_VALUE_POS) THEN
  REAL_ARITH_TAC);;

(* The semi-local topology is second countable.                              *)

let SECOND_COUNTABLE_SEMILOCAL_TOPOLOGY = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0(ring_of_integers k)})
     ==> second_countable
          (product_topology (prime_fibre (k,l) h v)
            (\P. adic_completion_field_topology (ring_of_integers l) P))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
  ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; FINITE_PRIME_FIBRE] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `P:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SECOND_COUNTABLE_ADIC_COMPLETION_FIELD_TOPOLOGY THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS;
               RING_OF_INTEGERS]);;

(* A Galois automorphism maps the primes above v to primes above v (promoted *)
(* from the local lets of FLT/splitmatching.ml and                           *)
(* FLT/twistedcutshift.ml).                                                  *)

let GALOIS_PRIME_FIBRE_IMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) v w.
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) v /\ w IN prime_fibre (k,l) h v
     ==> IMAGE sg w IN prime_fibre (k,l) h v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN STRIP_TAC
    THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `ring_of_integers(l:B ring)`;
      `sg:B->B`; `w:B->bool`] PRIME_IDEAL_ISOMORPHIC_IMAGE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET];
    UNDISCH_TAC `sg IN group_carrier(galois_group(k,l) (h:A->B))` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `(h:A->B) x` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier(ring_of_integers k)`
        MP_TAC THENL
       [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET]; ALL_TAC]
         THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
      ASM SET_TAC[]]]);;

(* sigma_tensor is a ring endomorphism of the fibre ring (promoted from the  *)
(* local let FLS_SIGMA_TENSOR_HOM of FLT/splitmatching.ml).                  *)

let SIGMA_TENSOR_RING_HOMOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool).
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      sg IN group_carrier(galois_group(k,l) h) /\
      prime_ideal (ring_of_integers k) v /\
      ~(v = {ring_0(ring_of_integers k)})
      ==> ring_homomorphism
            (completion_fibre (k,l) h v,completion_fibre (k,l) h v)
            (sigma_tensor (k,l) h v sg)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM) THEN
  SUBGOAL_THEN
   `completion_fibre (k:A ring,l:B ring) h v =
    product_ring (prime_fibre (k,l) h v)
      (\P. fraction_ring(adic_completion_ring (ring_of_integers l) P))`
  (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV) [th] THEN
             ASSUME_TAC th) THENL
   [REWRITE_TAC[completion_fibre; prime_fibre]; ALL_TAC] THEN
  REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; sigma_tensor;
                RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(sg:B->B) permutes ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(sg:B->B) IN group_carrier(galois_group(k:A ring,l:B ring) h)` THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?Q. Q IN prime_fibre (k:A ring,l:B ring) h v /\ P = IMAGE (sg:B->B) Q`
  (X_CHOOSE_THEN `Q:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
  THENL
   [EXISTS_TAC `IMAGE (inverse(sg:B->B)) P` THEN CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_PRIME_FIBRE_IMAGE THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `inverse(sg:B->B) = group_inv(galois_group(k:A ring,l:B ring) h) sg`
      SUBST1_TAC THENL [REWRITE_TAC[GALOIS_GROUP]; ASM_SIMP_TAC[GROUP_INV]];
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
      ASM_REWRITE_TAC[GSYM IMAGE_o; o_DEF; IMAGE_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers l) (Q:B->bool) /\
    ~(Q = {ring_0(ring_of_integers l)})`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(Q:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 RING_OF_INTEGERS]) THEN
    ASM_SIMP_TAC[CONJUNCT1 RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. sigma_tensor (k:A ring,l:B ring) h v sg x (IMAGE (sg:B->B) Q)) =
    adic_completion_field_hom (ring_of_integers l,ring_of_integers l) sg
      Q (IMAGE sg Q) o (\x. x Q)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[o_THM] THEN
    X_GEN_TAC `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
    ASM_REWRITE_TAC[sigma_tensor; RESTRICTION] THEN
    MATCH_MP_TAC FINITE_ADELE_TRANSPORT_COMPONENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC
   `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`\P. fraction_ring(adic_completion_ring (ring_of_integers l)
                          (P:B->bool))`;
      `prime_fibre (k:A ring,l:B ring) h v`; `Q:B->bool`]
      RING_HOMOMORPHISM_PRODUCT_PROJECTION)) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
    MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `ring_of_integers(l:B ring)`;
                   `sg:B->B`; `Q:B->bool`; `IMAGE (sg:B->B) Q`]
      ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

the_interface := orbscalar_saved_interface;;
