(* ========================================================================= *)
(* Level facts and convolution-kernel reductions for adelic GL2:             *)
(* integrability and additivity of convolution                               *)
(* kernels for the slab projection, the cut form, continuity and compact     *)
(* support of level spherical functions, the open, closed and compact        *)
(* finite image of a compact level U = O meet the finite adelic              *)
(* subgroup, and the reduction of the commutation of right convolutions      *)
(* by level spherical and factorizable test functions to the                 *)
(* commutation of the archimedean slice kernels. General lemmas are          *)
(* top-level theorems.                                                       *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: the             *)
(* interface is saved right after the needs block, the real priority         *)
(* is pinned, and the saved interface is restored at the end.                *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/profinite_groups.ml";;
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
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/sunits.ml";;
needs "ANT/absolute_values.ml";;
needs "ANT/places.ml";;
needs "FLT/cuspcyclic.ml";;
needs "FLT/spectralcuspintegral.ml";;
needs "FLT/siegelsets.ml";;
needs "FLT/convslabassembly.ml";;

let convlevelcore_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A level spherical function of a type is the cut of an archimedean         *)
(* test factor of that type by the finite image of the level.                *)
(* ------------------------------------------------------------------------- *)

let IS_LEVEL_SPHERICAL_OF_TYPE_CUT = prove
 (`!(k:A ring) tys
    (U:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool) f.
        is_level_spherical_of_type k tys U f
        ==> ?fa. is_arch_test_factor k fa /\
                 is_arch_factor_bi_finite k tys fa /\
                 (!w c x.
                    w IN infinite_places k /\ c IN arch_row_isometry0 k w /\
                    x IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                    ==> fa(group_mul
                            (general_linear_group(infinite_adele_ring k))
                            (group_mul
                              (general_linear_group(infinite_adele_ring k))
                              (arch_inf_gl_incl_at k w c) x)
                            (group_inv
                              (general_linear_group(infinite_adele_ring k))
                              (arch_inf_gl_incl_at k w c))) = fa x) /\
                 (!g. ~(g IN group_carrier(general_linear_group(adele_ring k)))
                      ==> f g = Cx(&0)) /\
                 (!g. g IN group_carrier(general_linear_group(adele_ring k))
                      ==> f g = if ring_matrix_map SND g IN
                                   IMAGE (ring_matrix_map SND) U
                                then fa(ring_matrix_map FST g)
                                else Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_level_spherical_of_type] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `fa:((A->complex)->complex)^2^2->complex` THEN
  SUBGOAL_THEN
   `(\u:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
       (lambda i j. SND(u$i$j))
       :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) =
    ring_matrix_map SND`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ring_matrix_map]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ring_matrix_map] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* On GL(R1 x R2) with a Haar measure m and u open, closed and compact       *)
(* in GL(R2): a continuous compactly supported g on GL(R1) is integrable     *)
(* for the projection nu of m restricted to the slab of u.                   *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_PROD_RING_SLAB_NU_INTEGRABLE =
  let MEASURE_INTEGRAL_RESTRICT = prove
   (`!(m:A measure_space) (e:A->bool) (g:A->real^N).
          e IN measure_sets m
          ==> (measure_integrable (restrict_measure m e) g <=>
               measure_integrable m (\x. if x IN e then g x else vec 0)) /\
              measure_integral (restrict_measure m e) g =
              measure_integral m (\x. if x IN e then g x else vec 0)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[measure_integrable; measure_integral] THEN
    ASM_SIMP_TAC[COND_COMPONENT; VEC_COMPONENT;
      MEASURE_REAL_INTEGRAL_RESTRICT]) in
  prove
 (`!(r1:A ring) (r2:B ring) (top1:A topology) (top2:B topology)
    (m:((A#B)^N^N)measure_space) (u:B^N^N->bool) (g:A^N^N->complex)
    (k:A^N^N->bool).
        topspace top1 = ring_carrier r1 /\ topspace top2 = ring_carrier r2 /\
        haar_measure (general_linear_group(prod_ring r1 r2))
          (general_linear_topology (prod_ring r1 r2)
             (prod_topology top1 top2)) m /\
        open_in (general_linear_topology r2 top2) u /\
        closed_in (general_linear_topology r2 top2) u /\
        compact_in (general_linear_topology r2 top2) u /\
        continuous_map (general_linear_topology r1 top1,euclidean) g /\
        compact_in (general_linear_topology r1 top1) k /\
        (!a. a IN group_carrier(general_linear_group r1) /\ ~(a IN k)
             ==> g a = Cx(&0))
        ==> measure_integrable
              (pushforward_measure (ring_matrix_map FST)
                (group_carrier(general_linear_group r1))
                (restrict_measure m
                  {y | y IN group_carrier
                             (general_linear_group(prod_ring r1 r2)) /\
                       ring_matrix_map SND y IN u})) g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r1:A ring`; `r2:B ring`; `top1:A topology`;
                 `top2:B topology`]
    (INST_TYPE [`:N`,`:N`]
      CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_FST_SND)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:(A#B)^N^N.
      y IN group_carrier
            (general_linear_group(prod_ring (r1:A ring) (r2:B ring)))
      ==> ring_matrix_map FST y IN group_carrier(general_linear_group r1)`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `continuous_map
       (general_linear_topology (prod_ring (r1:A ring) (r2:B ring))
          (prod_topology (top1:A topology) (top2:B topology)),
        general_linear_topology r1 top1)
       (ring_matrix_map FST:(A#B)^N^N->A^N^N)`) THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r1:A ring`; `r2:B ring`; `top1:A topology`;
                 `top2:B topology`; `m:((A#B)^N^N)measure_space`;
                 `u:B^N^N->bool`]
    GENERAL_LINEAR_PROD_RING_SLAB_IN_MEASURE_SETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_matrix_map FST:(A#B)^N^N->A^N^N`;
    `group_carrier(general_linear_group (r1:A ring)):A^N^N->bool`;
    `restrict_measure (m:((A#B)^N^N)measure_space)
       {y | y IN group_carrier(general_linear_group(prod_ring r1 r2)) /\
            ring_matrix_map SND y IN (u:B^N^N->bool)}`;
    `g:A^N^N->complex`] MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_RESTRICT] THEN
  MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_group(prod_ring (r1:A ring) (r2:B ring)):((A#B)^N^N)group`;
    `general_linear_topology (prod_ring (r1:A ring) (r2:B ring))
       (prod_topology top1 top2):((A#B)^N^N)topology`;
    `IMAGE (\z:A^N^N#B^N^N. (lambda i j. (FST z$i$j,SND z$i$j)):(A#B)^N^N)
       ((k:A^N^N->bool) CROSS (u:B^N^N->bool))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_CASES_ALT THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[o_DEF] THEN BETA_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
      EXISTS_TAC `general_linear_topology (r1:A ring) top1:(A^N^N)topology` THEN
      ASM_REWRITE_TAC[ETA_AX];
      REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
      SUBGOAL_THEN
       `general_linear_topology (prod_ring (r1:A ring) (r2:B ring))
          (prod_topology top1 top2) frontier_of
        {x:(A#B)^N^N | x IN topspace(general_linear_topology (prod_ring r1 r2)
                           (prod_topology top1 top2)) /\
                       x IN {y | y IN group_carrier
                                   (general_linear_group(prod_ring r1 r2)) /\
                                 ring_matrix_map SND y IN u}} = {}`
       (fun th -> REWRITE_TAC[th; NOT_IN_EMPTY]) THEN
      W(MP_TAC o PART_MATCH (lhand o rand) FRONTIER_OF_EQ_EMPTY o snd) THEN
      ANTS_TAC THENL [SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                  TAUT `(a /\ a /\ b) <=> (a /\ b)`] THEN
      REWRITE_TAC[GSYM(ISPECL
       [`prod_ring (r1:A ring) (r2:B ring)`;
        `prod_topology (top1:A topology) (top2:B topology)`]
       (INST_TYPE [`:N`,`:N`] TOPSPACE_GENERAL_LINEAR_TOPOLOGY))] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE;
        MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE] THEN
      EXISTS_TAC `general_linear_topology (r2:B ring) top2:(B^N^N)topology` THEN
      ASM_REWRITE_TAC[ETA_AX]];
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (general_linear_topology (r1:A ring) top1)
                  (general_linear_topology (r2:B ring) top2):
                  (A^N^N#B^N^N)topology` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_PAIR THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_IMAGE; EXISTS_PAIR_THM;
                IN_CROSS; o_THM; IN_ELIM_THM] THEN
    X_GEN_TAC `x:(A#B)^N^N` THEN STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
       [`ring_matrix_map FST (x:(A#B)^N^N):A^N^N`;
        `ring_matrix_map SND (x:(A#B)^N^N):B^N^N`] o
       REWRITE_RULE[NOT_EXISTS_THM]) THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map; PAIR]]]);;

(* ------------------------------------------------------------------------- *)
(* The two convolution-kernel integrands of continuous P and compactly       *)
(* supported continuous Q are integrable when the measure integrates         *)
(* continuous compactly supported functions.                                 *)
(* ------------------------------------------------------------------------- *)

let CONV_KER_INTEGRANDS_INTEGRABLE = prove
 (`!(G:A group) (top:A topology) (nu:A measure_space) (P:A->complex)
    (Q:A->complex) (k:A->bool) x.
        topological_group G top /\
        (!h kh. continuous_map (top,euclidean) h /\ compact_in top kh /\
                (!a. a IN group_carrier G /\ ~(a IN kh) ==> h a = Cx(&0))
                ==> measure_integrable nu h) /\
        continuous_map (top,euclidean) P /\
        continuous_map (top,euclidean) Q /\ compact_in top k /\
        (!a. a IN group_carrier G /\ ~(a IN k) ==> Q a = Cx(&0)) /\
        x IN group_carrier G
        ==> measure_integrable nu
              (\y. P y * Q(group_mul G (group_inv G y) x)) /\
            measure_integrable nu
              (\y. Q y * P(group_mul G (group_inv G y) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = group_carrier(G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (top,top) (\y:A. group_mul G (group_inv G y) x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID];
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!R:A->complex. continuous_map (top,euclidean) R
         ==> continuous_map (top,euclidean)
               (\y:A. R(group_mul G (group_inv G y) x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THENL
   [EXISTS_TAC `IMAGE (\s:A. group_mul G x (group_inv G s)) k` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID];
      X_GEN_TAC `a:A` THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
      ASM_CASES_TAC `group_mul G (group_inv G a) (x:A) IN k` THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G (group_inv G a) (x:A)` o
          REWRITE_RULE[NOT_EXISTS_THM]) THEN
        ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV; GROUP_MUL;
                     GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID];
        FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G (group_inv G a) (x:A)`) THEN
        ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; COMPLEX_MUL_RZERO]]];
    EXISTS_TAC `k:A->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO]]]);;

(* ------------------------------------------------------------------------- *)
(* The convolution kernel is additive in each argument for continuous        *)
(* compactly supported functions.                                            *)
(* ------------------------------------------------------------------------- *)

let CONV_KER_ADD_OF_COMPACT_SUPPORT = prove
 (`!(G:A group) (top:A topology) (nu:A measure_space) (F0:A->complex)
    (P1:A->complex) (P2:A->complex) (k:A->bool) x.
        topological_group G top /\
        (!h kh. continuous_map (top,euclidean) h /\ compact_in top kh /\
                (!a. a IN group_carrier G /\ ~(a IN kh) ==> h a = Cx(&0))
                ==> measure_integrable nu h) /\
        continuous_map (top,euclidean) F0 /\ compact_in top k /\
        (!a. a IN group_carrier G /\ ~(a IN k) ==> F0 a = Cx(&0)) /\
        continuous_map (top,euclidean) P1 /\
        continuous_map (top,euclidean) P2 /\
        x IN group_carrier G
        ==> measure_integral nu
              (\y. (P1 y + P2 y) * F0(group_mul G (group_inv G y) x)) =
            measure_integral nu
              (\y. P1 y * F0(group_mul G (group_inv G y) x)) +
            measure_integral nu
              (\y. P2 y * F0(group_mul G (group_inv G y) x)) /\
            measure_integral nu
              (\y. F0 y * (P1(group_mul G (group_inv G y) x) +
                           P2(group_mul G (group_inv G y) x))) =
            measure_integral nu
              (\y. F0 y * P1(group_mul G (group_inv G y) x)) +
            measure_integral nu
              (\y. F0 y * P2(group_mul G (group_inv G y) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                 `P1:A->complex`; `F0:A->complex`; `k:A->bool`; `x:A`]
    CONV_KER_INTEGRANDS_INTEGRABLE) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                 `P2:A->complex`; `F0:A->complex`; `k:A->bool`; `x:A`]
    CONV_KER_INTEGRANDS_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_ADD_RDISTRIB; COMPLEX_ADD_LDISTRIB] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The convolution kernel commutes with scalar multiples.                    *)
(* ------------------------------------------------------------------------- *)

let CONV_KER_CMUL = prove
 (`!(G:A group) (nu:A measure_space) (F0:A->complex) (P:A->complex)
    (c:complex) x.
        measure_integral nu
          (\y. (c * P y) * F0(group_mul G (group_inv G y) x)) =
        c * measure_integral nu
              (\y. P y * F0(group_mul G (group_inv G y) x)) /\
        measure_integral nu
          (\y. F0 y * (c * P(group_mul G (group_inv G y) x))) =
        c * measure_integral nu
              (\y. F0 y * P(group_mul G (group_inv G y) x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN BETA_TAC THEN
  CONJ_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* A slice a |-> h(a,b) of a continuous h on GL(R1 x R2) is continuous.      *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_PROD_RING_SLICE_CONTINUOUS = prove
 (`!(r1:A ring) (r2:B ring) (top1:A topology) (top2:B topology)
    (h:(A#B)^N^N->complex) (b:B^N^N).
        topspace top1 = ring_carrier r1 /\ topspace top2 = ring_carrier r2 /\
        continuous_map
         (general_linear_topology (prod_ring r1 r2) (prod_topology top1 top2),
          euclidean) h /\
        b IN group_carrier(general_linear_group r2)
        ==> continuous_map (general_linear_topology r1 top1,euclidean)
              (\a:A^N^N. h((lambda i j. (a$i$j,b$i$j)):(A#B)^N^N))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
  EXISTS_TAC `general_linear_topology (prod_ring (r1:A ring) (r2:B ring))
                (prod_topology top1 top2):((A#B)^N^N)topology` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_PAIR THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;

(* ------------------------------------------------------------------------- *)
(* An archimedean test factor is continuous with compact support.            *)
(* ------------------------------------------------------------------------- *)

let IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT = prove
 (`!(l:B ring) (fa:((B->complex)->complex)^2^2->complex).
        is_arch_test_factor l fa
        ==> continuous_map
              (general_linear_topology (infinite_adele_ring l)
                 (infinite_adele_topology l),euclidean) fa /\
            ?c. compact_in (general_linear_topology (infinite_adele_ring l)
                              (infinite_adele_topology l)) c /\
                !g. g IN group_carrier
                           (general_linear_group(infinite_adele_ring l)) /\
                    ~(g IN c)
                    ==> fa g = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_arch_test_factor] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A right convolution with Q o inv is a convolution kernel.                 *)
(* ------------------------------------------------------------------------- *)

let RIGHT_CONVOLUTION_INV_EQ_CONV_KER = prove
 (`!(G:A group) (m:A measure_space) (P:A->complex) (Q:A->complex) g.
        left_invariant_measure G m /\ g IN group_carrier G
        ==> right_convolution G m P (\x. Q(group_inv G x)) g =
            measure_integral m
              (\y. P y * Q(group_mul G (group_inv G y) g))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[right_convolution] THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group)` ASSUME_TAC
  THENL [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `m:A measure_space`; `g:A`;
    `\y:A. (P:A->complex) y * Q(group_mul G (group_inv G y) g)`]
   GRP_LINV_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:A measure_space) (f:A->complex) g.
      (!x. x IN measure_carrier m ==> f x = g x)
      ==> measure_integral m f = measure_integral m g`) THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_MUL; GSYM GROUP_MUL_ASSOC;
               GROUP_MUL_LINV; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* On adelic GL2: the right convolutions by f and h commute when the         *)
(* kernels of (h, f o inv) and (f, h o inv) agree.                           *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_RIGHT_CONV_RIGHT_CONV_COMM_OF_KERNEL_COMM = prove
 (`!(k:A ring)
    (m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
    psi f h g.
        number_field k /\
        haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
         psi /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
         f /\
        compact_in (general_linear_topology (adele_ring k) (adele_topology k))
         (general_linear_topology (adele_ring k) (adele_topology k) closure_of
          {x | x IN group_carrier(general_linear_group(adele_ring k)) /\
               ~(f x = Cx(&0))}) /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
         h /\
        compact_in (general_linear_topology (adele_ring k) (adele_topology k))
         (general_linear_topology (adele_ring k) (adele_topology k) closure_of
          {x | x IN group_carrier(general_linear_group(adele_ring k)) /\
               ~(h x = Cx(&0))}) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> right_convolution (general_linear_group(adele_ring k)) m h
                   (\y. f(group_inv (general_linear_group(adele_ring k)) y)) x =
                 right_convolution (general_linear_group(adele_ring k)) m f
                   (\y. h(group_inv (general_linear_group(adele_ring k)) y)) x)
        ==> right_convolution (general_linear_group(adele_ring k)) m
              (right_convolution (general_linear_group(adele_ring k)) m psi f)
              h g =
            right_convolution (general_linear_group(adele_ring k)) m
              (right_convolution (general_linear_group(adele_ring k)) m psi h)
              f g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
    `psi:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
    RIGHT_CONV_RIGHT_CONV_COMP_INV) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
    `psi:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
    RIGHT_CONV_RIGHT_CONV_COMP_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[right_convolution] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:A measure_space) (f:A->complex) g.
      (!x. x IN measure_carrier m ==> f x = g x)
      ==> measure_integral m f = measure_integral m g`) THEN
  SUBGOAL_THEN
   `measure_carrier
     (m:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space) =
    group_carrier(general_linear_group(adele_ring k))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
  X_GEN_TAC
   `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
  THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  REWRITE_TAC[right_convolution] THEN BETA_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Convolution kernels only see the integrands on the carrier.               *)
(* ------------------------------------------------------------------------- *)

let CONV_KER_EQ_ON_CARRIER = prove
 (`!(G:A group) (m:A measure_space) (f:A->complex) f' (h:A->complex) x.
        measure_carrier m = group_carrier G /\ x IN group_carrier G /\
        (!y. y IN group_carrier G ==> f y = f' y)
        ==> measure_integral m
              (\y. h y * f(group_mul G (group_inv G y) x)) =
            measure_integral m
              (\y. h y * f'(group_mul G (group_inv G y) x)) /\
            measure_integral m
              (\y. f y * h(group_mul G (group_inv G y) x)) =
            measure_integral m
              (\y. f' y * h(group_mul G (group_inv G y) x))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:A measure_space) (f:A->complex) g.
      (!x. x IN measure_carrier m ==> f x = g x)
      ==> measure_integral m f = measure_integral m g`) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* On adelic GL2: for f level spherical of a type and h invariant on         *)
(* both sides under the level elements, the kernels commute when the         *)
(* slice kernels of every archimedean test factor of the type do.            *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_KERNEL_COMM_OF_LEVEL_SPHERICAL_SLICES = prove
 (`!(k:A ring)
    (m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
    tys (U:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
    (u:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool)
    (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (h:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x.
        number_field k /\
        haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m /\
        is_level_spherical_of_type k tys U f /\
        u = IMAGE (ring_matrix_map SND) U /\
        u subgroup_of
          (general_linear_group(finite_adele_ring(ring_of_integers k))) /\
        open_in (general_linear_topology
                   (finite_adele_ring(ring_of_integers k))
                   (finite_adele_topology(ring_of_integers k))) u /\
        (!v z. v IN group_carrier(general_linear_group(adele_ring k)) /\
               ring_matrix_map FST v =
               group_id(general_linear_group(infinite_adele_ring k)) /\
               ring_matrix_map SND v IN u /\
               z IN group_carrier(general_linear_group(adele_ring k))
               ==> h(group_mul (general_linear_group(adele_ring k)) v z) =
                   h z) /\
        (!v z. v IN group_carrier(general_linear_group(adele_ring k)) /\
               ring_matrix_map FST v =
               group_id(general_linear_group(infinite_adele_ring k)) /\
               ring_matrix_map SND v IN u /\
               z IN group_carrier(general_linear_group(adele_ring k))
               ==> h(group_mul (general_linear_group(adele_ring k)) z v) =
                   h z) /\
        (!fa. is_arch_test_factor k fa /\ is_arch_factor_bi_finite k tys fa /\
              (!w c x.
                       w IN infinite_places k /\ c IN arch_row_isometry0 k w /\
                       x IN group_carrier
                              (general_linear_group(infinite_adele_ring k))
                       ==> fa(group_mul
                               (general_linear_group(infinite_adele_ring k))
                               (group_mul
                                 (general_linear_group(infinite_adele_ring k))
                                 (arch_inf_gl_incl_at k w c) x)
                               (group_inv
                                 (general_linear_group(infinite_adele_ring k))
                                 (arch_inf_gl_incl_at k w c))) = fa x)
              ==>
           (!z. z IN group_carrier(general_linear_group(adele_ring k))
                ==> measure_integral
                      (pushforward_measure (ring_matrix_map FST)
                        (group_carrier
                          (general_linear_group(infinite_adele_ring k)))
                        (restrict_measure m
                          {y | y IN group_carrier
                                     (general_linear_group(adele_ring k)) /\
                               ring_matrix_map SND y IN u}))
                      (\a. fa a *
                           h(lambda i j.
                              ((group_mul
                                 (general_linear_group(infinite_adele_ring k))
                                 (group_inv
                                   (general_linear_group(infinite_adele_ring k))
                                   a)
                                 (ring_matrix_map FST z))$i$j,
                               (ring_matrix_map SND z)$i$j))) =
                    measure_integral
                      (pushforward_measure (ring_matrix_map FST)
                        (group_carrier
                          (general_linear_group(infinite_adele_ring k)))
                        (restrict_measure m
                          {y | y IN group_carrier
                                     (general_linear_group(adele_ring k)) /\
                               ring_matrix_map SND y IN u}))
                      (\a. h(lambda i j. (a$i$j,(ring_matrix_map SND z)$i$j)) *
                           fa(group_mul
                               (general_linear_group(infinite_adele_ring k))
                               (group_inv
                                (general_linear_group(infinite_adele_ring k)) a)
                               (ring_matrix_map FST z))))) /\
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> right_convolution (general_linear_group(adele_ring k)) m h
              (\y. f(group_inv (general_linear_group(adele_ring k)) y)) x =
            right_convolution (general_linear_group(adele_ring k)) m f
              (\y. h(group_inv (general_linear_group(adele_ring k)) y)) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try fst(dest_var(lhs(concl th))) = "u" with Failure _ -> false)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP IS_LEVEL_SPHERICAL_OF_TYPE_CUT) THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:((A->complex)->complex)^2^2->complex`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `left_invariant_measure (general_linear_group(adele_ring (k:A ring)))
     (m:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)`
  ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (m:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space) =
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_CONVOLUTION_INV_EQ_CONV_KER] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `m:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
    `IMAGE (ring_matrix_map SND) (U:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`;
    `fa:((A->complex)->complex)^2^2->complex`; `h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
    ADELE_GL2_CUT_CONV_KER_COMM_OF_SLICES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`general_linear_group(adele_ring (k:A ring)):
      ((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
    `m:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
    `f:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `\y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
       if ring_matrix_map SND y IN
          IMAGE (ring_matrix_map SND)
           (U:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
       then (fa:((A->complex)->complex)^2^2->complex)
              (ring_matrix_map FST y) else Cx(&0)`;
    `h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
    CONV_KER_EQ_ON_CARRIER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  BETA_TAC THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The cut of a continuous F0 by a clopen u is continuous, and it            *)
(* vanishes off a compact set when u is compact and F0 vanishes off one.     *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_PROD_RING_CUT_CONTINUOUS_COMPACT_SUPPORT = prove
 (`!(r1:A ring) (r2:B ring) (top1:A topology) (top2:B topology)
    (F0:A^N^N->complex) (u:B^N^N->bool) (k:A^N^N->bool).
        topspace top1 = ring_carrier r1 /\ topspace top2 = ring_carrier r2 /\
        open_in (general_linear_topology r2 top2) u /\
        closed_in (general_linear_topology r2 top2) u /\
        continuous_map (general_linear_topology r1 top1,euclidean) F0
        ==> continuous_map
              (general_linear_topology (prod_ring r1 r2)
                 (prod_topology top1 top2),euclidean)
              (\y. if ring_matrix_map SND y IN u
                   then F0(ring_matrix_map FST y) else Cx(&0)) /\
            (compact_in (general_linear_topology r2 top2) u /\
             compact_in (general_linear_topology r1 top1) k /\
             (!a. a IN group_carrier(general_linear_group r1) /\ ~(a IN k)
                  ==> F0 a = Cx(&0))
             ==> compact_in
                   (general_linear_topology (prod_ring r1 r2)
                      (prod_topology top1 top2))
                   (IMAGE (\z:A^N^N#B^N^N.
                             (lambda i j. (FST z$i$j,SND z$i$j)):(A#B)^N^N)
                          (k CROSS u)) /\
                 !y. y IN group_carrier
                            (general_linear_group(prod_ring r1 r2)) /\
                     ~(y IN IMAGE (\z:A^N^N#B^N^N.
                                     (lambda i j. (FST z$i$j,SND z$i$j)):
                                     (A#B)^N^N)
                                  (k CROSS u))
                     ==> (if ring_matrix_map SND y IN u
                          then F0(ring_matrix_map FST y) else Cx(&0)) =
                         Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r1:A ring`; `r2:B ring`; `top1:A topology`;
                 `top2:B topology`]
    (INST_TYPE [`:N`,`:N`]
      CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_FST_SND)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:(A#B)^N^N.
      y IN group_carrier
            (general_linear_group(prod_ring (r1:A ring) (r2:B ring)))
      ==> ring_matrix_map FST y IN group_carrier(general_linear_group r1)`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `continuous_map
       (general_linear_topology (prod_ring (r1:A ring) (r2:B ring))
          (prod_topology (top1:A topology) (top2:B topology)),
        general_linear_topology r1 top1)
       (ring_matrix_map FST:(A#B)^N^N->A^N^N)`) THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_CASES_ALT THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
      EXISTS_TAC `general_linear_topology (r1:A ring) top1:(A^N^N)topology` THEN
      ASM_REWRITE_TAC[ETA_AX];
      REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
      SUBGOAL_THEN
       `general_linear_topology (prod_ring (r1:A ring) (r2:B ring))
          (prod_topology top1 top2) frontier_of
        {x:(A#B)^N^N | x IN topspace(general_linear_topology (prod_ring r1 r2)
                           (prod_topology top1 top2)) /\
                       ring_matrix_map SND x IN u} = {}`
       (fun th -> REWRITE_TAC[th; NOT_IN_EMPTY]) THEN
      W(MP_TAC o PART_MATCH (lhand o rand) FRONTIER_OF_EQ_EMPTY o snd) THEN
      ANTS_TAC THENL [SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE;
        MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE] THEN
      EXISTS_TAC `general_linear_topology (r2:B ring) top2:(B^N^N)topology` THEN
      ASM_REWRITE_TAC[ETA_AX]];
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `prod_topology (general_linear_topology (r1:A ring) top1)
                    (general_linear_topology (r2:B ring) top2):
                    (A^N^N#B^N^N)topology` THEN
      ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_PAIR THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
      REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
      X_GEN_TAC `y:(A#B)^N^N` THEN STRIP_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
         [`ring_matrix_map FST (y:(A#B)^N^N):A^N^N`;
          `ring_matrix_map SND (y:(A#B)^N^N):B^N^N`] o
         REWRITE_RULE[NOT_EXISTS_THM]) THEN
        ASM_REWRITE_TAC[] THEN
        SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map; PAIR]]]]);;

(* ------------------------------------------------------------------------- *)
(* In a Hausdorff space, a function vanishing off a compact set has          *)
(* support with compact closure.                                             *)
(* ------------------------------------------------------------------------- *)

let COMPACT_IN_CLOSURE_OF_SUPPORT = prove
 (`!(top:A topology) (s:A->bool) (k:A->bool) (f:A->complex).
        hausdorff_space top /\ compact_in top k /\
        (!x. x IN s /\ ~(x IN k) ==> f x = Cx(&0))
        ==> compact_in top (top closure_of {x | x IN s /\ ~(f x = Cx(&0))})`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC `k:A->bool` THEN ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
  MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
  ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In a group frame, the B-image of O meet the kernel of p is the            *)
(* preimage of O under the embedding j.                                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_LEVEL_IMAGE_EQ_PREIMAGE = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j (O:C->bool) (U:C->bool).
        group_frame G A B p q i j /\
        U = O INTER {x | x IN group_carrier G /\ p x = group_id A}
        ==> IMAGE q U = {b | b IN group_carrier B /\ j b IN O}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_frame] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[EXTENSION; IN_IMAGE; IN_INTER; IN_ELIM_THM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  X_GEN_TAC `b:B` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(j:B->C)(q(w:C)) = w` (fun th -> ASM_SMT_TAC[th]) THEN
    ASM_SMT_TAC[];
    STRIP_TAC THEN EXISTS_TAC `(j:B->C) b` THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For U = O meet the finite adelic subgroup, O an open subgroup and U       *)
(* compact: the finite image of U is an open, closed and compact             *)
(* subgroup of GL2 of the finite adeles.                                     *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_LEVEL_IMAGE_FACTS = prove
 (`!(k:A ring)
    (O:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) U.
        number_field k /\
        O subgroup_of general_linear_group(adele_ring k) /\
        open_in (general_linear_topology (adele_ring k) (adele_topology k)) O /\
        U = O INTER finite_adelic_gl_subgroup k /\
        compact_in (general_linear_topology (adele_ring k) (adele_topology k))
          U
        ==> IMAGE (ring_matrix_map SND) U subgroup_of
              general_linear_group(finite_adele_ring(ring_of_integers k)) /\
            open_in (general_linear_topology
                       (finite_adele_ring(ring_of_integers k))
                       (finite_adele_topology(ring_of_integers k)))
              (IMAGE (ring_matrix_map SND) U) /\
            closed_in (general_linear_topology
                         (finite_adele_ring(ring_of_integers k))
                         (finite_adele_topology(ring_of_integers k)))
              (IMAGE (ring_matrix_map SND) U) /\
            compact_in (general_linear_topology
                          (finite_adele_ring(ring_of_integers k))
                          (finite_adele_topology(ring_of_integers k)))
              (IMAGE (ring_matrix_map SND) U)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `compact_in (general_linear_topology
                  (finite_adele_ring(ring_of_integers k))
                  (finite_adele_topology(ring_of_integers k)))
      (IMAGE (ring_matrix_map SND)
        (U:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring k) (adele_topology k)
       :((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[adele_ring; adele_topology] THEN
    MP_TAC(ISPECL [`infinite_adele_ring k:((A->complex)->complex)ring`;
                   `finite_adele_ring(ring_of_integers k)
                      :((A->bool)->(num->A->bool)#(num->A->bool)->bool)ring`;
                   `infinite_adele_topology k
                      :((A->complex)->complex)topology`;
                   `finite_adele_topology(ring_of_integers k)
                      :((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                       topology`]
      (INST_TYPE [`:2`,`:N`]
        CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_FST_SND)) THEN
    ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE;
                 TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` GROUP_FRAME_GENERAL_LINEAR_ADELE) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] GROUP_FRAME_LEVEL_IMAGE_EQ_PREIMAGE)) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`O:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `U:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM;
                IN_FINITE_ADELIC_GL_SUBGROUP_FST];
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                         REWRITE_TAC[th])] THEN
  SUBGOAL_THEN
   `continuous_map
     (general_linear_topology (finite_adele_ring(ring_of_integers k))
        (finite_adele_topology(ring_of_integers k)),
      general_linear_topology (adele_ring k) (adele_topology k))
     (\b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2.
        (lambda i j. ((ring_matrix_1 (infinite_adele_ring k)
                        :((A->complex)->complex)^2^2)$i$j,b$i$j))
        :(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; adele_topology] THEN
    MP_TAC(ISPECL [`infinite_adele_ring k:((A->complex)->complex)ring`;
                   `finite_adele_ring(ring_of_integers k)
                      :((A->bool)->(num->A->bool)#(num->A->bool)->bool)ring`;
                   `infinite_adele_topology k
                      :((A->complex)->complex)topology`;
                   `finite_adele_topology(ring_of_integers k)
                      :((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                       topology`;
                   `general_linear_topology
                      (finite_adele_ring(ring_of_integers k))
                      (finite_adele_topology(ring_of_integers k))
                     :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                      topology`;
                   `\b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2.
                      ring_matrix_1 (infinite_adele_ring k)
                        :((A->complex)->complex)^2^2`;
                   `\b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2.
                      b`]
      (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_PAIR)) THEN
    ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE;
                 TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
                 CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST; ETA_AX;
                 TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    SMT_TAC[GROUP_ID; GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC
     `general_linear_group(adele_ring k)
       :((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group` THEN
    ASM_SMT_TAC[group_frame];
    MP_TAC(ISPECL
     [`\b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2.
        (lambda i j. ((ring_matrix_1 (infinite_adele_ring k)
                        :((A->complex)->complex)^2^2)$i$j,b$i$j))
        :(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `general_linear_topology (finite_adele_ring(ring_of_integers k))
        (finite_adele_topology(ring_of_integers k))
        :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
      `general_linear_topology (adele_ring k) (adele_topology k)
        :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
      `O:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
     OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    MP_TAC(ISPECL
     [`\b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2.
        (lambda i j. ((ring_matrix_1 (infinite_adele_ring k)
                        :((A->complex)->complex)^2^2)$i$j,b$i$j))
        :(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `general_linear_topology (finite_adele_ring(ring_of_integers k))
        (finite_adele_topology(ring_of_integers k))
        :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
      `general_linear_topology (adele_ring k) (adele_topology k)
        :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
      `O:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
     CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC
     `general_linear_group(adele_ring k)
       :((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group` THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An element with trivial infinite part whose finite part lies in the       *)
(* finite image of U (inside the finite adelic subgroup) is in U.            *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_LEVEL_ELEMENT_IN = prove
 (`!(k:A ring)
    (U:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) v.
        U SUBSET finite_adelic_gl_subgroup k /\
        v IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_matrix_map FST v =
        group_id(general_linear_group(infinite_adele_ring k)) /\
        ring_matrix_map SND v IN IMAGE (ring_matrix_map SND) U
        ==> v IN U`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` GROUP_FRAME_GENERAL_LINEAR_ADELE) THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(REWRITE_RULE[IMP_IMP]
    (MATCH_MP (REWRITE_RULE[IMP_CONJ] GROUP_FRAME_LEVEL_IMAGE) th))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; IN_FINITE_ADELIC_GL_SUBGROUP_FST]) THEN
  ASM_SIMP_TAC[SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* A continuous function composed with a left or right translation of        *)
(* a topological group is continuous.                                        *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_GROUP_TRANSLATES_COMPOSE = prove
 (`!(G:A group) (top:A topology) (top':B topology) (f:A->B) a.
        topological_group G top /\ continuous_map (top,top') f /\
        a IN group_carrier G
        ==> continuous_map (top,top') (\x. f(group_mul G a x)) /\
            continuous_map (top,top') (\x. f(group_mul G x a))`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `(\x. (f:A->B)(group_mul G a x)) = f o (\x. group_mul G a x)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC];
    SUBGOAL_THEN `(\x. (f:A->B)(group_mul G x a)) = f o (\x. group_mul G x a)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC]] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
  ASM_MESON_TAC[topological_group]);;

(* ------------------------------------------------------------------------- *)
(* A level spherical function of a type with clopen compact finite           *)
(* level image is continuous and vanishes off a compact set.                 *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_LEVEL_SPHERICAL_CONTINUOUS_COMPACT_SUPPORT = prove
 (`!(k:A ring) tys
    (U:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
        number_field k /\ is_level_spherical_of_type k tys U f /\
        open_in (general_linear_topology
                   (finite_adele_ring(ring_of_integers k))
                   (finite_adele_topology(ring_of_integers k)))
          (IMAGE (ring_matrix_map SND) U) /\
        closed_in (general_linear_topology
                     (finite_adele_ring(ring_of_integers k))
                     (finite_adele_topology(ring_of_integers k)))
          (IMAGE (ring_matrix_map SND) U) /\
        compact_in (general_linear_topology
                      (finite_adele_ring(ring_of_integers k))
                      (finite_adele_topology(ring_of_integers k)))
          (IMAGE (ring_matrix_map SND) U)
        ==> continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               euclidean) f /\
            ?K. compact_in
                  (general_linear_topology (adele_ring k) (adele_topology k))
                  K /\
                !z. z IN group_carrier(general_linear_group(adele_ring k)) /\
                    ~(z IN K)
                    ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP IS_LEVEL_SPHERICAL_OF_TYPE_CUT) THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:((A->complex)->complex)^2^2->complex`
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:((A->complex)->complex)^2^2->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`infinite_adele_ring k:((A->complex)->complex)ring`;
                 `finite_adele_ring(ring_of_integers k)
                    :((A->bool)->(num->A->bool)#(num->A->bool)->bool)ring`;
                 `infinite_adele_topology k
                    :((A->complex)->complex)topology`;
                 `finite_adele_topology(ring_of_integers k)
                    :((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                     topology`;
                 `fa:((A->complex)->complex)^2^2->complex`;
                 `IMAGE (ring_matrix_map SND)
                   (U:(((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                      ->bool)`;
                 `c:((A->complex)->complex)^2^2->bool`]
    (INST_TYPE [`:2`,`:N`]
      GENERAL_LINEAR_PROD_RING_CUT_CONTINUOUS_COMPACT_SUPPORT)) THEN
  ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE;
               TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS] THEN
  REWRITE_TAC[GSYM adele_ring; GSYM adele_topology] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        if ring_matrix_map SND y IN
           IMAGE (ring_matrix_map SND)
            (U:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
        then fa(ring_matrix_map FST y):complex else Cx(&0)` THEN
    ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    EXISTS_TAC
     `IMAGE (\z:((A->complex)->complex)^2^2#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2.
               (lambda i j. (FST z$i$j,SND z$i$j)):
               (((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
            (c CROSS
             IMAGE (ring_matrix_map SND)
              (U:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                 ->bool))` THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* On adelic GL2, for U = O meet the finite adelic subgroup (O open, U       *)
(* compact), f level spherical of a type and h factorizable and              *)
(* invariant under U: the right convolutions by f and h commute when         *)
(* the slice kernels of every archimedean test factor of the type do.        *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_RIGHT_CONV_RIGHT_CONV_COMM_OF_LEVEL_SLICES = prove
 (`!(k:A ring)
    (m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
    tys
    (O:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
    (U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
    (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (psi:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) g.
        number_field k /\
        haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m /\
        O subgroup_of general_linear_group(adele_ring k) /\
        open_in (general_linear_topology (adele_ring k) (adele_topology k)) O /\
        U = O INTER finite_adelic_gl_subgroup k /\
        compact_in (general_linear_topology (adele_ring k) (adele_topology k))
          U /\
        is_level_spherical_of_type k tys U f /\
        is_factorizable_test_fn k h /\
        (!x v. x IN group_carrier(general_linear_group(adele_ring k)) /\
               v IN U
               ==> h(group_mul (general_linear_group(adele_ring k)) v x) =
                   h x /\
                   h(group_mul (general_linear_group(adele_ring k)) x v) =
                   h x) /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
         psi /\
        (!fa. is_arch_test_factor k fa /\ is_arch_factor_bi_finite k tys fa /\
              (!w c x.
                       w IN infinite_places k /\ c IN arch_row_isometry0 k w /\
                       x IN group_carrier
                              (general_linear_group(infinite_adele_ring k))
                       ==> fa(group_mul
                               (general_linear_group(infinite_adele_ring k))
                               (group_mul
                                 (general_linear_group(infinite_adele_ring k))
                                 (arch_inf_gl_incl_at k w c) x)
                               (group_inv
                                 (general_linear_group(infinite_adele_ring k))
                                 (arch_inf_gl_incl_at k w c))) = fa x)
              ==>
           (!z. z IN group_carrier(general_linear_group(adele_ring k))
                ==> measure_integral
                      (pushforward_measure (ring_matrix_map FST)
                        (group_carrier
                          (general_linear_group(infinite_adele_ring k)))
                        (restrict_measure m
                          {y | y IN group_carrier
                                     (general_linear_group(adele_ring k)) /\
                               ring_matrix_map SND y IN
                               IMAGE (ring_matrix_map SND) U}))
                      (\a. fa a *
                           h(lambda i j.
                              ((group_mul
                                 (general_linear_group(infinite_adele_ring k))
                                 (group_inv
                                   (general_linear_group(infinite_adele_ring k))
                                   a)
                                 (ring_matrix_map FST z))$i$j,
                               (ring_matrix_map SND z)$i$j))) =
                    measure_integral
                      (pushforward_measure (ring_matrix_map FST)
                        (group_carrier
                          (general_linear_group(infinite_adele_ring k)))
                        (restrict_measure m
                          {y | y IN group_carrier
                                     (general_linear_group(adele_ring k)) /\
                               ring_matrix_map SND y IN
                               IMAGE (ring_matrix_map SND) U}))
                      (\a. h(lambda i j. (a$i$j,(ring_matrix_map SND z)$i$j)) *
                           fa(group_mul
                               (general_linear_group(infinite_adele_ring k))
                               (group_inv
                                (general_linear_group(infinite_adele_ring k)) a)
                               (ring_matrix_map FST z))))) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> right_convolution (general_linear_group(adele_ring k)) m
              (right_convolution (general_linear_group(adele_ring k)) m psi f)
              h g =
            right_convolution (general_linear_group(adele_ring k)) m
              (right_convolution (general_linear_group(adele_ring k)) m psi h)
              f g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `O:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
    ADELE_GL2_LEVEL_IMAGE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) SUBSET
    finite_adelic_gl_subgroup k`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[INTER_SUBSET]; ALL_TAC] THEN
  UNDISCH_THEN
   `(U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) =
    O INTER finite_adelic_gl_subgroup k` (K ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `tys:((A->real)->num)#
        ((A->real)->num->num#(complex^2^2->num->num->complex))`;
    `U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`]
    ADELE_GL2_LEVEL_SPHERICAL_CONTINUOUS_COMPACT_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `Kf:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`]
    IS_FACTORIZABLE_TEST_FN_CONTINUOUS_COMPACT_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `Kh:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(INST_TYPE [`:2`,`:N`]
   (ISPEC `k:A ring` HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `compact_in (general_linear_topology (adele_ring k) (adele_topology k))
     (general_linear_topology (adele_ring k) (adele_topology k) closure_of
      {x | x IN group_carrier(general_linear_group(adele_ring k)) /\
           ~((f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x =
           Cx(&0))}) /\
    compact_in (general_linear_topology (adele_ring k) (adele_topology k))
     (general_linear_topology (adele_ring k) (adele_topology k) closure_of
      {x | x IN group_carrier(general_linear_group(adele_ring k)) /\
           ~((h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x =
           Cx(&0))})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC COMPACT_IN_CLOSURE_OF_SUPPORT THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ADELE_GL2_RIGHT_CONV_RIGHT_CONV_COMM_OF_KERNEL_COMM THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC ADELE_GL2_KERNEL_COMM_OF_LEVEL_SPHERICAL_SLICES THEN
  MAP_EVERY EXISTS_TAC
   [`tys:((A->real)->num)#
        ((A->real)->num->num#(complex^2^2->num->num->complex))`;
    `U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `IMAGE (ring_matrix_map SND)
      (U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_matrix_map FST v =
        group_id(general_linear_group(infinite_adele_ring k)) /\
        ring_matrix_map SND v IN
        IMAGE (ring_matrix_map SND)
         (U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
        ==> v IN U`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ADELE_GL2_LEVEL_ELEMENT_IN THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The adelic level-one subgroup of a nonzero ideal is open.                 *)
(* ------------------------------------------------------------------------- *)

let OPEN_IN_ADELIC_LEVEL_ONE = prove
 (`!(k:A ring) n.
        number_field k /\ ring_ideal (ring_of_integers k) n /\
        ~(n = {ring_0 (ring_of_integers k)})
        ==> open_in (general_linear_topology (adele_ring k) (adele_topology k))
                    (adelic_level_one k n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_id(general_linear_group(adele_ring k)) IN adelic_level_one k n /\
    ring_matrix_mul (adele_ring k)
     (ring_matrix_mul (adele_ring k)
       ((lambda i j. if i = j then ring_0 (adele_ring k)
                     else ring_1 (adele_ring k)):
        (((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
       (group_id(general_linear_group(adele_ring k))))
     (lambda i j. if i = j then ring_0 (adele_ring k)
                  else ring_1 (adele_ring k)) =
    group_id(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `n:A->bool`] ADELIC_LEVEL_ONE_SUBGROUP) THEN
      SIMP_TAC[subgroup_of];
      REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
      SUBGOAL_THEN
       `((lambda i j. if i = j then ring_0 (adele_ring k)
                      else ring_1 (adele_ring k)):
         (((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
        ring_mat2 (ring_0 (adele_ring k)) (ring_1 (adele_ring k))
                  (ring_1 (adele_ring k)) (ring_0 (adele_ring k))`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
        SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
        ALL_TAC] THEN
      SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL_LZERO;
               RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID; RING_ADD_LZERO;
               RING_ADD_RZERO; RING_MUL; RING_ADD]];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_group(adele_ring k)
      :((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
    `adelic_principal_level (k:A ring) n`] THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING; ADELIC_LEVEL_ONE_SUBGROUP;
               OPEN_IN_ADELIC_PRINCIPAL_LEVEL] THEN
  ASM_SIMP_TAC[adelic_principal_level; SUBSET; IN_ELIM_THM]);;

the_interface := convlevelcore_saved_interface;;
