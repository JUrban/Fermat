(* ========================================================================= *)
(* Lemmas for cyclic cuspidal subrepresentations on GL2 over the adeles of a *)
(* number field k.                                                           *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/representations.ml";;
needs "ANT/ring_of_integers.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/adeles_topology.ml";;
needs "FLT/gltopology.ml";;
needs "FLT/adele_gltopology.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/gl2_unimodular.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/archtypes.ml";;
needs "FLT/cuspconstituent.ml";;
needs "FLT/cuspspectral.ml";;
needs "FLT/spectralconv.ml";;
needs "FLT/funspanbasis.ml";;
needs "FLT/locconstgroup.ml";;
needs "FLT/archtestconv.ml";;
needs "FLT/adele_glhaar.ml";;

(* ------------------------------------------------------------------------- *)
(* HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT:                       *)
(* a continuous complex function that vanishes off a compact set is          *)
(* integrable for a Haar measure (local lemmas: measurability and            *)
(* integrability on the compact set).                                        *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT =
  let mmr = prove
   (`!(m:A measure_space) (e:A->bool) (g:A->real).
          e IN measure_sets m
          ==> (measure_measurable (restrict_measure m e) (lift o g) <=>
               measure_measurable m (lift o (\x. if x IN e then g x else
                   &0)))`,
    (* FLT/haarquotient.ml *)
    ACCEPT_TAC MEASURE_MEASURABLE_RESTRICT) in
(* Local twin of MEASURE_REAL_INTEGRAL_RESTRICT (FLT/haarquotient.ml). *)
  let mrir = prove
   (`!(m:A measure_space) (e:A->bool) (g:A->real).
          e IN measure_sets m
          ==> (measure_real_integrable (restrict_measure m e) g <=>
               measure_real_integrable m (\x. if x IN e then g x else &0)) /\
              measure_real_integral (restrict_measure m e) g =
              measure_real_integral m (\x. if x IN e then g x else &0)`,
    (* FLT/haarquotient.ml *)
    ACCEPT_TAC MEASURE_REAL_INTEGRAL_RESTRICT) in
  (* Integrals of h vanishing off e over restrict_measure m e (complex). *)
  let cr = prove
   (`!(m:A measure_space) e (h:A->complex).
          e IN measure_sets m /\
          (!x. x IN measure_carrier m /\ ~(x IN e) ==> h x = Cx(&0))
          ==> (measure_integrable (restrict_measure m e) h <=>
               measure_integrable m h) /\
              measure_integral (restrict_measure m e) h = measure_integral m
                  h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. (measure_real_integrable (restrict_measure (m:A measure_space) e)
             (\x. (h:A->complex) x$i) <=>
           measure_real_integrable m (\x. h x$i)) /\
          measure_real_integral (restrict_measure m e) (\x. h x$i) =
          measure_real_integral m (\x. h x$i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN
      MP_TAC(ISPECL [`m:A measure_space`; `e:A->bool`;
                     `\x. (h:A->complex) x$i`] mrir) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT];
      ASM_REWRITE_TAC[measure_integrable; measure_integral]]) in
  (* restrict_measure m k for compact k: carrier k, finite, open pieces. *)
  let rk = prove
   (`!G top (m:A measure_space) k.
          haar_measure G top m /\ compact_in top k
          ==> k IN measure_sets m /\
              measure_carrier(restrict_measure m k) = k /\
              measure_carrier(restrict_measure m k) IN
                measure_finite(restrict_measure m k) /\
              (!u. open_in top u
                   ==> {x | x IN measure_carrier(restrict_measure m k) /\
                            x IN u} IN measure_sets(restrict_measure m k))`,
    REWRITE_TAC[haar_measure; radon_measure] THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `borel_in (top:A topology) k` ASSUME_TAC THENL
     [MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(k:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `k:A->bool`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM INTER; INTER_SUBSET] THEN
    ASM_SIMP_TAC[BOREL_IN_INTER; OPEN_IMP_BOREL_IN]) in
  prove
   (`!G top (m:A measure_space) (f:A->complex) k.
        haar_measure G top m /\
        continuous_map (top,euclidean) f /\
        compact_in top k /\
        (!x. x IN topspace top /\ ~(x IN k) ==> f x = Cx(&0))
        ==> measure_integrable m f`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `k:A->bool`] rk) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `k:A->bool`; `f:A->complex`] cr) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_conj o concl) o
        GEN_REWRITE_RULE I [haar_measure]) THEN
      REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)]) THEN
    MATCH_MP_TAC MEASURE_INTEGRABLE_CONTINUOUS_MAP_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `k:A->bool`] THEN
    ASM_REWRITE_TAC[SUBSET_REFL]);;

(* ------------------------------------------------------------------------- *)
(* IS_FACTORIZABLE_TEST_FN_CONTINUOUS_COMPACT_SUPPORT:                       *)
(* a factorizable test function on GL2(A_k) is continuous and vanishes       *)
(* off a compact set (local lemmas: the product topology and the             *)
(* supports of the two factors).                                             *)
(* ------------------------------------------------------------------------- *)

let IS_FACTORIZABLE_TEST_FN_CONTINUOUS_COMPACT_SUPPORT =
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
