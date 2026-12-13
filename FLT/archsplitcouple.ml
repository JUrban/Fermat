(* ========================================================================= *)
(* Split matching at the archimedean places, part 2: Haar weights, the       *)
(* coupling of the Theta model and the transport of test factors.            *)
(*                                                                           *)
(* Haar weights on the centralizer and on the twisted stabilizer             *)
(* (SPM_ARCH_CENTRALIZER_WEIGHTS, SPM_ARCH_TWISTED_STAB_WEIGHTS), the Haar   *)
(* measure of the Theta torus and the coupling of the Theta model with the   *)
(* norm map (SPM_ARCH_THETA_TORUS_HAAR, SPM_ARCH_THETA_COUPLING,             *)
(* SPM_ARCH_NORM_GAMMA, SPM_HAAR_CENTRALIZER_CARRIER), and the transport of  *)
(* archimedean test factors through the tuple map PSI (SPM_PSI_THETA_MATRIX, *)
(* SPM_ARCH_TEST_FACTOR_TRANSPORT, SPM_THETA_PSI_TUPLE).                     *)
(*                                                                           *)
(* These are inputs of the split matching at the archimedean places, which   *)
(* is not done here; its statement and the assembly follow in a later file.  *)
(*                                                                           *)
(* The loads run with type_invention_error off (archtypes.ml needs order);   *)
(* it is set back on before the theorems of this file.                       *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_field.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/cuspspectral.ml";;
needs "FLT/archtypes.ml";;
needs "FLT/casimirshift.ml";;
needs "FLT/archsplitmatch.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/adele_haarinf.ml";;
needs "FLT/archsplittheta.ml";;
type_invention_error := true;;

(* Section weights for a Haar measure mh on an abelian subgroup h         *)
(* (subspace                                                              *)
(* topology) of a second countable group with Haar measure mu: the        *)
(* weighted                                                               *)
(* integrals agree (inversion preserves mh since inv is an automorphism   *)
(* of                                                                     *)
(* h).                                                                    *)
let SPM_SUBGROUP_WEIGHTS_HAAR =
  let SPM_PROD_NULL_OF_SECTIONS2 = prove
 (`!(m1:A measure_space) (m2:B measure_space) (e:A#B->bool).
     sigma_finite_measure (prod_measure m2 m1) /\
     e IN measure_sets (prod_measure m1 m2) /\
     measure_ae m2 (\y. measure_null m1 {x | (x,y) IN e})
     ==> measure_null (prod_measure m1 m2) e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(e:A#B->bool) SUBSET measure_carrier m1 CROSS measure_carrier m2`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
                   `e:A#B->bool`] MEASURE_SETS_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `e:A#B->bool`]
    PROD_MEASURE_SWAP_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_null (prod_measure (m2:B measure_space) (m1:A measure_space))
      {q | q IN measure_carrier m2 CROSS measure_carrier m1 /\
           (SND q,FST q) IN (e:A#B->bool)}`
  MP_TAC THENL
   [MATCH_MP_TAC SPM_PROD_NULL_OF_SECTIONS THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`m2:B measure_space`; `m1:A measure_space`]
        PROD_MEASURE_SWAP) THEN
      MP_TAC(ISPECL [`\z:B#A. SND z,FST z`;
        `measure_carrier (m1:A measure_space) CROSS
         measure_carrier (m2:B measure_space)`;
        `prod_measure (m2:B measure_space) (m1:A measure_space)`]
        PUSHFORWARD_MEASURE) THEN
      REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
      ANTS_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> DISCH_THEN(fun eq ->
        MP_TAC(REWRITE_RULE[eq] (CONJUNCT1(CONJUNCT2 th))))) THEN
      DISCH_THEN(fun th -> MP_TAC(ASSUME `(e:A#B->bool) IN measure_sets
        (prod_measure (m1:A measure_space) (m2:B measure_space))`) THEN
        REWRITE_TAC[th; IN_ELIM_THM]) THEN
      SIMP_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        MEASURE_AE_MONO)) THEN
      X_GEN_TAC `y:B` THEN STRIP_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
      EXISTS_TAC `{x:A | (x,y:B) IN (e:A#B->bool)}` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; FST; SND] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[measure_null] THEN ASM_REWRITE_TAC[]) in
  let SPM_SUBGROUP_ACTION_BOREL = prove
 (`!(G:A group) (top:A topology) (mu:A measure_space) (h:A->bool)
    (mh:A measure_space) (a:A->A) (b:A->bool).
     haar_measure G top mu /\ second_countable top /\ h subgroup_of G /\
     sigma_finite_measure mh /\ measure_carrier mh = h /\
     (!v. open_in (subtopology top h) v ==> v IN measure_sets mh) /\
     continuous_map (subtopology top h,top) a /\ borel_in top b
     ==> {z | z IN group_carrier G CROSS h /\
              group_mul G (a(SND z)) (FST z) IN b} IN
         measure_sets (prod_measure mu mh)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `sigma_finite_measure (mu:A measure_space)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HAAR_MEASURE_SIGMA_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (mu:A measure_space) = group_carrier G /\
                topspace top = group_carrier (G:A group)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top (mu:A measure_space)` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; topological_group];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  MP_TAC(ASSUME `haar_measure (G:A group) top (mu:A measure_space)`) THEN
  REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!u:A->bool. open_in top u ==> u IN measure_sets mu`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `radon_measure top (mu:A measure_space)`) THEN
    REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN
    X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && not(can (find_term is_exists) (concl th)) &&
      can (find_term ((=) `borel_in (top:A topology)`)) (concl th))) THEN
    ASM_SIMP_TAC[borel_in_RULES];
    ALL_TAC] THEN
  MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
  MAP_EVERY EXISTS_TAC [`top:A topology`; `subtopology top (h:A->bool)`] THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; TOPSPACE_SUBTOPOLOGY;
               SET_RULE `(h:A->bool) SUBSET g ==> g INTER h = h`] THEN
  MP_TAC(ISPECL [`prod_topology (top:A topology) (subtopology top h)`;
                 `top:A topology`;
                 `\z:A#A. group_mul G ((a:A->A)(SND z)) (FST z)`;
                 `b:A->bool`]
    BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_SIMP_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_SUBTOPOLOGY;
               SET_RULE `(h:A->bool) SUBSET g ==> g INTER h = h`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(\z:A#A. (a:A->A)(SND z)) = a o SND` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `subtopology top (h:A->bool)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_SND];
    REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST]]) in
  let SPM_SUBGROUP_ACTION_NULL = prove
 (`!(G:A group) (top:A topology) (mu:A measure_space) (h:A->bool)
    (mh:A measure_space) (a:A->A) (b:A->bool).
     haar_measure G top mu /\ second_countable top /\ h subgroup_of G /\
     sigma_finite_measure mh /\ measure_carrier mh = h /\
     (!v. open_in (subtopology top h) v ==> v IN measure_sets mh) /\
     continuous_map (subtopology top h,top) a /\
     (!t. t IN h ==> a t IN group_carrier G) /\
     borel_in top b /\ measure_null mu b
     ==> measure_null (prod_measure mu mh)
           {z | z IN group_carrier G CROSS h /\
                group_mul G (a(SND z)) (FST z) IN b}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `sigma_finite_measure (mu:A measure_space)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HAAR_MEASURE_SIGMA_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (mu:A measure_space) = group_carrier G /\
                topspace top = group_carrier (G:A group)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top (mu:A measure_space)` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; topological_group];
    ALL_TAC] THEN
  MP_TAC(ASSUME `haar_measure (G:A group) top (mu:A measure_space)`) THEN
  REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  MATCH_MP_TAC SPM_PROD_NULL_OF_SECTIONS2 THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PROD_SIGMA_FINITE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SPM_SUBGROUP_ACTION_BOREL THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC `{x | x IN group_carrier G /\
                     group_mul G ((a:A->A) y) x IN (b:A->bool)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SPM_HAAR_TRANSLATE_NULL THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_CROSS; FST; SND] THEN SIMP_TAC[]]]) in
  let SPM_SUBGROUP_ACTION_SETS = prove
 (`!(G:A group) (top:A topology) (mu:A measure_space) (h:A->bool)
    (mh:A measure_space) (a:A->A) (s:A->bool).
     haar_measure G top mu /\ second_countable top /\ h subgroup_of G /\
     sigma_finite_measure mh /\ measure_carrier mh = h /\
     (!v. open_in (subtopology top h) v ==> v IN measure_sets mh) /\
     continuous_map (subtopology top h,top) a /\
     (!t. t IN h ==> a t IN group_carrier G) /\
     s IN measure_sets mu
     ==> {z | z IN group_carrier G CROSS h /\
              group_mul G (a(SND z)) (FST z) IN s} IN
         measure_sets (prod_measure mu mh)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `haar_measure (G:A group) top (mu:A measure_space)`) THEN
  REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `radon_measure top (mu:A measure_space)`) THEN
  REWRITE_TAC[radon_measure] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A->bool` o check (fun th ->
    is_forall(concl th) && can (find_term is_exists) (concl th) &&
    can (find_term ((=) `borel_in (top:A topology)`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`top:A topology`; `mu:A measure_space`;
                 `((s:A->bool) DIFF t) UNION (t DIFF s)`]
    RADON_MEASURE_NULL_BOREL_HULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`;
                 `h:A->bool`; `mh:A measure_space`; `a:A->A`; `t:A->bool`]
    SPM_SUBGROUP_ACTION_BOREL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`;
                 `h:A->bool`; `mh:A measure_space`; `a:A->A`; `d:A->bool`]
    SPM_SUBGROUP_ACTION_NULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{z | z IN group_carrier G CROSS h /\
         group_mul G ((a:A->A)(SND z)) (FST z) IN s} =
    ({z | z IN group_carrier G CROSS h /\
          group_mul G ((a:A->A)(SND z)) (FST z) IN t} DIFF
     {z | z IN group_carrier G CROSS h /\
           group_mul G ((a:A->A)(SND z)) (FST z) IN d}) UNION
    ({z | z IN group_carrier G CROSS h /\
          group_mul G ((a:A->A)(SND z)) (FST z) IN s} INTER
     {z | z IN group_carrier G CROSS h /\
           group_mul G ((a:A->A)(SND z)) (FST z) IN d})`
  SUBST1_TAC THENL
   [MP_TAC(ASSUME `((s:A->bool) DIFF t) UNION (t DIFF s) SUBSET d`) THEN
    SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SETS_UNION THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_DIFF THEN ASM_SIMP_TAC[MEASURE_NULL_IMP_SETS];
    MATCH_MP_TAC MEASURE_NULL_IMP_SETS THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC
     `{z | z IN group_carrier G CROSS h /\
            group_mul G ((a:A->A)(SND z)) (FST z) IN d}` THEN
    ASM_REWRITE_TAC[INTER_SUBSET]]) in
 prove
 (`!(G:A group) (top:A topology) (mu:A measure_space) (h:A->bool)
    (mh:A measure_space).
     haar_measure G top mu /\ second_countable top /\ h subgroup_of G /\
     (!x y. x IN h /\ y IN h ==> group_mul G x y = group_mul G y x) /\
     haar_measure (subgroup_generated G h) (subtopology top h) mh
     ==> !(f:A->complex) (w:A->real) (w':A->real).
           measure_measurable mu f /\
           (!s x. s IN h /\ x IN group_carrier G
                  ==> f(group_mul G s x) = f x) /\
           (!x. x IN group_carrier G ==> &0 <= w x /\ &0 <= w' x) /\
           measure_measurable mu (lift o w) /\
           measure_measurable mu (lift o w') /\
           (!x. x IN group_carrier G /\ ~(f x = Cx(&0))
                ==> measure_real_integral mh (\s. w(group_mul G s x)) = &1 /\
                    measure_real_integral mh (\s. w'(group_mul G s x)) = &1)
           ==> measure_integral mu (\x. f x * Cx(w x)) =
               measure_integral mu (\x. f x * Cx(w' x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `sigma_finite_measure (mu:A measure_space) /\
                sigma_finite_measure (mh:A measure_space)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HAAR_MEASURE_SIGMA_FINITE; SECOND_COUNTABLE_SUBTOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ASSUME `haar_measure (G:A group) top (mu:A measure_space)`) THEN
  REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `haar_measure (subgroup_generated G h) (subtopology top h)
                   (mh:A measure_space)`) THEN
  REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (mh:A measure_space) = h` ASSUME_TAC THENL
   [MP_TAC(ASSUME `left_invariant_measure (subgroup_generated G h)
                     (mh:A measure_space)`) THEN
    REWRITE_TAC[left_invariant_measure] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:A->bool. open_in (subtopology top h) v ==> v IN measure_sets mh`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `radon_measure (subtopology top h) (mh:A measure_space)`) THEN
    REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN
    X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && not(can (find_term is_exists) (concl th)) &&
      can (find_term ((=) `borel_in (subtopology (top:A topology) h)`))
        (concl th))) THEN
    ASM_SIMP_TAC[borel_in_RULES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology top h,subtopology top h)
      (group_inv (G:A group))`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `topological_group (subgroup_generated G h)
                     (subtopology (top:A topology) h)`) THEN
    SIMP_TAC[topological_group; SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `pushforward_measure (group_inv G) h (mh:A measure_space) = mh`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (h:A->bool)`;
                   `subtopology top (h:A->bool)`; `mh:A measure_space`;
                   `group_inv (subgroup_generated G (h:A->bool))`]
      HAAR_MEASURE_PUSHFORWARD_INVOLUTIVE_EQ_SELF) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SECOND_COUNTABLE_SUBTOPOLOGY] THEN
    REWRITE_TAC[group_automorphism; ABELIAN_GROUP_ISOMORPHISM_INVERSION;
                abelian_group] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_INV_INV THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology top h,top) (\t:A. t) /\
    continuous_map (subtopology top h,top) (group_inv (G:A group))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_ID] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    MP_TAC(ASSUME `topological_group (G:A group) top`) THEN
    SIMP_TAC[topological_group];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_MUL_EQ_OF_SUBGROUP_WEIGHTS THEN
  MAP_EVERY EXISTS_TAC [`G:A group`; `h:A->bool`; `mh:A measure_space`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `s:A->bool` THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`; `\t:A. t`; `s:A->bool`]
      SPM_SUBGROUP_ACTION_SETS);
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`;
                   `h:A->bool`; `mh:A measure_space`; `group_inv (G:A group)`;
                   `s:A->bool`]
      SPM_SUBGROUP_ACTION_SETS)] THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[SUBSET; GROUP_INV]);;

(* tZ a Haar measure on the centralizer of gam in GL_2(A_inf k), gam with *)
(* unit discriminant. *)
let SPM_ARCH_CENTRALIZER_WEIGHTS =
  let SPM_ARCH_SUBGROUP_WEIGHTS =
  let tops = prove
   (`!k:C ring.
        topspace(infinite_adele_topology k) =
        ring_carrier(infinite_adele_ring k)`,
    GEN_TAC THEN
    REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN] THEN
    REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[]) in
  prove
 (`!(k:A ring) (h:(((A->complex)->complex)^2^2)->bool)
    (mh:(((A->complex)->complex)^2^2) measure_space).
     number_field k /\
     h subgroup_of general_linear_group(infinite_adele_ring k) /\
     (!x y. x IN h /\ y IN h
            ==> group_mul (general_linear_group(infinite_adele_ring k)) x y =
                group_mul (general_linear_group(infinite_adele_ring k)) y x) /\
     haar_measure
       (subgroup_generated (general_linear_group(infinite_adele_ring k)) h)
       (subtopology (general_linear_topology (infinite_adele_ring k)
                       (infinite_adele_topology k)) h) mh
     ==> !(f:((A->complex)->complex)^2^2->complex)
          (w:((A->complex)->complex)^2^2->real)
          (w':((A->complex)->complex)^2^2->real).
           measure_measurable (arch_haar_gl2 k) f /\
           (!s x. s IN h /\
                  x IN group_carrier
                        (general_linear_group(infinite_adele_ring k))
                  ==> f(group_mul (general_linear_group(infinite_adele_ring k))
                          s x) = f x) /\
           (!x. x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
                ==> &0 <= w x /\ &0 <= w' x) /\
           measure_measurable (arch_haar_gl2 k) (lift o w) /\
           measure_measurable (arch_haar_gl2 k) (lift o w') /\
           (!x. x IN group_carrier
                       (general_linear_group(infinite_adele_ring k)) /\
                ~(f x = Cx(&0))
                ==> measure_real_integral mh
                     (\s. w(group_mul
                             (general_linear_group(infinite_adele_ring k))
                             s x)) = &1 /\
                    measure_real_integral mh
                     (\s. w'(group_mul
                              (general_linear_group(infinite_adele_ring k))
                              s x)) = &1)
           ==> measure_integral (arch_haar_gl2 k) (\x. f x * Cx(w x)) =
               measure_integral (arch_haar_gl2 k) (\x. f x * Cx(w' x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SPM_SUBGROUP_WEIGHTS_HAAR THEN
  EXISTS_TAC `general_linear_topology (infinite_adele_ring (k:A ring))
                (infinite_adele_topology k):
                (((A->complex)->complex)^2^2)topology` THEN
  ASM_SIMP_TAC[SPM_ARCH_HAAR_GL2] THEN
  MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
  ASM_SIMP_TAC[tops; SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY]) in
 prove
 (`!(k:A ring) (gam:((A->complex)->complex)^2^2)
    (tZ:(((A->complex)->complex)^2^2) measure_space).
     number_field k /\
     gam IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ring_unit (infinite_adele_ring k)
      (ring_sub (infinite_adele_ring k)
        (ring_pow (infinite_adele_ring k)
          (ring_matrix_trace (infinite_adele_ring k) gam) 2)
        (ring_mul (infinite_adele_ring k) (ring_of_num (infinite_adele_ring k)
            4)
          (ring_matrix_det (infinite_adele_ring k) gam))) /\
     measure_carrier tZ =
     {s | s IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          group_mul (general_linear_group(infinite_adele_ring k)) s gam =
          group_mul (general_linear_group(infinite_adele_ring k)) gam s} /\
     haar_measure
       (subgroup_generated (general_linear_group(infinite_adele_ring k))
         (measure_carrier tZ))
       (subtopology (general_linear_topology (infinite_adele_ring k)
                       (infinite_adele_topology k)) (measure_carrier tZ)) tZ
     ==> !(f:((A->complex)->complex)^2^2->complex)
          (w:((A->complex)->complex)^2^2->real)
          (w':((A->complex)->complex)^2^2->real).
           measure_measurable (arch_haar_gl2 k) f /\
           (!s x. s IN measure_carrier tZ /\
                  x IN group_carrier
                        (general_linear_group(infinite_adele_ring k))
                  ==> f(group_mul (general_linear_group(infinite_adele_ring k))
                          s x) = f x) /\
           (!x. x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
                ==> &0 <= w x /\ &0 <= w' x) /\
           measure_measurable (arch_haar_gl2 k) (lift o w) /\
           measure_measurable (arch_haar_gl2 k) (lift o w') /\
           (!x. x IN group_carrier
                       (general_linear_group(infinite_adele_ring k)) /\
                ~(f x = Cx(&0))
                ==> measure_real_integral tZ
                     (\s. w(group_mul
                             (general_linear_group(infinite_adele_ring k))
                             s x)) = &1 /\
                    measure_real_integral tZ
                     (\s. w'(group_mul
                              (general_linear_group(infinite_adele_ring k))
                              s x)) = &1)
           ==> measure_integral (arch_haar_gl2 k) (\x. f x * Cx(w x)) =
               measure_integral (arch_haar_gl2 k) (\x. f x * Cx(w' x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SPM_ARCH_SUBGROUP_WEIGHTS THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{s | s IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
         group_mul (general_linear_group(infinite_adele_ring k)) s gam =
         group_mul (general_linear_group(infinite_adele_ring k)) gam s} =
    group_centralizer (general_linear_group(infinite_adele_ring (k:A ring)))
      {gam:((A->complex)->complex)^2^2}`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_CENTRALIZER; SING_SUBSET; IN_SING; FORALL_UNWIND_THM2];
    ALL_TAC] THEN
  REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
  EXISTS_TAC `gam:((A->complex)->complex)^2^2` THEN ASM_REWRITE_TAC[]);;

(* the twisted stabilizer ts of delta is a subgroup of     *)
(* the product group G^(n+2).                                               *)
let SPM_TWISTED_STAB_SUBGROUP =
  let inv1 = prove
   (`!(G:A group) a b c.
        a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G /\
        group_mul G (group_mul G (group_inv G a) b) c = b
        ==> group_mul G (group_mul G (group_inv G (group_inv G a)) b)
              (group_inv G c) = b`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC
      (LAND_CONV o LAND_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_mul (G:A group) (group_mul G (group_inv G (group_inv G a))
        (group_mul G (group_mul G (group_inv G a) b) c)) (group_inv G c) = b`)
            THEN
    ASM_REWRITE_TAC[]) in
  let mul1 = prove
   (`!(G:A group) a b c e f.
        a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G /\
        e IN group_carrier G /\ f IN group_carrier G /\
        group_mul G (group_mul G (group_inv G a) b) c = b /\
        group_mul G (group_mul G (group_inv G e) b) f = b
        ==> group_mul G (group_mul G (group_inv G (group_mul G a e)) b)
              (group_mul G c f) = b`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `group_mul G (group_mul G (group_inv G e)
      (group_mul G (group_mul G (group_inv G a) b) c)) (f:A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(GROUP_RULE
       `group_mul (G:A group) (group_mul G (group_inv G (group_mul G a e)) b)
          (group_mul G c f) =
        group_mul G (group_mul G (group_inv G e)
          (group_mul G (group_mul G (group_inv G a) b) c)) f`) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]) in
  prove
 (`!(G:A group) n (delta:num->A) (ts:(num->A)->bool).
     (!j. j <= SUC n ==> delta j IN group_carrier G) /\
     ts = {t | t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
               !j. j <= SUC n
                   ==> group_mul G (group_mul G (group_inv G (t j)) (delta j))
                        (t((j + 1) MOD (n + 2))) = delta j}
     ==> ts subgroup_of product_group (0..SUC n) (\j. G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. (j + 1) MOD (n + 2) <= SUC n` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(ARITH_RULE `m < n + 2 ==> m <= SUC n`) THEN
    REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM; PRODUCT_GROUP] THEN
  BETA_TAC THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT;
              IN_NUMSEG; LE_0] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_ID; RESTRICTION; IN_NUMSEG; LE_0; GROUP_INV_ID;
                 GROUP_MUL_LID; GROUP_MUL_RID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:num->A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV; RESTRICTION; IN_NUMSEG; LE_0] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC inv1 THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`s:num->A`; `t:num->A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; RESTRICTION; IN_NUMSEG; LE_0] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC mul1 THEN ASM_SIMP_TAC[]]);;

(* tT a Haar measure on the twisted stabilizer ts of delta in GL_2(A_inf *)
(* k)^(n+2), gam with unit discriminant. *)
let SPM_ARCH_TWISTED_STAB_WEIGHTS =
  let SPM_SUBGROUP_WEIGHTS_PI = prove
 (`!(G:A group) (top:A topology) (mu:A measure_space) n
    (ts:(num->A)->bool) (tT:(num->A) measure_space).
     haar_measure G top mu /\ second_countable top /\
     ts subgroup_of product_group (0..SUC n) (\j. G) /\
     (!x y. x IN ts /\ y IN ts
            ==> group_mul (product_group (0..SUC n) (\j. G)) x y =
                group_mul (product_group (0..SUC n) (\j. G)) y x) /\
     haar_measure (subgroup_generated (product_group (0..SUC n) (\j. G)) ts)
       (subtopology (product_topology (0..SUC n) (\j. top)) ts) tT
     ==> !(f:(num->A)->complex) (w:(num->A)->real) (w':(num->A)->real).
           measure_measurable (pi_measure (SUC n) mu) f /\
           (!t x. t IN ts /\
                  x IN cartesian_product (0..SUC n) (\j. group_carrier G)
                  ==> f(group_mul (product_group (0..SUC n) (\j. G)) t x) =
                      f x) /\
           (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G)
                ==> &0 <= w x /\ &0 <= w' x) /\
           measure_measurable (pi_measure (SUC n) mu) (lift o w) /\
           measure_measurable (pi_measure (SUC n) mu) (lift o w') /\
           (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
                ~(f x = Cx(&0))
                ==> measure_real_integral tT
                     (\t. w(group_mul (product_group (0..SUC n) (\j. G))
                             t x)) = &1 /\
                    measure_real_integral tT
                     (\t. w'(group_mul (product_group (0..SUC n) (\j. G))
                              t x)) = &1)
           ==> measure_integral (pi_measure (SUC n) mu) (\x. f x * Cx(w x)) =
               measure_integral (pi_measure (SUC n) mu) (\x. f x * Cx(w' x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`product_group (0..SUC n) (\j:num. G:A group)`;
                 `product_topology (0..SUC n) (\j:num. top:A topology)`;
                 `pi_measure (SUC n) (mu:A measure_space)`;
                 `ts:(num->A)->bool`; `tT:(num->A) measure_space`]
    SPM_SUBGROUP_WEIGHTS_HAAR) THEN
  ASM_SIMP_TAC[SPM_PI_MEASURE_HAAR] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; FINITE_NUMSEG];
    REWRITE_TAC[CONJUNCT1 PRODUCT_GROUP] THEN DISCH_THEN ACCEPT_TAC]) in
  let SPM_TWISTED_STAB_ABELIAN =
  let l600_itlist_in = prove
   (`!(G:A group) l b.
        ALL (\x. x IN group_carrier G) l /\ b IN group_carrier G
        ==> ITLIST (group_mul G) l b IN group_carrier G`,
    GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ITLIST; ALL; GROUP_MUL]) in
  let l600_itlist_mul = prove
   (`!(G:A group) l b.
        ALL (\x. x IN group_carrier G) l /\ b IN group_carrier G
        ==> ITLIST (group_mul G) l b =
            group_mul G (ITLIST (group_mul G) l (group_id G)) b`,
    GEN_TAC THEN LIST_INDUCT_TAC THEN SIMP_TAC[ITLIST; ALL; GROUP_MUL_LID] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `b:A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; l600_itlist_in; GROUP_ID]) in
  let l600_all_seq = prove
   (`!(P:A->bool) d k. ALL P (list_of_seq d k) <=> !i. i < k ==> P (d i)`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[list_of_seq; ALL; ALL_APPEND; LT] THEN MESON_TAC[]) in
  let l600_itlist_snoc = prove
   (`!(G:A group) l a.
        ALL (\x. x IN group_carrier G) l /\ a IN group_carrier G
        ==> ITLIST (group_mul G) (APPEND l [a]) (group_id G) =
            group_mul G (ITLIST (group_mul G) l (group_id G)) a`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ITLIST_APPEND; ITLIST] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN MATCH_MP_TAC l600_itlist_mul THEN
    ASM_REWRITE_TAC[]) in
  let MEMB = REPEAT((MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) ORELSE
                     MATCH_MP_TAC GROUP_INV) THEN ASM_REWRITE_TAC[] in
  let st1 = prove
 (`!(G:A group) q a d x.
      q IN group_carrier G /\ a IN group_carrier G /\ d IN group_carrier G /\
      x IN group_carrier G /\
      group_mul G (group_mul G (group_inv G
        (group_mul G (group_mul G (group_inv G q) a) q)) d) x = d
      ==> x = group_mul G (group_mul G (group_inv G (group_mul G q d)) a)
                (group_mul G q d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G
      (group_mul G (group_mul G (group_inv G q) a) q)) d IN group_carrier (G:A
          group)` ASSUME_TAC THENL
   [MEMB; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) = group_mul G (group_inv G (group_mul G (group_inv G
      (group_mul G (group_mul G (group_inv G q) a) q)) d)) d` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM
     `group_mul G (group_inv G (group_mul G (group_inv G
      (group_mul G (group_mul G (group_inv G q) a) q)) d)):A->A`) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC(GROUP_RULE
   `group_mul (G:A group)
      (group_inv G (group_mul G (group_inv G
        (group_mul G (group_mul G (group_inv G q) a) q)) d)) d =
    group_mul G (group_mul G (group_inv G (group_mul G q d)) a)
      (group_mul G q d)`) THEN
  ASM_REWRITE_TAC[]) in
  let st1b = prove
   (`!(G:A group) w a.
        w IN group_carrier G /\ a IN group_carrier G /\
        a = group_mul G (group_mul G (group_inv G w) a) w
        ==> group_mul G a w = group_mul G w a`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_mul (G:A group) a w =
      group_mul G w (group_mul G (group_mul G (group_inv G w) a) w)`) THEN
    ASM_REWRITE_TAC[]) in
  let cl = prove
   (`!(G:A group) n (delta:num->A) (t:num->A).
        (!j. j <= SUC n ==> delta j IN group_carrier G) /\
        (!j. j <= SUC n ==> t j IN group_carrier G) /\
        (!j. j <= SUC n
             ==> group_mul G (group_mul G (group_inv G (t j)) (delta j))
                  (t((j + 1) MOD (n + 2))) = delta j)
        ==> !j. j <= SUC n
                ==> t j =
                    group_mul G
                     (group_mul G
                       (group_inv G
                         (ITLIST (group_mul G) (list_of_seq delta j)
                           (group_id G))) (t 0))
                     (ITLIST (group_mul G) (list_of_seq delta j)
                       (group_id G))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tw"))) THEN
    INDUCT_TAC THENL
     [ASM_SIMP_TAC[list_of_seq; ITLIST; GROUP_INV_ID; GROUP_MUL_LID;
                   GROUP_MUL_RID; LE_0];
      ALL_TAC] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    USE_THEN "tw" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(j + 1) MOD (n + 2) = SUC j` SUBST1_TAC THENL
     [REWRITE_TAC[ADD1] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(delta:num->A) j IN group_carrier G /\ (t:num->A) j IN group_carrier G /\
      t (SUC j) IN group_carrier G /\ t 0 IN group_carrier G /\
      ITLIST (group_mul G) (list_of_seq delta j) (group_id G) IN
      group_carrier G /\
      ALL (\x. x IN group_carrier G) (list_of_seq delta j)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `a /\ b /\ c /\ d /\ (f ==> e) /\ f
                         ==> a /\ b /\ c /\ d /\ e /\ f`) THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
        DISCH_TAC THEN MATCH_MP_TAC l600_itlist_in THEN
        ASM_REWRITE_TAC[GROUP_ID];
        REWRITE_TAC[l600_all_seq] THEN REPEAT STRIP_TAC THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[list_of_seq; l600_itlist_snoc] THEN
    MATCH_MP_TAC st1 THEN ASM_REWRITE_TAC[]) in
  let cp = GROUP_RULE
   `group_mul (G:A group) (group_mul G (group_mul G (group_inv G q) a) q)
      (group_mul G (group_mul G (group_inv G q) b) q) =
    group_mul G (group_mul G (group_inv G q) (group_mul G a b)) q` in
  let cc = prove
   (`!(G:A group) q u v.
        q IN group_carrier G /\ u IN group_carrier G /\ v IN group_carrier G
        ==> (group_mul G (group_mul G (group_inv G q) u) q =
             group_mul G (group_mul G (group_inv G q) v) q <=> u = v)`,
    SIMP_TAC[GROUP_MUL_RCANCEL; GROUP_MUL_LCANCEL; GROUP_INV; GROUP_MUL]) in
  prove
 (`!(G:A group) n (delta:num->A) (y0:A) (gam:A) (ts:(num->A)->bool).
     (!j. j <= SUC n ==> delta j IN group_carrier G) /\
     ts = {t | t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
               !j. j <= SUC n
                   ==> group_mul G (group_mul G (group_inv G (t j)) (delta j))
                        (t((j + 1) MOD (n + 2))) = delta j} /\
     y0 IN group_carrier G /\
     gam = group_mul G (group_mul G (group_inv G y0)
               (ITLIST (group_mul G) (list_of_seq delta (n + 2))
                  (group_id G))) y0 /\
     (!x y. x IN group_centralizer G {gam} /\ y IN group_centralizer G {gam}
            ==> group_mul G x y = group_mul G y x)
     ==> !x y. x IN ts /\ y IN ts
               ==> group_mul (product_group (0..SUC n) (\j. G)) x y =
                   group_mul (product_group (0..SUC n) (\j. G)) y x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "ab"))))) THEN
  SUBGOAL_THEN `!j. j <= n + 2 ==> (ITLIST (group_mul G) (list_of_seq
      (delta:num->A) j) (group_id G)) IN group_carrier G` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC l600_itlist_in THEN
    REWRITE_TAC[l600_all_seq; GROUP_ID] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2))
      (group_id G)) IN group_carrier G /\ (ITLIST (group_mul G) (list_of_seq
          (delta:num->A) (SUC n)) (group_id G)) IN group_carrier G`
              STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ts
        ==> (!j. j <= SUC n ==> (t:num->A) j IN group_carrier G) /\
            (!j. j <= SUC n ==> t j = (group_mul G (group_mul G (group_inv G
                (ITLIST (group_mul G) (list_of_seq (delta:num->A) j) (group_id
                    G))) (t 0)) (ITLIST (group_mul G) (list_of_seq
                        (delta:num->A) j) (group_id G)))) /\
            group_mul G (t 0) (ITLIST (group_mul G) (list_of_seq (delta:num->A)
                (n + 2)) (group_id G)) = group_mul G (ITLIST (group_mul G)
                    (list_of_seq (delta:num->A) (n + 2)) (group_id G)) (t 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:num->A` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; IN_NUMSEG; LE_0] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "tw")) THEN
    MP_TAC(ISPECL [`G:A group`; `n:num`; `delta:num->A`; `t:num->A`] cl) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cl") THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(t:num->A) 0 IN group_carrier G /\
      (delta:num->A) (SUC n) IN group_carrier G /\
      ALL (\x. x IN group_carrier G) (list_of_seq delta (SUC n))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
        FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
        REWRITE_TAC[l600_all_seq] THEN REPEAT STRIP_TAC THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ITLIST (group_mul G) (list_of_seq (delta:num->A) (n + 2))
        (group_id G)) = group_mul G (ITLIST (group_mul G) (list_of_seq
            (delta:num->A) (SUC n)) (group_id G)) ((delta:num->A) (SUC n))`
                SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `n + 2 = SUC(SUC n)`] THEN
      MP_TAC(ISPECL [`G:A group`; `list_of_seq (delta:num->A) (SUC n)`;
                     `(delta:num->A) (SUC n)`] l600_itlist_snoc) THEN
      REWRITE_TAC[GSYM(CONJUNCT2 list_of_seq)] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "tw" (MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[LE_REFL] THEN
    SUBGOAL_THEN `(SUC n + 1) MOD (n + 2) = 0` SUBST1_TAC THENL
     [SIMP_TAC[ARITH_RULE `SUC n + 1 = n + 2`; MOD_REFL;
               ARITH_RULE `~(n + 2 = 0)`];
      ALL_TAC] THEN
    USE_THEN "cl" (MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC st1b THEN
    CONJ_TAC THENL [MEMB; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC st1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num->A`; `y:num->A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:num->A`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:num->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xin")
    (CONJUNCTS_THEN2 (LABEL_TAC "xcl") ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yin")
    (CONJUNCTS_THEN2 (LABEL_TAC "ycl") ASSUME_TAC)) THEN
  SUBGOAL_THEN `(x:num->A) 0 IN group_carrier G /\ (y:num->A) 0 IN
      group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "xin" MATCH_MP_TAC THEN ARITH_TAC;
      USE_THEN "yin" MATCH_MP_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(group_mul G (group_mul G (group_inv G y0) ((x:num->A) 0)) y0) IN
       group_carrier G /\ (group_mul G (group_mul G (group_inv G y0)
           ((y:num->A) 0)) y0) IN group_carrier G /\
    (group_mul G (group_mul G (group_inv G y0) (ITLIST (group_mul G)
        (list_of_seq (delta:num->A) (n + 2)) (group_id G))) y0) IN
            group_carrier G`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN MEMB; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G ((x:num->A) 0) ((y:num->A) 0) = group_mul G (y 0)
      (x 0)`
  ASSUME_TAC THENL
   [REMOVE_THEN "xcl" (K ALL_TAC) THEN REMOVE_THEN "ycl" (K ALL_TAC) THEN
    REMOVE_THEN "ab" (MP_TAC o SPECL [`(group_mul G (group_mul G (group_inv G
        y0) ((x:num->A) 0)) y0)`; `(group_mul G (group_mul G (group_inv G y0)
            ((y:num->A) 0)) y0)`]) THEN
    ASM_SIMP_TAC[GROUP_CENTRALIZER; SING_SUBSET; IN_SING; FORALL_UNWIND_THM2;
                 IN_ELIM_THM; cp; cc; GROUP_MUL];
    ALL_TAC] THEN
  REMOVE_THEN "ab" (K ALL_TAC) THEN
  REWRITE_TAC[PRODUCT_GROUP] THEN BETA_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REMOVE_THEN "xcl" (MP_TAC o SPEC `i:num`) THEN
  REMOVE_THEN "ycl" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN `(ITLIST (group_mul G) (list_of_seq (delta:num->A) i) (group_id
      G)) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[cp]) in

  let tops = prove
   (`!k:C ring.
        topspace(infinite_adele_topology k) =
        ring_carrier(infinite_adele_ring k)`,
    GEN_TAC THEN
    REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN] THEN
    REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[]) in
  prove
 (`!(k:A ring) n (delta:num->((A->complex)->complex)^2^2)
    (y0:((A->complex)->complex)^2^2) (gam:((A->complex)->complex)^2^2)
    (ts:(num->((A->complex)->complex)^2^2)->bool)
    (tT:(num->((A->complex)->complex)^2^2) measure_space).
     number_field k /\
     (!j. j <= SUC n ==> delta j IN group_carrier
         (general_linear_group(infinite_adele_ring k))) /\
     ts = {t | t IN cartesian_product (0..SUC n) (\j. group_carrier
         (general_linear_group(infinite_adele_ring k))) /\
               !j. j <= SUC n
                   ==> group_mul (general_linear_group(infinite_adele_ring k))
                       (group_mul (general_linear_group(infinite_adele_ring k))
                           (group_inv (general_linear_group(infinite_adele_ring
                               k)) (t j)) (delta j))
                        (t((j + 1) MOD (n + 2))) = delta j} /\
     y0 IN group_carrier (general_linear_group(infinite_adele_ring k)) /\
     gam = group_mul (general_linear_group(infinite_adele_ring k)) (group_mul
         (general_linear_group(infinite_adele_ring k)) (group_inv
             (general_linear_group(infinite_adele_ring k)) y0)
               (ITLIST (group_mul (general_linear_group(infinite_adele_ring
                   k))) (list_of_seq delta (n + 2))
                  (group_id (general_linear_group(infinite_adele_ring k))))) y0
                      /\
     gam IN group_carrier (general_linear_group(infinite_adele_ring k)) /\
     ring_unit (infinite_adele_ring k)
      (ring_sub (infinite_adele_ring k)
        (ring_pow (infinite_adele_ring k)
          (ring_matrix_trace (infinite_adele_ring k) gam) 2)
        (ring_mul (infinite_adele_ring k) (ring_of_num (infinite_adele_ring k)
            4)
          (ring_matrix_det (infinite_adele_ring k) gam))) /\
     haar_measure (subgroup_generated (product_group (0..SUC n) (\j.
         (general_linear_group(infinite_adele_ring k)))) ts)
       (subtopology (product_topology (0..SUC n) (\j. general_linear_topology
           (infinite_adele_ring k)
                          (infinite_adele_topology k))) ts) tT
     ==> !(f:(num->((A->complex)->complex)^2^2)->complex)
         (w:(num->((A->complex)->complex)^2^2)->real)
             (w':(num->((A->complex)->complex)^2^2)->real).
           measure_measurable (pi_measure (SUC n) (arch_haar_gl2 k)) f /\
           (!t x. t IN ts /\
                  x IN cartesian_product (0..SUC n) (\j. group_carrier
                      (general_linear_group(infinite_adele_ring k)))
                  ==> f(group_mul (product_group (0..SUC n) (\j.
                      (general_linear_group(infinite_adele_ring k)))) t x) =
                      f x) /\
           (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier
               (general_linear_group(infinite_adele_ring k)))
                ==> &0 <= w x /\ &0 <= w' x) /\
           measure_measurable (pi_measure (SUC n) (arch_haar_gl2 k)) (lift o w)
               /\
           measure_measurable (pi_measure (SUC n) (arch_haar_gl2 k)) (lift o
               w') /\
           (!x. x IN cartesian_product (0..SUC n) (\j. group_carrier
               (general_linear_group(infinite_adele_ring k))) /\
                ~(f x = Cx(&0))
                ==> measure_real_integral tT
                     (\t. w(group_mul (product_group (0..SUC n) (\j.
                         (general_linear_group(infinite_adele_ring k))))
                             t x)) = &1 /\
                    measure_real_integral tT
                     (\t. w'(group_mul (product_group (0..SUC n) (\j.
                         (general_linear_group(infinite_adele_ring k))))
                              t x)) = &1)
           ==> measure_integral (pi_measure (SUC n) (arch_haar_gl2 k)) (\x. f x
               * Cx(w x)) =
               measure_integral (pi_measure (SUC n) (arch_haar_gl2 k)) (\x. f x
                   * Cx(w' x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SPM_SUBGROUP_WEIGHTS_PI THEN
  EXISTS_TAC `general_linear_topology (infinite_adele_ring (k:A ring))
                (infinite_adele_topology k):
                (((A->complex)->complex)^2^2)topology` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SPM_ARCH_HAAR_GL2];
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_SIMP_TAC[tops; SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY];
    MATCH_MP_TAC SPM_TWISTED_STAB_SUBGROUP THEN
    EXISTS_TAC `delta:num->((A->complex)->complex)^2^2` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SPM_TWISTED_STAB_ABELIAN THEN
    MAP_EVERY EXISTS_TAC
     [`delta:num->((A->complex)->complex)^2^2`;
      `y0:((A->complex)->complex)^2^2`; `gam:((A->complex)->complex)^2^2`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
    EXISTS_TAC `gam:((A->complex)->complex)^2^2` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

(* the l-side sigma action on the infinite adeles is a    *)
(* ring endomorphism.                                                      *)
let SPM_SIGMA_ADELE_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
     sg IN group_carrier(galois_group(k,l) h)
     ==> ring_homomorphism(infinite_adele_ring l,infinite_adele_ring l)
           (\z. RESTRICTION (complex_embeddings l)
                  (\e. z (RESTRICTION (ring_carrier l) (e o sg))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`;
                 `\e:B->complex. RESTRICTION (ring_carrier l) (e o (sg:B->B))`]
         SPM_ADELE_PULLBACK_HOM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM]) THEN
  SUBGOAL_THEN `ring_homomorphism(l:B ring,l) sg` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_AUTOMORPHISM_IMP_ENDOMORPHISM;
                  ring_endomorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  X_GEN_TAC `f:B->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[complex_embeddings; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL]
       THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(f:B->complex) o (sg:B->B)` THEN
    SIMP_TAC[RESTRICTION; o_THM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FUN_EQ_THM; o_THM; RESTRICTION] THEN X_GEN_TAC `x:B` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(sg:B->B) x IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_REWRITE_TAC[]]]);;

(* Theta carries the l-side twisted centralizer of d onto  *)
(* the twisted stabilizer T of Theta d, and the pushforward of a Haar      *)
(* measure on the first is a Haar measure on T.                            *)
let SPM_ARCH_THETA_TORUS_HAAR =
  let SPM_HAAR_SUBGROUP_TRANSPORT = prove
 (`!(G:A group) (H:B group) (top:A topology) (top':B topology) (f:A->B)
    (s:A->bool) (m:A measure_space).
     group_isomorphism (G,H) f /\ homeomorphic_map (top,top') f /\
     s subgroup_of G /\
     haar_measure (subgroup_generated G s) (subtopology top s) m
     ==> haar_measure (subgroup_generated H (IMAGE f s))
           (subtopology top' (IMAGE f s))
           (pushforward_measure f (IMAGE f s) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (f:A->B) s subgroup_of H` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `G:A group` THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `topspace top INTER s = (s:A->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (subgroup_generated G s) (subtopology top s)
                   (m:A measure_space)` THEN
    REWRITE_TAC[haar_measure; topological_group; TOPSPACE_SUBTOPOLOGY] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (s:A->bool)`;
                 `subgroup_generated H (IMAGE (f:A->B) s)`;
                 `subtopology top (s:A->bool)`;
                 `subtopology top' (IMAGE (f:A->B) s)`;
                 `f:A->B`; `m:A measure_space`]
    HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
      check (can (find_term ((=) `group_isomorphism:A group#B
          group->(A->B)->bool`)) o concl)) THEN
    STRIP_TAC THEN REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET_REFL];
      RULE_ASSUM_TAC(REWRITE_RULE[subgroup_of]) THEN ASM SET_TAC[]];
    MATCH_MP_TAC HOMEOMORPHIC_MAP_SUBTOPOLOGIES THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    ASM SET_TAC[]]) in
  let SPM_TWISTED_CENTRALIZER_IMAGE =
  let MEMB = REPEAT((MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) ORELSE
                     MATCH_MP_TAC GROUP_INV) THEN ASM_REWRITE_TAC[] in
  let eqv = prove
   (`!(G:A group) a b c.
        a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G
        ==> (group_mul G (group_mul G a b) (group_inv G c) = b <=>
             group_mul G (group_mul G (group_inv G a) b) c = b)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `group_mul G a b = group_mul G b (c:A)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `group_mul G (group_mul G (group_mul G a b) (group_inv G c)) c
          =
                  group_mul G b (c:A)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RCANCEL THEN REPEAT
           CONJ_TAC THEN MEMB;
        AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC(GROUP_RULE
         `group_mul (G:A group) (group_mul G (group_mul G a b) (group_inv G c))
             c =
          group_mul G a b`) THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `group_mul G a (group_mul G (group_mul G (group_inv G a) b) c)
          =
                  group_mul G a (b:A)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_RULE
         `group_mul (G:A group) a (group_mul G (group_mul G (group_inv G a) b)
             c) =
          group_mul G b c`] THEN MESON_TAC[];
        MATCH_MP_TAC GROUP_MUL_LCANCEL THEN REPEAT CONJ_TAC THEN MEMB]]) in
  prove
 (`!(G':B group) (G:A group) n (th:B->num->A) (sm:B->B) (d:B).
     group_isomorphism (G',product_group (0..SUC n) (\j. G)) th /\
     (!x. x IN group_carrier G'
          ==> sm x IN group_carrier G' /\
              !j. j <= SUC n ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
     d IN group_carrier G'
     ==> IMAGE th {t | t IN group_carrier G' /\
                       group_mul G' (group_mul G' t d) (group_inv G' (sm t)) =
                       d} =
         {t | t IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
              !j. j <= SUC n
                  ==> group_mul G (group_mul G (group_inv G (t j)) (th d j))
                       (t((j + 1) MOD (n + 2))) = th d j}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  SUBGOAL_THEN `!j. (j + 1) MOD (n + 2) <= SUC n` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(ARITH_RULE `m < n + 2 ==> m <= SUC n`) THEN
    REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PRODUCT_GROUP]) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G'
        ==> (th:B->num->A) x IN
            cartesian_product (0..SUC n) (\j. group_carrier G)`
  (LABEL_TAC "it") THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN cartesian_product (0..SUC n) (\j. group_carrier G)
        ==> ?x. x IN group_carrier G' /\ y = (th:B->num->A) x`
  (LABEL_TAC "sj") THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G'
        ==> (group_mul G' (group_mul G' x d) (group_inv G' (sm x)) = d <=>
             !j. j <= SUC n
                 ==> group_mul G (group_mul G (group_inv G ((th:B->num->A) x j))
                       (th d j)) (th x ((j + 1) MOD (n + 2))) = th d j)`
  (LABEL_TAC "kc") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(sm:B->B) x IN group_carrier G'` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(th:B->num->A)
                 (group_mul G' (group_mul G' x d) (group_inv G' (sm x))) =
                th d` THEN
    CONJ_TAC THENL
     [EQ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN MEMB;
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_MUL; GROUP_INV;
      MATCH_MP GROUP_HOMOMORPHISM_MUL th; MATCH_MP GROUP_HOMOMORPHISM_INV th])
          THEN
    REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_UNIQUE] THEN
    SUBGOAL_THEN `EXTENSIONAL (0..SUC n) ((th:B->num->A) d)` (fun th ->
        REWRITE_TAC[th])
    THENL [ASM_MESON_TAC[cartesian_product; IN_ELIM_THM]; ALL_TAC] THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN BETA_TAC THEN
    SUBGOAL_THEN
     `!j. j <= SUC n
          ==> (th:B->num->A) x j IN group_carrier G /\ th d j IN group_carrier
              G`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[cartesian_product; IN_ELIM_THM; IN_NUMSEG;
                                  LE_0]) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_NUMSEG; LE_0; eqv];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:num->A` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    REMOVE_THEN "kc" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[];
    STRIP_TAC THEN REMOVE_THEN "sj" (MP_TAC o SPEC `y:num->A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "kc" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[]]) in

  let hv s = check (fun t -> try fst(dest_var(lhs(concl t))) = s
                             with Failure _ -> false) in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
    (sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2)
    (d:((B->complex)->complex)^2^2) tc ts nu2.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     th = (\m. RESTRICTION (0..SUC n)
                 (\j. ring_matrix_map
                        (\z. RESTRICTION (complex_embeddings k)
                               (\f. z (RESTRICTION (ring_carrier l)
                (\x. iota (group_pow (galois_group(k,l) h)
                                                     sg j x) f)))) m)) /\
     sm = ring_matrix_map
            (\z. RESTRICTION (complex_embeddings l)
                   (\e. z (RESTRICTION (ring_carrier l) (e o sg)))) /\
     d IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     tc = {t | t IN group_carrier(general_linear_group(infinite_adele_ring l))
         /\
               group_mul (general_linear_group(infinite_adele_ring l))
                 (group_mul (general_linear_group(infinite_adele_ring l)) t d)
                 (group_inv (general_linear_group(infinite_adele_ring l)) (sm
                     t)) = d} /\
     ts = {t | t IN cartesian_product (0..SUC n)
                      (\j.
                          group_carrier(general_linear_group(
                              infinite_adele_ring k))) /\
               !j. j <= SUC n
                   ==> group_mul (general_linear_group(infinite_adele_ring k))
                         (group_mul (general_linear_group(infinite_adele_ring
                             k))
                           (group_inv (general_linear_group(infinite_adele_ring
                               k)) (t j))
                           (th d j))
                         (t((j + 1) MOD (n + 2))) = th d j} /\
     haar_measure (subgroup_generated (general_linear_group(infinite_adele_ring
         l)) tc)
       (subtopology (general_linear_topology (infinite_adele_ring l)
                       (infinite_adele_topology l)) tc) nu2
     ==> IMAGE th tc = ts /\
         haar_measure
           (subgroup_generated
              (product_group (0..SUC n)
                 (\j. general_linear_group(infinite_adele_ring k))) ts)
           (subtopology
              (product_topology (0..SUC n)
                 (\j. general_linear_topology (infinite_adele_ring k)
                        (infinite_adele_topology k))) ts)
           (pushforward_measure th ts nu2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "tc" o hv "tc") THEN
  FIRST_X_ASSUM(LABEL_TAC "ts" o hv "ts") THEN
  SUBGOAL_THEN
   `group_isomorphism (general_linear_group(infinite_adele_ring l),
      product_group (0..SUC n) (\j. general_linear_group(infinite_adele_ring
          k)))
      (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SPM_THETA_GL_ISO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `homeomorphic_map
      (general_linear_topology (infinite_adele_ring l) (infinite_adele_topology
          l),
       product_topology (0..SUC n)
         (\j. general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)))
      (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SPM_THETA_GL_HOMEO THEN
       ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. (j + 1) MOD (n + 2) <= SUC n` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(ARITH_RULE `m < n + 2 ==> m <= SUC n`) THEN
    REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group(infinite_adele_ring l))
        ==> (sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2) x IN
              group_carrier(general_linear_group(infinite_adele_ring l)) /\
            !j. j <= SUC n
                ==>
                    (th:((B->complex)->complex)^2^2->num->((A->complex)->
                        complex)^2^2)
                      (sm x) j = th x ((j + 1) MOD (n + 2))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
      EXISTS_TAC `infinite_adele_ring(l:B ring)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SPM_SIGMA_ADELE_HOM THEN ASM_SMT_TAC[];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
                     `x:((B->complex)->complex)^2^2`] SPM_THETA_GL_SHIFT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `j:num`) THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o hv "th") THEN FIRST_X_ASSUM(K ALL_TAC o hv "sm")
      THEN
  MP_TAC(ISPECL [`general_linear_group(infinite_adele_ring(l:B
      ring)):(((B->complex)->complex)^2^2)group`;
                 `general_linear_group(infinite_adele_ring(k:A
                     ring)):(((A->complex)->complex)^2^2)group`; `n:num`;
                 `th:((B->complex)->complex)^2^2->num->((A->complex)->
                     complex)^2^2`;
                 `sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2`;
                 `d:((B->complex)->complex)^2^2`]
                     SPM_TWISTED_CENTRALIZER_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "tc" (fun t -> REWRITE_TAC[GSYM t]) THEN
  USE_THEN "ts" (fun t -> REWRITE_TAC[GSYM t]) THEN DISCH_THEN(LABEL_TAC "im")
      THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  SUBGOAL_THEN
   `!j. j <= SUC n
        ==> (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
            d j IN
              group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) d IN
      IMAGE th (group_carrier(general_linear_group(infinite_adele_ring l)))`
    MP_TAC THENL [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC]
        THEN
    ASM_REWRITE_TAC[PRODUCT_GROUP; cartesian_product; IN_ELIM_THM; IN_NUMSEG;
        LE_0] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`general_linear_group(infinite_adele_ring(k:A
      ring)):(((A->complex)->complex)^2^2)group`; `n:num`;
                 `(th:((B->complex)->complex)^2^2->num->((A->complex)->
                     complex)^2^2) d`;
                 `ts:(num->((A->complex)->complex)^2^2)->bool`]
         SPM_TWISTED_STAB_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(tc:((B->complex)->complex)^2^2->bool) SUBSET
       group_carrier(general_linear_group(infinite_adele_ring(l:B ring)))`
  ASSUME_TAC THENL [USE_THEN "tc" SUBST1_TAC THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(tc:((B->complex)->complex)^2^2->bool) subgroup_of
       general_linear_group(infinite_adele_ring(l:B ring))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `tc = {x | x IN group_carrier(general_linear_group(infinite_adele_ring l))
         /\
                (th:((B->complex)->complex)^2^2->num->((A->complex)->
                    complex)^2^2) x
                IN ts}`
    SUBST1_TAC THENL
     [USE_THEN "im" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN ASM_SMT_TAC[SUBSET];
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `product_group (0..SUC n)
                    (\j. general_linear_group(infinite_adele_ring(k:A
                        ring))):(num->((A->complex)->complex)^2^2)group` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "tc" (K ALL_TAC) THEN REMOVE_THEN "ts" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`general_linear_group(infinite_adele_ring(l:B
      ring)):(((B->complex)->complex)^2^2)group`;
                 `product_group (0..SUC n)
                    (\j. general_linear_group(infinite_adele_ring(k:A
                        ring))):(num->((A->complex)->complex)^2^2)group`;
                 `general_linear_topology (infinite_adele_ring l)
                    (infinite_adele_topology(l:B
                        ring)):(((B->complex)->complex)^2^2)topology`;
                 `product_topology (0..SUC n)
                    (\j. general_linear_topology (infinite_adele_ring k)
                           (infinite_adele_topology(k:A
                ring))):(num->((A->complex)->complex)^2^2)topology`;
                 `th:((B->complex)->complex)^2^2->num->((A->complex)->
                     complex)^2^2`;
                 `tc:((B->complex)->complex)^2^2->bool`;
                 `nu2:(((B->complex)->complex)^2^2)measure_space`]
         SPM_HAAR_SUBGROUP_TRANSPORT) THEN
  ASM_REWRITE_TAC[]);;

(* twisted_coupled for nu1, nu2 gives the fibre theorem's *)
(* coupling of the Theta pushforward of nu2 with nu1 (y0 = Theta y 0).     *)
let SPM_ARCH_THETA_COUPLING =
  let SPM_ADELE_EXTEND_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
     ring_homomorphism(k,l) h
     ==> ring_homomorphism(infinite_adele_ring k,infinite_adele_ring l)
           (\a. RESTRICTION (complex_embeddings l)
                  (\e. a (RESTRICTION (ring_carrier k) (e o h))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `k:A ring`;
                 `\e:B->complex. RESTRICTION (ring_carrier k) (e o (h:A->B))`]
         SPM_ADELE_PULLBACK_HOM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `f:B->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[complex_embeddings; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL]
       THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(f:B->complex) o (h:A->B)` THEN
    SIMP_TAC[RESTRICTION; o_THM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FUN_EQ_THM; o_THM; RESTRICTION] THEN X_GEN_TAC `x:A` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B) x IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_REWRITE_TAC[]]]) in

  let hv s = check (fun t -> try fst(dest_var(lhs(concl t))) = s
                             with Failure _ -> false) in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
    (jm:((A->complex)->complex)^2^2->((B->complex)->complex)^2^2)
    (y:((B->complex)->complex)^2^2) ts nu1 nu2.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     th = (\m. RESTRICTION (0..SUC n)
                 (\j. ring_matrix_map
                        (\z. RESTRICTION (complex_embeddings k)
                               (\f. z (RESTRICTION (ring_carrier l)
                (\x. iota (group_pow (galois_group(k,l) h)
                                                     sg j x) f)))) m)) /\
     jm = ring_matrix_map
            (\a. RESTRICTION (complex_embeddings l)
                   (\e. a (RESTRICTION (ring_carrier k) (e o h)))) /\
     y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
     measure_carrier nu1 SUBSET
         group_carrier(general_linear_group(infinite_adele_ring k)) /\
     measure_carrier nu2 SUBSET
         group_carrier(general_linear_group(infinite_adele_ring l)) /\
     (!x. x IN measure_carrier nu2 ==> th x IN ts) /\
     ts SUBSET cartesian_product (0..SUC n) (\j.
         group_carrier(general_linear_group(infinite_adele_ring k))) /\
     twisted_coupled (general_linear_group(infinite_adele_ring l)) jm y nu1 nu2
     ==> pushforward_measure
           (\t. group_mul (general_linear_group(infinite_adele_ring k))
                  (group_mul (general_linear_group(infinite_adele_ring k))
                      (group_inv (general_linear_group(infinite_adele_ring k))
                          (th y 0)) (t 0))
                  (th y 0))
           (group_carrier(general_linear_group(infinite_adele_ring k)))
               (pushforward_measure th ts nu2) =
         pushforward_measure (\s. s)
             (group_carrier(general_linear_group(infinite_adele_ring k))) nu1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "cp" o REWRITE_RULE[twisted_coupled] o
    check (fun t -> try fst(dest_const(repeat rator (concl t))) =
                        "twisted_coupled" with Failure _ -> false)) THEN
  SUBGOAL_THEN `group_isomorphism ((general_linear_group(infinite_adele_ring
      l)),
      product_group (0..SUC n) (\j. general_linear_group(infinite_adele_ring
          k)))
              (th:((B->complex)->complex)^2^2->num->((A->complex)->
                  complex)^2^2)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SPM_THETA_GL_ISO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> (jm:((A->complex)->complex)^2^2->((B->complex)->complex)^2^2) x IN
              group_carrier(general_linear_group(infinite_adele_ring l)) /\
            (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
                (jm x) 0 = x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SPM_ADELE_EXTEND_HOM THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `ring_matrix (infinite_adele_ring k)
          (x:((A->complex)->complex)^2^2)`
      ASSUME_TAC THENL
       [UNDISCH_TAC `x IN
           group_carrier(general_linear_group(infinite_adele_ring
               k):(((A->complex)->complex)^2^2)group)` THEN
        SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
                     `x:((A->complex)->complex)^2^2`] SPM_THETA_GL_DIAG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `0`) THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o hv "th") THEN FIRST_X_ASSUM(K ALL_TAC o hv "jm")
      THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group(infinite_adele_ring l)) ==>
       (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) x 0
           IN group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
        `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) x
            IN IMAGE th (group_carrier(general_linear_group(infinite_adele_ring
                l)))`
    MP_TAC THENL [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC]
        THEN
    ASM_REWRITE_TAC[PRODUCT_GROUP; cartesian_product; IN_ELIM_THM; IN_NUMSEG]
        THEN
    MESON_TAC[LE_0];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `pushforward_measure
      (\x. (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
          (group_mul (general_linear_group(infinite_adele_ring l)) (group_inv
              (general_linear_group(infinite_adele_ring l)) y) (group_mul
                  (general_linear_group(infinite_adele_ring l)) x y)) 0)
      (group_carrier(general_linear_group(infinite_adele_ring k))) nu2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `t:num->((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(t:num->((A->complex)->complex)^2^2) 0 IN
          group_carrier(general_linear_group(infinite_adele_ring k))`
      ASSUME_TAC THENL
       [UNDISCH_TAC `t IN (ts:(num->((A->complex)->complex)^2^2)->bool)` THEN
        UNDISCH_TAC `ts SUBSET cartesian_product (0..SUC n)
                       (\j.
                           group_carrier(general_linear_group(
                infinite_adele_ring k):(((A->complex)->complex)^2^2)group))`
                    THEN
        REWRITE_TAC[SUBSET; cartesian_product; IN_ELIM_THM; IN_NUMSEG] THEN
        MESON_TAC[LE_0];
        ALL_TAC] THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `x IN group_carrier(general_linear_group(infinite_adele_ring
          l):(((B->complex)->complex)^2^2)group)`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun t -> ASM_SIMP_TAC[GROUP_MUL; GROUP_INV;
        MATCH_MP GROUP_HOMOMORPHISM_MUL t; MATCH_MP GROUP_HOMOMORPHISM_INV t])
            THEN
      REWRITE_TAC[PRODUCT_GROUP; RESTRICTION; IN_NUMSEG; LE_0] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `pushforward_measure (\t.
       (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) t 0)
           (group_carrier(general_linear_group(infinite_adele_ring k)))
      (pushforward_measure
        (\t. group_mul (general_linear_group(infinite_adele_ring l)) (group_inv
            (general_linear_group(infinite_adele_ring l)) y) (group_mul
                (general_linear_group(infinite_adele_ring l)) t y))
        (group_carrier(general_linear_group(infinite_adele_ring l))) nu2)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `x IN group_carrier(general_linear_group(infinite_adele_ring
          l):(((B->complex)->complex)^2^2)group)`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[GROUP_MUL;
          GROUP_INV];
      REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "cp" SUBST1_TAC THEN
  MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x IN group_carrier(general_linear_group(infinite_adele_ring
        k):(((A->complex)->complex)^2^2)group)`
    ASSUME_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]];
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x IN group_carrier(general_linear_group(infinite_adele_ring
        k):(((A->complex)->complex)^2^2)group)`
    ASSUME_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]]]);;

(* component j of the norm of the cyclic shift action on a
   product group is the ordered product t j * t (j+1) * ... (indices mod n+2).
       *)
let SPM_SHIFT_NORM_COMPONENT = prove
 (`!(G:A group) (n:num) (m:num) (t:num->A) (j:num).
     j <= SUC n
     ==> sigma_norm_pow (product_group (0..SUC n) (\i. G))
           (\x. RESTRICTION (0..SUC n) (\i. x((i + 1) MOD (n + 2)))) m t j =
         ITLIST (group_mul G) (list_of_seq (\i. t((j + i) MOD (n + 2))) m)
           (group_id G)`,
  GEN_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN `!x:num. x MOD (n + 2) <= SUC n` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(ARITH_RULE `x < n + 2 ==> x <= SUC n`) THEN
    REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[sigma_norm_pow; PRODUCT_GROUP; LIST_OF_SEQ; ITLIST] THEN
    SIMP_TAC[RESTRICTION; IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[sigma_norm_pow; PRODUCT_GROUP; LIST_OF_SEQ; ITLIST] THEN
  ASM_SIMP_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN
  ASM_SIMP_TAC[ADD_CLAUSES; MOD_LT; ARITH_RULE `j <= SUC n ==> j < n + 2`] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `i:num` THEN
      AP_TERM_TAC THEN
  SMT_TAC[MOD_ADD_MOD; MOD_MOD_REFL; ARITH_RULE `j + SUC i = (j + 1) + i`]);;

(* the regular semisimple c of the matching condition is the  *)
(* conjugate (th y 0)^-1 (delta 0 ... delta (n+1)) (th y 0) of the ordered    *)
(* product of the components delta = th d (the fibre theorem's gam).          *)
let SPM_ARCH_NORM_GAMMA =
  let hv s = check (fun t -> try fst(dest_var(lhs(concl t))) = s
                             with Failure _ -> false) in
  prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2)
        (jm:((A->complex)->complex)^2^2->((B->complex)->complex)^2^2)
            (sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2)
    (c:((A->complex)->complex)^2^2) (d:((B->complex)->complex)^2^2)
    (y:((B->complex)->complex)^2^2).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     th = (\m. RESTRICTION (0..SUC n)
                 (\j. ring_matrix_map
                        (\z. RESTRICTION (complex_embeddings k)
                               (\f. z (RESTRICTION (ring_carrier l)
                (\x. iota (group_pow (galois_group(k,l) h)
                sg j x) f)))) m)) /\ jm = ring_matrix_map
            (\a. RESTRICTION (complex_embeddings l)
                   (\e. a (RESTRICTION (ring_carrier k) (e o h)))) /\ sm =
                       ring_matrix_map
            (\z. RESTRICTION (complex_embeddings l)
                   (\e. z (RESTRICTION (ring_carrier l) (e o sg)))) /\
     c IN group_carrier (general_linear_group(infinite_adele_ring k)) /\ d IN
         group_carrier (general_linear_group(infinite_adele_ring l)) /\
     y IN group_carrier (general_linear_group(infinite_adele_ring l)) /\
     jm c = group_mul (general_linear_group(infinite_adele_ring l)) (group_inv
         (general_linear_group(infinite_adele_ring l)) y)
              (group_mul (general_linear_group(infinite_adele_ring l))
                 (sigma_norm_pow (general_linear_group(infinite_adele_ring l))
                     sm (extension_degree(k,l) h) d) y)
     ==> c = group_mul (general_linear_group(infinite_adele_ring k))
               (group_mul (general_linear_group(infinite_adele_ring k))
                   (group_inv (general_linear_group(infinite_adele_ring k)) (th
                       y 0))
                  (ITLIST (group_mul (general_linear_group(infinite_adele_ring
                      k))) (list_of_seq (th d) (n + 2))
                     (group_id (general_linear_group(infinite_adele_ring k)))))
               (th y 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun t -> is_eq(concl t) &&
    (try fst(dest_var(rator(lhs(concl t)))) = "jm" with Failure _ -> false)))
        THEN
  SUBGOAL_THEN `!x:num. x MOD (n + 2) <= SUC n` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(ARITH_RULE `x < n + 2 ==> x <= SUC n`) THEN
    REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `group_isomorphism ((general_linear_group(infinite_adele_ring
      l)), product_group (0..SUC n) (\j.
          (general_linear_group(infinite_adele_ring k))))
                  (th:((B->complex)->complex)^2^2->num->((A->complex)->
                      complex)^2^2)` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SPM_THETA_GL_ISO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC)) o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  SUBGOAL_THEN
      `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) (jm
          c) 0 = c` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_matrix (infinite_adele_ring k)
                    (c:((A->complex)->complex)^2^2)` ASSUME_TAC THENL
     [UNDISCH_TAC `(c:((A->complex)->complex)^2^2) IN group_carrier
         (general_linear_group(infinite_adele_ring k))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
                   `c:((A->complex)->complex)^2^2`] SPM_THETA_GL_DIAG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `0`) THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. m IN group_carrier
      (general_linear_group(infinite_adele_ring l)) ==>
          (sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2) m IN
              group_carrier (general_linear_group(infinite_adele_ring l))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `infinite_adele_ring(l:B ring)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SPM_SIGMA_ADELE_HOM THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. m IN group_carrier
      (general_linear_group(infinite_adele_ring l))
                    ==>
                        (th:((B->complex)->complex)^2^2->num->((A->complex)->
                            complex)^2^2)
                ((sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2)
                    m) =
                        RESTRICTION (0..SUC n) (\i. th m ((i + 1) MOD (n + 2)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
                   `m:((B->complex)->complex)^2^2`] SPM_THETA_GL_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_NUMSEG; LE_0] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o hv "th") THEN FIRST_X_ASSUM(K ALL_TAC o hv "jm")
      THEN
  FIRST_X_ASSUM(K ALL_TAC o hv "sm") THEN
  SUBGOAL_THEN `!x. x IN group_carrier
      (general_linear_group(infinite_adele_ring l))
                    ==> !j. j <= SUC n ==>
                        (th:((B->complex)->complex)^2^2->num->((A->complex)->
                            complex)^2^2) x j IN group_carrier
                                (general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
        `(th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2) x
            IN IMAGE th (group_carrier
                (general_linear_group(infinite_adele_ring l)))` MP_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[PRODUCT_GROUP; cartesian_product; IN_ELIM_THM; IN_NUMSEG]
        THEN
    MESON_TAC[LE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `sigma_norm_pow (general_linear_group(infinite_adele_ring l))
      (sm:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2) (n + 2) d
          IN group_carrier (general_linear_group(infinite_adele_ring l))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o C AP_THM `0` o AP_TERM
      `th:((B->complex)->complex)^2^2->num->((A->complex)->complex)^2^2`) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[PRODUCT_GROUP; RESTRICTION; IN_NUMSEG; LE_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; LE_0] THEN
  MP_TAC(ISPECL [`(general_linear_group(infinite_adele_ring(l:B
      ring))):(((B->complex)->complex)^2^2)group`;
                 `product_group (0..SUC n) (\j:num.
                     (general_linear_group(infinite_adele_ring(k:A
                         ring))):(((A->complex)->complex)^2^2)group)`;
                 `th:((B->complex)->complex)^2^2->num->((A->complex)->
                     complex)^2^2`;
                         `sm:((B->complex)->complex)^2^2->((B->complex)->
                             complex)^2^2`;
                 `(\x. RESTRICTION (0..SUC n) (\i. x((i + 1) MOD (n + 2)))):
                  (num->((A->complex)->complex)^2^2)->
                  (num->((A->complex)->complex)^2^2)`;
                 `n + 2`; `d:((B->complex)->complex)^2^2`]
         SIGMA_NORM_POW_HOM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[SPM_SHIFT_NORM_COMPONENT; LE_0] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[LIST_EQ; LENGTH_LIST_OF_SEQ] THEN
  SIMP_TAC[EL_LIST_OF_SEQ; ADD_CLAUSES; MOD_LT]);;

(* a Haar measure on the centralizer of c lives on the set of *)
(* elements commuting with c (the fibre theorem's carrier of tZ).            *)
let SPM_HAAR_CENTRALIZER_CARRIER = prove
 (`!(G:A group) (top:A topology) (c:A) (nu:A measure_space).
     c IN group_carrier G /\
     haar_measure (subgroup_generated G (group_centralizer G {c}))
       (subtopology top (group_centralizer G {c})) nu
     ==> measure_carrier nu =
         {s | s IN group_carrier G /\ group_mul G s c = group_mul G c s}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[haar_measure; radon_measure; topological_group] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_GROUP_CENTRALIZER] THEN
  REWRITE_TAC[group_centralizer; IN_SING; EXTENSION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

(* the index J g (the j <= SUC n with g = e_j(g o h)) and the *)
(* restriction R g = g o h of an embedding g of l: the hypothesis of         *)
(* SPM_PSI_LIN for the explicit inverse of Theta.                            *)
let SPM_PSI_INDEX = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n.
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h))
     ==> !g. g IN complex_embeddings l
             ==> (@j. j <= SUC n /\
                      g = RESTRICTION (ring_carrier l)
                            (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                                 (RESTRICTION (ring_carrier k) (g o h))))
                 <= SUC n /\
                 RESTRICTION (ring_carrier k) (g o h) IN complex_embeddings k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `g:B->complex` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
                 `g:B->complex`] SPM_EMB_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> REWRITE_TAC[CONJUNCT1(SELECT_RULE th)])) THEN
  ASM_REWRITE_TAC[]);;

let SPM_PSI_THETA_MATRIX = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (m:((B->complex)->complex)^2^2).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     ring_matrix (infinite_adele_ring l) m
     ==> (\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                h)))):((B->complex)->complex)^2^2) ((\m. RESTRICTION (0..SUC n)
                 (\j. ring_matrix_map
                        (\z. RESTRICTION (complex_embeddings k)
                               (\f. z (RESTRICTION (ring_carrier l)
                (\x. iota (group_pow (galois_group(k,l) h)
                                                     sg j x) f)))) m)) m) = m`,
  let rl = prove
   (`!n (f:num->C) j. j <= SUC n ==> RESTRICTION (0..SUC n) f j = f j`,
    SIMP_TAC[RESTRICTION; IN_NUMSEG; LE_0]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
    `(m:((B->complex)->complex)^2^2)$i$i'`] SPM_THETA_LEFT_INV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[ring_matrix]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:B->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`] SPM_PSI_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `g:B->complex`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[rl; RING_MATRIX_MAP_COMPONENT]);;

let SPM_THETA_PSI_TUPLE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (iota:B->(A->complex)->complex) sg n
    (t:num->((A->complex)->complex)^2^2).
     number_field k /\ number_field l /\
     finite_extension(k,l) h /\ galois_extension(k,l) h /\
     extension_degree(k,l) h = n + 2 /\ prime(n + 2) /\
     ring_homomorphism(k,l) h /\ arch_algebra_embedding (k,l) h iota /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     t IN group_carrier(product_group (0..SUC n) (\j.
         (general_linear_group(infinite_adele_ring k))))
     ==> (\m. RESTRICTION (0..SUC n)
                 (\j. ring_matrix_map
                        (\z. RESTRICTION (complex_embeddings k)
                               (\f. z (RESTRICTION (ring_carrier l)
                (\x. iota (group_pow (galois_group(k,l) h)
                sg j x) f)))) m)) ((\t:num->((A->complex)->complex)^2^2.
        (lambda i i'. RESTRICTION (complex_embeddings l)
           (\g. ((t (@j. j <= SUC n /\
              g = RESTRICTION (ring_carrier l)
                    (\x. iota (group_pow (galois_group(k,l) h) sg j x)
                         (RESTRICTION (ring_carrier k) (g o h)))))$i$i')
                             (RESTRICTION (ring_carrier k) (g o
                                 h)))):((B->complex)->complex)^2^2) t) = t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`] SPM_THETA_GL_ISO)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o REWRITE_RULE[group_epimorphism] o
    MATCH_MP GROUP_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `t:num->((A->complex)->complex)^2^2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:((B->complex)->complex)^2^2`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `iota:B->(A->complex)->complex`; `sg:B->B`; `n:num`;
    `m:((B->complex)->complex)^2^2`] SPM_PSI_THETA_MATRIX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(m:((B->complex)->complex)^2^2) IN
      group_carrier(general_linear_group(infinite_adele_ring l))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    BETA_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]);;
