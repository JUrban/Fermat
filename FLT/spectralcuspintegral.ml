(* ========================================================================= *)
(* Cuspidal spectrum: integrals of right translates over compact subgroups,  *)
(* right translation by det-norm-one elements and a norm bound for right     *)
(* convolution by a compactly supported continuous function.                 *)
(* General measure, Haar and adelic GL2 lemmas used by these statements are  *)
(* top-level theorems here.                                                  *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: the             *)
(* interface is saved right after the needs block, the real priority is      *)
(* pinned, and the saved interface is restored at the end.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 51 of the 95 theorems of this file are kept.  *)

needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Multivariate/complexes.ml";;
needs "FLT/archmaxcompact.ml";;
needs "FLT/spectralcuspadj.ml";;

let spectralcuspintegral_saved_interface = !the_interface;;
prioritize_real();;

let GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS = prove
 (`!(k:A ring) (alpha:real) (beta:real) s.
     number_field k /\ is_slab_fundamental_domain k alpha beta s
     ==> IMAGE (ring_matrix_map (adele_map k))
           (group_carrier(general_linear_group k:(A^2^2)group))
         subgroup_of general_linear_group(adele_ring k) /\
         COUNTABLE (IMAGE (ring_matrix_map (adele_map k))
           (group_carrier(general_linear_group k:(A^2^2)group))) /\
         left_invariant_measure (general_linear_group(adele_ring k))
           (@m:((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                measure_space.
              haar_measure (general_linear_group(adele_ring k))
                  (general_linear_topology (adele_ring k) (adele_topology k))
                  m) /\
         det_norm_slab k alpha beta IN measure_sets
           (@m:((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                measure_space.
              haar_measure (general_linear_group(adele_ring k))
                  (general_linear_topology (adele_ring k) (adele_topology k))
                  m) /\
         fundamental_domain
           (IMAGE (ring_matrix_map (adele_map k))
              (group_carrier(general_linear_group k:(A^2^2)group)))
           (group_mul (general_linear_group(adele_ring k)))
           (restrict_measure
             (@m:((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                measure_space.
              haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) m)
             (det_norm_slab k alpha beta)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_slab_fundamental_domain] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `haar_measure (general_linear_group(adele_ring k))
      (general_linear_topology (adele_ring k) (adele_topology k))
      (@m:((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
             measure_space.
           haar_measure (general_linear_group(adele_ring (k:A ring)))
             (general_linear_topology (adele_ring k) (adele_topology k)) m)`
  ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(GEN_ALL SUBGROUP_OF_HOMOMORPHIC_IMAGE) THEN
    EXISTS_TAC `general_linear_group k:(A^2^2)group` THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism];
    MATCH_MP_TAC COUNTABLE_IMAGE THEN MATCH_MP_TAC
        COUNTABLE_GL2_NUMBER_FIELD THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[haar_measure];
    MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `group_mul (general_linear_group(adele_ring (k:A ring)):
        ((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) =
      (\a g. ring_matrix_mul (adele_ring k) a g)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; ETA_AX]]);;

let MEASURE_REAL_INTEGRAL_PROD_KERNEL_NORM_BOUND = prove
   (`!(m1:A measure_space) (m2:B measure_space) (kf:A#B->complex) (c:A->real).
       sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
       measure_measurable (prod_measure m1 m2) kf /\
       (!a. a IN measure_carrier m1
            ==> measure_real_integrable m2 (\b. norm(kf(a,b))) /\
                measure_real_integral m2 (\b. norm(kf(a,b))) <= c a) /\
       measure_real_integrable m1 c
       ==> measure_integrable (prod_measure m1 m2) kf /\
           measure_integral m1 (\a. measure_integral m2 (\b. kf(a,b))) =
           measure_integral m2 (\b. measure_integral m1 (\a. kf(a,b)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_measurable (prod_measure (m1:A measure_space)
        (m2:B measure_space)) (lift o (\z. norm((kf:A#B->complex) z)))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `lift o (\z. norm((kf:A#B->complex) z)) =
                    (lift o norm) o kf` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable (prod_measure (m1:A measure_space)
        (m2:B measure_space)) (\z. norm((kf:A#B->complex) z))` ASSUME_TAC THENL
     [MATCH_MP_TAC PROD_TONELLI THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRABLE_POS_MONO]
         `!m (f:A->real) g. measure_measurable m (lift o f) /\
            measure_real_integrable m g /\
            (!x. x IN measure_carrier m ==> &0 <= f x /\ f x <= g x)
            ==> measure_real_integrable m f`) THEN
        EXISTS_TAC `c:A->real` THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
             `\z. norm((kf:A#B->complex) z)`]
                 PROD_SECTION_INTEGRAL_MEASURABLE) THEN
          ASM_REWRITE_TAC[NORM_POS_LE] THEN SIMP_TAC[];
          REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN
          ASM_SIMP_TAC[NORM_POS_LE]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_integrable (prod_measure (m1:A measure_space)
        (m2:B measure_space)) (kf:A#B->complex)` ASSUME_TAC THENL
     [REWRITE_TAC[measure_integrable] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_COMPONENT_NORM THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `lift o (\x. (kf:A#B->complex) x$i) =
                    (\z:complex. lift(z$i)) o kf` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_LIFT_COMPONENT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `kf:A#B->complex`] PROD_FUBINI_VECTOR) THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `kf:A#B->complex`] PROD_FUBINI_VECTOR_SWAP) THEN
    ASM_SIMP_TAC[]);;

let CONTINUOUS_MAP_PARAMETRIC_INTEGRAL_COMPACT_CARRIER =
  let ebound_l = prove
   (`!r b. &0 < r
           ==> &0 < r / (&2 * (abs b + &1)) /\
               &2 * (r / (&2 * (abs b + &1))) * b < r`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < &2 * (abs (b:real) + &1)` ASSUME_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
    SUBGOAL_THEN `&2 * (r / (&2 * (abs b + &1))) * b = (r * b) / (abs b + &1)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < &2 * (abs (b:real) + &1)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH `&0 < abs (b:real) + &1`] THEN
    ASM_SIMP_TAC[REAL_LT_LMUL_EQ] THEN REAL_ARITH_TAC) in prove
 (`!(top:A topology) (top':B topology) (m:B measure_space) (f:A#B->complex)
    (k:B->bool).
     compact_in top' k /\ measure_carrier m SUBSET k /\
     measure_carrier m IN measure_finite m /\
     (!u. open_in top' u
          ==> {x | x IN measure_carrier m /\ x IN u} IN measure_sets m) /\
     continuous_map (prod_topology top top',euclidean) f
     ==> continuous_map (top,euclidean)
           (\x. measure_integral m (\y. f(x,y)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!g:B->complex. continuous_map (top',euclidean) g
                   ==> measure_integrable m g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_INTEGRABLE_CONTINUOUS_MAP_COMPACT
    THEN MAP_EVERY EXISTS_TAC [`top':B topology`; `k:B->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN topspace top
          ==> continuous_map (top',euclidean) (\y:B. (f:A#B->complex)(x,y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\y:B. (f:A#B->complex)(x,y)) = f o (\y. (x,y))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:A topology) (top':B topology)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_CONST;
                    CONTINUOUS_MAP_ID; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC] THEN
  REWRITE_TAC[MTOPOLOGY_EUCLIDEAN_METRIC; IN_MBALL; EUCLIDEAN_METRIC; IN_UNIV]
  THEN X_GEN_TAC `x0:A` THEN DISCH_TAC THEN X_GEN_TAC `r:real` THEN
  DISCH_TAC THEN
  ABBREV_TAC `b = measure_value (m:B measure_space) (measure_carrier m)` THEN
  SUBGOAL_THEN `?e. &0 < e /\ &2 * e * (b:real) < r` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `r / (&2 * (abs b + &1))` THEN ASM_SIMP_TAC[ebound_l];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`top:A topology`; `top':B topology`; `x0:A`; `k:B->bool`;
    `{z | z IN topspace(prod_topology (top:A topology) (top':B topology)) /\
          (\z. (f:A#B->complex) z - f(x0,SND z)) z IN ball(vec 0,e)}`]
   TUBE_LEMMA_RIGHT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `euclidean:(complex)topology` THEN
      REWRITE_TAC[GSYM OPEN_IN; OPEN_BALL] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(\z:A#B. (f:A#B->complex)(x0,SND z)) =
                    f o (\z. (x0,SND z))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (top:A topology) (top':B topology)` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_CONST;
                      CONTINUOUS_MAP_SND; ETA_AX; TOPSPACE_PROD_TOPOLOGY;
                      CROSS_EQ_EMPTY] THEN
      REWRITE_TAC[CONTINUOUS_MAP_SND; GSYM ETA_AX];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_CROSS; IN_SING; IN_ELIM_THM;
                  TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_SUB_REFL; CENTRE_IN_BALL]
      THEN ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_CROSS; IN_ELIM_THM; IN_BALL_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A->bool` (X_CHOOSE_THEN `v:B->bool`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `u:A->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN topspace top` ASSUME_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[dist] THEN
  MP_TAC(ISPECL [`m:B measure_space`; `\y:B. (f:A#B->complex)(x0,y)`;
                 `\y:B. (f:A#B->complex)(x,y)`] MEASURE_INTEGRAL_SUB) THEN
  ASM_SIMP_TAC[ETA_AX] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&2 * (e:real) * b` THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "b" THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_NORM_BOUND THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
  MATCH_MP_TAC REAL_LT_IMP_LE THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:B`]) THEN
  ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
  ASM_SMT_TAC[SUBSET; COMPACT_IN_SUBSET_TOPSPACE]);;

let TOPOLOGICAL_GROUP_GL2_ADELE_RING = prove
 (`!k:A ring. number_field k
       ==> topological_group
            (general_linear_group (adele_ring k):((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
            (general_linear_topology (adele_ring k) (adele_topology k))`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD) THEN
  REWRITE_TAC[haar_measure] THEN MESON_TAC[]);;

let MEASURE_INTEGRABLE_PROD_COMPACT_CONTINUOUS = prove
 (`!(t1:A topology) (t2:B topology) m1 m2 k1 k2 (h:A#B->complex).
     second_countable t1 /\ second_countable t2 /\
     compact_in t1 k1 /\ measure_carrier m1 SUBSET k1 /\
     measure_carrier m1 SUBSET topspace t1 /\
     measure_carrier m1 IN measure_finite m1 /\
     (!u. open_in (subtopology t1 (measure_carrier m1)) u
          ==> u IN measure_sets m1) /\
     compact_in t2 k2 /\ measure_carrier m2 SUBSET k2 /\
     measure_carrier m2 SUBSET topspace t2 /\
     measure_carrier m2 IN measure_finite m2 /\
     (!u. open_in (subtopology t2 (measure_carrier m2)) u
          ==> u IN measure_sets m2) /\
     continuous_map (prod_topology t1 t2,euclidean) h
     ==> measure_integrable (prod_measure m1 m2) h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `sigma_finite_measure (m1:A measure_space) /\
                sigma_finite_measure (m2:B measure_space)` STRIP_ASSUME_TAC
  THENL
   [REWRITE_TAC[sigma_finite_measure] THEN CONJ_TAC THENL
     [EXISTS_TAC `{measure_carrier(m1:A measure_space)}`;
      EXISTS_TAC `{measure_carrier(m2:B measure_space)}`] THEN
    ASM_REWRITE_TAC[COUNTABLE_SING; SING_SUBSET; UNIONS_1];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_CONTINUOUS_MAP_COMPACT THEN
  MAP_EVERY EXISTS_TAC [`prod_topology (t1:A topology) (t2:B topology)`;
                        `(k1:A->bool) CROSS (k2:B->bool)`] THEN
  ASM_REWRITE_TAC[COMPACT_IN_CROSS; PROD_MEASURE_CARRIER] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBSET_CROSS];
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `measure_carrier(m1:A measure_space)`;
                   `measure_carrier(m2:B measure_space)`]
      PROD_MEASURE_RECTANGLE) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `u:A#B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
    MAP_EVERY EXISTS_TAC
     [`subtopology (t1:A topology) (measure_carrier m1)`;
      `subtopology (t2:B topology) (measure_carrier m2)`] THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; TOPSPACE_SUBTOPOLOGY;
                 SET_RULE `(s:C->bool) SUBSET t ==> t INTER s = s`] THEN
    MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    REWRITE_TAC[PROD_TOPOLOGY_SUBTOPOLOGY; SUBTOPOLOGY_SUBTOPOLOGY;
                OPEN_IN_SUBTOPOLOGY] THEN
    EXISTS_TAC `u:A#B->bool` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; FORALL_PAIR_THM;
                IN_CROSS] THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN ASM_SMT_TAC[SUBSET]]);;

let RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP = prove
 (`!(r:A ring) x.
        x IN ring_carrier r
        ==> ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r) IN
            group_carrier(general_linear_group r)`,
  SIMP_TAC[IN_GENERAL_LINEAR_GROUP; RING_MATRIX_MAT2; RING_MATRIX_DET_MAT2;
           RING_0; RING_1; RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO;
           RING_UNIT_1]);;

let CONTINUOUS_MAP_ADELE_UNIPOTENT_GL2 = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map
             (adele_topology k,
              general_linear_topology (adele_ring k) (adele_topology k))
             (\x. ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                            (ring_1(adele_ring k)))`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
               TOPSPACE_ADELE_TOPOLOGY;
                   RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\x. (ring_mat2 (ring_1(adele_ring k))
                      (ring_neg (adele_ring k) x) (ring_0(adele_ring k))
                      (ring_1(adele_ring (k:A ring))))$i$j` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; RING_MATRIX_INV_MAT2_DET_1;
                   RING_0; RING_1; RING_MUL_LID; RING_MUL_RZERO;
                   RING_SUB_RZERO; RING_NEG_0];
      ALL_TAC]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_2]) THEN
  (SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC]) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID;
               TOPSPACE_ADELE_TOPOLOGY; RING_0; RING_1;
               CONTINUOUS_MAP_RING_NEG; TOPOLOGICAL_RING_ADELE_RING]);;

let INFINITE_ADELE_BOX_NORM_BOUND = prove
   (`!(k:A ring) (w:num->A) (z:(A->complex)->complex) (g:A->complex).
       z IN infinite_adele_box k w /\ g IN complex_embeddings k
       ==> norm(z g) <=
           sum {i | i < extension_degree (subfield_generated k {},k)
               I}
               (\i. norm(g(w i)))`,
    REWRITE_TAC[infinite_adele_box; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC VSUM_NORM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; COMPLEX_NORM_MUL;
                COMPLEX_NORM_CX] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC);;

let ADELIC_BOX_COMPACT_SUBSET = prove
   (`!(k:A ring) (w:num->A).
       number_field k
       ==> ?K. compact_in (adele_topology k) K /\ adelic_box k w SUBSET K`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `R = sum (complex_embeddings (k:A ring))
       (\g. sum {i | i < extension_degree (subfield_generated k {},k)
           I}
                (\i. norm((g:A->complex)((w:num->A) i))))` THEN
    EXISTS_TAC
     `{z | z IN ring_carrier(infinite_adele_ring (k:A ring)) /\
           !g. g IN complex_embeddings k ==> norm(z g) <= (R:real)} CROSS
      integral_finite_adeles(ring_of_integers (k:A ring))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[adele_topology; COMPACT_IN_CROSS] THEN
      REPEAT DISJ2_TAC THEN REWRITE_TAC[COMPACT_IN_INFINITE_ADELE_BOX] THEN
      MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
                   RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
      ALL_TAC] THEN
    REWRITE_TAC[adelic_box; SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                FST; SND] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [infinite_adele_box])
         THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      EXPAND_TAC "R" THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum {i | i < extension_degree (subfield_generated (k:A ring)
                                         {},k) I}
            (\i. norm((g:A->complex)((w:num->A) i)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC INFINITE_ADELE_BOX_NORM_BOUND THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`{g:A->complex}`; `complex_embeddings (k:A ring)`;
          `\g:A->complex.
             sum {i | i < extension_degree (subfield_generated (k:A ring)
                                              {},k) I}
                 (\i. norm(g((w:num->A) i)))`] SUM_SUBSET_SIMPLE) THEN
        ASM_SIMP_TAC[SUM_SING; FINITE_COMPLEX_EMBEDDINGS; SING_SUBSET;
                     EMPTY_SUBSET;
                     SUM_POS_LE; FINITE_NUMSEG_LT; NORM_POS_LE]]]);;

let ADELIC_BOX_HAAR_MEASURE_POS = prove
   (`!(k:A ring) (w:num->A)
      (m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space).
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w
                      /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m
       ==> &0 < measure_value m (adelic_box k w)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!m':(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space.
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m'
        ==> adelic_box (k:A ring) w IN measure_sets m'`
    ASSUME_TAC THENL
     [REWRITE_TAC[haar_measure; radon_measure] THEN
      ASM_SMT_TAC[BOREL_IN_ADELIC_BOX];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:num->A`]
      ADELIC_BOX_HAAR_MEASURE_NORMALIZED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `m0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`;
     `m0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space`;
     `m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space`]
      ADELE_RING_HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `adelic_box (k:A ring) w`) THEN
    ASM_SIMP_TAC[REAL_MUL_RID]);;

let ADELIC_BOX_HAAR_MEASURE_FINITE = prove
 (`!(k:A ring) (w:num->A)
    (ha:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)) measure_space) nu.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) ha /\
     nu = measure_scale (inv(measure_value ha (adelic_box k w)))
            (restrict_measure ha (adelic_box k w))
     ==> measure_carrier nu = adelic_box k w /\
         adelic_box k w SUBSET topspace(adele_topology k) /\
         (!u. open_in (adele_topology k) u
              ==> adelic_box k w INTER u IN measure_sets nu) /\
         adelic_box k w IN measure_finite nu /\
         sigma_finite_measure nu /\
         ?K. compact_in (adele_topology k) K /\ adelic_box k w SUBSET K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:num->A`] ADELIC_BOX_COMPACT_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `K:((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < measure_value ha (adelic_box (k:A ring) w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ADELIC_BOX_HAAR_MEASURE_POS THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN `adelic_box (k:A ring) w IN measure_sets ha` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN
      MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `adelic_box (k:A ring) w IN measure_finite ha` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC
     `K:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[sigma_finite_measure] THEN
  ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; REAL_LT_INV; RESTRICT_MEASURE] THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL; INTER_SUBSET] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY] THEN
    REWRITE_TAC[adelic_box; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    X_GEN_TAC `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
    EXISTS_TAC `{adelic_box (k:A ring) w}` THEN
    ASM_REWRITE_TAC[COUNTABLE_SING; UNIONS_1; SING_SUBSET; EMPTY_SUBSET;
                    IN_ELIM_THM;
                    SUBSET_REFL];
    ASM_SMT_TAC[]]);;

let FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_INVARIANT_EQ = prove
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
    [ASM_SMT_TAC[]; ASM_REWRITE_TAC[measure_real_integral]]);;

let FUNDAMENTAL_DOMAIN_INTEGRAL_INVARIANT_EQ = prove
 (`!(H:B group) (act:B->A->A) (m:A measure_space) s t (f:A->complex).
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
   `!i. 1 <= i /\ i <= 2
        ==> measure_measurable m (lift o (\x. (f:A->complex) x$i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    UNDISCH_TAC `measure_measurable m (f:A->complex)` THEN
    REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1; DIMINDEX_2;
                o_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `j:num` THEN X_GEN_TAC `r:real` THEN
    STRIP_TAC THEN SUBGOAL_THEN `j = 1` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[LIFT_COMPONENT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 2
        ==> (measure_real_integrable (restrict_measure m s)
               (\x. (f:A->complex) x$i) <=>
             measure_real_integrable (restrict_measure m t) (\x. f x$i)) /\
            measure_real_integral (restrict_measure m s) (\x. f x$i) =
            measure_real_integral (restrict_measure m t) (\x. f x$i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN MATCH_MP_TAC
       FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_INVARIANT_EQ THEN
    MAP_EVERY EXISTS_TAC [`H:B group`; `act:B->A->A`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable (restrict_measure m s) (f:A->complex) <=>
    measure_integrable (restrict_measure m t) f`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_integral] THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN
  ASM_SMT_TAC[]);;

let LEFT_INVARIANT_RESTRICT_REAL_INTEGRAL_TRANSLATE = prove
   (`!(G:A group) (m:A measure_space) (a:A) (s:A->bool) (t:A->bool)
      (f:A->real).
       left_invariant_measure G m /\ a IN group_carrier G /\
       s IN measure_sets m /\ t IN measure_sets m /\
       (!x. x IN group_carrier G ==> (group_mul G a x IN s <=> x IN t))
       ==> (measure_real_integrable (restrict_measure m t)
              (\x. f(group_mul G a x)) <=>
            measure_real_integrable (restrict_measure m s) f) /\
           measure_real_integral (restrict_measure m t)
              (\x. f(group_mul G a x)) =
           measure_real_integral (restrict_measure m s) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                   `\x:A. if x IN s then (f:A->real) x else &0`]
      LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
      `\x:A. if group_mul G a x IN s then (f:A->real)(group_mul G a x)
             else &0`;
      `\x:A. if x IN t then (f:A->real)(group_mul G a x) else &0`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [left_invariant_measure]) THEN
      ASM_SIMP_TAC[];
      SMT_TAC[]]);;

let LEFT_INVARIANT_RESTRICT_INTEGRAL_TRANSLATE = prove
 (`!(G:A group) (m:A measure_space) (a:A) (s:A->bool) (t:A->bool)
    (f:A->complex).
     left_invariant_measure G m /\ a IN group_carrier G /\
     s IN measure_sets m /\ t IN measure_sets m /\
     (!x. x IN group_carrier G ==> (group_mul G a x IN s <=> x IN t))
     ==> (measure_integrable (restrict_measure m t)
            (\x. f(group_mul G a x)) <=>
          measure_integrable (restrict_measure m s) f) /\
         measure_integral (restrict_measure m t)
            (\x. f(group_mul G a x)) =
         measure_integral (restrict_measure m s) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 2
        ==> (measure_real_integrable (restrict_measure m t)
               (\x. (f:A->complex)(group_mul G a x)$i) <=>
             measure_real_integrable (restrict_measure m s) (\x. f x$i)) /\
            measure_real_integral (restrict_measure m t)
               (\x. f(group_mul G a x)$i) =
            measure_real_integral (restrict_measure m s) (\x. f x$i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`; `s:A->bool`;
                   `t:A->bool`; `\x:A. (f:A->complex) x$i`]
                       LEFT_INVARIANT_RESTRICT_REAL_INTEGRAL_TRANSLATE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable (restrict_measure m t)
      (\x. (f:A->complex)(group_mul G a x)) <=>
    measure_integrable (restrict_measure m s) f`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_integral] THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN
  ASM_SMT_TAC[]);;

let FUNDAMENTAL_DOMAIN_PUSHFORWARD_TRANSFER = prove
   (`!(h:B->bool) (act:B->A->A) (m:A measure_space) (n:A measure_space)
      (p:A->A) (s:A->bool).
       fundamental_domain h act m s /\
       (!x. x IN measure_carrier n ==> p x IN measure_carrier m) /\
       pushforward_measure p (measure_carrier m) n = m /\
       (!z x. z IN h /\ x IN measure_carrier n
              ==> act z x IN measure_carrier n /\ p(act z x) = act z (p x))
       ==> fundamental_domain h act n {x | x IN measure_carrier n /\ p x IN s}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:A->A`; `measure_carrier(m:A measure_space)`;
                   `n:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `fundamental_domain (h:B->bool) (act:B->A->A) m s` THEN
    REWRITE_TAC[fundamental_domain] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`p:A->A`; `measure_carrier(m:A measure_space)`;
                     `n:A measure_space`;
                     `\x:A. ?z:B. z IN h /\ (act:B->A->A) z x IN s`]
        MEASURE_AE_PUSHFORWARD) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[measure_ae; IN_ELIM_THM] THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
      DISCH_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`z:B`; `w:B`] THEN STRIP_TAC THEN
      MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
      EXISTS_TAC `{x:A | x IN measure_carrier n /\
                         p x IN IMAGE ((act:B->A->A) z) s INTER
                                IMAGE (act w) s}` THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL [`z:B`; `w:B`]) THEN
        ASM_REWRITE_TAC[measure_null; IN_ELIM_THM] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o check (is_cond o lhs o concl)) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
        ASM_SMT_TAC[]]]);;

let PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE = prove
   (`!(m:A measure_space) (n:B measure_space) (p:A->B) (s:B->bool).
       (!x. x IN measure_carrier m ==> p x IN measure_carrier n) /\
       pushforward_measure p (measure_carrier n) m = n /\
       s IN measure_sets n
       ==> pushforward_measure p s
             (restrict_measure m {x | x IN measure_carrier m /\ p x IN s}) =
           restrict_measure n s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:A->B`; `measure_carrier(n:B measure_space)`;
                   `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `s SUBSET measure_carrier(n:B measure_space) /\
      {x | x IN measure_carrier m /\ (p:A->B) x IN s} IN measure_sets m`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(s:B->bool) IN measure_sets n` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
       `{x | x IN measure_carrier m /\ (p:A->B) x IN s}`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:A->B`; `s:B->bool`;
       `restrict_measure m {x | x IN measure_carrier m /\ (p:A->B) x IN s}`]
       PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [SIMP_TAC[IN_ELIM_THM]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`n:B measure_space`; `s:B->bool`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_SPACE_EQ THEN REWRITE_TAC[EXTENSION] THEN
    CONJ_TAC THENL
     [ALL_TAC; CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[FUN_EQ_THM]]] THEN
    X_GEN_TAC `t:B->bool` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(t:B->bool) SUBSET s` THEN ASM_REWRITE_TAC[] THEN
    (SUBGOAL_THEN
     `t SUBSET measure_carrier(n:B measure_space) /\
      {x | (x IN measure_carrier m /\ (p:A->B) x IN s) /\ p x IN t} =
      {x | x IN measure_carrier m /\ p x IN t} /\
      {x | x IN measure_carrier m /\ (p:A->B) x IN t} SUBSET
      {x | x IN measure_carrier m /\ p x IN s}`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]]));;

let MEASURE_SETS_PUSHFORWARD_PREIMAGE = prove
   (`!(m:A measure_space) (n:B measure_space) (p:A->B) (s:B->bool).
       (!x. x IN measure_carrier m ==> p x IN measure_carrier n) /\
       pushforward_measure p (measure_carrier n) m = n /\
       s IN measure_sets n
       ==> {x | x IN measure_carrier m /\ p x IN s} IN measure_sets m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:A->B`; `measure_carrier(n:B measure_space)`;
                   `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `(s:B->bool) IN measure_sets n` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]);;

let FUNDAMENTAL_DOMAIN_RESTRICT_PUSHFORWARD = prove
   (`!(h:B->bool) (act:B->A->A) (m:A measure_space) (p:A->A) S s T.
       fundamental_domain h act (restrict_measure m S) s /\
       S IN measure_sets m /\
       (!x. x IN measure_carrier m ==> p x IN measure_carrier m) /\
       pushforward_measure p (measure_carrier m) m = m /\
       T = {x | x IN measure_carrier m /\ p x IN S} /\
       (!z x. z IN h /\ x IN T ==> act z x IN T /\ p(act z x) = act z (p x))
       ==> T IN measure_sets m /\
           fundamental_domain h act (restrict_measure m T)
             {x | x IN T /\ p x IN s}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ (p:A->A) x IN S} IN measure_sets m`
    ASSUME_TAC THENL
     [MATCH_MP_TAC (ISPECL [`m:A measure_space`; `m:A measure_space`]
         MEASURE_SETS_PUSHFORWARD_PREIMAGE)
      THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`h:B->bool`; `act:B->A->A`; `restrict_measure m (S:A->bool)`;
       `restrict_measure m {x | x IN measure_carrier m /\ (p:A->A) x IN S}`;
       `p:A->A`; `s:A->bool`] FUNDAMENTAL_DOMAIN_PUSHFORWARD_TRANSFER) THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`]
        PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE) THEN
    ASM_REWRITE_TAC[]);;

let RESTRICT_MEASURE_RESTRICT_MEASURE_SUBSET = prove
   (`!(m:A measure_space) (s:A->bool) (t:A->bool).
       s IN measure_sets m /\ t IN measure_sets m /\ s SUBSET t
       ==> restrict_measure (restrict_measure m t) s = restrict_measure m s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:A->bool) IN measure_sets(restrict_measure m t)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SPACE_EQ THEN REWRITE_TAC[EXTENSION] THEN
    CONJ_TAC THENL
     [ALL_TAC; CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[FUN_EQ_THM]]] THEN
    X_GEN_TAC `u:A->bool` THEN ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN
    ASM_CASES_TAC `(u:A->bool) SUBSET s` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:A->bool) SUBSET t` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[SUBSET_TRANS]);;

let IDELE_NORM_DET_RING_MATRIX_MUL = prove
   (`!(k:A ring) (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           (y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       number_field k /\ x IN group_carrier (general_linear_group(adele_ring
           (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\ y IN
           group_carrier (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       ==> idele_norm k (ring_matrix_det (adele_ring k)
                          (ring_matrix_mul (adele_ring k) x y)) =
           idele_norm k (ring_matrix_det (adele_ring k) x) *
           idele_norm k (ring_matrix_det (adele_ring k) y)`,
    REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; IDELE_NORM_MUL]);;

let IDELE_NORM_RING_1 = prove
   (`!k:A ring. number_field k ==> idele_norm k (ring_1(adele_ring k)) = &1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1(adele_ring(k:A ring))`;
                   `ring_1(adele_ring(k:A ring))`] IDELE_NORM_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1(adele_ring(k:A ring))`]
           IDELE_NORM_POS) THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_1] THEN
    SPEC_TAC(`idele_norm k (ring_1(adele_ring(k:A ring)))`,`n:real`) THEN
    GEN_TAC THEN
    REWRITE_TAC[REAL_ARITH `(n:real) = n * n <=> n * (n - &1) = &0`;
                REAL_ENTIRE] THEN
    REAL_ARITH_TAC);;

let REAL_QUADRATIC_DISCRIMINANT_BOUND = prove
   (`!(P:real) (Q:real) (R:real).
       &0 <= R /\ (!t:real. &0 <= P - &2 * t * Q + t pow 2 * R)
       ==> Q pow 2 <= P * R`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `R:real = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
      ASM_CASES_TAC `Q:real = &0` THENL
       [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `((P:real) + &1) / (&2 * Q)`) THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN
      SUBGOAL_THEN `&2 * (((P:real) + &1) / (&2 * Q)) * Q = P + &1`
       SUBST1_TAC THENL
       [UNDISCH_TAC `~(Q:real = &0)` THEN CONV_TAC REAL_FIELD; REAL_ARITH_TAC];
      FIRST_X_ASSUM(MP_TAC o SPEC `(Q:real) / R`) THEN
      SUBGOAL_THEN `(P:real) - &2 * (Q / R) * Q + (Q / R) pow 2 * R =
        (P * R - Q pow 2) / R` SUBST1_TAC THENL
       [UNDISCH_TAC `~(R:real = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < (R:real)` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC]);;

let MEASURE_REAL_INTEGRAL_WEIGHTED_CAUCHY_SCHWARZ = prove
   (`!(m:B measure_space) (a:B->real) (h:B->real).
       (!x. x IN measure_carrier m ==> &0 <= h x) /\
       measure_real_integrable m (\x. a x pow 2 * h x) /\
       measure_real_integrable m h /\
       measure_real_integrable m (\x. a x * h x)
       ==> measure_real_integral m (\x. a x * h x) pow 2 <=
           measure_real_integral m (\x. a x pow 2 * h x) *
           measure_real_integral m h`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_QUADRATIC_DISCRIMINANT_BOUND THEN
        CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `t:real`] THEN
    MP_TAC(ISPECL [`m:B measure_space`; `\x:B. (a:B->real) x * h x`;
      `&2 * (t:real)`] MEASURE_REAL_INTEGRAL_LMUL) THEN
    MP_TAC(ISPECL [`m:B measure_space`; `h:B->real`; `(t:real) pow 2`]
      MEASURE_REAL_INTEGRAL_LMUL) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:B measure_space`; `\x:B. (a:B->real) x pow 2 * h x`;
      `\x:B. (&2 * (t:real)) * ((a:B->real) x * h x)`]
      MEASURE_REAL_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:B measure_space`;
      `\x:B. (a:B->real) x pow 2 * h x - (&2 * (t:real)) * (a x * h x)`;
      `\x:B. (t:real) pow 2 * (h:B->real) x`]
      MEASURE_REAL_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:B measure_space`;
      `\x:B. ((a:B->real) x pow 2 * h x - (&2 * (t:real)) * (a x * h x)) +
             t pow 2 * h x`] MEASURE_REAL_INTEGRAL_POS_LE) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN ANTS_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_RING `((a:real) pow 2 * h - (&2 * t) * (a * h)) +
        t pow 2 * h = (a - t) pow 2 * h`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_POW_2];
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let MEASURE_REAL_INTEGRAL_RMUL_CONST = prove
   (`!(m:A measure_space) f c. measure_real_integrable m f
       ==> measure_real_integrable m (\x. f x * c) /\
           measure_real_integral m (\x. f x * c) = measure_real_integral m f *
               c`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL]);;

let MEASURE_MEASURABLE_COMPLEX_MUL_CNJ = prove
   (`!(m:A measure_space) (f:A->complex) (g:A->complex).
       (measure_measurable m f /\ measure_measurable m g
        ==> measure_measurable m (\x. f x * g x)) /\
       (measure_measurable m g ==> measure_measurable m (\x. cnj(g x)))`,
    REPEAT GEN_TAC THEN CONJ_TAC THEN STRIP_TAC THENL
     [MP_TAC(ISPECL
       [`m:A measure_space`;
        `\x:A. pastecart ((f:A->complex) x) ((g:A->complex) x)`;
        `\v:real^(2,2)finite_sum. fstcart v * sndcart v`]
        MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC MEASURE_MEASURABLE_PASTECART THEN ASM_REWRITE_TAC[];
          GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN
          SIMP_TAC[ETA_AX; LINEAR_CONTINUOUS_AT; LINEAR_FSTCART;
                   LINEAR_SNDCART]];
        REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART]];
      MP_TAC(ISPECL [`m:A measure_space`; `g:A->complex`; `cnj`]
        MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_CNJ; o_DEF]]);;

let MEASURE_MEASURABLE_PROD_FST_SND = prove
 (`!(m1:A measure_space) (m2:B measure_space) (h:A->real^N) (g:B->real^N).
     sigma_finite_measure m1 /\ sigma_finite_measure m2
     ==> (measure_measurable m1 h
          ==> measure_measurable (prod_measure m1 m2) (\p. h(FST p))) /\
         (measure_measurable m2 g
          ==> measure_measurable (prod_measure m1 m2) (\p. g(SND p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[measure_measurable] THEN
  CONJ_TAC THEN DISCH_TAC THEN X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THENL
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
      ASM_SIMP_TAC[MEASURE_SETS_CARRIER]]]);;

let MEASURE_MEASURABLE_BOREL_COMPOSE_CONTINUOUS = prove
   (`!(top:C topology) (top1:D topology) (m:C measure_space) (h:C->D)
      (f:D->real^N).
       radon_measure top m /\ continuous_map (top,top1) h /\
       borel_measurable_map (top1,euclidean) f
       ==> measure_measurable m (\x. f(h x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `borel_measurable_map (top,euclidean) ((f:D->real^N) o (h:C->D))`
    MP_TAC THENL
     [MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
      EXISTS_TAC `top1:D topology` THEN
      ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP];
      ALL_TAC] THEN
    REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN; measure_measurable; o_THM;
                GSYM OPEN_IN] THEN
    STRIP_TAC THEN X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[radon_measure]) THEN ASM_SIMP_TAC[]);;

let CONTINUOUS_AT_LIFT_MAX_RPOW = prove
   (`!(a:real) (t:real).
          &0 < a
          ==> !y:real^1. (\v:real^1. lift(max a (drop v) rpow t)) continuous
              at y`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\v:real^1. lift(max a (drop v) rpow t)) =
                  lift o ((\x:real. x rpow t) o (\x:real. max a x)) o drop`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM LIFT_DROP] THEN
    REWRITE_TAC[GSYM REAL_CONTINUOUS_CONTINUOUS_ATREAL] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_MAX THEN
      REWRITE_TAC[REAL_CONTINUOUS_CONST; REAL_CONTINUOUS_AT_ID];
      MATCH_MP_TAC REAL_CONTINUOUS_AT_RPOW THEN BETA_TAC THEN
      ASM_REAL_ARITH_TAC]);;

let MEASURE_MEASURABLE_IDELE_NORM_DET_HAAR = prove
   (`!(k:A ring)
      (h:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space).
          number_field k /\
          haar_measure (general_linear_group(adele_ring k))
            (general_linear_topology (adele_ring k) (adele_topology k)) h
          ==> measure_measurable h
                (lift o (\g. idele_norm k (ring_matrix_det (adele_ring k) g)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_topology (adele_ring k) (adele_topology (k:A ring))
        :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
      `euclideanreal`;
      `h:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
      `\g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
         idele_norm (k:A ring) (ring_matrix_det (adele_ring k) g)`;
      `lift`] MEASURE_MEASURABLE_BOREL_COMPOSE_CONTINUOUS) THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[haar_measure]) THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM_DET;
                   CONTINUOUS_IMP_BOREL_MEASURABLE_MAP; CONTINUOUS_MAP_LIFT];
      SIMP_TAC[o_DEF]]);;

let MEASURE_MEASURABLE_RESTRICT_MEASURE_EQ_ON = prove
   (`!(m:A measure_space) (s:A->bool) (f:A->real^N) (g:A->real^N).
          s IN measure_sets m /\ measure_measurable m g /\
          (!x. x IN s ==> f x = g x)
          ==> measure_measurable (restrict_measure m s) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
    ASM_SIMP_TAC[measure_measurable; RESTRICT_MEASURE; IN_ELIM_THM] THEN
    X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `{x:A | x IN s /\ (f:A->real^N) x IN u} =
                  s INTER {x | x IN measure_carrier m /\ (g:A->real^N) x IN u}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[measure_measurable]) THEN ASM_SIMP_TAC[]);;

let RPOW_SLAB_BOUNDS = prove
   (`!(a:real) (b:real) (y:real) (t:real).
          &0 < a /\ a <= y /\ y <= b
          ==> &0 < y rpow t /\ y rpow t <= a rpow t + b rpow t`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= a rpow t /\ &0 <= b rpow t` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISJ_CASES_TAC(REAL_ARITH `&0 <= (t:real) \/ t < &0`) THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ (y:real) <= z ==> y <= x +
         z`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= (z:real) /\ (y:real) <= x ==> y <= x +
          z`) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `!z:real. z rpow t = inv(z rpow (--t))`
       (fun th -> ONCE_REWRITE_TAC[th]) THENL
       [REWRITE_TAC[RPOW_NEG; REAL_INV_INV]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC]]);;

let SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS = prove
 (`!(k:A ring) (alpha:real) (beta:real) (s:((((A->complex)->complex)#((A->
     bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool) (sg:real).
   number_field k /\ is_slab_fundamental_domain k alpha beta s
   ==> s IN measure_sets (@m. haar_measure (general_linear_group(adele_ring (
       k:A ring))) (general_linear_topology (adele_ring (k:A ring)) (
       adele_topology k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(
       num->A->bool)->bool))^2^2) topology) m) /\
       measure_carrier (restrict_measure (@m. haar_measure (
           general_linear_group(adele_ring (k:A ring))) (
           general_linear_topology (adele_ring (k:A ring)) (adele_topology k):(
           (((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2) topology) m) s) = s /\
       s SUBSET group_carrier(general_linear_group(adele_ring k)) /\
       measure_measurable (restrict_measure (@m. haar_measure (
           general_linear_group(adele_ring (k:A ring))) (
           general_linear_topology (adele_ring (k:A ring)) (adele_topology k):(
           (((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2) topology) m) s) (lift o spectrum_weight k sg) /\
       (!x. x IN s ==> &0 < spectrum_weight k sg x /\
                       spectrum_weight k sg x <= alpha rpow --sg + beta rpow
                           --sg)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_slab_fundamental_domain] THEN STRIP_TAC
      THEN
  SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A ring))) (
      general_linear_topology (adele_ring (k:A ring)) (adele_topology k):((((
      A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2) topology) (@m. haar_measure (general_linear_group(adele_ring
      (k:A ring))) (general_linear_topology (adele_ring (k:A ring)) (
      adele_topology k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(
      num->A->bool)->bool))^2^2) topology) m)` ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN
       ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `det_norm_slab (k:A ring) alpha beta IN measure_sets (@m.
      haar_measure (general_linear_group(adele_ring (k:A ring))) (
      general_linear_topology (adele_ring (k:A ring)) (adele_topology k):((((
      A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2) topology) m)` ASSUME_TAC THENL
   [MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
  SUBGOAL_THEN `(s:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2)->bool) IN measure_sets (@m. haar_measure (
      general_linear_group(adele_ring (k:A ring))) (general_linear_topology (
      adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#((A->
      bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) topology) m)`
      ASSUME_TAC THENL
   [SUBGOAL_THEN `(s:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(
       num->A->bool)->bool))^2^2)->bool) IN measure_sets (restrict_measure (@m.
       haar_measure (general_linear_group(adele_ring (k:A ring))) (
       general_linear_topology (adele_ring (k:A ring)) (adele_topology k):((((
       A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2) topology) m) (det_norm_slab (k:A ring) alpha beta))` MP_TAC
       THENL
     [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2). x IN s ==> x IN group_carrier(
      general_linear_group(adele_ring (k:A ring))) /\
       alpha <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
       idele_norm k (ring_matrix_det (adele_ring k) x) <= beta` ASSUME_TAC THENL
   [UNDISCH_TAC `(s:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))^2^2)->bool) SUBSET det_norm_slab (k:A ring) alpha beta`
       THEN
    REWRITE_TAC[SUBSET; det_norm_slab; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC]
        THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE_EQ_ON THEN
    EXISTS_TAC `(\v:real^1. lift(max alpha (drop v) rpow (--sg))) o
        (lift o (\g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool))^2^2). idele_norm (k:A ring) (ring_matrix_det (
            adele_ring k) g)))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_IDELE_NORM_DET_HAAR THEN
           ASM_REWRITE_TAC[];
        MATCH_MP_TAC CONTINUOUS_AT_LIFT_MAX_RPOW THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2)` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM; spectrum_weight; LIFT_DROP] THEN
      ASM_SIMP_TAC[REAL_ARITH `(a:real) <= y ==> max a y = y`]];
    X_GEN_TAC `x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)` THEN DISCH_TAC THEN REWRITE_TAC[spectrum_weight]
        THEN
    MATCH_MP_TAC RPOW_SLAB_BOUNDS THEN ASM_SIMP_TAC[]]);;

let CONTINUOUS_AT_LIFT_NORM_POW_2 = prove
 (`!y:complex. (\v:complex. lift(norm v pow 2)) continuous at y`,
  GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_LIFT_POW THEN
  MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_AT_ID]);;

let CONTINUOUS_AT_CX_DROP = prove
 (`!y:real^1. (\v:real^1. Cx(drop v)) continuous at y`,
  GEN_TAC THEN REWRITE_TAC[GSYM o_DEF; ETA_AX] THEN
  MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
  REWRITE_TAC[linear; CX_ADD; DROP_ADD; DROP_CMUL; COMPLEX_CMUL; CX_MUL;
      o_THM]);;

let MEASURE_INTEGRABLE_OF_NORM_INTEGRABLE = prove
 (`!(m:B measure_space) (h:B->complex).
     measure_measurable m h /\ measure_real_integrable m (\x. norm(h x))
     ==> measure_integrable m h`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[measure_integrable] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_COMPONENT_NORM THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `lift o (\x. (h:B->complex) x$i) =
                (\z:complex. lift(z$i)) o h` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
  ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_LIFT_COMPONENT]);;

let CONTINUOUS_MAP_MAX_IDELE_NORM_DET_RPOW = prove
 (`!(k:A ring) (a:real) (t:real).
   number_field k /\ &0 < a
   ==> continuous_map ((general_linear_topology (adele_ring (k:A ring)) (
       adele_topology k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(
       num->A->bool)->bool))^2^2) topology),euclideanreal)
         (\g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^2^2). max a (idele_norm k (ring_matrix_det (
             adele_ring k) g))
                  rpow t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTINUOUS_MAP_EQ_LIFT] THEN
  SUBGOAL_THEN
   `lift o (\g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2). max a (idele_norm (k:A ring)
                          (ring_matrix_det (adele_ring k) g)) rpow t) =
    (\v:real^1. lift(max a (drop v) rpow t)) o
    (lift o (\g:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2). idele_norm k (ring_matrix_det (adele_ring k) g)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `euclidean:(real^1)topology` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM CONTINUOUS_MAP_EQ_LIFT] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM_DET];
    MP_TAC(ISPECL [`\v:real^1. lift(max a (drop v) rpow t)`; `(:real^1)`]
      CONTINUOUS_MAP_EUCLIDEAN) THEN
    REWRITE_TAC[SUBTOPOLOGY_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    MP_TAC(SPECL [`a:real`; `t:real`] CONTINUOUS_AT_LIFT_MAX_RPOW) THEN
        ASM_SIMP_TAC[]]);;

let IDELE_NORM_DET_GROUP_ID = prove
 (`!(k:A ring).
     number_field k
     ==> idele_norm k (ring_matrix_det (adele_ring k)
           (group_id (general_linear_group(adele_ring k)):
            ((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))) = &1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IDELE_NORM_DET_EQ_1_COMPACT_SUBGROUP THEN
  EXISTS_TAC `{group_id (general_linear_group(adele_ring (k:A ring)))}:
    ((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)->bool` THEN
  ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF; COMPACT_IN_SING; IN_SING;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY; GROUP_ID]);;

let MEASURE_MEASURABLE_CONTINUOUS_MAP_OPEN_SETS = prove
 (`!(top:A topology) (m:A measure_space) (f:A->real^N).
     measure_carrier m = topspace top /\
     (!u. open_in top u ==> u IN measure_sets m) /\
     continuous_map (top,euclidean) f
     ==> measure_measurable m f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `w:real^N->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONTINUOUS_MAP]) THEN
  DISCH_THEN(MP_TAC o SPEC `w:real^N->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[GSYM OPEN_IN] THEN ASM_SIMP_TAC[]);;

let MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE = prove
 (`!m (f:A->real^N).
     measure_integrable m f ==> measure_real_integrable m (\x. norm(f x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_measurable m (f:A->real^N)` ASSUME_TAC THENL
   [REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `t:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o REWRITE_RULE[measure_integrable])
      THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN
    REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n <= dimindex(:N)
        ==> measure_real_integrable m
             (\x. sum(1..n) (\i. abs((f:A->real^N) x$i)))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_EQ; MEASURE_REAL_INTEGRAL_ZERO];
      DISCH_TAC THEN REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC
        n`] THEN
      MP_TAC(ISPECL [`m:A measure_space`;
                     `\x:A. sum(1..n) (\i. abs((f:A->real^N) x$i))`;
                     `\x:A. abs((f:A->real^N) x$(SUC n))`]
                    MEASURE_REAL_INTEGRAL_ADD) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `SUC n` o REWRITE_RULE[measure_integrable])
        THEN
      ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC n`] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o
                 ONCE_REWRITE_RULE[MEASURE_REAL_INTEGRABLE_ABS_EQ]) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_measurable m (lift o (\x. norm((f:A->real^N) x)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `lift o (\x. norm((f:A->real^N) x)) = (lift o norm) o f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. norm((f:A->real^N) x)`;
                 `\x:A. sum(1..dimindex(:N)) (\i. abs((f:A->real^N) x$i))`]
                MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ASM_SIMP_TAC[LE_REFL; NORM_POS_LE; NORM_LE_L1]);;

let NORM_MEASURE_INTEGRAL_LE_INTEGRAL_NORM = prove
   (`!m (h:A->complex).
       measure_integrable m h
       ==> norm(measure_integral m h) <=
           measure_real_integral m (\x. norm(h x))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP
        MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE) THEN
    ABBREV_TAC `c = measure_integral m (h:A->complex)` THEN
    ASM_CASES_TAC `c = Cx(&0)` THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `\x:A. &0:real`;
                     `\x:A. norm((h:A->complex) x)`]
        MEASURE_REAL_INTEGRAL_LE_AE) THEN
      REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      REWRITE_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `h:A->complex`;
                   `cnj c / Cx(norm(c:complex))`]
      MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\x:A. cnj c / Cx(norm(c:complex)) * (h:A->complex) x`;
                   `1`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `measure_real_integral m
                 (\x:A. (cnj c / Cx(norm(c:complex)) * (h:A->complex) x)$1)`
                     THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      SUBGOAL_THEN `cnj c / Cx(norm(c:complex)) * c = Cx(norm c)`
       (fun th -> REWRITE_TAC[th; GSYM RE_DEF; RE_CX]) THEN
      REWRITE_TAC[complex_div;
        COMPLEX_RING `(a * b) * c:complex = (a * c) * b`] THEN
      REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_INV; GSYM CX_MUL;
          CX_INJ] THEN
      ASM_SIMP_TAC[COMPLEX_NORM_ZERO; REAL_POW_2;
        REAL_FIELD `!x:real. ~(x = &0) ==> (x * x) * inv x = x`];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM RE_DEF] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(cnj c / Cx(norm(c:complex)) * (h:A->complex) x)` THEN
    CONJ_TAC THENL
     [MESON_TAC[COMPLEX_NORM_GE_RE_IM; REAL_ABS_LE; REAL_LE_TRANS];
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; COMPLEX_NORM_CNJ;
                  COMPLEX_NORM_CX; REAL_ABS_NORM] THEN
      ASM_SIMP_TAC[REAL_DIV_REFL; COMPLEX_NORM_ZERO; REAL_MUL_LID;
                   REAL_LE_REFL]]);;

let MEASURE_REAL_INTEGRABLE_NORM_MUL_COMPACT_SUPPORT_GL2 = prove
 (`!(k:A ring)
     (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex)
     (p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex).
     number_field k /\ continuous_map ((general_linear_topology (adele_ring
         (k:A ring)) (adele_topology k)),euclidean) g /\
     continuous_map ((general_linear_topology (adele_ring (k:A ring))
         (adele_topology k)),euclidean) p /\
     compact_in (general_linear_topology (adele_ring (k:A ring))
         (adele_topology k)) ((general_linear_topology (adele_ring (k:A
         ring)) (adele_topology k)) closure_of
       {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) /\ ~(g z = Cx(&0))})
     ==> measure_real_integrable (@m. haar_measure
         (general_linear_group(adele_ring (k:A ring)))
         (general_linear_topology (adele_ring (k:A ring)) (adele_topology
         k)) m) (\y. norm(p y) * norm(g y))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC
      MEASURE_REAL_INTEGRABLE_RADON_COMPACT_SUPPORT THEN
  EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
      (adele_topology
      k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)topology` THEN
  EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
      (adele_topology k)) closure_of
    {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
        (adele_topology k)) /\
        ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex) z = Cx(&0))}` THEN
  ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
       `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->complex`;
       `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->complex`;
      `group_id(general_linear_group(adele_ring (k:A
          ring))):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2`; `&0:real`]
      HAAR_GL2_MEASURABLE_RIGHT_TRANSLATE_WEIGHTED) THEN
    ASM_SIMP_TAC[GROUP_ID];
    REWRITE_TAC[CX_MUL] THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
    CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_CX_EUCLIDEANREAL THEN
    MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_REWRITE_TAC[];
    X_GEN_TAC
        `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN
        `(g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex) x = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_NORM_0; REAL_MUL_RZERO]) THEN
    SUBGOAL_THEN `{z | z IN topspace (general_linear_topology (adele_ring
        (k:A ring)) (adele_topology k)) /\
        ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex) z = Cx(&0))}
      SUBSET (general_linear_topology (adele_ring (k:A ring))
          (adele_topology k)) closure_of
      {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
          (adele_topology k)) /\
          ~((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex) z = Cx(&0))}` MP_TAC
    THENL [MATCH_MP_TAC CLOSURE_OF_SUBSET THEN SET_TAC[]; ASM SET_TAC[]]]);;

let NORM_CONV_OP_POW_2_LE_HAAR_INTEGRAL = prove
 (`!(k:A ring)
     (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex)
     (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex)
     (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2).
     number_field k /\ continuous_map ((general_linear_topology (adele_ring
         (k:A ring)) (adele_topology k)),euclidean) g /\
     continuous_map ((general_linear_topology (adele_ring (k:A ring))
         (adele_topology k)),euclidean) u /\
     compact_in (general_linear_topology (adele_ring (k:A ring))
         (adele_topology k)) ((general_linear_topology (adele_ring (k:A
         ring)) (adele_topology k)) closure_of
       {z | z IN topspace (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k)) /\ ~(g z = Cx(&0))}) /\
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> norm(conv_op k g u x) pow 2 <=
         measure_real_integral (@m. haar_measure
             (general_linear_group(adele_ring (k:A ring)))
             (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) m)
           (\y. norm(u(ring_matrix_mul (adele_ring k) x y)) pow 2 * norm(g
               y)) *
         measure_real_integral (@m. haar_measure
             (general_linear_group(adele_ring (k:A ring)))
             (general_linear_topology (adele_ring (k:A ring))
             (adele_topology k)) m) (\y. norm(g y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A
      ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)group)
    (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
        (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
        m)`
  MP_TAC THENL
   [CONV_TAC SELECT_CONV THEN
    ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  SUBGOAL_THEN `continuous_map ((general_linear_topology (adele_ring (k:A
      ring)) (adele_topology k)),euclidean)
    (\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2.
        (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A ring))
        x y))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
       `(\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2.
       (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A ring)) x
       y)) =
      u o (\y. group_mul (general_linear_group(adele_ring k)) x y)`
          SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
        (adele_topology
        k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[conv_op; right_convolution] THEN
  SUBGOAL_THEN
      `!y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2. group_mul (general_linear_group(adele_ring (k:A
      ring))) x y =
    ring_matrix_mul (adele_ring k) x y` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `measure_real_integral (@m. haar_measure
      (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
      (adele_ring (k:A ring)) (adele_topology k)) m)
    (\y. norm((u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
        A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
        ring)) x y)) *
         norm((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
             A->bool)->bool))^2^2->complex) y)) pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    MP_TAC(ISPECL [`(@m. haar_measure (general_linear_group(adele_ring (k:A
        ring))) (general_linear_topology (adele_ring (k:A ring))
        (adele_topology k))
        m):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)measure_space`;
        `\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2.
        (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A ring))
        x y) *
      (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex) y`]
              NORM_MEASURE_INTEGRAL_LE_INTEGRAL_NORM) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC MEASURE_INTEGRABLE_OF_NORM_INTEGRABLE THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_CONTINUOUS_MAP_OPEN_SETS THEN EXISTS_TAC
         `(general_linear_topology
         (adele_ring (k:A ring)) (adele_topology
         k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2)topology` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[radon_measure]) THEN
      ASM_SIMP_TAC[OPEN_IMP_BOREL_IN; CONTINUOUS_MAP_COMPLEX_MUL];
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC
          MEASURE_REAL_INTEGRABLE_NORM_MUL_COMPACT_SUPPORT_GL2 THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_WEIGHTED_CAUCHY_SCHWARZ THEN
        REWRITE_TAC[NORM_POS_LE] THEN REPEAT CONJ_TAC
        THENL
     [MP_TAC(ISPECL [`k:A ring`;
         `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->complex`;
        `\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2.
            (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
            ring)) x y) *
                   u(ring_matrix_mul (adele_ring k) x y)`]
                       MEASURE_REAL_INTEGRABLE_NORM_MUL_COMPACT_SUPPORT_GL2)
                       THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_COMPLEX_MUL; COMPLEX_NORM_MUL; REAL_POW_2];
      MP_TAC(ISPECL [`k:A ring`;
          `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex`;
          `\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2. Cx(&1)`]
        MEASURE_REAL_INTEGRABLE_NORM_MUL_COMPACT_SUPPORT_GL2) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
                      COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_MUL_LID; ETA_AX];
      MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_NORM_MUL_COMPACT_SUPPORT_GL2 THEN
          ASM_REWRITE_TAC[]]]);;

let HAAR_WEIGHTED_TONELLI_RIGHT_TRANSLATE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (s:A->bool)
    (u:A->complex) (g:A->complex) (w:A->real) (b:A->real).
     topological_group G top /\ topspace top = group_carrier G /\
     second_countable top /\ radon_measure top m /\ sigma_finite_measure m /\
     s IN measure_sets m /\
     continuous_map (top,euclidean) u /\ continuous_map (top,euclidean) g /\
     continuous_map (top,euclideanreal) w /\ (!x. &0 <= w x) /\
     measure_real_integrable m (\y. norm(g y) * b y) /\
     (!y. y IN group_carrier G
          ==> measure_real_integrable (restrict_measure m s)
                (\x. norm(u(group_mul G x y)) pow 2 * w x) /\
              measure_real_integral (restrict_measure m s)
                (\x. norm(u(group_mul G x y)) pow 2 * w x) <= b y)
     ==> measure_real_integrable (restrict_measure m s)
           (\x. measure_real_integral m
                  (\y. norm(g y) * (norm(u(group_mul G x y)) pow 2 * w x))) /\
         measure_real_integral (restrict_measure m s)
           (\x. measure_real_integral m
                  (\y. norm(g y) * (norm(u(group_mul G x y)) pow 2 * w x))) =
         measure_real_integral m
           (\y. norm(g y) *
                measure_real_integral (restrict_measure m s)
                  (\x. norm(u(group_mul G x y)) pow 2 * w x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `sigma_finite_measure (restrict_measure (m:A measure_space) s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SIGMA_FINITE_MEASURE_RESTRICT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN `!v. open_in top v ==> v IN measure_sets (m:A measure_space)`
  ASSUME_TAC THENL [ASM_SMT_TAC[OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (restrict_measure (m:A measure_space) s) =
      topspace (subtopology top s) /\
     (!v. open_in (subtopology top s) v ==> v IN measure_sets
         (restrict_measure (m:A measure_space) s))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC RESTRICT_MEASURE_SUBTOPOLOGY_OPEN_SETS THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (prod_topology top (subtopology top s),euclidean)
       (\z:A#A. (u:A->complex)(group_mul G (SND z) (FST z))) /\
    continuous_map (prod_topology top (subtopology top s),euclidean)
       (\z:A#A. (g:A->complex)(FST z)) /\
    continuous_map (prod_topology top (subtopology top s),euclideanreal)
       (\z:A#A. (w:A->real)(SND z))` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `(\z:A#A. (u:A->complex)(group_mul G (SND z) (FST z))) =
         u o (\z. group_mul G (SND z) (FST z))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_INTO_FULLTOPOLOGY THEN
      EXISTS_TAC `s:A->bool` THEN REWRITE_TAC[CONTINUOUS_MAP_SND];
      SUBGOAL_THEN `(\z:A#A. (g:A->complex)(FST z)) = g o FST` SUBST1_TAC
      THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
      SUBGOAL_THEN `(\z:A#A. (w:A->real)(SND z)) = w o SND` SUBST1_TAC
      THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_INTO_FULLTOPOLOGY THEN
      EXISTS_TAC `s:A->bool` THEN REWRITE_TAC[CONTINUOUS_MAP_SND]];
    ALL_TAC] THEN
  ABBREV_TAC `kf = \z:A#A. norm((g:A->complex)(FST z)) *
     (norm((u:A->complex)(group_mul G (SND z) (FST z))) pow 2 *
      (w:A->real)(SND z))` THEN
  SUBGOAL_THEN `measure_measurable (prod_measure (m:A measure_space)
      (restrict_measure (m:A measure_space) s)) (lift o (kf:A#A->real))`
  ASSUME_TAC THENL
   [EXPAND_TAC "kf" THEN MATCH_MP_TAC MEASURE_MEASURABLE_CX_LIFT THEN
    MATCH_MP_TAC PROD_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `subtopology top (s:A->bool)`] THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY] THEN
    REWRITE_TAC[CX_MUL; REAL_POW_2] THEN
    REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC) THEN
    MATCH_MP_TAC CONTINUOUS_MAP_CX_EUCLIDEANREAL THEN
    TRY(MATCH_MP_TAC CONTINUOUS_MAP_NORM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:A#A. &0 <= (kf:A#A->real) z` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "kf" THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2; NORM_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:A. y IN measure_carrier m ==> y IN group_carrier G`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN measure_carrier m
          ==> measure_real_integrable (restrict_measure m s)
                (\x. (kf:A#A->real)(y,x)) /\
              measure_real_integral (restrict_measure m s)
                (\x. (kf:A#A->real)(y,x)) =
              norm((g:A->complex) y) *
              measure_real_integral (restrict_measure m s)
                (\x. norm((u:A->complex)(group_mul G x y)) pow 2 * w x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN EXPAND_TAC "kf" THEN
    REWRITE_TAC[FST; SND] THEN
    MP_TAC(ISPECL [`restrict_measure (m:A measure_space) s`;
      `\x:A. norm((u:A->complex)(group_mul G x y)) pow 2 * (w:A->real) x`;
      `norm((g:A->complex) y)`] MEASURE_REAL_INTEGRAL_LMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_real_integrable
      (prod_measure (m:A measure_space) (restrict_measure m s))
      (kf:A#A->real)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `restrict_measure (m:A measure_space)
       s`;
                   `kf:A#A->real`] PROD_TONELLI_IFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT1
        th)]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRABLE_POS_MONO]
     `!m (f:A->real) g. measure_measurable m (lift o f) /\
        measure_real_integrable m g /\
        (!x. x IN measure_carrier m ==> &0 <= f x /\ f x <= g x)
        ==> measure_real_integrable m f`) THEN
    EXISTS_TAC `\y:A. norm((g:A->complex) y) * (b:A->real) y` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`;
        `restrict_measure (m:A measure_space) s`; `kf:A#A->real`]
        PROD_SECTION_INTEGRAL_MEASURABLE) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
          MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN
          ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2] THEN NO_TAC) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. norm((g:A->complex) y) *
      (norm((u:A->complex)(group_mul G x y)) pow 2 * (w:A->real) x) =
      (kf:A#A->real)(y,x)` (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "kf" THEN REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `restrict_measure (m:A measure_space) s`;
                 `kf:A#A->real`] PROD_TONELLI_IFF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `measure_real_integral
      (prod_measure (m:A measure_space) (restrict_measure m s))
      (kf:A#A->real)` THEN
  CONJ_TAC THENL [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `measure_real_integral (m:A measure_space)
      (\y. measure_real_integral (restrict_measure m s)
              (\x. (kf:A#A->real)(y,x)))` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
   `!m (f:A->real) g. (!x. x IN measure_carrier m ==> f x = g x)
      ==> measure_real_integral m f = measure_real_integral m g`) THEN
  ASM_SIMP_TAC[]);;

let IS_LS_XI_FUNCTION_RIGHT_MUL = prove
 (`!(k:A ring) z xi (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(
     num->A->bool)->bool))^2^2->complex) (y:(((A->complex)->complex)#((A->
     bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     number_field k /\ (!x. x IN z ==> ring_unit (adele_ring k) x) /\
     is_ls_xi_function k z xi f /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> is_ls_xi_function k z xi (\x. f(ring_matrix_mul (adele_ring k) x y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_ls_xi_function] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a b c:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(
      num->A->bool)->bool))^2^2. a IN group_carrier(general_linear_group(
      adele_ring (k:A ring)):((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2)group) /\ b IN group_carrier(
      general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#((
      A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\ c IN
      group_carrier(general_linear_group(adele_ring (k:A ring)):((((A->
      complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)group)
        ==> ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_mul (
            adele_ring k) a b) c =
            ring_matrix_mul (adele_ring k) a (ring_matrix_mul (adele_ring k) b
                c)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A ring)):((((A->
        complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)group)`;
      `a:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2`; `b:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(
          num->A->bool)->bool))^2^2`; `c:(((A->complex)->complex)#((A->bool)->(
          num->A->bool)#(num->A->bool)->bool))^2^2`] GROUP_MUL_ASSOC) THEN
    ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    DISCH_THEN(ACCEPT_TAC o SYM); ALL_TAC] THEN
  SUBGOAL_THEN `!g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2. g IN group_carrier(general_linear_group(adele_ring
      (k:A ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2)group)
        ==> ring_matrix_mul (adele_ring (k:A ring)) g y IN group_carrier(
            general_linear_group(adele_ring (k:A ring)):((((A->complex)->
            complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
            bool))^2^2)group)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A ring)):((((A->
        complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)group)`;
      `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2`; `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(
          num->A->bool)->bool))^2^2`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))];
        ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`c:A^2^2`; `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN STRIP_TAC
           THEN
      SUBGOAL_THEN
       `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
      ASSUME_TAC THENL
       [SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
        ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP;
                        RING_MONOMORPHISM_IMP_HOMOMORPHISM];
          ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP (INST_TYPE [`:2`,`:N`]
          GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
           `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN STRIP_TAC
           THEN
      SUBGOAL_THEN
       `ring_matrix_scalar (adele_ring (k:A ring)) (a:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN group_carrier
           (general_linear_group(adele_ring (k:A
           ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC]
          THEN
      ASM_SIMP_TAC[]]);;

let AUTOMORPHIC_FUNCTION_EQ_LS_XI_MEASURE_LP_2 = prove
   (`!(k:A ring) (m:((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
      d z xi f.
       automorphic_function k m d z xi f <=>
       is_ls_xi_function k z xi f /\ f IN measure_lp (restrict_measure m d)
           (&2)`,
    REWRITE_TAC[automorphic_function; is_ls_xi_function; CONJ_ASSOC]);;

let IS_LS_XI_FUNCTION_CONV_OP = prove
   (`!(k:A ring)
       (z:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))->bool)
       (xi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))->complex)
      (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2->complex)
          (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex).
       number_field k /\ (!x. x IN z ==> ring_unit (adele_ring k) x) /\
       is_ls_xi_function k z xi u
       ==> is_ls_xi_function k z xi (conv_op k f u)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[is_ls_xi_function] THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (@m. haar_measure
        (general_linear_group(adele_ring (k:A ring))) (general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k)) m) =
      group_carrier(general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2)group)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A ring)):
        ((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
            bool))^2^2)group) (general_linear_topology (adele_ring (k:A ring))
            (adele_topology k)) (@m. haar_measure
            (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k)) m)` MP_TAC THENL
       [CONV_TAC SELECT_CONV THEN
        ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD]; ALL_TAC] THEN
      DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
      SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x
        y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2. group_mul (general_linear_group(adele_ring
      (k:A ring))) x y = ring_matrix_mul (adele_ring k) x y` ASSUME_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `!g
        y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2.
        g IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix (adele_ring k) g /\
            ring_matrix_mul (adele_ring k) g y IN
              group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [UNDISCH_TAC
           `(g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2) IN
           group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
        SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
        MP_TAC(ISPECL
         [`general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))^2^2)group`;
          `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2`;
              `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2`] GROUP_MUL) THEN
        ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!m
        (a:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex) b.
        (!x. x IN measure_carrier m ==> a x = b x)
        ==> measure_integral m a = measure_integral m b` ASSUME_TAC THENL
     [SMT_TAC[MEASURE_INTEGRAL_EQ_ON]; ALL_TAC] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN
       `ring_matrix_map (adele_map k) (q:A^2^2) IN
          group_carrier(general_linear_group(adele_ring (k:A ring)))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP;
                      RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism];
        ALL_TAC] THEN
      ASM_SIMP_TAC[conv_op; right_convolution] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC
          `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2` THEN DISCH_TAC THEN BETA_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_mul (adele_ring k)
          (ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) q)
            (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                bool)->bool))^2^2))
                (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2) =
        ring_matrix_mul (adele_ring (k:A ring))
          (ring_matrix_map (adele_map k) (q:A^2^2))
          (ring_matrix_mul (adele_ring k) g x)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
        ASM_MESON_TAC[];
        ASM_SMT_TAC[]];
      SUBGOAL_THEN
       `ring_matrix_scalar (adele_ring k) x IN
          group_carrier(general_linear_group(adele_ring (k:A ring))):
          ((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2)->bool`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
      ASM_SIMP_TAC[conv_op; right_convolution] THEN
      REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC
          `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2` THEN DISCH_TAC THEN BETA_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_mul (adele_ring k)
          (ring_matrix_mul (adele_ring k)
            (ring_matrix_scalar (adele_ring k)
                x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2)
                (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2))
          (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2) =
        ring_matrix_mul (adele_ring (k:A ring))
          (ring_matrix_scalar (adele_ring k) x)
          (ring_matrix_mul (adele_ring k) g y)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
        ASM_MESON_TAC[];
        ASM_SMT_TAC[]]]);;

let SLAB_WEIGHTED_NORM_POW_2_RIGHT_TRANSLATE = prove
 (`!(k:A ring) (alpha:real) (beta:real) (s:(((A->complex)->complex)#((A->
     bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) xi (sg:real) (u:((
     (A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex) (y:(((A->complex)->complex)#((A->bool)->(num->A->
     bool)#(num->A->bool)->bool))^2^2).
   number_field k /\ is_slab_fundamental_domain k alpha beta s /\
   group_homomorphism (unit_group(adele_ring k),unit_group complex_ring) xi /\
       has_modulus k xi sg /\
   is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi u /\
   continuous_map ((general_linear_topology (adele_ring (k:A ring)) (
       adele_topology k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(
       num->A->bool)->bool))^2^2) topology),(euclidean:(complex)topology)) u /\
   u IN measure_lp (restrict_measure (@m. haar_measure (general_linear_group(
       adele_ring (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
       (adele_topology k)) m) s) (&2) /\
   y IN group_carrier(general_linear_group(adele_ring k))
   ==> (\x. u(ring_matrix_mul (adele_ring k) x y)) IN measure_lp (
       restrict_measure (@m. haar_measure (general_linear_group(adele_ring (k:A
       ring))) (general_linear_topology (adele_ring (k:A ring)) (adele_topology
       k)) m) s) (&2) /\
       measure_real_integral (restrict_measure (@m. haar_measure (
           general_linear_group(adele_ring (k:A ring))) (
           general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
           m) s) (\x. norm(u(ring_matrix_mul (adele_ring k) x y)) pow 2 *
           idele_norm k (ring_matrix_det (adele_ring k) x) rpow --sg) =
       idele_norm k (ring_matrix_det (adele_ring k) y) rpow sg *
       measure_real_integral (restrict_measure (@m. haar_measure (
           general_linear_group(adele_ring (k:A ring))) (
           general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
           m) s) (\x. norm(u x) pow 2 * idele_norm k (ring_matrix_det (
           adele_ring k) x) rpow --sg)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s:(((A->complex)->
      complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `sg:real`] SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `is_slab_fundamental_domain (k:A ring) alpha beta (s:(((A->
      complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool)`) THEN
  REWRITE_TAC[is_slab_fundamental_domain] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `continuous_map ((general_linear_topology (adele_ring (k:A
      ring)) (adele_topology k):((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2) topology),euclidean) (\x. (u:(((A->
      complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex)(ring_matrix_mul (adele_ring k) x y))` ASSUME_TAC
      THENL
   [REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    SUBGOAL_THEN `(\x. (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(
        num->A->bool)->bool))^2^2->complex)(group_mul (general_linear_group(
        adele_ring (k:A ring))) x y)) =
       u o (\x. group_mul (general_linear_group(adele_ring k)) ((\x. x) x) ((
           \x. y) x))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `(
        general_linear_topology (adele_ring (k:A ring)) (adele_topology k):((((
        A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2) topology)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING; CONTINUOUS_MAP_ID;
          CONTINUOUS_MAP_CONST;
                   TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s:(((A->complex)->
      complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `xi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->complex`;
    `sg:real`; `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex`; `u:(((A->complex)->complex)#((A->bool)->(
        num->A->bool)#(num->A->bool)->bool))^2^2->complex`; `y:(((A->complex)->
        complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
        RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s:(((A->complex)->
      complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `xi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->complex`;
    `sg:real`; `u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex`; `\x:(((A->complex)->complex)#((A->bool)->(
        num->A->bool)#(num->A->bool)->bool))^2^2. (u:(((A->complex)->complex)#(
        (A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)(
        ring_matrix_mul (adele_ring (k:A ring)) x y)`; `y:(((A->complex)->
        complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
    RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [MATCH_MP_TAC IS_LS_XI_FUNCTION_RIGHT_MUL THEN
      ASM_SIMP_TAC[IN_ELIM_THM]; DISCH_THEN(MP_TAC o CONJUNCT2)]) THEN
  (SUBGOAL_THEN `!x. x IN s ==> ring_matrix_mul (adele_ring k) (ring_matrix_mul
      (adele_ring k) x (group_inv (general_linear_group (adele_ring k)) y)) y =
      (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)` ASSUME_TAC THENL
   [X_GEN_TAC `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
        A->bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring
        (k:A ring)))` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
        GROUP_MUL_RID];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`restrict_measure (@m. haar_measure (general_linear_group(
      adele_ring (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
      (adele_topology k)) m) (s:(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2->bool)`;
    `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2. (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(
        num->A->bool)->bool))^2^2->complex) x * cnj(u(ring_matrix_mul (
        adele_ring (k:A ring)) (ring_matrix_mul (adele_ring k) x (group_inv (
        general_linear_group (adele_ring k)) y)) y)) * Cx(idele_norm k (
        ring_matrix_det (adele_ring k) x) rpow --sg)`;
    `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2. (u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(
        num->A->bool)->bool))^2^2->complex) x * cnj(u x) * Cx(idele_norm (k:A
        ring) (ring_matrix_det (adele_ring k) x) rpow --sg)`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])) THEN
  (REWRITE_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_MUL;
      MEASURE_INTEGRAL_CX; CX_INJ]));;

let MEASURE_REAL_INTEGRABLE_DOMINATED = prove
 (`!(m:B measure_space) (f:B->real) g.
     measure_measurable m (lift o f) /\ measure_real_integrable m g /\
     (!x. x IN measure_carrier m ==> &0 <= f x /\ f x <= g x)
     ==> measure_real_integrable m f`,
  MESON_TAC[MEASURE_REAL_INTEGRABLE_POS_MONO]);;

let MEASURE_LNORM_2_WEIGHTED_MEASURE_EQ_INTEGRAL =
  let mlm_l = prove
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
          prove
 (`!(k:A ring) (alpha:real) (beta:real) (s:(((A->complex)->complex)#((A->
     bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) (sg:real) (f:(((
     A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex).
   number_field k /\ is_slab_fundamental_domain k alpha beta s /\
   f IN measure_lp (restrict_measure (@m. haar_measure (general_linear_group(
       adele_ring (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
       (adele_topology k)) m) s) (&2)
   ==> measure_real_integrable (restrict_measure (@m. haar_measure (
       general_linear_group(adele_ring (k:A ring))) (general_linear_topology (
       adele_ring (k:A ring)) (adele_topology k)) m) s) (\x. norm(f x) pow 2 *
       spectrum_weight k sg x) /\
       measure_lnorm (weighted_measure k s sg) (&2) f =
       measure_real_integral (restrict_measure (@m. haar_measure (
           general_linear_group(adele_ring (k:A ring))) (
           general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
           m) s) (\x. norm(f x) pow 2 * spectrum_weight k sg x) rpow inv(&2)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s:(((A->complex)->
       complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
       `sg:real`] SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
       [IN_MEASURE_LP_2_COMPLEX])) THEN
  (SUBGOAL_THEN `measure_real_integrable (restrict_measure (@m. haar_measure (
      general_linear_group(adele_ring (k:A ring))) (general_linear_topology (
      adele_ring (k:A ring)) (adele_topology k)) m) s) (\x. norm((f:(((A->
      complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex) x) pow 2 * spectrum_weight (k:A ring) sg x)`
      ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_DOMINATED THEN
    EXISTS_TAC `\x. (alpha rpow --sg + beta rpow --sg) * norm((f:(((A->
        complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex) x) pow 2` THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC mlm_l THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE];
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ETA_AX] THEN
            ASM_REWRITE_TAC[]];
      X_GEN_TAC `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:(((A->complex)->
          complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
          s`))) THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE;
           REAL_LE_POW_2];
        GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_LMUL
            THEN
        ASM_REWRITE_TAC[REAL_LE_POW_2]]];
    ALL_TAC]) THEN
  (ASM_REWRITE_TAC[measure_lnorm; weighted_measure; RPOW_POW] THEN
   MP_TAC(ISPECL [`restrict_measure (@m. haar_measure (general_linear_group(
       adele_ring (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
       (adele_topology k)) m) (s:(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2->bool)`; `spectrum_weight (k:A ring)
       sg`; `\x. norm((f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(
       num->A->bool)->bool))^2^2->complex) x) pow 2`]
       MEASURE_REAL_INTEGRAL_DENSITY) THEN
   ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2;
       MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[th])));;

let EXISTS_NORM_TO_CARRIER_RIGHT_CONV_LE =
  let rl1_l = prove
   (`!a b c n:real. a <= b * c /\ &0 <= n ==> a * n <= c * (n * b)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(b * c) *
        n:real` THEN
    ASM_SIMP_TAC[REAL_LE_RMUL] THEN REAL_ARITH_TAC) in prove
 (`!(k:A ring) (alpha:real) (beta:real) (s:(((A->complex)->complex)#((A->
     bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) (sg:real) (xi:((
     A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
     complex) (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2->complex).
   number_field k /\ is_slab_fundamental_domain k alpha beta s /\
   group_homomorphism (unit_group(adele_ring k),unit_group complex_ring) xi /\
       has_modulus k xi sg /\
   continuous_map ((general_linear_topology (adele_ring (k:A ring)) (
       adele_topology k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(
       num->A->bool)->bool))^2^2) topology),(euclidean:(complex)topology)) g /\
   compact_in (general_linear_topology (adele_ring (k:A ring)) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2) topology) ((general_linear_topology (adele_ring (k:A ring))
       (adele_topology k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2) topology) closure_of {x | x IN topspace (
       general_linear_topology (adele_ring (k:A ring)) (adele_topology k):((((
       A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2) topology) /\ ~(g x = Cx(&0))})
   ==> ?C. &0 <= C /\
           !ph. ph IN cont_member_submodule k s xi
                ==> conv_op k g ph IN member_submodule k s xi /\
                    measure_lnorm (weighted_measure k s sg) (&2) (conv_op k g
                        ph) <=
                    C * measure_lnorm (weighted_measure k s sg) (&2) ph`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s:(((A->complex)->
       complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
       `sg:real`] SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   MP_TAC(ASSUME `is_slab_fundamental_domain (k:A ring) alpha beta (s:(((A->
       complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool)`) THEN
   REWRITE_TAC[is_slab_fundamental_domain] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A ring))) (
      general_linear_topology (adele_ring (k:A ring)) (adele_topology k):((((
      A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2) topology) (@m. haar_measure (general_linear_group(adele_ring
      (k:A ring))) (general_linear_topology (adele_ring (k:A ring)) (
      adele_topology k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(
      num->A->bool)->bool))^2^2) topology) m)` ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN
       ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD]; ALL_TAC] THEN
   FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
   SUBGOAL_THEN `second_countable (general_linear_topology (adele_ring (k:A
       ring)) (adele_topology k):((((A->complex)->complex)#((A->bool)->(num->
       A->bool)#(num->A->bool)->bool))^2^2) topology)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY]; ALL_TAC] THEN
   SUBGOAL_THEN `sigma_finite_measure (@m. haar_measure (general_linear_group(
       adele_ring (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
       (adele_topology k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2) topology) m)` ASSUME_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
    MAP_EVERY EXISTS_TAC [`general_linear_group(adele_ring (k:A ring)):((((A->
        complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)group`; `(general_linear_topology (adele_ring (k:A ring)) (
        adele_topology k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2) topology)`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `measure_carrier (@m. haar_measure (general_linear_group(
      adele_ring (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
      (adele_topology k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(
      num->A->bool)->bool))^2^2) topology) m) = group_carrier(
      general_linear_group(adele_ring (k:A ring)))` ASSUME_TAC THENL
   [MP_TAC(ASSUME `radon_measure (general_linear_topology (adele_ring (k:A
       ring)) (adele_topology k):((((A->complex)->complex)#((A->bool)->(num->
       A->bool)#(num->A->bool)->bool))^2^2) topology) (@m. haar_measure (
       general_linear_group(adele_ring (k:A ring))) (general_linear_topology (
       adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#((
       A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) topology) m)`) THEN
       SIMP_TAC[radon_measure; TOPSPACE_GENERAL_LINEAR_TOPOLOGY]; ALL_TAC] THEN
   SUBGOAL_THEN `!y. y IN group_carrier(general_linear_group(adele_ring (k:A
       ring))) ==> &0 < idele_norm k (ring_matrix_det (adele_ring k) (y:(((A->
       complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]
       THEN
    UNDISCH_TAC `(y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
        A->bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring
        (k:A ring)))` THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC]) THEN
  (SUBGOAL_THEN `measure_real_integrable (@m. haar_measure (
      general_linear_group(adele_ring (k:A ring))) (general_linear_topology (
      adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#((A->
      bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) topology) m) (\y. norm(
      (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex) y))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `g:(((A->complex)->complex)#((A->bool)->(num->
       A->bool)#(num->A->bool)->bool))^2^2->complex`; `\y:(((A->complex)->
       complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx(&1)`]
       MEASURE_REAL_INTEGRABLE_NORM_MUL_COMPACT_SUPPORT_GL2) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
                    COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_MUL_LID; ETA_AX];
                        ALL_TAC] THEN
   SUBGOAL_THEN `measure_real_integrable (@m. haar_measure (
       general_linear_group(adele_ring (k:A ring))) (general_linear_topology (
       adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#((
       A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) topology) m) (\y.
       norm((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->complex) y) * idele_norm (k:A ring) (ring_matrix_det
       (adele_ring k) y) rpow sg)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `g:(((A->complex)->complex)#((A->bool)->(num->
       A->bool)#(num->A->bool)->bool))^2^2->complex`; `\y:(((A->complex)->
       complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx(
       idele_norm (k:A ring) (ring_matrix_det (adele_ring k) y) rpow sg)`]
       MEASURE_REAL_INTEGRABLE_NORM_MUL_COMPACT_SUPPORT_GL2) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(@m. haar_measure (general_linear_group(adele_ring (k:A
        ring))) (general_linear_topology (adele_ring (k:A ring)) (
        adele_topology k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2) topology) m)`; `\y:(((A->complex)->
        complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. norm(
        Cx(idele_norm (k:A ring) (ring_matrix_det (adele_ring k) y) rpow sg)) *
        norm((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex) y)`;
      `\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2. norm((g:(((A->complex)->complex)#((A->bool)->(num->A->
          bool)#(num->A->bool)->bool))^2^2->complex) y) * idele_norm (k:A ring)
          (ring_matrix_det (adele_ring k) y) rpow sg`]
          MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:(((A->complex)->complex)#((A->bool)->
         (num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_CX] THEN
      ASM_SIMP_TAC[real_abs; RPOW_POS_LE; REAL_LT_IMP_LE; REAL_MUL_SYM];
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `&0 <= measure_real_integral (@m. haar_measure (
      general_linear_group(adele_ring (k:A ring))) (general_linear_topology (
      adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#((A->
      bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) topology) m) (\y. norm(
      (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex) y))` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN ASM_SIMP_TAC[NORM_POS_LE];
       ALL_TAC] THEN
   SUBGOAL_THEN `&0 <= measure_real_integral (@m. haar_measure (
       general_linear_group(adele_ring (k:A ring))) (general_linear_topology (
       adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#((
       A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) topology) m) (\y.
       norm((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->complex) y) * idele_norm (k:A ring) (ring_matrix_det
       (adele_ring k) y) rpow sg)` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN ASM_SIMP_TAC[NORM_POS_LE;
       REAL_LE_MUL; RPOW_POS_LE; REAL_LT_IMP_LE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
        REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
        ASM_SIMP_TAC[]; ALL_TAC]) THEN
  (ABBREV_TAC `N1 = measure_real_integral (@m. haar_measure (
      general_linear_group(adele_ring (k:A ring))) (general_linear_topology (
      adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#((A->
      bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) topology) m) (\y. norm(
      (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex) y))` THEN
   ABBREV_TAC `N2 = measure_real_integral (@m. haar_measure (
       general_linear_group(adele_ring (k:A ring))) (general_linear_topology (
       adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#((
       A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) topology) m) (\y.
       norm((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->complex) y) * idele_norm (k:A ring) (ring_matrix_det
       (adele_ring k) y) rpow sg)` THEN
   EXISTS_TAC `(N1 * N2) rpow inv(&2)` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RPOW_POS_LE; REAL_LE_MUL]; ALL_TAC]) THEN
  (X_GEN_TAC `ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2->complex` THEN
   REWRITE_TAC[cont_member_submodule; member_submodule; IN_ELIM_THM;
       AUTOMORPHIC_FUNCTION_EQ_LS_XI_MEASURE_LP_2] THEN STRIP_TAC THEN
   MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s:(((A->complex)->
       complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
       `xi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->complex`; `sg:real`;
     `ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2->complex`; `ph:(((A->complex)->complex)#((A->bool)->(num->
         A->bool)#(num->A->bool)->bool))^2^2->complex`; `g:(((A->complex)->
         complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
         complex`] ADJOINT_RIGHT_CONV_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION)
         THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   SUBGOAL_THEN `is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi (
       conv_op k g (ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(
       num->A->bool)->bool))^2^2->complex))` ASSUME_TAC THENL
   [MATCH_MP_TAC IS_LS_XI_FUNCTION_CONV_OP THEN ASM_SIMP_TAC[IN_ELIM_THM];
       ALL_TAC] THEN
   ASM_REWRITE_TAC[]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s:(((A->complex)->
      complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `sg:real`; `ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2->complex`]
      MEASURE_LNORM_2_WEIGHTED_MEASURE_EQ_INTEGRAL) THEN
   MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s:(((A->complex)->
       complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
       `sg:real`; `conv_op k g (ph:(((A->complex)->complex)#((A->bool)->(num->
       A->bool)#(num->A->bool)->bool))^2^2->complex)`]
       MEASURE_LNORM_2_WEIGHTED_MEASURE_EQ_INTEGRAL) THEN
   ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
   ABBREV_TAC `P = measure_real_integral (restrict_measure (@m. haar_measure (
       general_linear_group(adele_ring (k:A ring))) (general_linear_topology (
       adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#((
       A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) topology) m) s) (
       \x. norm((ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))^2^2->complex) x) pow 2 * spectrum_weight (k:A ring) sg
       x)` THEN
   REWRITE_TAC[GSYM RPOW_MUL] THEN MATCH_MP_TAC RPOW_LE2 THEN
   CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN ASM_SIMP_TAC[REAL_LE_MUL;
       REAL_LE_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
   CONJ_TAC THENL [ALL_TAC; CONV_TAC REAL_RAT_REDUCE_CONV]) THEN
  (SUBGOAL_THEN `!x. x IN s ==> max alpha (idele_norm k (ring_matrix_det (
      adele_ring k) (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(
      num->A->bool)->bool))^2^2))) rpow --sg = spectrum_weight (k:A ring) sg x`
      ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[spectrum_weight] THEN AP_THM_TAC THEN
       AP_TERM_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) <= t ==> max a t = t`) THEN
    UNDISCH_TAC `s SUBSET det_norm_slab (k:A ring) alpha beta` THEN
    REWRITE_TAC[SUBSET; det_norm_slab; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!y. y IN group_carrier(general_linear_group(adele_ring (k:A
      ring))) ==>
     measure_real_integrable (restrict_measure (@m. haar_measure (
         general_linear_group(adele_ring (k:A ring))) (general_linear_topology
         (adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#(
         (A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) topology) m) s)
         (\x. norm((ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(
         num->A->bool)->bool))^2^2->complex)(group_mul (general_linear_group(
         adele_ring k)) x y)) pow 2 * max alpha (idele_norm k (ring_matrix_det
         (adele_ring k) x)) rpow --sg) /\
     measure_real_integral (restrict_measure (@m. haar_measure (
         general_linear_group(adele_ring (k:A ring))) (general_linear_topology
         (adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#(
         (A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) topology) m) s)
         (\x. norm((ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(
         num->A->bool)->bool))^2^2->complex)(group_mul (general_linear_group(
         adele_ring k)) x y)) pow 2 * max alpha (idele_norm k (ring_matrix_det
         (adele_ring k) x)) rpow --sg) =
     idele_norm k (ring_matrix_det (adele_ring k) y) rpow sg * P` ASSUME_TAC
         THENL
   [X_GEN_TAC `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    MP_TAC(ISPECL [`restrict_measure (@m. haar_measure (general_linear_group(
        adele_ring (k:A ring))) (general_linear_topology (adele_ring (k:A
        ring)) (adele_topology k):((((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))^2^2) topology) m) (s:(((A->complex)->
        complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`;
      `\x. norm((ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
          ring)) x y)) pow 2 * max alpha (idele_norm k (ring_matrix_det (
          adele_ring k) x)) rpow --sg`;
      `\x. norm((ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A
          ring)) x y)) pow 2 * spectrum_weight k sg x`]
          MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s:(((A->complex)->
        complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
        `xi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)->complex`; `sg:real`; `ph:(((A->complex)->complex)#((A->bool)->(
        num->A->bool)#(num->A->bool)->bool))^2^2->complex`; `y:(((A->complex)->
        complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
        SLAB_WEIGHTED_NORM_POW_2_RIGHT_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s:(((A->complex)->
        complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
        `sg:real`; `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(
        num->A->bool)->bool))^2^2. (ph:(((A->complex)->complex)#((A->bool)->(
        num->A->bool)#(num->A->bool)->bool))^2^2->complex)(ring_matrix_mul (
        adele_ring (k:A ring)) x y)`]
        MEASURE_LNORM_2_WEIGHTED_MEASURE_EQ_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[spectrum_weight] THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "P"
        THEN REWRITE_TAC[spectrum_weight];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`general_linear_group(adele_ring (k:A ring)):((((A->
      complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)group`; `(general_linear_topology (adele_ring (k:A ring)) (
      adele_topology k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(
      num->A->bool)->bool))^2^2) topology)`; `(@m. haar_measure (
      general_linear_group(adele_ring (k:A ring))) (general_linear_topology (
      adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#((A->
      bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) topology) m)`; `s:(((
      A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool`; `ph:(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2->complex`; `g:(((A->complex)->complex)#(
      (A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
     `\x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2. max alpha (idele_norm (k:A ring) (ring_matrix_det (
         adele_ring k) x)) rpow --sg`;
     `\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2. idele_norm (k:A ring) (ring_matrix_det (adele_ring k) y)
         rpow sg * P`] HAAR_WEIGHTED_TONELLI_RIGHT_TRANSLATE) THEN
   ANTS_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
       CONTINUOUS_MAP_MAX_IDELE_NORM_DET_RPOW; RPOW_POS_LE; REAL_LE_MAX;
       REAL_LT_IMP_LE; REAL_LE_REFL] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN
        ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RMUL_CONST];
    REWRITE_TAC[] THEN STRIP_TAC]) THEN
  (SUBGOAL_THEN `measure_real_integral (@m. haar_measure (general_linear_group(
      adele_ring (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
      (adele_topology k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(
      num->A->bool)->bool))^2^2) topology) m) (\y. norm((g:(((A->complex)->
      complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
      y) * measure_real_integral (restrict_measure (@m. haar_measure (
      general_linear_group(adele_ring (k:A ring))) (general_linear_topology (
      adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#((A->
      bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) topology) m) s) (\x.
      norm((ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2->complex)(group_mul (general_linear_group(adele_ring (
      k:A ring))) x y)) pow 2 * max alpha (idele_norm k (ring_matrix_det (
      adele_ring k) x)) rpow --sg)) = N2 * P` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(@m. haar_measure (general_linear_group(adele_ring (k:A
       ring))) (general_linear_topology (adele_ring (k:A ring)) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2) topology) m)`; `\y. norm((g:(((A->complex)->complex)#((A->
       bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) y) *
       measure_real_integral (restrict_measure (@m. haar_measure (
       general_linear_group(adele_ring (k:A ring))) (general_linear_topology (
       adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#((
       A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) topology) m) s) (
       \x. norm((ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))^2^2->complex)(group_mul (general_linear_group(
       adele_ring (k:A ring))) x y)) pow 2 * max alpha (idele_norm k (
       ring_matrix_det (adele_ring k) x)) rpow --sg)`;
       `\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
           bool))^2^2. (norm((g:(((A->complex)->complex)#((A->bool)->(num->A->
           bool)#(num->A->bool)->bool))^2^2->complex) y) * idele_norm (k:A
           ring) (ring_matrix_det (adele_ring k) y) rpow sg) * P`]
           MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GSYM REAL_MUL_ASSOC]; DISCH_THEN(fun th ->
        REWRITE_TAC[CONJUNCT2 th])] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RMUL_CONST];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!x. x IN s ==> norm(conv_op k g (ph:(((A->complex)->complex)#(
      (A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x) pow 2 *
      spectrum_weight (k:A ring) sg x <= N1 * measure_real_integral (@m.
      haar_measure (general_linear_group(adele_ring (k:A ring))) (
      general_linear_topology (adele_ring (k:A ring)) (adele_topology k):((((
      A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2) topology) m) (\y. norm((g:(((A->complex)->complex)#((A->
      bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) y) * norm(ph(
      group_mul (general_linear_group(adele_ring k)) x y)) pow 2 * max alpha (
      idele_norm k (ring_matrix_det (adele_ring k) x)) rpow --sg)` ASSUME_TAC
      THENL
 [X_GEN_TAC `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring (
      k:A ring)))` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map ((general_linear_topology (adele_ring (k:A
      ring)) (adele_topology k):((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2) topology),euclidean) (\y. (ph:(((A->
      complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex)(ring_matrix_mul (adele_ring k) x y))` ASSUME_TAC
      THENL
   [REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    SUBGOAL_THEN `(\y. (ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2->complex)(group_mul (general_linear_group(
        adele_ring (k:A ring))) x y)) = ph o (\y. group_mul (
        general_linear_group(adele_ring k)) ((\y. x) y) ((\y. y) y))`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `(
        general_linear_topology (adele_ring (k:A ring)) (adele_topology k):((((
        A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2) topology)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
         ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING; CONTINUOUS_MAP_ID;
         CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_real_integrable (@m. haar_measure (
      general_linear_group(adele_ring (k:A ring))) (general_linear_topology (
      adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#((A->
      bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) topology) m) (\y. norm(
      (ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A ring)) x y)) pow 2
      * norm((g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2->complex) y))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `g:(((A->complex)->complex)#((A->bool)->(num->
       A->bool)#(num->A->bool)->bool))^2^2->complex`; `\y:(((A->complex)->
       complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. (ph:(((
       A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex)(ring_matrix_mul (adele_ring (k:A ring)) x y) * ph(
       ring_matrix_mul (adele_ring k) x y)`]
       MEASURE_REAL_INTEGRABLE_NORM_MUL_COMPACT_SUPPORT_GL2) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_COMPLEX_MUL; COMPLEX_NORM_MUL; REAL_POW_2];
        ALL_TAC] THEN
  REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(\y. norm((g:(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2->complex) y) * norm((ph:(((A->complex)->
      complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)(
      ring_matrix_mul (adele_ring (k:A ring)) x y)) pow 2 * spectrum_weight k
      sg x) = (\y. spectrum_weight k sg x * (norm(ph(ring_matrix_mul (
      adele_ring k) x y)) pow 2 * norm(g y)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN
  MATCH_MP_TAC rl1_l THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `g:(((A->complex)->complex)#((A->bool)->(num->
       A->bool)#(num->A->bool)->bool))^2^2->complex`; `ph:(((A->complex)->
       complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
       complex`; `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))^2^2`] NORM_CONV_OP_POW_2_LE_HAAR_INTEGRAL) THEN
       ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[REAL_LT_IMP_LE]];
  ALL_TAC]) THEN
  (MATCH_MP_TAC REAL_LE_TRANS THEN
   EXISTS_TAC `measure_real_integral (restrict_measure (@m. haar_measure (
       general_linear_group(adele_ring (k:A ring))) (general_linear_topology (
       adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#((
       A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) topology) m) s) (
       \x. N1 * measure_real_integral (@m. haar_measure (general_linear_group(
       adele_ring (k:A ring))) (general_linear_topology (adele_ring (k:A ring))
       (adele_topology k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2) topology) m) (\y. norm((g:(((A->complex)->
       complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
       y) * norm((ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))^2^2->complex)(group_mul (general_linear_group(
       adele_ring (k:A ring))) x y)) pow 2 * max alpha (idele_norm k (
       ring_matrix_det (adele_ring k) x)) rpow --sg))` THEN
   CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN
       ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN REWRITE_TAC[REAL_MUL_ASSOC;
        REAL_LE_REFL]]));;

the_interface := spectralcuspintegral_saved_interface;;
