(* ========================================================================= *)
(* Spectral core: two cusp constituents with a common nonzero member are     *)
(* equal; a nonzero isotypic cusp form has a smooth cusp realization for     *)
(* its Hecke eigensystem; cuspidal functions at the production pins are      *)
(* closed under right convolution with factorizable test functions.          *)
(*                                                                           *)
(* No new definitions, no overloads, no infix or priority changes.           *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   CUSP_CONSTITUENT_EQ_OF_EXISTS_MEM_NE_ZERO                               *)
(*   IS_ISOTYPIC_CUSP_FORM_AT_EXISTS_SMOOTH_CUSP_REALIZATION                 *)
(*   IS_CUSPIDAL_FN_RIGHT_CONV                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

needs "Multivariate/measure.ml";;
needs "FLT/cuspconstituent.ml";;
needs "FLT/cuspspectral.ml";;
needs "FLT/cusprealization.ml";;
needs "FLT/productionpins.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/archtypes.ml";;
needs "FLT/adele_haargl2.ml";;
needs "FLT/adelicpoisson.ml";;

(* ------------------------------------------------------------------------- *)
(* Cuspidal functions at the production pins of a box family are closed      *)
(* under right convolution with a factorizable test function (Fubini on      *)
(* the scaled box measure times Haar measure of adelic GL2; local lemmas:    *)
(* the box measure facts, continuity and compact support of the kernel).     *)
(* ------------------------------------------------------------------------- *)

let IS_CUSPIDAL_FN_RIGHT_CONV =
  let sc_eq_on =
    prove
     (`!m (f:A->complex) g.
            (!x. x IN measure_carrier m ==> f x = g x)
            ==> measure_integral m f = measure_integral m g`,
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!i. (measure_real_integrable (m:A measure_space)
               (\x:A. (f:A->complex) x$i) <=>
             measure_real_integrable m (\x. (g:A->complex) x$i)) /\
            measure_real_integral m (\x. f x$i) =
            measure_real_integral m (\x. g x$i)`
      ASSUME_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[measure_integrable; measure_integral]) in
  let sc_ct_kernel =
    let EQ_ON = prove
     (`!m (f:A->complex) g.
            (!x. x IN measure_carrier m ==> f x = g x)
            ==> measure_integral m f = measure_integral m g`,
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!i. (measure_real_integrable (m:A measure_space)
               (\x:A. (f:A->complex) x$i) <=>
             measure_real_integrable m (\x. (g:A->complex) x$i)) /\
            measure_real_integral m (\x. f x$i) =
            measure_real_integral m (\x. g x$i)`
      ASSUME_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[measure_integrable; measure_integral]) in
    prove
    (`!(G:A group) (nu:B measure_space) (mu:A measure_space) (u:B->A)
        (psi:A->complex) (kf:A->complex) (g:A).
          g IN group_carrier G /\
          (!q. q IN measure_carrier nu ==> u q IN group_carrier G) /\
          (!x. x IN measure_carrier mu ==> x IN group_carrier G) /\
          cuspidal_fn G nu u psi /\
          measure_integrable (prod_measure nu mu)
            (\p. psi(group_mul G (group_mul G (u(FST p)) g) (SND p)) *
                 kf(SND p))
          ==> measure_integral nu
               (\q. measure_integral mu
                      (\x. psi(group_mul G (group_mul G (u q) g) x) * kf x)) =
              Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PROD_FUBINI_VECTOR) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PROD_FUBINI_VECTOR_SWAP) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2 th))]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
    TRANS_TAC EQ_TRANS `measure_integral (mu:A measure_space) (\x. Cx(&0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_ON THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      BETA_TAC THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ABS_CONV) [COMPLEX_MUL_SYM] THEN
      REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G g (x:A)` o
        REWRITE_RULE[cuspidal_fn]) THEN
      ASM_SIMP_TAC[GROUP_MUL; constant_term] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `measure_integral (nu:B measure_space)
          (\q. (psi:A->complex)(group_mul G (group_mul G (u q) g) x)) =
        measure_integral nu (\q. psi(group_mul G (u q) (group_mul G g x)))`
       (fun th -> ASM_REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
      MATCH_MP_TAC EQ_ON THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC];
      REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]]) in
  let sc_unip_in_gl = prove
   (`!(r:A ring) x.
          x IN ring_carrier r
          ==> ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r) IN
              group_carrier(general_linear_group r)`,
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP; RING_MATRIX_MAT2; RING_MATRIX_DET_MAT2;
             RING_0; RING_1; RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO;
             RING_UNIT_1]) in
  let sc_unip_cont = prove
   (`!k:A ring.
          number_field k
          ==> continuous_map
               (adele_topology k,
                general_linear_topology (adele_ring k) (adele_topology k))
               (\x. ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                              (ring_1(adele_ring k)))`,
    GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
                 TOPSPACE_ADELE_TOPOLOGY; sc_unip_in_gl] THEN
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
                 CONTINUOUS_MAP_RING_NEG; TOPOLOGICAL_RING_ADELE_RING]) in
  let sc_pic2 =
    let cr = prove
     (`!(m:C measure_space) e (h:C->complex).
            e IN measure_sets m /\
            (!x. x IN measure_carrier m /\ ~(x IN e) ==> h x = Cx(&0))
            ==> (measure_integrable (restrict_measure m e) h <=>
                 measure_integrable m h) /\
                measure_integral (restrict_measure m e) h = measure_integral m
                    h`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!i. (measure_real_integrable (restrict_measure (m:C measure_space) e)
               (\x. (h:C->complex) x$i) <=>
             measure_real_integrable m (\x. h x$i)) /\
            measure_real_integral (restrict_measure m e) (\x. h x$i) =
            measure_real_integral m (\x. h x$i)`
      ASSUME_TAC THENL
       [X_GEN_TAC `i:num` THEN
        MP_TAC(ISPECL [`m:C measure_space`; `e:C->bool`;
                       `\x. (h:C->complex) x$i`]
          MEASURE_REAL_INTEGRAL_RESTRICT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
        X_GEN_TAC `x:C` THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT];
        ASM_REWRITE_TAC[measure_integrable; measure_integral]]) in
    prove
    (`!(top1:A topology) (top2:B topology) m1 m2 (h:A#B->complex) e1 k1 k2.
          second_countable top1 /\ second_countable top2 /\
          sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
          measure_carrier m1 = e1 /\ e1 SUBSET topspace top1 /\
          (!u. open_in top1 u ==> e1 INTER u IN measure_sets m1) /\
          e1 IN measure_finite m1 /\ radon_measure top2 m2 /\
          compact_in top1 k1 /\ e1 SUBSET k1 /\ compact_in top2 k2 /\
          continuous_map (prod_topology top1 top2,euclidean) h /\
          (!x y. x IN e1 /\ y IN topspace top2 /\ ~(y IN k2)
                 ==> h(x,y) = Cx(&0))
          ==> measure_integrable (prod_measure m1 m2) h`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    SUBGOAL_THEN
     `!s. borel_in (prod_topology (subtopology top1 e1) top2) s
          ==> s IN measure_sets (prod_measure (m1:A measure_space)
                                   (m2:B measure_space))`
    (LABEL_TAC "bor") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
      MAP_EVERY EXISTS_TAC [`subtopology top1 (e1:A->bool)`; `top2:B topology`]
          THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; TOPSPACE_SUBTOPOLOGY] THEN
      REPEAT CONJ_TAC THENL
       [ASM SET_TAC[];
        REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN REPEAT STRIP_TAC THEN
        ASM_SMT_TAC[INTER_COMM];
        ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(k2:B->bool) IN measure_finite m2` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `e1:A->bool`; `k2:B->bool`] PROD_MEASURE_RECTANGLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `e = (e1:A->bool) CROSS (k2:B->bool)` THEN
    SUBGOAL_THEN `e IN measure_sets (prod_measure (m1:A measure_space)
                                       (m2:B measure_space))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
                   `e:A#B->bool`; `h:A#B->complex`] cr) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
      EXPAND_TAC "e" THEN REWRITE_TAC[IN_CROSS] THEN ASM_SMT_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
                   `e:A#B->bool`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_INTEGRABLE_CONTINUOUS_MAP_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`prod_topology (top1:A topology) (top2:B topology)`;
                          `(k1:A->bool) CROSS (k2:B->bool)`] THEN
    ASM_REWRITE_TAC[SUBSET_REFL; IN_ELIM_THM; COMPACT_IN_CROSS] THEN
    CONJ_TAC THENL
     [SUBST1_TAC(SYM(ASSUME `(e1:A->bool) CROSS (k2:B->bool) = e`)) THEN
      UNDISCH_TAC `(e1:A->bool) SUBSET k1` THEN
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS] THEN MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `u:A#B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM INTER; INTER_SUBSET] THEN
    SUBGOAL_THEN `(k2:B->bool) SUBSET topspace top2` ASSUME_TAC THENL
     [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:A#B->bool) INTER u =
                  e INTER (u INTER (e1 CROSS topspace top2))` SUBST1_TAC THENL
     [SUBST1_TAC(SYM(ASSUME `(e1:A->bool) CROSS (k2:B->bool) = e`)) THEN
      UNDISCH_TAC `(k2:B->bool) SUBSET topspace top2` THEN
      REWRITE_TAC[SUBSET; EXTENSION; IN_INTER; IN_CROSS; FORALL_PAIR_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "bor" MATCH_MP_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    REWRITE_TAC[PROD_TOPOLOGY_SUBTOPOLOGY; OPEN_IN_SUBTOPOLOGY] THEN
    EXISTS_TAC `u:A#B->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[]) in
  let sc_fcc =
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
    SMT_TAC[]) in
  let sc_box_bound = prove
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
      REAL_ARITH_TAC) in
  let sc_box_compact = prove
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
         `sum {i | i < extension_degree (subfield_generated (k:A ring) {},k) I}
              (\i. norm((g:A->complex)((w:num->A) i)))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC sc_box_bound THEN ASM_REWRITE_TAC[];
          MP_TAC(ISPECL
           [`{g:A->complex}`; `complex_embeddings (k:A ring)`;
            `\g:A->complex.
               sum {i | i < extension_degree (subfield_generated (k:A ring)
                                                {},k) I}
                   (\i. norm(g((w:num->A) i)))`] SUM_SUBSET_SIMPLE) THEN
          ASM_SIMP_TAC[SUM_SING; FINITE_COMPLEX_EMBEDDINGS; SING_SUBSET;
                       EMPTY_SUBSET;
                       SUM_POS_LE; FINITE_NUMSEG_LT; NORM_POS_LE]]]) in
  let sc_box_pos = prove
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
      ASM_SIMP_TAC[REAL_MUL_RID]) in
  let sc_nuf = prove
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
    MP_TAC(ISPECL [`k:A ring`; `w:num->A`] sc_box_compact) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `K:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&0 < measure_value ha (adelic_box (k:A ring) w)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC sc_box_pos THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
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
      ASM_SMT_TAC[]]) in
  let sc_fcont =
    let cmul = prove
     (`!top1 (f:A->complex) (h:A->complex).
          continuous_map (top1,euclidean) f /\ continuous_map (top1,euclidean) h
          ==> continuous_map (top1,euclidean) (\x. f x * h x)`,
      (* FLT/infinite_adele_mixed.ml *)
      MATCH_ACCEPT_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN) in
    prove
   (`!(k:A ring) (ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool))^2^2->complex) f g.
       number_field k /\
       topological_group (general_linear_group(adele_ring k))
         (general_linear_topology (adele_ring k) (adele_topology k)
          :((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool))^2^2)topology) /\
       continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
         ph /\
       continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
         f /\
       g IN group_carrier(general_linear_group(adele_ring k))
       ==> continuous_map
            (prod_topology (adele_topology k)
               (general_linear_topology (adele_ring k) (adele_topology k)),
             euclidean)
            (\p. ph(group_mul (general_linear_group(adele_ring k))
                     (group_mul (general_linear_group(adele_ring k))
                       (ring_mat2 (ring_1(adele_ring k)) (FST p)
                          (ring_0(adele_ring k)) (ring_1(adele_ring k))) g)
                     (SND p)) * f(SND p))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC cmul THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology k)
          :((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))^2^2)topology` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY]
          THEN
      SUBGOAL_THEN
       `(\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))#
            ((((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))^2^2).
           ring_mat2 (ring_1(adele_ring k)) (FST p) (ring_0(adele_ring k))
             (ring_1(adele_ring k))) =
        (\x. ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
               (ring_1(adele_ring k))) o FST`
       SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology (k:A ring)` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_FST; sc_unip_cont];
      GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology k)
          :((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))^2^2)topology` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_SND]]) in
  prove
 (
`!(k:A ring) d u gen ph f.
        number_field k /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          (euclidean:(complex)topology)) ph /\
        cuspidal_fn (general_linear_group(adele_ring k))
         (SND(SND(SND(SND(SND(production_pins_of k d u gen
           (adelic_box k
             (@w. free_basis (integer_ring,ring_of_integers k)
                    (ring_of_int k)
                    (extension_degree (subfield_generated k {},k) I)
                    w))))))))
         (\x. ring_mat2 (ring_1(adele_ring k)) x
                        (ring_0(adele_ring k)) (ring_1(adele_ring k)))
         ph /\
        is_factorizable_test_fn k f
        ==> cuspidal_fn (general_linear_group(adele_ring k))
             (SND(SND(SND(SND(SND(production_pins_of k d u gen
               (adelic_box k
                 (@w. free_basis (integer_ring,ring_of_integers k)
                        (ring_of_int k)
                        (extension_degree
                           (subfield_generated k {},k) I)
                        w))))))))
             (\x. ring_mat2 (ring_1(adele_ring k)) x
                            (ring_0(adele_ring k)) (ring_1(adele_ring k)))
             (conv_op k f ph)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `nu = SND(SND(SND(SND(SND(production_pins_of (k:A ring) d u gen
           (adelic_box k
             (@w. free_basis (integer_ring,ring_of_integers k)
                    (ring_of_int k)
                    (extension_degree (subfield_generated k {},k) I)
                    w)))))))` THEN
  ABBREV_TAC
   `H = (@m:((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
            measure_space.
          haar_measure (general_linear_group(adele_ring k))
            (general_linear_topology (adele_ring k) (adele_topology k)) m)` THEN
  SUBGOAL_THEN
   `free_basis (integer_ring,ring_of_integers (k:A ring)) (ring_of_int k)
      (extension_degree (subfield_generated k {},k) I)
      (@w. free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
        (extension_degree (subfield_generated k {},k) I) w)` ASSUME_TAC
            THENL
   [CONV_TAC SELECT_CONV THEN ASM_SIMP_TAC[RING_OF_INTEGERS_FREE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
      (@h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)) measure_space.
         haar_measure (ring_additive_group(adele_ring (k:A ring)))
           (adele_topology k) h)` ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN ASM_SIMP_TAC[ADELE_RING_HAAR_EXISTS]; ALL_TAC]
       THEN
  SUBGOAL_THEN
   `haar_measure (general_linear_group(adele_ring k))
      (general_linear_topology (adele_ring k) (adele_topology k))
      (H:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2) measure_space)` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN CONV_TAC SELECT_CONV THEN
    ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `(@w. free_basis (integer_ring,ring_of_integers (k:A ring)) (ring_of_int k)
        (extension_degree (subfield_generated k {},k) I) w)`;
    `@h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space.
       haar_measure (ring_additive_group(adele_ring (k:A ring)))
         (adele_topology k) h`;
    `nu:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space`] sc_nuf) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "nu" THEN
    REWRITE_TAC[production_pins_of]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `K1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool))->bool` STRIP_ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`] sc_fcc)
          THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `K2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2)->bool` STRIP_ASSUME_TAC)) THEN
  GEN_REWRITE_TAC I [cuspidal_fn] THEN
  ASM_REWRITE_TAC[constant_term; conv_op] THEN
  X_GEN_TAC `g:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `measure_integral (nu:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
     (\q. measure_integral H
       (\x. ph(group_mul (general_linear_group(adele_ring k))
                 (group_mul (general_linear_group(adele_ring k))
                   (ring_mat2 (ring_1(adele_ring k)) q
                      (ring_0(adele_ring k)) (ring_1(adele_ring k))) g) x) *
            f x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC sc_eq_on THEN X_GEN_TAC `q:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN REWRITE_TAC[right_convolution] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group (adele_ring k))
        (ring_mat2 (ring_1 (adele_ring k)) q (ring_0 (adele_ring k))
          (ring_1 (adele_ring k))) g IN
      group_carrier (general_linear_group (adele_ring (k:A ring)))`
     (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC sc_unip_in_gl THEN
    ASM_SMT_TAC[SUBSET; TOPSPACE_ADELE_TOPOLOGY];
    MATCH_MP_TAC sc_ct_kernel THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure] o
      check (free_in `H:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2) measure_space` o concl)) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure] o
      check (free_in `H:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool))^2^2) measure_space` o concl)) THEN
    SUBGOAL_THEN `sigma_finite_measure (H:((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) measure_space)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
      MAP_EVERY EXISTS_TAC [`general_linear_group(adele_ring (k:A ring))
          :((((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2) group`;
        `general_linear_topology (adele_ring k) (adele_topology k)
          :((((A->complex)->complex)#((A->bool)->(num->A->bool)#
              (num->A->bool)->bool))^2^2)topology`] THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `q:((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)` THEN DISCH_TAC THEN MATCH_MP_TAC sc_unip_in_gl
             THEN
      ASM_SMT_TAC[SUBSET; TOPSPACE_ADELE_TOPOLOGY];
      ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      MATCH_MP_TAC sc_pic2 THEN
      MAP_EVERY EXISTS_TAC
       [`adele_topology (k:A ring)`;
        `general_linear_topology (adele_ring k) (adele_topology k)
            :((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool))^2^2)topology`;
        `adelic_box (k:A ring)
          (@w. free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
            (extension_degree (subfield_generated k {},k) I) w)`;
        `K1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))->bool`; `K2:((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool`]
                    THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_ADELE_TOPOLOGY;
                   SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC sc_fcont THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; FST; SND] THEN
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]]]);;
