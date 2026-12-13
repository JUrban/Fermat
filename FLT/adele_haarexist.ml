(* ========================================================================= *)
(* Existence of Haar measures on general linear groups used by the adelic    *)
(* Haar comparison:                                                          *)
(*                                                                           *)
(*   - EXISTS_HAAR_MEASURE_GL2_REAL_RIGHT_INVARIANT: GL_2(R) has a Haar      *)
(*     measure that is also right invariant;                                 *)
(*   - EXISTS_HAAR_MEASURE_ROW_ISOMETRY_GL2_REAL: the compact subgroup of    *)
(*     row isometries (the orthogonal matrices) of GL_2(R) has a Haar        *)
(*     measure, the pushforward of a right-invariant Haar measure of GL_2(R) *)
(*     restricted to a compact set D.K along the Iwasawa projection onto K;  *)
(*   - EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_RATIONAL: GL_2 of the infinite *)
(*     adele ring of Q has a Haar measure;                                   *)
(*   - EXISTS_HAAR_MEASURE_GL_FINITE_ADELE: GL_N of the finite adele ring of *)
(*     a number field has a Haar measure, by the index content of the        *)
(*     decreasing chain of open compact subgroups of the matrices g with     *)
(*     g - 1 and g^-1 - 1 entrywise in n! times the integral finite adeles   *)
(*     (HAAR_MEASURE_INDEX_CONTENT).                                         *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/gltopology.ml";;
needs "FLT/adele_gltopology.ml";;
needs "FLT/adelichaar.ml";;
needs "ANT/places.ml";;
needs "Library/rational_field.ml";;

let EXISTS_HAAR_MEASURE_GL2_REAL_RIGHT_INVARIANT =
  let hg_mul893 = `\(x:real^4) (y:real^4). vector[x$1 * y$1 + x$2 * y$3;
    x$1 * y$2 + x$2 * y$4;
                                       x$3 * y$1 + x$4 * y$3;
                                        x$3 * y$2 + x$4 * y$4]:real^4` in
  let hg_e893 = `vector[&1; &0; &0; &1]:real^4` in
  let hg_chi893 = `\x:real^4. (x$1 * x$4 - x$2 * x$3) pow 2` in
  let hg_i893 = BETA_RULE(ISPECL [hg_mul893; hg_e893; `\x:real^4. x`; hg_chi893]
                    EXISTS_HAAR_MEASURE_UNIT_SUBGROUP_PUSHFORWARD_EQ_DENSITY) in
  let hg_comp4 = BETA_RULE(MATCH_MP CONTINUOUS_MAP_EUCLIDEAN_COMPONENT
                     (ISPEC `euclidean:(real^4)topology` CONTINUOUS_MAP_ID)) in
  let hg_a893 = prove(lhand(concl hg_i893),
    let pq_tac = CONJ_TAC THENL
       [SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; matrix_vector_mul; LAMBDA_BETA;
                 ARITH; SUM_4; VECTOR_4] THEN REAL_ARITH_TAC;
        REWRITE_TAC[DET_4; VECTOR_4] THEN AP_TERM_TAC THEN CONV_TAC REAL_RING]
          in
    REWRITE_TAC[IMAGE_ID; IN_UNIV; LINEAR_ID] THEN REPEAT CONJ_TAC THEN
    FIRST
     [REWRITE_TAC[bilinear; linear; CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4;
                  VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REPEAT STRIP_TAC THEN REAL_ARITH_TAC THEN NO_TAC;
      REPEAT GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4]
        THEN
      REPEAT CONJ_TAC THEN CONV_TAC REAL_RING THEN NO_TAC;
      MESON_TAC[] THEN NO_TAC;
      REWRITE_TAC[VECTOR_4] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN NO_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN MATCH_MP_TAC
        CONTINUOUS_MAP_REAL_SUB THEN
      CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL
        THEN REWRITE_TAC[hg_comp4] THEN
      NO_TAC;
      REPEAT STRIP_TAC THEN
      EXISTS_TAC `vector[vector[(g:real^4)$1;&0;g$2;&0]; vector[&0;g$1;&0;g$2];
                         vector[g$3;&0;g$4;&0]; vector[&0;g$3;&0;g$4]]:real^4^4`
                           THEN
      pq_tac THEN NO_TAC;
      REPEAT STRIP_TAC THEN
      EXISTS_TAC `vector[vector[(g:real^4)$1;g$3;&0;&0]; vector[g$2;g$4;&0;&0];
                         vector[&0;&0;g$1;g$3]; vector[&0;&0;g$2;g$4]]:real^4^4`
                           THEN
      pq_tac THEN NO_TAC]) in
  let hg_unit_mul = prove
     (`!(mul:A->A->A) e x y a b.
         (!x y z. mul x (mul y z) = mul (mul x y) z) /\
         (!x. mul e x = x /\ mul x e = x) /\
         mul x a = e /\ mul a x = e /\ mul y b = e /\ mul b y = e
         ==> mul (mul x y) (mul b a) = e /\ mul (mul b a) (mul x y) = e`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(mul:A->A->A) y (mul b a) = a /\ mul a (mul x y) = y`
      STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `!x y z. (mul:A->A->A) x (mul y z) = mul (mul x y) z` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[]) in
  let hg_units_group = prove
     (`!(mul:A->A->A) e s.
         (!x y z. mul x (mul y z) = mul (mul x y) z) /\
         (!x. mul e x = x /\ mul x e = x) /\
         e IN s /\ (!x y. x IN s /\ y IN s ==> mul x y IN s) /\
         (!g h. g IN s /\ mul g h = e /\ mul h g = e ==> h IN s)
         ==> group_carrier(group({g | g IN s /\ ?h. mul g h = e /\ mul h g = e},
                                 e,(\g. @h. mul g h = e /\ mul h g = e),mul)) =
             {g | g IN s /\ ?h. mul g h = e /\ mul h g = e} /\
             group_id(group({g | g IN s /\ ?h. mul g h = e /\ mul h g = e},
                            e,(\g. @h. mul g h = e /\ mul h g = e),mul)) = e /\
             group_inv(group({g | g IN s /\ ?h. mul g h = e /\ mul h g = e},
                             e,(\g. @h. mul g h = e /\ mul h g = e),mul)) =
             (\g. @h. mul g h = e /\ mul h g = e) /\
             group_mul(group({g | g IN s /\ ?h. mul g h = e /\ mul h g = e},
                             e,(\g. @h. mul g h = e /\ mul h g = e),mul)) =
                               mul`,
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "assoc") (CONJUNCTS_THEN2
       (LABEL_TAC "ident") (CONJUNCTS_THEN2 (LABEL_TAC "es") (CONJUNCTS_THEN2
       (LABEL_TAC "cl") (LABEL_TAC "invs"))))) THEN
      MP_TAC(fst(EQ_IMP_RULE
       (ISPEC `({g | g IN s /\ ?h. mul g h = e /\ mul h g = e},
                e,(\g. @h. mul g h = e /\ mul h g = e),mul):
               (A->bool)#A#(A->A)#(A->A->A)`
       (CONJUNCT2 group_tybij)))) THEN
      ANTS_TAC THENL
       [ABBREV_TAC `i = \g:A. @h:A. (mul:A->A->A) g h = e /\ mul h g = e` THEN
        SUBGOAL_THEN
         `!g:A. (?h:A. (mul:A->A->A) g h = e /\ mul h g = e)
                ==> mul g ((i:A->A) g) = e /\ mul (i g) g = e`
        (LABEL_TAC "sel") THENL
         [EXPAND_TAC "i" THEN REWRITE_TAC[] THEN GEN_TAC THEN
          DISCH_THEN(ACCEPT_TAC o SELECT_RULE);
          ALL_TAC] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[]; EXISTS_TAC `e:A` THEN ASM_REWRITE_TAC[];
          X_GEN_TAC `x:A` THEN
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `y:A`)) THEN
          USE_THEN "sel" (MP_TAC o SPEC `x:A`) THEN ANTS_TAC THENL
           [EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[]; STRIP_TAC] THEN
          CONJ_TAC THENL
           [USE_THEN "invs" MATCH_MP_TAC THEN EXISTS_TAC `x:A` THEN
            ASM_REWRITE_TAC[];
            EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]];
          MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
          DISCH_THEN(CONJUNCTS_THEN2
           (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `a:A`))
           (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `b:A`))) THEN
          CONJ_TAC THENL
           [USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            EXISTS_TAC `(mul:A->A->A) b a` THEN
            MATCH_MP_TAC hg_unit_mul THEN ASM_REWRITE_TAC[]];
          REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
          USE_THEN "assoc" (fun th -> REWRITE_TAC[th]);
          REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
          USE_THEN "ident" (fun th -> REWRITE_TAC[th]);
          X_GEN_TAC `x:A` THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
          USE_THEN "sel" (fun th -> DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP th))
            THEN
          ASM_REWRITE_TAC[]];
        SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]) in
  let hg_G0 = rand(rand(concl hg_i893)) in
  let hg_c893 = prove
   (vsubst [hg_G0,`G0:(real^4)group`; hg_mul893,`mul0:real^4->real^4->real^4`]
     `group_carrier G0 = {x:real^4 | ~(x$1 * x$4 - x$2 * x$3 = &0)} /\
      group_id G0 = vector[&1; &0; &0; &1] /\ group_mul G0 = mul0`,
    MP_TAC(BETA_RULE(ISPECL [hg_mul893; hg_e893; `IMAGE (\x:real^4. x)
      (:real^4)`]
      hg_units_group)) THEN
    REWRITE_TAC[IMAGE_ID; IN_UNIV] THEN
    ANTS_TAC THENL [MP_TAC hg_a893 THEN SIMP_TAC[IMAGE_ID; IN_UNIV]; ALL_TAC]
      THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `g:real^4` THEN EQ_TAC
      THENL
     [DISCH_THEN(X_CHOOSE_THEN `h:real^4` MP_TAC) THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4]
        THEN CONV_TAC REAL_RING;
      DISCH_TAC THEN
      EXISTS_TAC `vector[g$4 / (g$1 * g$4 - g$2 * g$3); --(g$2) / (g$1 * g$4 -
        g$2 * g$3);
                         --(g$3) / (g$1 * g$4 - g$2 * g$3);
                         (g:real^4)$1 / (g$1 * g$4 - g$2 * g$3)]:real^4` THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4] THEN
      UNDISCH_TAC `~((g:real^4)$1 * g$4 - g$2 * g$3 = &0)`
        THEN CONV_TAC REAL_FIELD]) in
  let hg_rm893 = prove
   (`(!m:real^N^M. ring_matrix real_ring m) /\
     (!(m1:real^N^M) (m2:real^P^N). ring_matrix_mul real_ring m1 m2 = m1 ** m2)
       /\
     (!m:real^N^N. ring_matrix_det real_ring m = det m) /\
     (!x. ring_unit real_ring x <=> ~(x = &0))`,
    REWRITE_TAC[ring_matrix; ring_matrix_mul; matrix_mul; ring_matrix_det;
                ring_det; det; ring_sign; sign; REAL_RING_SUM;
                REAL_RING_PRODUCT; REAL_RING_CLAUSES; IN_UNIV] THEN
    SIMP_TAC[FIELD_UNIT; FIELD_REAL_RING; REAL_RING_CLAUSES; IN_UNIV]) in
  let hg_mat893 = `\x:real^4. vector[vector[x$1; x$2]; vector[x$3;
    x$4]]:real^2^2` in
  let hg_d893 = prove
   (vsubst [hg_G0,`G0:(real^4)group`; hg_mat893,`mat0:real^4->real^2^2`]
     `group_isomorphism (G0:(real^4)group,general_linear_group
       real_ring:(real^2^2)group)
                        (mat0:real^4->real^2^2)`,
    REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; hg_c893;
                GENERAL_LINEAR_GROUP; hg_rm893] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; DET_2; VECTOR_2];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; matrix_mul; LAMBDA_BETA; ARITH;
               SUM_2; VECTOR_2; VECTOR_4] THEN REAL_ARITH_TAC;
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `m:real^2^2` THEN EQ_TAC THENL
       [STRIP_TAC THEN ASM_REWRITE_TAC[DET_2; VECTOR_2];
        DISCH_TAC THEN EXISTS_TAC `vector[(m:real^2^2)$1$1; m$1$2; m$2$1;
          m$2$2]:real^4` THEN
        REWRITE_TAC[VECTOR_4] THEN CONJ_TAC THENL
         [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2];
          UNDISCH_TAC `~(det(m:real^2^2) = &0)` THEN REWRITE_TAC[DET_2]]];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; DIMINDEX_4; FORALL_2; FORALL_4; VECTOR_2;
               VECTOR_4] THEN MESON_TAC[]]) in
  let hg_minv893 = prove
   (`!x:real^4. ~(x$1 * x$4 - x$2 * x$3 = &0)
       ==> ring_matrix_inv real_ring (vector[vector[x$1; x$2]; vector[x$3;
         x$4]]:real^2^2) =
           vector[vector[x$4 / (x$1 * x$4 - x$2 * x$3); --(x$2) / (x$1 * x$4 -
             x$2 * x$3)];
                  vector[--(x$3) / (x$1 * x$4 - x$2 * x$3);
                    x$1 / (x$1 * x$4 - x$2 * x$3)]]`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`general_linear_group real_ring:(real^2^2)group`;
                   `vector[vector[(x:real^4)$1; x$2]; vector[x$3;
                     x$4]]:real^2^2`;
                   `vector[vector[x$4 / (x$1 * x$4 - x$2 * x$3);
                     --(x$2) / (x$1 * x$4 - x$2 * x$3)];
                  vector[--(x$3) / (x$1 * x$4 - x$2 * x$3);
                    (x:real^4)$1 / (x$1 * x$4 - x$2 * x$3)]]:real^2^2`]
      GROUP_RINV_EQ) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; hg_rm893; IN_ELIM_THM; ring_matrix_1;
                REAL_RING_CLAUSES; DET_2; VECTOR_2] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `~((x:real^4)$1 * x$4 - x$2 * x$3 = &0)`
       THEN CONV_TAC REAL_FIELD;
      DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; matrix_mul; LAMBDA_BETA; ARITH;
      SUM_2;
             VECTOR_2] THEN
    UNDISCH_TAC `~((x:real^4)$1 * x$4 - x$2 * x$3 = &0)`
      THEN CONV_TAC REAL_FIELD) in
  let hg_flat893 = `\m:real^2^2. vector[m$1$1; m$1$2; m$2$1; m$2$2]:real^4` in
  let hg_f893 = prove
   (vsubst [hg_G0,`G0:(real^4)group`; hg_mat893,`mat0:real^4->real^2^2`]
     `homeomorphic_map (subtopology euclidean (group_carrier
       (G0:(real^4)group)),
                        general_linear_topology real_ring
                          euclideanreal:(real^2^2)topology)
                       (mat0:real^4->real^2^2)`,
    let ctac = REPEAT(FIRST
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV THEN REPEAT CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_NEG;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN REWRITE_TAC[hg_comp4];
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM] THEN SIMP_TAC[]
        THEN
      NO_TAC]) in
    let ijtac = SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; DISCH_THEN(CONJUNCTS_THEN (DISJ_CASES_THEN SUBST1_TAC))]
       THEN
     REWRITE_TAC[VECTOR_2] THEN ctac in
    REWRITE_TAC[hg_c893; HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
    EXISTS_TAC hg_flat893 THEN
    REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY;
      TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                GENERAL_LINEAR_GROUP; hg_rm893; IN_ELIM_THM; DET_2; VECTOR_2;
                VECTOR_4] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`subtopology euclidean {x:real^4 | ~(x$1 * x$4 - x$2 * x$3
       = &0)}`;
                     `real_ring`; `euclideanreal`; hg_mat893]
        CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY) THEN
      BETA_TAC THEN REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; GENERAL_LINEAR_GROUP;
        hg_rm893;
                  IN_ELIM_THM; DET_2; VECTOR_2; DIMINDEX_2] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [ijtac;
        MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
        EXISTS_TAC `\x:real^4. (vector[vector[x$4 / (x$1 * x$4 - x$2 * x$3);
                                              --(x$2) / (x$1 * x$4 - x$2 *
                                        x$3)];
                                       vector[--(x$3) / (x$1 * x$4 - x$2 * x$3);
                                              x$1 / (x$1 * x$4 - x$2 *
                                        x$3)]]:real^2^2)$i$j` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM] THEN
          SIMP_TAC[hg_minv893];
          ijtac]];
      REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_4; FORALL_4;
         VECTOR_4] THEN
        SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY; TOPSPACE_EUCLIDEANREAL;
                 REAL_RING_CLAUSES; DIMINDEX_2; ARITH];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                    GENERAL_LINEAR_GROUP; hg_rm893; IN_ELIM_THM; VECTOR_4;
                      DET_2]];
      SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4];
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]]) in
  let hg_rinv997 = prove
   (`!(G:A group) (H:B group) (f:A->B) top top' mu.
       haar_measure G top mu /\ right_invariant_measure G mu /\
       group_isomorphism (G,H) f /\ homeomorphic_map (top,top') f
       ==> haar_measure H top' (pushforward_measure f (group_carrier H) mu) /\
           right_invariant_measure H (pushforward_measure f (group_carrier H)
             mu)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`]
        THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[haar_measure; left_invariant_measure] THEN STRIP_TAC] THEN
    ASM_REWRITE_TAC[right_invariant_measure] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [right_invariant_measure]) THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_isomorphism]) THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B->A` MP_TAC) THEN
    REWRITE_TAC[group_isomorphisms; group_homomorphism; SUBSET; FORALL_IN_IMAGE]
      THEN
    STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `pushforward_measure (\y. (f:A->B) (group_mul G y ((g:B->A) a)))
                  (group_carrier H) (mu:A measure_space)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN ASM_SIMP_TAC[GROUP_MUL];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `pushforward_measure (f:A->B) (group_carrier H)
                   (pushforward_measure (\y. group_mul G y ((g:B->A) a))
                     (group_carrier G) (mu:A measure_space))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN ASM_SIMP_TAC[GROUP_MUL]]])
          in
  prove
   (`?m. haar_measure (general_linear_group real_ring)
                      (general_linear_topology real_ring euclideanreal) m /\
         right_invariant_measure (general_linear_group
           real_ring:(real^2^2)group) m`,
    MP_TAC(MATCH_MP hg_i893 hg_a893) THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    DISCH_THEN(X_CHOOSE_THEN `mu:(real^4)measure_space` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC (vsubst [hg_mat893,`mat0:real^4->real^2^2`]
     `pushforward_measure (mat0:real^4->real^2^2)
        (group_carrier(general_linear_group real_ring))
          (mu:(real^4)measure_space)`) THEN
    MATCH_MP_TAC hg_rinv997 THEN
    MAP_EVERY EXISTS_TAC [hg_G0; vsubst [hg_G0,`G0:(real^4)group`]
        `subtopology euclidean (group_carrier (G0:(real^4)group))`] THEN
    ASM_REWRITE_TAC[hg_d893; hg_f893]);;

let EXISTS_HAAR_MEASURE_ROW_ISOMETRY_GL2_REAL =
  let hr_ic = prove
   (`!(top:A topology) (m:A measure_space) (c:A->bool) (a:A->bool) (e:real).
          radon_measure top m /\ hausdorff_space top /\ compact_in top c /\
          a IN measure_sets m /\ a SUBSET c /\ &0 < e
          ==> ?q. compact_in top q /\ q SUBSET a /\
                  measure_value m a < measure_value m q + e`,
    REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(c:A->bool) IN measure_finite m` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:A->bool) DIFF a IN measure_finite m` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_FINITE_DIFF]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?u:A->bool. open_in top u /\ c DIFF a SUBSET u /\ u IN measure_finite m /\
                  measure_value m u < measure_value m (c DIFF a) + e`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(u:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_MESON_TAC[OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
    EXISTS_TAC `(c:A->bool) DIFF u` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `c:A->bool` THEN
      ASM_REWRITE_TAC[SUBSET_DIFF] THEN MATCH_MP_TAC CLOSED_IN_DIFF THEN
      ASM_SMT_TAC[COMPACT_IN_IMP_CLOSED_IN];
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:A->bool) IN measure_finite m` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_FINITE_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:A->bool) DIFF u IN measure_sets m` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_SETS_DIFF]; ALL_TAC] THEN
    SUBGOAL_THEN `(a:A->bool) INTER u IN measure_sets m` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_SETS_INTER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(c:A->bool) DIFF u`; `a:A->bool`]
      MEASURE_VALUE_DIFF_SUBSET) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(a:A->bool) DIFF (c DIFF u) = a INTER u` SUBST1_TAC THENL
     [ASM SET_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(c:A->bool) DIFF a`; `u:A->bool`]
      MEASURE_VALUE_DIFF_SUBSET) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[MEASURE_FINITE_IMP_SETS]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(a:A->bool) INTER u`;
                   `(u:A->bool) DIFF (c DIFF a)`] MEASURE_VALUE_MONO) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_FINITE_DIFF; MEASURE_FINITE_IMP_SETS] THEN
      ASM SET_TAC[];
      ASM_REAL_ARITH_TAC]) in
  let hr_pfr = prove
   (`!(m:A measure_space) (c:A->bool) (p:A->B) (u:B->bool).
          c IN measure_sets m /\ (!x. x IN c ==> p x IN u)
          ==> measure_carrier(pushforward_measure p u (restrict_measure m c)) =
          u /\
              (!t. t IN measure_sets(pushforward_measure p u (restrict_measure
          m c)) <=>
                   t SUBSET u /\ {x | x IN c /\ p x IN t} IN measure_sets m) /\
              (!t. t IN measure_finite(pushforward_measure p u
          (restrict_measure m c)) <=>
                   t SUBSET u /\ {x | x IN c /\ p x IN t} IN measure_finite m)
          /\
              (!t. t SUBSET u
                   ==> measure_value(pushforward_measure p u (restrict_measure
          m c)) t =
                       measure_value m {x | x IN c /\ p x IN t})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RESTRICT_MEASURE) THEN
    MP_TAC(ISPECL [`p:A->B`; `u:B->bool`; `restrict_measure m (c:A->bool)`]
      PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IN_ELIM_THM; SUBSET_RESTRICT]) in
  let hr_radpush = prove
   (`!(top:A topology) (top2:B topology) (m:A measure_space) (c:A->bool)
       (p:A->B).
          radon_measure top m /\ hausdorff_space top /\ compact_in top c /\
          continuous_map (subtopology top c,top2) p /\ hausdorff_space top2
          ==> radon_measure top2
               (pushforward_measure p (topspace top2) (restrict_measure m c))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    SUBGOAL_THEN `(c:A->bool) SUBSET topspace top` ASSUME_TAC THENL
     [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
    SUBGOAL_THEN `topspace(subtopology top (c:A->bool)) = c` ASSUME_TAC THENL
     [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `borel_in top (c:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[COMPACT_IN_IMP_CLOSED_IN; CLOSED_IMP_BOREL_IN]; ALL_TAC]
         THEN
    SUBGOAL_THEN `(c:A->bool) IN measure_finite m` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN c ==> (p:A->B) x IN topspace top2` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:B->bool. borel_in top2 t
                  ==> {x:A | x IN c /\ (p:A->B) x IN t} IN measure_sets m`
    (LABEL_TAC "B") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`subtopology top (c:A->bool)`; `top2:B topology`;
                     `p:A->B`; `t:B->bool`] BOREL_IN_CONTINUOUS_MAP_PREIMAGE)
          THEN
      ASM_SIMP_TAC[BOREL_IN_SUBTOPOLOGY_EQ; SUBSET_RESTRICT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:B->bool. {x:A | x IN c /\ (p:A->B) x IN t} IN measure_sets m
                  ==> {x | x IN c /\ p x IN t} IN measure_finite m`
    (LABEL_TAC "F") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `c:A->bool` THEN ASM_REWRITE_TAC[SUBSET_RESTRICT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q:A->bool. compact_in top q /\ q SUBSET c
                  ==> compact_in top2 (IMAGE (p:A->B) q) /\
                      borel_in top2 (IMAGE p q) /\
                      q SUBSET {x | x IN c /\ p x IN IMAGE p q} /\
                      q IN measure_sets m`
    (LABEL_TAC "K") THENL
     [GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `compact_in top2 (IMAGE (p:A->B) q)` ASSUME_TAC THENL
       [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
        EXISTS_TAC `subtopology top (c:A->bool)` THEN
        ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY];
        ALL_TAC] THEN
      ASM_SIMP_TAC[CLOSED_IMP_BOREL_IN; COMPACT_IN_IMP_CLOSED_IN] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `c:A->bool`; `p:A->B`;
                   `topspace top2:B->bool`] hr_pfr) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `nu = pushforward_measure (p:A->B) (topspace top2)
            (restrict_measure m (c:A->bool))` THEN
    STRIP_TAC THEN REWRITE_TAC[radon_measure] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [(* Borel sets *)
      GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[BOREL_IN_SUBSET_TOPSPACE];
      (* Borel hull *)
      X_GEN_TAC `s:B->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `{x:A | x IN c /\ (p:A->B) x IN s} IN measure_finite m`
      ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `?q:num->A->bool.
          !n. compact_in top (q n) /\
              q n SUBSET {x | x IN c /\ (p:A->B) x IN s} /\
              measure_value m {x | x IN c /\ p x IN s} <
              measure_value m (q n) + inv(&n + &1)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `n:num` THEN
        MATCH_MP_TAC hr_ic THEN EXISTS_TAC `c:A->bool` THEN
        ASM_REWRITE_TAC[SUBSET_RESTRICT; REAL_LT_INV_EQ] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `borel_in top2 (UNIONS {IMAGE (p:A->B) (q n) | n IN (:num)})`
      ASSUME_TAC THENL
       [MATCH_MP_TAC BOREL_IN_UNIONS THEN
        REWRITE_TAC[SIMPLE_IMAGE; FORALL_IN_IMAGE; IN_UNIV] THEN
        SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE] THEN X_GEN_TAC `n:num` THEN
        USE_THEN "K" (MP_TAC o SPEC `(q:num->A->bool) n`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM(MP_TAC o SPEC `n:num`) THEN SET_TAC[]; ALL_TAC] THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `UNIONS {IMAGE (p:A->B) (q n) | n IN (:num)} SUBSET s`
      ASSUME_TAC THENL
       [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN
        X_GEN_TAC `n:num` THEN FIRST_ASSUM(MP_TAC o SPEC `n:num`) THEN
          SET_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `UNIONS {IMAGE (p:A->B) (q n) | n IN (:num)}` THEN
      ASM_SIMP_TAC[SET_RULE
       `(t:B->bool) SUBSET s ==> (s DIFF t) UNION (t DIFF s) = s DIFF t`] THEN
      ABBREV_TAC `tt = UNIONS {IMAGE (p:A->B) (q n) | n IN (:num)}` THEN
      REWRITE_TAC[measure_null] THEN
      SUBGOAL_THEN `(s:B->bool) DIFF tt SUBSET topspace top2` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `{x:A | x IN c /\ (p:A->B) x IN s DIFF tt} =
        {x | x IN c /\ p x IN s} DIFF {x | x IN c /\ p x IN tt}`
      SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `{x:A | x IN c /\ (p:A->B) x IN s} DIFF {x | x IN c /\ p x IN tt} IN
        measure_finite m`
      ASSUME_TAC THENL
       [MATCH_MP_TAC MEASURE_FINITE_DIFF THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(prove
       (`!x:real. &0 <= x /\ (!e. &0 < e ==> x < e) ==> x = &0`,
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
        ASM_REAL_ARITH_TAC)) THEN
      REWRITE_TAC[MEASURE_VALUE_POS] THEN
      MATCH_MP_TAC FORALL_POS_MONO_1 THEN REWRITE_TAC[] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `n:num` THEN FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num`) THEN
      SUBGOAL_THEN `IMAGE (p:A->B) (q(n:num)) SUBSET tt` ASSUME_TAC THENL
       [EXPAND_TAC "tt" THEN
        REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[];
        ALL_TAC] THEN
      USE_THEN "K" (MP_TAC o SPEC `(q:num->A->bool) n`) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`;
        `{x:A | x IN c /\ (p:A->B) x IN s} DIFF {x | x IN c /\ p x IN tt}`;
        `{x:A | x IN c /\ (p:A->B) x IN s} DIFF q(n:num)`]
        MEASURE_VALUE_MONO) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS; MEASURE_FINITE_DIFF] THEN
        ASM SET_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `(q:num->A->bool) n`;
        `{x:A | x IN c /\ (p:A->B) x IN s}`] MEASURE_VALUE_DIFF_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> not (is_forall (concl th)) &&
        can (find_term (fun u -> u = `inv:real->real`)) (concl th))) THEN
      MATCH_ACCEPT_TAC(REAL_ARITH
       `!a b c d i:real. a < b + i ==> d = a - b ==> c <= d ==> c < i`);
      (* compact sets finite *)
      X_GEN_TAC `k:B->bool` THEN DISCH_TAC THEN
      ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE; COMPACT_IN_IMP_CLOSED_IN;
                    CLOSED_IMP_BOREL_IN];
      (* outer regularity *)
      MAP_EVERY X_GEN_TAC [`s:B->bool`; `e:real`] THEN STRIP_TAC THEN
      ABBREV_TAC `a = {x:A | x IN c /\ (p:A->B) x IN s}` THEN
      MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`; `c:A->bool`;
                     `(c:A->bool) DIFF a`; `e:real`] hr_ic) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_FINITE_IMP_SETS; SUBSET_DIFF];
        DISCH_THEN(X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC)] THEN
      USE_THEN "K" (MP_TAC o SPEC `q:A->bool`) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
      EXISTS_TAC `topspace top2 DIFF IMAGE (p:A->B) q` THEN
      SUBGOAL_THEN `open_in top2 (topspace top2 DIFF IMAGE (p:A->B) q)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC OPEN_IN_DIFF THEN
        ASM_SIMP_TAC[OPEN_IN_TOPSPACE; COMPACT_IN_IMP_CLOSED_IN];
        ALL_TAC] THEN
      ABBREV_TAC
       `d = {x:A | x IN c /\ (p:A->B) x IN topspace top2 DIFF IMAGE p q}` THEN
      SUBGOAL_THEN `(d:A->bool) IN measure_sets m /\ d IN measure_finite m`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "d" THEN
        USE_THEN "B" (MP_TAC o SPEC `topspace top2 DIFF IMAGE (p:A->B) q`) THEN
        ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
        ALL_TAC] THEN
      ASM_SIMP_TAC[SUBSET_DIFF] THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `d:A->bool`; `(c:A->bool) DIFF q`]
        MEASURE_VALUE_MONO) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MEASURE_FINITE_DIFF] THEN ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `q:A->bool`; `c:A->bool`]
        MEASURE_VALUE_DIFF_SUBSET) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `a:A->bool`; `c:A->bool`]
        MEASURE_VALUE_DIFF_SUBSET) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN EXPAND_TAC "a" THEN
        REWRITE_TAC[SUBSET_RESTRICT];
        ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      (* inner regularity on open sets *)
      MAP_EVERY X_GEN_TAC [`u:B->bool`; `b:real`] THEN STRIP_TAC THEN
      ABBREV_TAC `a = {x:A | x IN c /\ (p:A->B) x IN u}` THEN
      SUBGOAL_THEN `(u:B->bool) SUBSET topspace top2` ASSUME_TAC THENL
       [ASM_SIMP_TAC[OPEN_IN_SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `(a:A->bool) IN measure_sets m /\ a IN measure_finite m`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "a" THEN USE_THEN "B" (MP_TAC o SPEC `u:B->bool`) THEN
        ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`; `c:A->bool`;
                     `a:A->bool`; `measure_value m (a:A->bool) - b`]
        hr_ic) THEN
      ASM_REWRITE_TAC[REAL_SUB_LT] THEN
      ANTS_TAC THENL
       [EXPAND_TAC "a" THEN REWRITE_TAC[SUBSET_RESTRICT];
        DISCH_THEN(X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC)] THEN
      USE_THEN "K" (MP_TAC o SPEC `q:A->bool`) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
      EXISTS_TAC `IMAGE (p:A->B) q` THEN
      ASM_SIMP_TAC[COMPACT_IN_SUBSET_TOPSPACE] THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LTE_TRANS THEN
      EXISTS_TAC `measure_value m (q:A->bool)` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_VALUE_MONO THEN ASM_SIMP_TAC[]]) in
  let hr_linv = prove
   (`!(G:A group) (m:A measure_space) (h:A->bool) (c:A->bool) (p:A->A).
          right_invariant_measure G m /\ h subgroup_of G /\
          c SUBSET group_carrier G /\ c IN measure_sets m /\
          (!g k. g IN c /\ k IN h ==> group_mul G g k IN c) /\
          (!g. g IN c ==> p g IN h) /\
          (!g k. g IN c /\ k IN h
                 ==> p(group_mul G g k) = group_mul G (group_inv G k) (p g))
          ==> left_invariant_measure (subgroup_generated G h)
                (pushforward_measure p h (restrict_measure m c))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[left_invariant_measure] THEN
    SUBGOAL_THEN `group_mul (subgroup_generated G h) = group_mul (G:A group)`
    SUBST1_TAC THENL [REWRITE_TAC[SUBGROUP_GENERATED]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    MP_TAC(ISPECL [`p:A->A`; `h:A->bool`; `restrict_measure m (c:A->bool)`]
      PUSHFORWARD_MEASURE) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `n = pushforward_measure (p:A->A) h (restrict_measure m c)` THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET_RESTRICT] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    ABBREV_TAC `b = group_inv G (a:A)` THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(a:A) IN h` THEN
      UNDISCH_TAC `(h:A->bool) SUBSET group_carrier G` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(b:A) IN h /\ b IN group_carrier G` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "b" THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G a b = group_id (G:A group)` ASSUME_TAC THENL
     [EXPAND_TAC "b" THEN ASM_SIMP_TAC[GROUP_MUL_RINV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!S:A->bool. S SUBSET group_carrier (G:A group)
          ==> (S IN measure_sets (m:A measure_space) <=>
               {x | x IN group_carrier G /\ group_mul G x (b:A) IN S} IN
               measure_sets m) /\
              (S IN measure_finite m <=>
               {x | x IN group_carrier G /\ group_mul G x b IN S} IN
               measure_finite m) /\
              measure_value m S =
              measure_value m {x | x IN group_carrier G /\ group_mul G x b IN
          S}`
    (LABEL_TAC "RI") THENL
     [UNDISCH_TAC `right_invariant_measure (G:A group) m` THEN
      REWRITE_TAC[right_invariant_measure] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `b:A`)) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`\x:A. group_mul G x (b:A)`; `group_carrier G:A->bool`;
                     `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN STRIP_TAC THEN
      DISCH_THEN(fun eq -> MAP_EVERY (fun f -> MP_TAC(AP_TERM f eq))
       [`measure_sets:A measure_space->(A->bool)->bool`;
        `measure_finite:A measure_space->(A->bool)->bool`;
        `measure_value:A measure_space->(A->bool)->real`]) THEN
      ASM_REWRITE_TAC[EXTENSION; FUN_EQ_THM; IN_ELIM_THM] THEN
      REPEAT DISCH_TAC THEN X_GEN_TAC `S:A->bool` THEN DISCH_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `S:A->bool`)) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN SIMP_TAC[] THEN
      REWRITE_TAC[IN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:A->bool. {x | x IN c /\ (p:A->A) x IN
                         {y | y IN h /\ group_mul (G:A group) a y IN t}} =
          {x | x IN group_carrier G /\
               group_mul G x b IN {x | x IN c /\ p x IN t}}`
    (LABEL_TAC "L1") THENL
     [X_GEN_TAC `t:A->bool` THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN EQ_TAC THEN STRIP_TAC THENL
       [SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
         [UNDISCH_TAC `(x:A) IN c` THEN
          UNDISCH_TAC `(c:A->bool) SUBSET group_carrier G` THEN SET_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN EXPAND_TAC "b" THEN
        ASM_SIMP_TAC[GROUP_INV_INV];
        SUBGOAL_THEN `(x:A) = group_mul G (group_mul G x b) (a:A)`
        SUBST1_TAC THENL
         [EXPAND_TAC "b" THEN
          ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                       GROUP_MUL_RID];
          ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN `(p:A->A)(group_mul G x b) IN group_carrier G` ASSUME_TAC
        THENL
         [UNDISCH_TAC `(h:A->bool) SUBSET group_carrier G` THEN
          MATCH_MP_TAC(SET_RULE `(y:A) IN h ==> h SUBSET g ==> y IN g`) THEN
          ASM_SIMP_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
          GROUP_MUL_LID]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`group_mul G (a:A)`; `h:A->bool`; `n:A measure_space`]
      PUSHFORWARD_MEASURE) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_SPACE_EQ THEN
    ASM_REWRITE_TAC[EXTENSION; FUN_EQ_THM; IN_ELIM_THM] THEN
    REWRITE_TAC[SUBSET_RESTRICT] THEN
    SUBGOAL_THEN
     `!t:A->bool. {x | x IN c /\ (p:A->A) x IN t} SUBSET group_carrier G`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `c:A->bool` THEN
      ASM_REWRITE_TAC[SUBSET_RESTRICT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IN_ELIM_THM]) in
  let hr_haarsub = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool) (c:A->bool)
      (p:A->A).
          topological_group G top /\ hausdorff_space top /\ radon_measure top m
          /\
          right_invariant_measure G m /\ h subgroup_of G /\ compact_in top h /\
          compact_in top c /\ ~measure_null m c /\ c SUBSET group_carrier G /\
          (!g k. g IN c /\ k IN h ==> group_mul G g k IN c) /\
          continuous_map (subtopology top c,subtopology top h) p /\
          (!g k. g IN c /\ k IN h
                 ==> p(group_mul G g k) = group_mul G (group_inv G k) (p g))
          ==> ?nu. haar_measure (subgroup_generated G h) (subtopology top h)
          nu`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `topspace(subtopology top (h:A->bool)) = h /\
                  topspace(subtopology top (c:A->bool)) = c`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC TOPSPACE_SUBTOPOLOGY_SUBSET THEN
      ASM_SIMP_TAC[COMPACT_IN_SUBSET_TOPSPACE];
      ALL_TAC] THEN
    SUBGOAL_THEN `!g:A. g IN c ==> (p:A->A) g IN h` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [UNDISCH_TAC `radon_measure top (m:A measure_space)` THEN
      REWRITE_TAC[radon_measure] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o
        CONJUNCT2) THEN
      MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `pushforward_measure (p:A->A) h (restrict_measure m c)` THEN
    REWRITE_TAC[haar_measure] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
        TOPOLOGICAL_GROUP_SUBGROUP;
                 HAUSDORFF_SPACE_SUBTOPOLOGY; COMPACT_SPACE_SUBTOPOLOGY;
                 COMPACT_IMP_LOCALLY_COMPACT_SPACE] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`top:A topology`; `subtopology top (h:A->bool)`;
                     `m:A measure_space`; `c:A->bool`; `p:A->A`]
        hr_radpush) THEN
      ASM_SIMP_TAC[HAUSDORFF_SPACE_SUBTOPOLOGY];
      MATCH_MP_TAC hr_linv THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`m:A measure_space`; `c:A->bool`; `p:A->A`; `h:A->bool`]
        hr_pfr) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[measure_null; SUBSET_REFL] THEN
      SUBGOAL_THEN `{x:A | x IN c /\ (p:A->A) x IN h} = c` SUBST1_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[measure_null]]) in
  let hr_haarsub2 = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (h:A->bool) (p:A->A).
          haar_measure G top m /\ right_invariant_measure G m /\
          h subgroup_of G /\ compact_in top h /\
          continuous_map (top,subtopology top h) p /\
          (!g k. g IN group_carrier G /\ k IN h
                 ==> p(group_mul G g k) = group_mul G (group_inv G k) (p g))
          ==> ?nu. haar_measure (subgroup_generated G h) (subtopology top h)
          nu`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    FIRST_ASSUM(MP_TAC o SPEC `group_id G:A` o
      GEN_REWRITE_RULE I [locally_compact_space]) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool` (X_CHOOSE_THEN `d:A->bool`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(d:A->bool) SUBSET group_carrier G /\ u SUBSET group_carrier
        G`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; OPEN_IN_SUBSET]; ALL_TAC] THEN
    ABBREV_TAC
     `c = IMAGE (\z. group_mul G (FST z) (SND z)) ((d:A->bool) CROSS h)` THEN
    SUBGOAL_THEN
     `!y:A. y IN c <=> ?x k. x IN d /\ k IN h /\ y = group_mul G x k`
    (LABEL_TAC "C") THENL
     [EXPAND_TAC "c" THEN REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET] THEN USE_THEN "C" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC hr_haarsub THEN
    MAP_EVERY EXISTS_TAC [`m:A measure_space`; `c:A->bool`; `p:A->A`] THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY] THEN
      REPEAT CONJ_TAC THENL
     [(* compact *)
      EXPAND_TAC "c" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `prod_topology (top:A topology) top` THEN
      ASM_REWRITE_TAC[COMPACT_IN_CROSS];
      (* not null *)
      DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                     `u:A->bool`] HAAR_MEASURE_OPEN_POS) THEN
      ASM_REWRITE_TAC[NOT_IMP] THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `c:A->bool` THEN
      ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      USE_THEN "C" (fun th -> REWRITE_TAC[th]) THEN
      MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
      SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID] THEN ASM SET_TAC[];
      (* closure under h *)
      MAP_EVERY X_GEN_TAC [`y:A`; `k:A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `j:A` STRIP_ASSUME_TAC)) ASSUME_TAC)
          THEN
      MAP_EVERY EXISTS_TAC [`x:A`; `group_mul G j k:A`] THEN
      ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC
          THEN
      ASM SET_TAC[];
      (* equivariance on c *)
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]]) in
  let hr_kkt = `\g:real^2^2.
      vector[vector[det g / abs(det g) * g$2$2 / sqrt(g$2$1 pow 2 + g$2$2 pow
          2);
                    --(det g / abs(det g) * g$2$1) /
                    sqrt(g$2$1 pow 2 + g$2$2 pow 2)];
             vector[g$2$1 / sqrt(g$2$1 pow 2 + g$2$2 pow 2);
                    g$2$2 / sqrt(g$2$1 pow 2 + g$2$2 pow 2)]]:real^2^2` in
  let hr_kkeq = prove
   (vsubst [hr_kkt,`kk:real^2^2->real^2^2`]
    `!g k:real^2^2. ~(det g = &0) /\ orthogonal_matrix k
                    ==> (kk:real^2^2->real^2^2)(g ** k) = kk g ** k`,
    REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN
    SUBGOAL_THEN `abs(det((g:real^2^2) ** k)) = abs(det g)` SUBST1_TAC THENL
     [REWRITE_TAC[DET_MUL; REAL_ABS_MUL] THEN
      FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP DET_ORTHOGONAL_MATRIX) THEN
      ASM_REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_1; REAL_MUL_RID];
      ALL_TAC] THEN
    UNDISCH_TAC `orthogonal_matrix(k:real^2^2)` THEN
    REWRITE_TAC[orthogonal_matrix; DET_MUL] THEN
    SIMP_TAC[CART_EQ; matrix_mul; transp; mat; LAMBDA_BETA; DIMINDEX_2;
             FORALL_2; SUM_2; VECTOR_2; ARITH] THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    UNDISCH_TAC `~(det(g:real^2^2) = &0)` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `((g:real^2^2)$2$1 * (k:real^2^2)$1$1 + g$2$2 * k$2$1) pow 2 +
      (g$2$1 * k$1$2 + g$2$2 * k$2$2) pow 2 = g$2$1 pow 2 + g$2$2 pow 2`
    SUBST1_TAC THENL
     [POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (g:real^2^2)$2$1 pow 2 + g$2$2 pow 2` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ARITH `&0 < (x:real) <=> &0 <= x /\ ~(x = &0)`;
       REAL_SOS_EQ_0] THEN
      SIMP_TAC[REAL_LE_ADD; REAL_LE_POW_2] THEN STRIP_TAC THEN
      UNDISCH_TAC `~(det(g:real^2^2) = &0)` THEN ASM_REWRITE_TAC[DET_2] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < sqrt((g:real^2^2)$2$1 pow 2 + g$2$2 pow 2)` MP_TAC THENL
     [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
    SPEC_TAC(`sqrt((g:real^2^2)$2$1 pow 2 + g$2$2 pow 2)`,`t:real`) THEN
    SUBGOAL_THEN `&0 < abs(det(g:real^2^2))` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM REAL_ABS_NZ]; ALL_TAC] THEN
    SPEC_TAC(`abs(det(g:real^2^2))`,`a:real`) THEN
    REWRITE_TAC[DET_2] THEN REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> not(is_forall(concl th)))))
        THEN
    CONV_TAC REAL_FIELD) in
  let hr_rm = prove
     (`(!m:real^N^M. ring_matrix real_ring m) /\
       (!(m1:real^N^M) (m2:real^P^N). ring_matrix_mul real_ring m1 m2 = m1 **
          m2)
         /\
       (!m:real^N^N. ring_matrix_det real_ring m = det m) /\
       (!x. ring_unit real_ring x <=> ~(x = &0))`,
      REWRITE_TAC[ring_matrix; ring_matrix_mul; matrix_mul; ring_matrix_det;
                  ring_det; det; ring_sign; sign; REAL_RING_SUM;
                  REAL_RING_PRODUCT; REAL_RING_CLAUSES; IN_UNIV] THEN
      SIMP_TAC[FIELD_UNIT; FIELD_REAL_RING; REAL_RING_CLAUSES; IN_UNIV]) in
  let hr_orth = prove
     (`!k:real^2^2.
         (!x y. (x * k$1$1 + y * k$2$1) pow 2 + (x * k$1$2 + y * k$2$2) pow 2 =
                x pow 2 + y pow 2) <=> orthogonal_matrix k`,
      GEN_TAC THEN REWRITE_TAC[ORTHOGONAL_MATRIX_ALT] THEN
      SIMP_TAC[CART_EQ; matrix_mul; transp; mat; LAMBDA_BETA; DIMINDEX_2;
               FORALL_2; SUM_2] THEN
      CONV_TAC NUM_REDUCE_CONV THEN EQ_TAC THENL
       [DISCH_TAC THEN
        FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`&1:real`; `&0:real`] th) THEN
          MP_TAC(SPECL [`&0:real`; `&1:real`] th) THEN MP_TAC(SPECL [`&1:real`;
            `&1:real`] th)) THEN
        CONV_TAC REAL_RING;
        STRIP_TAC THEN REPEAT GEN_TAC THEN
        POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
        CONV_TAC REAL_RING]) in
  let hr_glk = prove
   (`(!k:real^2^2. k IN group_carrier(general_linear_group real_ring) <=>
                   ~(det k = &0)) /\
     (!g h:real^2^2. group_mul (general_linear_group real_ring) g h = g ** h) /\
     (!k:real^2^2. orthogonal_matrix k
                   ==> group_inv (general_linear_group real_ring) k = transp k)
          /\
     {k:real^2^2 | orthogonal_matrix k} subgroup_of
       general_linear_group real_ring /\
     {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                   abs(det k) = &1 /\
                   !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                         (x * k$1$2 + y * k$2$2) pow 2 =
                         x pow 2 + y pow 2} =
     {k | orthogonal_matrix k}`,
    SUBGOAL_THEN `!k:real^2^2. k IN group_carrier(general_linear_group
                    real_ring) <=> ~(det k = &0)` ASSUME_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; hr_rm]; ALL_TAC] THEN
    SUBGOAL_THEN `!g h:real^2^2. group_mul (general_linear_group real_ring) g h
        =
                                 g ** h` ASSUME_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP; hr_rm]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_1 real_ring = mat 1:real^2^2` ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix_1; mat; REAL_RING_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN `!k:real^2^2. orthogonal_matrix k ==> ~(det k = &0)`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP DET_ORTHOGONAL_MATRIX) THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `!k:real^2^2. orthogonal_matrix k
                   ==> group_inv (general_linear_group real_ring) k = transp k`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_RINV_EQ; ORTHOGONAL_MATRIX_TRANSP] THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; hr_rm] THEN
      ASM_MESON_TAC[ORTHOGONAL_MATRIX]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[subgroup_of; SUBSET; IN_ELIM_THM; ORTHOGONAL_MATRIX_TRANSP]
        THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; hr_rm] THEN
      ASM_SIMP_TAC[ORTHOGONAL_MATRIX_ID; ORTHOGONAL_MATRIX_MUL];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; hr_orth] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `k:real^2^2` THEN
      ASM_CASES_TAC `orthogonal_matrix(k:real^2^2)` THEN ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP DET_ORTHOGONAL_MATRIX) THEN
          REAL_ARITH_TAC]) in
  let hr_ctk = prove
   (`!(top':B topology) (f:B->real^2^2).
       (!x. x IN topspace top' ==> orthogonal_matrix(f x)) /\
       (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
              ==> continuous_map (top',euclideanreal) (\x. f x$i$j))
       ==> continuous_map (top',general_linear_topology real_ring euclideanreal)
                          f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`top':B topology`; `real_ring`; `euclideanreal`;
                   `f:B->real^2^2`]
          CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY) THEN
    REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES; DIMINDEX_2] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[hr_glk] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `orthogonal_matrix((f:B->real^2^2) x)` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DET_ORTHOGONAL_MATRIX) THEN REAL_ARITH_TAC;
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x:B. (f:B->real^2^2) x$j$i` THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `orthogonal_matrix((f:B->real^2^2) x)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[hr_glk; transp; LAMBDA_BETA; DIMINDEX_2]]) in
  let hr_kc = prove
   (`compact_in (general_linear_topology real_ring euclideanreal)
                {k:real^2^2 | orthogonal_matrix k}`,
    let comp4 = BETA_RULE(MATCH_MP CONTINUOUS_MAP_EUCLIDEAN_COMPONENT
                  (ISPEC `euclidean:(real^4)topology` CONTINUOUS_MAP_ID)) in
    let ctac = REPEAT(FIRST
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW;
      REWRITE_TAC[comp4] THEN NO_TAC]) in
    let ltac = MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
               EXISTS_TAC `euclideanreal` THEN
               REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_SING] THEN ctac in
    SUBGOAL_THEN
       `{k:real^2^2 | orthogonal_matrix k} =
        IMAGE (\x:real^4. vector[vector[x$1; x$2]; vector[x$3; x$4]]:real^2^2)
         ({x:real^4 | x IN topspace euclidean /\ x$1 pow 2 + x$2 pow 2 IN {&1}}
           INTER
          {x:real^4 | x IN topspace euclidean /\ x$3 pow 2 + x$4 pow 2 IN {&1}}
            INTER
          {x:real^4 | x IN topspace euclidean /\ x$1 * x$3 + x$2 * x$4 IN
          {&0}})`
    ASSUME_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_INTER;
         TOPSPACE_EUCLIDEAN;
                    IN_UNIV; IN_SING; ORTHOGONAL_MATRIX_ALT] THEN
        X_GEN_TAC `k:real^2^2` THEN EQ_TAC THENL
         [DISCH_TAC THEN
          EXISTS_TAC `vector[(k:real^2^2)$1$1; k$1$2; k$2$1; k$2$2]:real^4` THEN
          POP_ASSUM MP_TAC THEN
          SIMP_TAC[CART_EQ; matrix_mul; transp; mat; LAMBDA_BETA; DIMINDEX_2;
                   FORALL_2; SUM_2; VECTOR_2; VECTOR_4] THEN
          CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RING;
          DISCH_THEN(X_CHOOSE_THEN `x:real^4` (CONJUNCTS_THEN2 SUBST1_TAC
          MP_TAC))
            THEN
          SIMP_TAC[CART_EQ; matrix_mul; transp; mat; LAMBDA_BETA; DIMINDEX_2;
                   FORALL_2; SUM_2; VECTOR_2] THEN
          CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RING];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `subtopology euclidean
      ({x:real^4 | x IN topspace euclidean /\ x$1 pow 2 + x$2 pow 2 IN {&1}}
            INTER
           {x:real^4 | x IN topspace euclidean /\ x$3 pow 2 + x$4 pow 2 IN {&1}}
            INTER
           {x:real^4 | x IN topspace euclidean /\ x$1 * x$3 + x$2 * x$4 IN
          {&0}})` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL; COMPACT_IN_EUCLIDEAN]
         THEN
      REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED; CLOSED_IN] THEN CONJ_TAC THENL
       [REWRITE_TAC[BOUNDED_POS; IN_INTER; IN_ELIM_THM; IN_SING] THEN
        EXISTS_TAC `&2:real` THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
        X_GEN_TAC `x:real^4` THEN STRIP_TAC THEN
        REWRITE_TAC[NORM_LE_SQUARE; DOT_4] THEN ASM_REAL_ARITH_TAC;
        REPEAT(MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC) THEN ltac];
      MATCH_MP_TAC hr_ctk THEN CONJ_TAC THENL
       [X_GEN_TAC `x:real^4` THEN REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER]
          THEN
        STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC
         `vector[vector[(x:real^4)$1; x$2]; vector[x$3; x$4]]:real^2^2` o
         GEN_REWRITE_RULE I [EXTENSION]) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:real^4` THEN
        ASM_REWRITE_TAC[IN_INTER];
        REPEAT GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
         [ASM_ARITH_TAC; ALL_TAC] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_2] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN REWRITE_TAC[comp4]]])
          in
  let hr_pc = prove
   (vsubst [hr_kkt,`kk:real^2^2->real^2^2`]
    `(!g:real^2^2. ~(det g = &0) ==> orthogonal_matrix(kk g)) /\
     continuous_map (general_linear_topology real_ring euclideanreal,
                     subtopology (general_linear_topology real_ring
          euclideanreal)
                                 {k:real^2^2 | orthogonal_matrix k})
                    (\g. transp((kk:real^2^2->real^2^2) g))`,
    let ent = prove
     (`!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
             ==> continuous_map (general_linear_topology real_ring
          euclideanreal,
                                 euclideanreal) (\g:real^2^2. g$i$j)`,
      SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY; TOPSPACE_EUCLIDEANREAL;
               REAL_RING_CLAUSES; DIMINDEX_2]) in
    let detc = prove
     (`continuous_map (general_linear_topology real_ring euclideanreal,
                       euclideanreal) (\g:real^2^2. det g)`,
      REWRITE_TAC[DET_2] THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
      CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC ent THEN ARITH_TAC) in
    let detc' = REWRITE_RULE[ETA_AX] detc in
    let nz = prove
     (`!g:real^2^2. ~(det g = &0)
                    ==> ~(abs(det g) = &0) /\
                        ~(sqrt(g$2$1 pow 2 + g$2$2 pow 2) = &0)`,
      GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[REAL_ABS_ZERO; SQRT_EQ_0] THEN
      REWRITE_TAC[REAL_SOS_EQ_0] THEN STRIP_TAC THEN
      UNDISCH_TAC `~(det(g:real^2^2) = &0)` THEN ASM_REWRITE_TAC[DET_2] THEN
      REAL_ARITH_TAC) in
    let ctac = REPEAT(FIRST
     [MATCH_ACCEPT_TAC detc; MATCH_ACCEPT_TAC detc';
      MATCH_MP_TAC ent THEN ARITH_TAC;
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; hr_glk] THEN BETA_TAC THEN
        SIMP_TAC[nz] THEN NO_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV THEN REPEAT CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_NEG;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS;
      MATCH_MP_TAC CONTINUOUS_MAP_SQRT;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW]) in
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 < (g:real^2^2)$2$1 pow 2 + g$2$2 pow 2` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_ARITH `&0 < (x:real) <=> &0 <= x /\ ~(x = &0)`;
         REAL_SOS_EQ_0] THEN
        SIMP_TAC[REAL_LE_ADD; REAL_LE_POW_2] THEN STRIP_TAC THEN
        UNDISCH_TAC `~(det(g:real^2^2) = &0)` THEN ASM_REWRITE_TAC[DET_2] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < sqrt((g:real^2^2)$2$1 pow 2 + g$2$2 pow 2) /\
                    sqrt(g$2$1 pow 2 + g$2$2 pow 2) pow 2 =
                    g$2$1 pow 2 + g$2$2 pow 2`
      MP_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
        ALL_TAC] THEN
      SPEC_TAC(`sqrt((g:real^2^2)$2$1 pow 2 + g$2$2 pow 2)`,`t:real`) THEN
      GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `~((t:real) = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[ORTHOGONAL_MATRIX_2; VECTOR_2] THEN
      UNDISCH_TAC `~(det(g:real^2^2) = &0)` THEN REWRITE_TAC[DET_2] THEN
      REWRITE_TAC[real_abs] THEN COND_CASES_TAC THEN
      UNDISCH_TAC `~((t:real) = &0)` THEN
      UNDISCH_TAC `t pow 2 = (g:real^2^2)$2$1 pow 2 + g$2$2 pow 2` THEN
      CONV_TAC REAL_FIELD;
      DISCH_TAC] THEN
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY; hr_glk] THEN
    ASM_SIMP_TAC[ORTHOGONAL_MATRIX_TRANSP] THEN
    MATCH_MP_TAC hr_ctk THEN
    ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; hr_glk;
                 ORTHOGONAL_MATRIX_TRANSP] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[transp; LAMBDA_BETA; DIMINDEX_2; ARITH; VECTOR_2] THEN ctac) in
  prove
   (`?nu. haar_measure
           (subgroup_generated (general_linear_group real_ring)
             {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                           abs(det k) = &1 /\
                           !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                                 (x * k$1$2 + y * k$2$2) pow 2 =
                                 x pow 2 + y pow 2})
           (subtopology (general_linear_topology real_ring euclideanreal)
             {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                           abs(det k) = &1 /\
                           !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                                 (x * k$1$2 + y * k$2$2) pow 2 =
                                 x pow 2 + y pow 2}) nu`,
    let pc' = CONV_RULE(DEPTH_CONV BETA_CONV) (CONJUNCT2 hr_pc)
    and kkeq' = CONV_RULE(DEPTH_CONV BETA_CONV) hr_kkeq in
    REWRITE_TAC[last(CONJUNCTS hr_glk)] THEN
    X_CHOOSE_THEN `m:(real^2^2)measure_space` STRIP_ASSUME_TAC
      EXISTS_HAAR_MEASURE_GL2_REAL_RIGHT_INVARIANT THEN
    MATCH_MP_TAC hr_haarsub2 THEN
    EXISTS_TAC `m:(real^2^2)measure_space` THEN
    EXISTS_TAC (vsubst [hr_kkt,`kk:real^2^2->real^2^2`]
      `\g:real^2^2. transp((kk:real^2^2->real^2^2) g)`) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[hr_glk; hr_kc; pc'] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[hr_glk; kkeq'; MATRIX_TRANSP_MUL]);;

let EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_RATIONAL =
  let hx_rmminv = prove
   (`!(R:B ring) (K:C ring) (h:B->C) (m:B^N^N).
          ring_homomorphism(R,K) h /\ m IN group_carrier(general_linear_group R)
          ==> ring_matrix_map h (ring_matrix_inv R m) =
              ring_matrix_inv K (ring_matrix_map h m)`,
    (* Library/matrix_groups.ml *)
    ACCEPT_TAC RING_MATRIX_MAP_INV) in
  let hx_cmglm = prove
   (`!(r:A ring) (s:B ring) (top1:A topology) (top2:B topology) (h:A->B).
          topspace top1 = ring_carrier r /\ topspace top2 = ring_carrier s /\
          ring_homomorphism(r,s) h /\ continuous_map (top1,top2) h
          ==> continuous_map (general_linear_topology r top1:(A^N^N)topology,
                              general_linear_topology s top2)
                             (ring_matrix_map h)`,
    let cmo = prove
     (`!t1 t2 t3 (f:X->Y) (g:Y->Z) (h:X->Z).
          continuous_map (t1,t2) f /\ continuous_map (t2,t3) g /\
          (!x. h x = g(f x))
          ==> continuous_map (t1,t3) h`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(h:X->Z) = (g:Y->Z) o (f:X->Y)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[FUN_EQ_THM; o_THM];
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `t2:Y topology` THEN
        ASM_REWRITE_TAC[]]) in
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
                 TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)
         THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THENL
     [EXISTS_TAC `\g:A^N^N. (h:A->B)(g$i$j)` THEN
      ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                   RING_MATRIX_MAP_COMPONENT] THEN
      MATCH_MP_TAC(INST_TYPE [`:A`,`:Y`] cmo) THEN
      MAP_EVERY EXISTS_TAC [`top1:A topology`; `\g:A^N^N. g$i$j`; `h:A->B`];
      EXISTS_TAC `\g:A^N^N. (h:A->B)((ring_matrix_inv r g)$i$j)` THEN
      ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; RING_MATRIX_MAP_COMPONENT;
                   GSYM(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
                          hx_rmminv)] THEN
      MATCH_MP_TAC(INST_TYPE [`:A`,`:Y`] cmo) THEN
      MAP_EVERY EXISTS_TAC
       [`top1:A topology`; `\g:A^N^N. (ring_matrix_inv r g)$i$j`; `h:A->B`]]
    THEN ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY]) in
  let hx_qcx = prove
   (`RESTRICTION (ring_carrier rational_field) Cx IN
     complex_embeddings rational_field`,
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL]
      THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES; COMPLEX_RING_CLAUSES;
                SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; RESTRICTION; IN_UNIV] THEN
    SIMP_TAC[RATIONAL_CLOSED; CX_NEG; CX_ADD; CX_MUL]) in
  let hx_qemb = prove
   (`complex_embeddings rational_field =
     {RESTRICTION (ring_carrier rational_field) Cx}`,
    SUBGOAL_THEN `subfield_generated real_ring {} = rational_field` ASSUME_TAC
    THENL
     [REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ; REAL_RING_CLAUSES];
      ALL_TAC] THEN
    MP_TAC RATIONAL_FIELD_COMPLEX_EMBEDDINGS THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_SING; NOT_IN_EMPTY] THEN
    X_GEN_TAC `g:real->complex` THEN EQ_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
      X_GEN_TAC `x:real` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(g:real->complex) IN complex_embeddings rational_field` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
      ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[hx_qcx]]) in
  let hx_carrier =
    let cnje0 = prove
     (`RESTRICTION (ring_carrier rational_field)
         (cnj o RESTRICTION (ring_carrier rational_field) Cx) =
       RESTRICTION (ring_carrier rational_field) Cx`,
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION; o_THM; CNJ_CX]) in
    prove
   (`!z:(real->complex)->complex.
          z IN ring_carrier(infinite_adele_ring rational_field) <=>
          z = RESTRICTION (complex_embeddings rational_field)
                (\e. Cx(Re(z (RESTRICTION (ring_carrier rational_field) Cx))))`,
    GEN_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_RING; hx_qemb; IN_ELIM_THM; IN_SING;
                NOT_IN_EMPTY;
                cartesian_product; IN_UNIV; FORALL_UNWIND_THM2; cnje0] THEN
    ABBREV_TAC `e0 = RESTRICTION (ring_carrier rational_field) Cx` THEN
    REWRITE_TAC[EXTENSIONAL; IN_SING; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [FUN_EQ_THM] THEN
    REWRITE_TAC[RESTRICTION; IN_SING; NOT_IN_EMPTY] THEN
    EQ_TAC THEN STRIP_TAC THENL
     [X_GEN_TAC `e:real->complex` THEN COND_CASES_TAC THENL
       [FIRST_X_ASSUM SUBST1_TAC THEN
        UNDISCH_TAC `(z:(real->complex)->complex) e0 = cnj(z e0)` THEN
        REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX; RE_CNJ; IM_CNJ] THEN
        REAL_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM ACCEPT_TAC];
      FIRST_X_ASSUM(fun th -> ONCE_REWRITE_TAC[th]) THEN
      SIMP_TAC[CNJ_CX]]) in
  let hx_im0 = prove
   (`!z:(real->complex)->complex.
          z IN ring_carrier(infinite_adele_ring rational_field)
          ==> Im(z (RESTRICTION (ring_carrier rational_field) Cx)) = &0`,
    GEN_TAC THEN REWRITE_TAC[hx_carrier] THEN
    DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION; hx_qcx; IM_CX]) in
  let hx_iso = prove
   (`ring_isomorphisms (real_ring,infinite_adele_ring rational_field)
       ((\t:real. RESTRICTION (complex_embeddings rational_field) (\e. Cx t)),
        (\z:(real->complex)->complex.
            Re(z (RESTRICTION (ring_carrier rational_field) Cx))))`,
    REWRITE_TAC[ring_isomorphisms; ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                REAL_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC(tl(CONJUNCTS INFINITE_ADELE_RING)) THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION; hx_qcx; CX_NEG; CX_ADD; CX_MUL; RE_CX; RE_NEG;
             RE_ADD] THEN
    TRY(ONCE_REWRITE_TAC[hx_carrier] THEN
        REWRITE_TAC[RESTRICTION; hx_qcx; RE_CX] THEN NO_TAC) THEN
    TRY(ASM_SIMP_TAC[complex_mul; RE; hx_im0; REAL_MUL_LZERO;
                     REAL_SUB_RZERO] THEN NO_TAC) THEN
    ASM_MESON_TAC[hx_carrier]) in
  let hx_homeo =
    let cxc = prove
     (`continuous_map (euclideanreal,euclidean) (\x:real. Cx x)`,
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL] THEN
      REWRITE_TAC[DIMINDEX_2] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(i:num) = 1 \/ i = 2` (DISJ_CASES_THEN SUBST1_TAC) THENL
       [ASM_ARITH_TAC;
        REWRITE_TAC[GSYM RE_DEF; RE_CX; CONTINUOUS_MAP_ID; ETA_AX];
        REWRITE_TAC[GSYM IM_DEF; IM_CX; CONTINUOUS_MAP_REAL_CONST]])
    and rec_re = prove
     (`continuous_map (euclidean,euclideanreal) Re`,
      MP_TAC(ISPEC `euclidean:complex topology` CONTINUOUS_MAP_ID) THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2] THEN
      DISCH_THEN(MP_TAC o SPEC `1`) THEN
      REWRITE_TAC[ARITH; I_DEF; GSYM RE_DEF; ETA_AX]) in
    prove
   (`homeomorphic_maps (euclideanreal,infinite_adele_topology rational_field)
       ((\t:real. RESTRICTION (complex_embeddings rational_field) (\e. Cx t)),
        (\z:(real->complex)->complex.
            Re(z (RESTRICTION (ring_carrier rational_field) Cx))))`,
    MP_TAC hx_iso THEN
    REWRITE_TAC[ring_isomorphisms; ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                REAL_RING_CLAUSES; IN_UNIV] THEN
    STRIP_TAC THEN
    REWRITE_TAC[homeomorphic_maps; infinite_adele_topology;
                TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEANREAL; IN_UNIV;
                IN_INTER] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE;
                      TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      SIMP_TAC[RESTRICTION; cxc];
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      SUBGOAL_THEN
       `(\z:(real->complex)->complex.
           Re(z (RESTRICTION (ring_carrier rational_field) Cx))) =
        Re o (\z. z (RESTRICTION (ring_carrier rational_field) Cx))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclidean:complex topology` THEN REWRITE_TAC[rec_re] THEN
      MP_TAC(ISPECL [`(\g. euclidean):(real->complex)->complex topology`;
                     `complex_embeddings rational_field`;
                     `RESTRICTION (ring_carrier rational_field) Cx`]
             CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      REWRITE_TAC[hx_qcx]]) in
  let hx_gliso = prove
   (`!(r:A ring) (r':B ring) f g.
          ring_isomorphisms (r,r') (f,g)
          ==> group_isomorphisms
               (general_linear_group r:(A^N^N)group,general_linear_group r')
               (ring_matrix_map f,ring_matrix_map g)`,
    (* Library/matrix_groups.ml *)
    ACCEPT_TAC GROUP_ISOMORPHISMS_GENERAL_LINEAR_GROUP) in
  let hx_glhomeo = prove
   (`!(r:A ring) (r':B ring) top top' f g.
          topspace top = ring_carrier r /\ topspace top' = ring_carrier r' /\
          ring_isomorphisms (r,r') (f,g) /\ homeomorphic_maps (top,top') (f,g)
          ==> homeomorphic_maps
               (general_linear_topology r top:(A^N^N)topology,
                general_linear_topology r' top')
               (ring_matrix_map f,ring_matrix_map g)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP hx_gliso) THEN
    REWRITE_TAC[group_isomorphisms] THEN STRIP_TAC THEN
    REWRITE_TAC[homeomorphic_maps; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_isomorphisms; homeomorphic_maps]) THEN
    CONJ_TAC THEN MATCH_MP_TAC hx_cmglm THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`?ma:(((real->complex)->complex)^2^2)measure_space.
          haar_measure
           (general_linear_group (infinite_adele_ring rational_field))
           (general_linear_topology (infinite_adele_ring rational_field)
             (infinite_adele_topology rational_field)) ma`,
    X_CHOOSE_THEN `m:(real^2^2)measure_space` (ASSUME_TAC o CONJUNCT1)
      EXISTS_HAAR_MEASURE_GL2_REAL_RIGHT_INVARIANT THEN
    ABBREV_TAC `phr = \t:real. RESTRICTION (complex_embeddings rational_field)
                                 (\e. Cx t)` THEN
    ABBREV_TAC
     `psr = \z:(real->complex)->complex.
              Re(z (RESTRICTION (ring_carrier rational_field) Cx))` THEN
    EXISTS_TAC
     `pushforward_measure
        (ring_matrix_map (phr:real->(real->complex)->complex):
           real^2^2->((real->complex)->complex)^2^2)
        (group_carrier
          (general_linear_group (infinite_adele_ring rational_field)))
        (m:(real^2^2)measure_space)` THEN
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC
     [`general_linear_group real_ring:(real^2^2)group`;
      `general_linear_topology real_ring euclideanreal:(real^2^2)topology`] THEN
    ASM_REWRITE_TAC[group_isomorphism; HOMEOMORPHIC_MAP_MAPS] THEN
    CONJ_TAC THEN
    EXISTS_TAC `ring_matrix_map (psr:((real->complex)->complex)->real):
                ((real->complex)->complex)^2^2->real^2^2` THENL
     [MATCH_MP_TAC hx_gliso THEN MAP_EVERY EXPAND_TAC ["phr"; "psr"] THEN
      REWRITE_TAC[hx_iso];
      MATCH_MP_TAC hx_glhomeo THEN MAP_EVERY EXPAND_TAC ["phr"; "psr"] THEN
      REWRITE_TAC[hx_iso; hx_homeo; TOPSPACE_EUCLIDEANREAL;
                  REAL_RING_CLAUSES; infinite_adele_topology;
                  TOPSPACE_SUBTOPOLOGY] THEN
      MATCH_MP_TAC(SET_RULE
       `(s:((real->complex)->complex)->bool) SUBSET t ==> t INTER s = s`) THEN
      REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN] THEN
      REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[]]);;

let EXISTS_HAAR_MEASURE_GL_FINITE_ADELE =
  let ADH_TOPRING_MUL_HOMEO = prove
   (`!(r:A ring) top a.
          topological_ring r top /\ ring_unit r a
          ==> homeomorphic_map (top,top) (ring_mul r a)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
    EXISTS_TAC `ring_mul r (ring_inv r a):A->A` THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!b:A. b IN ring_carrier r ==> continuous_map (top,top) (ring_mul r b)`
    ASSUME_TAC THENL
     [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x. b,x)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (top:A topology) top` THEN ASM_REWRITE_TAC[]
          THEN
      REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
      ALL_TAC] THEN
    REWRITE_TAC[homeomorphic_maps] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RINV;
                 RING_MUL_LID]) in
  let ADH_IMAGE_MUL_1 = prove
   (`!(r:A ring) s. s SUBSET ring_carrier r ==> IMAGE (ring_mul r (ring_1 r)) s
       = s`,
    REWRITE_TAC[SUBSET; EXTENSION; IN_IMAGE] THEN MESON_TAC[RING_MUL_LID]) in
  let ADH_FACT_SUC_IMAGE = prove
   (`!(r:A ring) s n. s subring_of r
       ==> IMAGE (ring_mul r (ring_of_num r (FACT(SUC n)))) s SUBSET
           IMAGE (ring_mul r (ring_of_num r (FACT n))) s`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul r (ring_of_num r (SUC n)) (x:A)` THEN CONJ_TAC THENL
     [REWRITE_TAC[FACT; RING_OF_NUM_MUL] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_NUM] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      REWRITE_TAC[RING_OF_NUM];
      ASM_MESON_TAC[subring_of; IN_SUBRING_NUM]]) in
  let ADH_MUL_IMAGE_OCS = prove
   (`!(r:A ring) top s c. topological_ring r top /\ ring_unit r c /\
       s subring_of r /\ open_in top s /\ compact_in top s
       ==> IMAGE (ring_mul r c) s subgroup_of ring_additive_group r /\
           open_in top (IMAGE (ring_mul r c) s) /\
           compact_in top (IMAGE (ring_mul r c) s)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `homeomorphic_map (top,top) (ring_mul (r:A ring) c)`
    ASSUME_TAC THENL [ASM_MESON_TAC[ADH_TOPRING_MUL_HOMEO]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->bool) SUBSET topspace top` ASSUME_TAC THENL
     [ASM_MESON_TAC[OPEN_IN_SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[HOMEOMORPHIC_MAP_OPENNESS; HOMEOMORPHIC_MAP_COMPACTNESS] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ring_additive_group (r:A ring)` THEN
    ASM_SIMP_TAC[SUBRING_IMP_SUBGROUP_ADDITIVE] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB; RING_MUL_RNEG; RING_MUL_RZERO]) in
  let ADH_FA_NUM_UNIT = prove
   (`!(k:A ring) n. number_field k /\ ~(n = 0)
       ==> ring_unit (finite_adele_ring (ring_of_integers k))
                     (ring_of_num (finite_adele_ring (ring_of_integers k)) n)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD; RING_OF_NUM;
                 RING_OF_NUM_EQ_0] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[number_field]) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO]) in
  let ADH_FA_RING_OF_NUM = prove
   (`!(r:A ring) m.
          ring_of_num (finite_adele_ring r) m =
          RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
           (\P. ring_of_num (fraction_ring(adic_completion_ring r P)) m)`,
    GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_of_num; FINITE_ADELE_RING] THEN BETA_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN BETA_TAC THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]) in
  let ADH_FACT_IN_IDEAL_POW = prove
   (`!(r:A ring) P N.
          ring_ideal r P /\ FINITE(ring_carrier(quotient_ring r P))
          ==> ?m. !n. m <= n ==> ring_of_num r (FACT n) IN ideal_pow r P N`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `quotient_ring r (P:A->bool)` RING_CHAR_FINITE) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `c = ring_char(quotient_ring r (P:A->bool))` THEN DISCH_TAC THEN
    EXISTS_TAC `c EXP N` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `c EXP N`] DIVIDES_FACT) THEN
    ASM_SIMP_TAC[LE_1; EXP_EQ_0] THEN
    REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
    SUBGOAL_THEN
     `!m p. ring_of_num r (m EXP p) = ring_pow r (ring_of_num (r:A ring) m) p`
    ASSUME_TAC THENL
     [GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[EXP; ring_pow; RING_OF_NUM_1; RING_OF_NUM_MUL];
      ASM_REWRITE_TAC[RING_OF_NUM_MUL]] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_OF_NUM; RING_POW_IN_IDEAL_POW;
                 GSYM RING_CHAR_QUOTIENT_RING_DIVIDES; DIVIDES_REFL]) in
  let ADH_ADIC_COMPONENT = prove
   (`!(r:A ring) P N m b.
          ring_ideal r P /\ ring_of_num r m IN ideal_pow r P N /\
          b IN ring_carrier(adic_completion_ring r P)
          ==> ring_sub (fraction_ring(adic_completion_ring r P))
               (ring_0 (fraction_ring(adic_completion_ring r P)))
               (ring_mul (fraction_ring(adic_completion_ring r P))
                 (ring_of_num (fraction_ring(adic_completion_ring r P)) m)
                 (ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a} b))
              IN IMAGE (ring_fractionate (adic_completion_ring r P)
                          {a | ring_regular (adic_completion_ring r P) a})
                       (ideal_pow (adic_completion_ring r P)
                         (ideal_generated (adic_completion_ring r P)
                           (IMAGE (adic_completion_ring_map r P) P)) N)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `s = adic_completion_ring (r:A ring) P` THEN
    ABBREV_TAC `f = ring_fractionate (s:(num->A->bool) ring) {a | ring_regular s
        a}` THEN
    SUBGOAL_THEN `ring_homomorphism (s,fraction_ring s)
                    (f:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)`
     (fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
       [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
        RING_HOMOMORPHISM_RING_OF_NUM]) THENL
     [EXPAND_TAC "f" THEN REWRITE_TAC[fraction_ring] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FRACTIONATE THEN
      REWRITE_TAC[RING_MULTSYS_REGULAR];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism (r,s) (adic_completion_ring_map r
        (P:A->bool))`
     (fun th -> ASSUME_TAC th THEN
                ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)) THENL
     [EXPAND_TAC "s" THEN MATCH_MP_TAC
         RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (adic_completion_ring_map r P) (P:A->bool) SUBSET
        ring_carrier s`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
        check (is_comb o concl)) THEN
      MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] RING_IDEAL_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num s m IN ideal_pow s (ideal_generated s
                    (IMAGE (adic_completion_ring_map r P) (P:A->bool))) N`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:(num->A->bool) ring`;
        `adic_completion_ring_map r (P:A->bool)`; `P:A->bool`;
        `ideal_generated s (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
        `N:num`] IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
       [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC `ring_of_num r m:A`) THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_sub s (ring_0 s) (ring_mul s (ring_of_num s m)
        (b:num->A->bool))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_0; RING_MUL; RING_OF_NUM];
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; IN_RING_IDEAL_0] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
          ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]]) in
  let ADH_NBHD_COMPONENT = prove
   (`!(r:A ring) P w.
          dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
          FINITE(ring_carrier(quotient_ring r P)) /\
          open_in (adic_completion_field_topology r P) w /\
          ring_0 (fraction_ring (adic_completion_ring r P)) IN w
          ==> ?m. !n a. m <= n /\
                        a IN IMAGE (ring_fractionate (adic_completion_ring r P)
                                     {a | ring_regular (adic_completion_ring r
                                         P) a})
                                   (ring_carrier(adic_completion_ring r P))
                        ==> ring_mul (fraction_ring (adic_completion_ring r P))
                             (ring_of_num (fraction_ring (adic_completion_ring r
                                 P))
                               (FACT n)) a IN w`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
      `w:((num->A->bool)#(num->A->bool)->bool)->bool`;
      `ring_0 (fraction_ring (adic_completion_ring (r:A ring) P))`]
     ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `N:num`] ADH_FACT_IN_IDEAL_POW) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `a:(num->A->bool)#(num->A->bool)->bool`] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:num->A->bool` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))
         THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `N:num`) THEN REWRITE_TAC[LE_REFL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_NUM; fraction_ring] THEN
      MATCH_MP_TAC RING_FRACTIONATE_IN_CARRIER THEN
      ASM_REWRITE_TAC[RING_MULTSYS_REGULAR];
      MATCH_MP_TAC ADH_ADIC_COMPONENT THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]]) in
  let ADH_NBHD = prove
   (`!k:A ring. number_field k
     ==> !v. open_in (finite_adele_topology (ring_of_integers k)) v /\
             ring_0 (finite_adele_ring (ring_of_integers k)) IN v
             ==> ?n. IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                      (ring_of_num (finite_adele_ring (ring_of_integers k))
                                   (FACT n)))
                     (integral_finite_adeles (ring_of_integers k)) SUBSET v`,
    X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
    X_GEN_TAC `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain (ring_of_integers (k:A ring))` ASSUME_TAC
        THENL
     [ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `ring_0 (finite_adele_ring (ring_of_integers (k:A ring)))` o
      GEN_REWRITE_RULE I [MATCH_MP OPEN_IN_FINITE_ADELE_TOPOLOGY
        (ASSUME `dedekind_domain (ring_of_integers (k:A ring))`)]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `w:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "open") (CONJUNCTS_THEN2 (LABEL_TAC "fin")
       (CONJUNCTS_THEN2 (LABEL_TAC "zero" o BETA_RULE o
          REWRITE_RULE[FINITE_ADELE_RING; RESTRICTION_IN_CARTESIAN_PRODUCT;
                       IN_ELIM_THM])
        (LABEL_TAC "sub"))))) THEN
    SUBGOAL_THEN
     `!P. ?m. prime_ideal (ring_of_integers k) P /\
              ~(P = {ring_0 (ring_of_integers (k:A ring))})
              ==> !n a. m <= n /\
                    a IN IMAGE
                     (ring_fractionate (adic_completion_ring (ring_of_integers
                         k) P)
                      {a | ring_regular (adic_completion_ring (ring_of_integers
                          k) P) a})
                     (ring_carrier(adic_completion_ring (ring_of_integers k) P))
                    ==> ring_mul
                         (fraction_ring (adic_completion_ring (ring_of_integers
                             k) P))
                         (ring_of_num
                           (fraction_ring (adic_completion_ring
                               (ring_of_integers k) P))
                           (FACT n)) a IN w P`
    MP_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
      STRIP_TAC THEN MATCH_MP_TAC ADH_NBHD_COMPONENT THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `M:(A->bool)->num` (LABEL_TAC "M"))] THEN
    SUBGOAL_THEN
     `?a. !P. prime_ideal (ring_of_integers k) P /\
              ~(P = {ring_0 (ring_of_integers (k:A ring))}) /\
              ~(w P = IMAGE
                       (ring_fractionate (adic_completion_ring (ring_of_integers
                           k) P)
                        {a | ring_regular (adic_completion_ring
                            (ring_of_integers k) P) a})
                       (ring_carrier (adic_completion_ring (ring_of_integers k)
                           P)))
              ==> (M:(A->bool)->num) P <= a`
    (X_CHOOSE_THEN `n:num` (LABEL_TAC "bd")) THENL
     [REMOVE_THEN "fin" (MP_TAC o MATCH_MP (ISPEC `M:(A->bool)->num`
         FINITE_IMAGE)) THEN
      REWRITE_TAC[num_FINITE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `n:num` THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    DISCH_THEN(LABEL_TAC "x" o CONJUNCT2) THEN
    REMOVE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[FINITE_ADELE_RING; ADH_FA_RING_OF_NUM] THEN BETA_TAC THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN BETA_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN BETA_TAC THEN
    REMOVE_THEN "x" (MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    ASM_CASES_TAC
     `w (P:A->bool) =
      IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers (k:A
          ring)) P)
              {a | ring_regular (adic_completion_ring (ring_of_integers k) P)
                  a})
            (ring_carrier (adic_completion_ring (ring_of_integers k) P))` THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_SIMP_TAC[SUBRING_ADIC_COMPLETION_INTEGERS; IN_SUBRING_NUM];
      REMOVE_THEN "M" (MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let hx_h3basic = prove
   (`!k:A ring.
          number_field k
          ==> topological_group
               (general_linear_group (finite_adele_ring (ring_of_integers k))
                :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)group)
               (general_linear_topology (finite_adele_ring (ring_of_integers k))
                  (finite_adele_topology (ring_of_integers k))) /\
              hausdorff_space
               (general_linear_topology (finite_adele_ring (ring_of_integers k))
                  (finite_adele_topology (ring_of_integers k))
                :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
                 topology) /\
              second_countable
               (general_linear_topology (finite_adele_ring (ring_of_integers k))
                  (finite_adele_topology (ring_of_integers k))
                :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
                 topology)`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `dedekind_domain (ring_of_integers (k:A ring))` ASSUME_TAC
    THENL [ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD]; ALL_TAC] THEN
    ASM_SIMP_TAC[HAUSDORFF_SPACE_GENERAL_LINEAR_FINITE_ADELE_TOPOLOGY;
                 SECOND_COUNTABLE_GENERAL_LINEAR_FINITE_ADELE_TOPOLOGY;
                 COUNTABLE_RING_OF_INTEGERS] THEN
    MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)`
      TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
    ASM_REWRITE_TAC[topological_ring] THEN SIMP_TAC[]) in
  let hx_ident = RING_RULE
     `!r a b c d:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                    c IN ring_carrier r /\ d IN ring_carrier r
       ==> ring_sub r (ring_mul r a b) (ring_mul r c d) =
           ring_add r (ring_mul r b (ring_sub r a c))
                      (ring_mul r c (ring_sub r b d))` in
  let hx_back = RING_RULE
     `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                ==> ring_add r (ring_sub r a b) b = a` in
  let hx_ifacts = prove
   (`!(k:A ring) n (J:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool).
          number_field k /\
          J = IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                     (ring_of_num (finite_adele_ring (ring_of_integers k))
                                  (FACT n)))
                    (integral_finite_adeles (ring_of_integers k))
          ==> J subgroup_of ring_additive_group
                              (finite_adele_ring (ring_of_integers k)) /\
              open_in (finite_adele_topology (ring_of_integers k)) J /\
              compact_in (finite_adele_topology (ring_of_integers k)) J /\
              closed_in (finite_adele_topology (ring_of_integers k)) J /\
              J SUBSET integral_finite_adeles (ring_of_integers k) /\
              (!x y. x IN integral_finite_adeles (ring_of_integers k) /\
                     y IN J
                     ==> ring_mul (finite_adele_ring (ring_of_integers k)) x y
                         IN J)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain (ring_of_integers (k:A ring))` ASSUME_TAC
    THENL [ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`finite_adele_ring (ring_of_integers (k:A ring))`;
      `finite_adele_topology (ring_of_integers (k:A ring))`;
      `integral_finite_adeles (ring_of_integers (k:A ring))`;
      `ring_of_num (finite_adele_ring (ring_of_integers (k:A ring))) (FACT n)`]
     ADH_MUL_IMAGE_OCS) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING; ADH_FA_NUM_UNIT;
      FACT_NZ; INTEGRAL_FINITE_ADELES_SUBRING; OPEN_IN_INTEGRAL_FINITE_ADELES;
      COMPACT_IN_INTEGRAL_FINITE_ADELES;
      RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN;
        HAUSDORFF_SPACE_FINITE_ADELE_TOPOLOGY;
                 IMP_CONJ] THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
        THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      ASSUME_TAC(SPEC `FACT n` (MATCH_MP IN_SUBRING_NUM th)) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[subring_of] th)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    ASM_SIMP_TAC[] THEN
    X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    DISCH_TAC THEN
    X_GEN_TAC `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
                  (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) z` THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        ring_carrier (finite_adele_ring (ring_of_integers (k:A ring))) /\
      z IN ring_carrier (finite_adele_ring (ring_of_integers k)) /\
      ring_of_num (finite_adele_ring (ring_of_integers k)) (FACT n) IN
        ring_carrier (finite_adele_ring (ring_of_integers k))`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_MUL_SYM; RING_MUL_ASSOC]) in
  let hx_prodj = prove
   (`!(r:A ring) (z:A->bool) (j:A->bool) (g:A^N^N) (h:A^N^N).
          z subring_of r /\ j subgroup_of ring_additive_group r /\ j SUBSET z /\
          (!x y. x IN z /\ y IN j ==> ring_mul r x y IN j) /\
          ring_matrix r g /\ ring_matrix r h /\
          (!i l. 1 <= i /\ i <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
                 ==> ring_sub r (g$i$l) ((ring_matrix_1 r:A^N^N)$i$l) IN j /\
                     ring_sub r (h$i$l) ((ring_matrix_1 r:A^N^N)$i$l) IN j)
          ==> !i l. 1 <= i /\ i <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
                    ==> ring_sub r ((ring_matrix_mul r g h)$i$l)
                                   ((ring_matrix_1 r:A^N^N)$i$l) IN j`,
    let ident = RING_RULE
     `!r a b c d:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                    c IN ring_carrier r /\ d IN ring_carrier r
       ==> ring_sub r (ring_mul r a b) (ring_mul r c d) =
           ring_add r (ring_mul r b (ring_sub r a c))
                      (ring_mul r c (ring_sub r b d))`
    and back = RING_RULE
     `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                ==> ring_add r (ring_sub r a b) b = a` in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ASSUME `(j:A->bool) subgroup_of ring_additive_group r`) THEN
    REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    MP_TAC(ASSUME `(z:A->bool) subring_of r`) THEN
    REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix r (ring_matrix_1 r:A^N^N)` ASSUME_TAC THENL
     [SIMP_TAC[ring_matrix; RING_MATRIX_1_COMPONENT] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i l. 1 <= i /\ i <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> (ring_matrix_1 r:A^N^N)$i$l IN z`
    ASSUME_TAC THENL
     [SIMP_TAC[RING_MATRIX_1_COMPONENT] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `z:A->bool`; `0`] IN_SUBRING_NUM) THEN
      ASM_REWRITE_TAC[ring_of_num];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i l. 1 <= i /\ i <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> (h:A^N^N)$i$l IN z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `(h:A^N^N)$i$l`;
                     `(ring_matrix_1 r:A^N^N)$i$l`] back) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[ring_matrix]; DISCH_THEN(SUBST1_TAC o SYM)]
          THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_matrix_1 r:A^N^N`; `ring_matrix_1 r:A^N^N`;
                   `i:num`; `l:num`] RING_MATRIX_MUL_COMPONENT) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (GSYM RING_SUM_SUB) o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SMT_TAC[ring_matrix];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `\x:A. x IN j`]
        RING_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[IN_NUMSEG] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ident o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[ring_matrix]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]) in
  let hx_usub = prove
   (`!(r:A ring) (z:A->bool) (j:A->bool) (u:A^N^N->bool).
          z subring_of r /\ j subgroup_of ring_additive_group r /\ j SUBSET z /\
          (!x y. x IN z /\ y IN j ==> ring_mul r x y IN j) /\
          u = {g | g IN group_carrier(general_linear_group r) /\
                   !i l. 1 <= i /\ i <= dimindex(:N) /\
                         1 <= l /\ l <= dimindex(:N)
                         ==> ring_sub r (g$i$l) ((ring_matrix_1 r:A^N^N)$i$l)
                             IN j /\
                             ring_sub r ((ring_matrix_inv r g)$i$l)
                                        ((ring_matrix_1 r:A^N^N)$i$l) IN j}
          ==> u subgroup_of general_linear_group r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN
     `!g:A^N^N. g IN group_carrier(general_linear_group r) ==> ring_matrix r g`
    ASSUME_TAC THENL [SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    MAP_EVERY (fun th -> MP_TAC(ISPEC `general_linear_group (r:A
        ring):(A^N^N)group` th))
     [GROUP_ID; GROUP_INV; GROUP_MUL; GROUP_INV_INV; GROUP_INV_MUL;
         GROUP_INV_ID] THEN
    REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN REPEAT DISCH_TAC THEN
    REWRITE_TAC[subgroup_of; CONJUNCT2 GENERAL_LINEAR_GROUP; SUBSET;
        IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN SIMP_TAC[RING_MATRIX_1_COMPONENT] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_0; RING_1] THEN
      MP_TAC(ASSUME `(j:A->bool) subgroup_of ring_additive_group r`) THEN
      SIMP_TAC[subgroup_of; RING_ADDITIVE_GROUP];
      X_GEN_TAC `g:A^N^N` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`g:A^N^N`; `h:A^N^N`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;
                  FORALL_AND_THM] THEN
      CONJ_TAC THEN MATCH_MP_TAC hx_prodj THEN EXISTS_TAC `z:A->bool` THEN
      ASM_SIMP_TAC[]]) in
  let hx_uoc = prove
   (`!(k:A ring) n (J:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)
       (u:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->bool).
          number_field k /\
          J = IMAGE (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
          (ring_of_num (finite_adele_ring (ring_of_integers (k:A ring))) (FACT
          n))) (integral_finite_adeles (ring_of_integers (k:A ring))) /\
          u = {g | g IN group_carrier(general_linear_group (finite_adele_ring
          (ring_of_integers (k:A ring)))) /\
                   !i l. 1 <= i /\ i <= dimindex(:N) /\
                         1 <= l /\ l <= dimindex(:N)
                         ==> ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) (g$i$l) ((ring_matrix_1 (finite_adele_ring (ring_of_integers
          (k:A ring))):((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)$i$l)
                             IN J /\
                             ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) ((ring_matrix_inv (finite_adele_ring (ring_of_integers (k:A
          ring))) g)$i$l)
                                        ((ring_matrix_1 (finite_adele_ring
          (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$l) IN
          J}
          ==> u subgroup_of general_linear_group (finite_adele_ring
          (ring_of_integers (k:A ring))) /\
              open_in (general_linear_topology (finite_adele_ring
          (ring_of_integers (k:A ring))) (finite_adele_topology
          (ring_of_integers (k:A ring)))) u /\
              compact_in (general_linear_topology (finite_adele_ring
          (ring_of_integers (k:A ring))) (finite_adele_topology
          (ring_of_integers (k:A ring)))) u`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`;
        `J:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`] hx_ifacts)
        THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `J:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
          bool`)) THEN
    SUBGOAL_THEN `dedekind_domain (ring_of_integers (k:A ring))` ASSUME_TAC
    THENL [ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `topological_ring (finite_adele_ring (ring_of_integers (k:A
        ring))) (finite_adele_topology (ring_of_integers (k:A ring)))`
        ASSUME_TAC THENL
     [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[topological_ring]) THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
        THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(u:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->
        bool) subgroup_of general_linear_group (finite_adele_ring
        (ring_of_integers (k:A ring)))` ASSUME_TAC THENL
     [MATCH_MP_TAC hx_usub THEN EXISTS_TAC `(integral_finite_adeles
         (ring_of_integers (k:A ring)))` THEN
      EXISTS_TAC `J:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
          THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ASSUME `(u:((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N->bool) subgroup_of general_linear_group (finite_adele_ring
          (ring_of_integers (k:A ring)))`]] THEN
    SUBGOAL_THEN
     `!m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N. m IN
         group_carrier(general_linear_group (finite_adele_ring
         (ring_of_integers (k:A ring))))
            ==> ring_matrix (finite_adele_ring (ring_of_integers (k:A ring))) m
          /\ ring_matrix (finite_adele_ring (ring_of_integers (k:A ring)))
          (ring_matrix_inv (finite_adele_ring (ring_of_integers (k:A ring))) m)`
    (LABEL_TAC "rm") THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`general_linear_group (finite_adele_ring (ring_of_integers
          (k:A ring))):(((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)group`; `m:((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N`]
        GROUP_INV) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
      UNDISCH_TAC `(m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N) IN
          group_carrier(general_linear_group (finite_adele_ring
          (ring_of_integers (k:A ring))))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i l. 1 <= i /\ i <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
            ==> (ring_matrix_1 (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$l IN
          (integral_finite_adeles (ring_of_integers (k:A ring))) /\
                (ring_matrix_1 (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$l IN
          ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
    ASSUME_TAC THENL
     [SIMP_TAC[RING_MATRIX_1_COMPONENT] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1] THEN
      MP_TAC(ISPECL [`(finite_adele_ring (ring_of_integers (k:A ring)))`;
          `(integral_finite_adeles (ring_of_integers (k:A ring)))`; `0`]
          IN_SUBRING_NUM) THEN
      MP_TAC(ISPECL [`(finite_adele_ring (ring_of_integers (k:A ring)))`;
          `(integral_finite_adeles (ring_of_integers (k:A ring)))`; `1`]
          IN_SUBRING_NUM) THEN
      ASM_SIMP_TAC[RING_OF_NUM_1; ring_of_num];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N. m IN u <=>
          m IN group_carrier(general_linear_group (finite_adele_ring
          (ring_of_integers (k:A ring)))) /\
          !i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
                ==> m$i$j IN
                    {x | x IN ring_carrier (finite_adele_ring (ring_of_integers
          (k:A ring))) /\
                         ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) x ((ring_matrix_1 (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$j) IN
          J} /\
                    (ring_matrix_inv (finite_adele_ring (ring_of_integers (k:A
          ring))) m)$i$j IN
                    {x | x IN ring_carrier (finite_adele_ring (ring_of_integers
          (k:A ring))) /\
                         ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) x ((ring_matrix_1 (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$j) IN
          J}`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N` THEN
         ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `(m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
          IN group_carrier(general_linear_group (finite_adele_ring
          (ring_of_integers (k:A ring))))` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "rm" (MP_TAC o SPEC
          `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ring_matrix]] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `u:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->
          bool`)) THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
            ==> open_in (finite_adele_topology (ring_of_integers (k:A ring)))
          {x | x IN ring_carrier (finite_adele_ring (ring_of_integers (k:A
          ring))) /\
                         ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) x ((ring_matrix_1 (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$j) IN
          J} /\
                closed_in (finite_adele_topology (ring_of_integers (k:A ring)))
          {x | x IN ring_carrier (finite_adele_ring (ring_of_integers (k:A
          ring))) /\
                         ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) x ((ring_matrix_1 (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$j) IN
          J}`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`(finite_adele_ring (ring_of_integers (k:A ring)))`;
          `(finite_adele_topology (ring_of_integers (k:A ring)))`;
          `(finite_adele_topology (ring_of_integers (k:A ring)))`;
          `\x:((A->bool)->(num->A->bool)#(num->A->bool)->bool). x`;
        `\x:((A->bool)->(num->A->bool)#(num->A->bool)->bool). (ring_matrix_1
          (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$j`]
          CONTINUOUS_MAP_RING_SUB) THEN
      BETA_TAC THEN ASM_SIMP_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`\x:((A->bool)->(num->A->bool)#(num->A->bool)->bool).
          ring_sub (finite_adele_ring (ring_of_integers (k:A ring))) x
          ((ring_matrix_1 (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$j)`;
                     `(finite_adele_topology (ring_of_integers (k:A ring)))`;
          `(finite_adele_topology (ring_of_integers (k:A ring)))`;
          `J:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
          OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      MP_TAC(ISPECL [`\x:((A->bool)->(num->A->bool)#(num->A->bool)->bool).
          ring_sub (finite_adele_ring (ring_of_integers (k:A ring))) x
          ((ring_matrix_1 (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$j)`;
                     `(finite_adele_topology (ring_of_integers (k:A ring)))`;
          `(finite_adele_topology (ring_of_integers (k:A ring)))`;
          `J:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
          CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      BETA_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_GENERAL_LINEAR_ENTRIES_IN THEN
      EXISTS_TAC `\i j. {x | x IN ring_carrier (finite_adele_ring
          (ring_of_integers (k:A ring))) /\
                       ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) x ((ring_matrix_1 (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$j) IN
          J}` THEN
      BETA_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `{g | g IN group_carrier(general_linear_group (finite_adele_ring
        (ring_of_integers (k:A ring)))) /\
                     !i j. 1 <= i /\ i <= dimindex(:N) /\
                           1 <= j /\ j <= dimindex(:N)
                           ==>
          (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$j IN
          (integral_finite_adeles (ring_of_integers (k:A ring))) /\
                               (ring_matrix_inv (finite_adele_ring
          (ring_of_integers (k:A ring))) g)$i$j IN (integral_finite_adeles
          (ring_of_integers (k:A ring)))}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_GENERAL_LINEAR_ENTRIES_IN THEN
      ASM_SIMP_TAC[HAUSDORFF_SPACE_FINITE_ADELE_TOPOLOGY;
        COMPACT_IN_INTEGRAL_FINITE_ADELES;
          RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
      SUBGOAL_THEN
       `!x d. x IN ring_carrier (finite_adele_ring (ring_of_integers (k:A
          ring))) /\ d IN (integral_finite_adeles (ring_of_integers (k:A
          ring))) /\ ring_sub (finite_adele_ring (ring_of_integers (k:A ring)))
          x d IN J
              ==> x IN (integral_finite_adeles (ring_of_integers (k:A ring)))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        MP_TAC(ASSUME `(integral_finite_adeles (ring_of_integers (k:A ring)))
          subring_of (finite_adele_ring (ring_of_integers (k:A ring)))`) THEN
          REWRITE_TAC[subring_of] THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL [`(finite_adele_ring (ring_of_integers (k:A ring)))`;
          `x:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
          `d:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] hx_back) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN UNDISCH_TAC
          `(d:((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
          (integral_finite_adeles (ring_of_integers (k:A ring)))` THEN
          UNDISCH_TAC `(integral_finite_adeles (ring_of_integers (k:A ring)))
          SUBSET ring_carrier (finite_adele_ring (ring_of_integers (k:A
          ring)))` THEN SET_TAC[];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `ring_sub (finite_adele_ring (ring_of_integers (k:A ring)))
          x (d:((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN J` THEN
        UNDISCH_TAC `(J:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)
          SUBSET (integral_finite_adeles (ring_of_integers (k:A ring)))` THEN
          SET_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC
          `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `(ring_matrix_1 (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$j`
          THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC CLOSED_IN_GENERAL_LINEAR_ENTRIES_IN THEN
      EXISTS_TAC `\i j. {x | x IN ring_carrier (finite_adele_ring
          (ring_of_integers (k:A ring))) /\
                       ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) x ((ring_matrix_1 (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$j) IN
          J}` THEN
      BETA_TAC THEN ASM_SIMP_TAC[]]) in
  let hx_chain = prove
   (`!(k:A ring) n.
          {g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N | g IN
          group_carrier(general_linear_group (finite_adele_ring
          (ring_of_integers (k:A ring)))) /\
               !i l. 1 <= i /\ i <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
                     ==> ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) (g$i$l) ((ring_matrix_1 (finite_adele_ring (ring_of_integers
          (k:A ring))):((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)$i$l) IN
                         IMAGE (ring_mul (finite_adele_ring (ring_of_integers
          (k:A ring))) (ring_of_num (finite_adele_ring (ring_of_integers (k:A
          ring))) (FACT(SUC n)))) (integral_finite_adeles (ring_of_integers
          (k:A ring))) /\
                         ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) ((ring_matrix_inv (finite_adele_ring (ring_of_integers (k:A
          ring))) g)$i$l)
                           ((ring_matrix_1 (finite_adele_ring (ring_of_integers
          (k:A ring))):((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)$i$l) IN
                         IMAGE (ring_mul (finite_adele_ring (ring_of_integers
          (k:A ring))) (ring_of_num (finite_adele_ring (ring_of_integers (k:A
          ring))) (FACT(SUC n)))) (integral_finite_adeles (ring_of_integers
          (k:A ring)))}
          SUBSET
          {g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N | g IN
          group_carrier(general_linear_group (finite_adele_ring
          (ring_of_integers (k:A ring)))) /\
               !i l. 1 <= i /\ i <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
                     ==> ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) (g$i$l) ((ring_matrix_1 (finite_adele_ring (ring_of_integers
          (k:A ring))):((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)$i$l) IN
                         IMAGE (ring_mul (finite_adele_ring (ring_of_integers
          (k:A ring))) (ring_of_num (finite_adele_ring (ring_of_integers (k:A
          ring))) (FACT n))) (integral_finite_adeles (ring_of_integers (k:A
          ring))) /\
                         ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) ((ring_matrix_inv (finite_adele_ring (ring_of_integers (k:A
          ring))) g)$i$l)
                           ((ring_matrix_1 (finite_adele_ring (ring_of_integers
          (k:A ring))):((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)$i$l) IN
                         IMAGE (ring_mul (finite_adele_ring (ring_of_integers
          (k:A ring))) (ring_of_num (finite_adele_ring (ring_of_integers (k:A
          ring))) (FACT n))) (integral_finite_adeles (ring_of_integers (k:A
          ring)))}`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`(finite_adele_ring (ring_of_integers (k:A ring)))`;
        `(integral_finite_adeles (ring_of_integers (k:A ring)))`; `n:num`]
        ADH_FACT_SUC_IMAGE) THEN
    REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N` THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]) in
  let hx_trans = prove
   (`!(k:A ring) (d:((A->bool)->(num->A->bool)#(num->A->bool)->bool)) w.
          number_field k /\ open_in (finite_adele_topology (ring_of_integers
          (k:A ring))) w /\ d IN w
          ==> ?n. !x. x IN ring_carrier (finite_adele_ring (ring_of_integers
          (k:A ring))) /\
                      ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) x d IN
                      IMAGE (ring_mul (finite_adele_ring (ring_of_integers (k:A
          ring))) (ring_of_num (finite_adele_ring (ring_of_integers (k:A
          ring))) (FACT n))) (integral_finite_adeles (ring_of_integers (k:A
          ring)))
                      ==> x IN w`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain (ring_of_integers (k:A ring))` ASSUME_TAC
    THENL [ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `topological_ring (finite_adele_ring (ring_of_integers (k:A
        ring))) (finite_adele_topology (ring_of_integers (k:A ring)))`
        ASSUME_TAC THENL
     [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[topological_ring]) THEN
    SUBGOAL_THEN `(d:((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
        ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
        ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `(d:((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN w`
          THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(finite_adele_ring (ring_of_integers (k:A ring)))`;
        `(finite_adele_topology (ring_of_integers (k:A ring)))`;
        `(finite_adele_topology (ring_of_integers (k:A ring)))`;
        `\x:((A->bool)->(num->A->bool)#(num->A->bool)->bool). x`;
        `\x:((A->bool)->(num->A->bool)#(num->A->bool)->bool).
        (d:((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
      CONTINUOUS_MAP_RING_ADD) THEN
    BETA_TAC THEN ASM_SIMP_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
    DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` ADH_NBHD) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
      `{x | x IN ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))
          /\ ring_add (finite_adele_ring (ring_of_integers (k:A ring))) x
          (d:((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN w}`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`\x:((A->bool)->(num->A->bool)#(num->A->bool)->bool).
          ring_add (finite_adele_ring (ring_of_integers (k:A ring))) x
          (d:((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
                       `(finite_adele_topology (ring_of_integers (k:A ring)))`;
          `(finite_adele_topology (ring_of_integers (k:A ring)))`;
          `w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
          OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
        BETA_TAC THEN ASM_SIMP_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_0; RING_ADD_LZERO]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `x:((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
        STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_sub (finite_adele_ring (ring_of_integers
        (k:A ring))) x (d:((A->bool)->(num->A->bool)#(num->A->bool)->bool))`)
        THEN
    ASM_SIMP_TAC[hx_back]) in
  let hx_nbhd = prove
   (`!(k:A ring) (v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->bool).
          number_field k /\ open_in (general_linear_topology (finite_adele_ring
          (ring_of_integers (k:A ring))) (finite_adele_topology
          (ring_of_integers (k:A ring)))) v /\
          (ring_matrix_1 (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N) IN v
          ==> ?n. {g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N | g
          IN group_carrier(general_linear_group (finite_adele_ring
          (ring_of_integers (k:A ring)))) /\
               !i l. 1 <= i /\ i <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
                     ==> ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) (g$i$l) ((ring_matrix_1 (finite_adele_ring (ring_of_integers
          (k:A ring))):((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)$i$l) IN
                         IMAGE (ring_mul (finite_adele_ring (ring_of_integers
          (k:A ring))) (ring_of_num (finite_adele_ring (ring_of_integers (k:A
          ring))) (FACT n))) (integral_finite_adeles (ring_of_integers (k:A
          ring))) /\
                         ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) ((ring_matrix_inv (finite_adele_ring (ring_of_integers (k:A
          ring))) g)$i$l)
                           ((ring_matrix_1 (finite_adele_ring (ring_of_integers
          (k:A ring))):((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)$i$l) IN
                         IMAGE (ring_mul (finite_adele_ring (ring_of_integers
          (k:A ring))) (ring_of_num (finite_adele_ring (ring_of_integers (k:A
          ring))) (FACT n))) (integral_finite_adeles (ring_of_integers (k:A
          ring)))}
                  SUBSET v`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `kb = \n. {g:((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)^N^N | g IN group_carrier(general_linear_group (finite_adele_ring
        (ring_of_integers (k:A ring)))) /\
               !i l. 1 <= i /\ i <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
                     ==> ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) (g$i$l) ((ring_matrix_1 (finite_adele_ring (ring_of_integers
          (k:A ring))):((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)$i$l) IN
                         IMAGE (ring_mul (finite_adele_ring (ring_of_integers
          (k:A ring))) (ring_of_num (finite_adele_ring (ring_of_integers (k:A
          ring))) (FACT n))) (integral_finite_adeles (ring_of_integers (k:A
          ring))) /\
                         ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) ((ring_matrix_inv (finite_adele_ring (ring_of_integers (k:A
          ring))) g)$i$l)
                           ((ring_matrix_1 (finite_adele_ring (ring_of_integers
          (k:A ring))):((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)$i$l) IN
                         IMAGE (ring_mul (finite_adele_ring (ring_of_integers
          (k:A ring))) (ring_of_num (finite_adele_ring (ring_of_integers (k:A
          ring))) (FACT n))) (integral_finite_adeles (ring_of_integers (k:A
          ring)))}` THEN
    SUBGOAL_THEN `?n. !g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N.
        g IN (kb:num->((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->
        bool) n ==> g IN v`
    MP_TAC THENL [ALL_TAC; EXPAND_TAC "kb" THEN REWRITE_TAC[SUBSET]] THEN
    SUBGOAL_THEN `!m n (g:((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)^N^N). g IN (kb:num->((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)^N^N->bool) n /\ m <= n
                                   ==> g IN kb m`
    (LABEL_TAC "mono") THENL
     [SUBGOAL_THEN `!m n. m <= n ==>
         (kb:num->((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->bool) n
         SUBSET kb m`
      MP_TAC THENL
       [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN REWRITE_TAC[SUBSET_REFL] THEN
        CONJ_TAC THENL [SET_TAC[]; EXPAND_TAC "kb" THEN REWRITE_TAC[hx_chain]];
        SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N) i j.
        h IN (kb:num->((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->
          bool) n /\
        1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
        ==> h$i$j IN ring_carrier (finite_adele_ring (ring_of_integers (k:A
          ring))) /\
            (ring_matrix_inv (finite_adele_ring (ring_of_integers (k:A ring)))
          h)$i$j IN ring_carrier (finite_adele_ring (ring_of_integers (k:A
          ring))) /\
            ring_sub (finite_adele_ring (ring_of_integers (k:A ring))) (h$i$j)
          ((ring_matrix_1 (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$j) IN
            IMAGE (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
          (ring_of_num (finite_adele_ring (ring_of_integers (k:A ring))) (FACT
          n))) (integral_finite_adeles (ring_of_integers (k:A ring))) /\
            ring_sub (finite_adele_ring (ring_of_integers (k:A ring)))
          ((ring_matrix_inv (finite_adele_ring (ring_of_integers (k:A ring)))
          h)$i$j)
              ((ring_matrix_1 (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$j) IN
            IMAGE (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
          (ring_of_num (finite_adele_ring (ring_of_integers (k:A ring))) (FACT
          n))) (integral_finite_adeles (ring_of_integers (k:A ring)))`
    (LABEL_TAC "entry") THENL
     [EXPAND_TAC "kb" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `ring_matrix (finite_adele_ring (ring_of_integers (k:A
          ring))) (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N) /\
                    ring_matrix (finite_adele_ring (ring_of_integers (k:A
          ring))) (ring_matrix_inv (finite_adele_ring (ring_of_integers (k:A
          ring))) h)` STRIP_ASSUME_TAC
      THENL
       [MP_TAC(ISPECL [`general_linear_group (finite_adele_ring
          (ring_of_integers (k:A
          ring))):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)group`;
          `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N`]
          GROUP_INV) THEN
        ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
        UNDISCH_TAC `(h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
          IN group_carrier(general_linear_group (finite_adele_ring
          (ring_of_integers (k:A ring))))` THEN
        SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `open_in (general_linear_topology (finite_adele_ring
        (ring_of_integers (k:A ring))) (finite_adele_topology (ring_of_integers
        (k:A ring)))) (v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->
        bool)` THEN
    REWRITE_TAC[general_linear_topology; OPEN_IN_SUBBASE;
                ARBITRARY_UNION_OF_ALT] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_matrix_1 (finite_adele_ring
        (ring_of_integers (k:A
        ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `v1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->bool`
     (CONJUNCTS_THEN2 (MP_TAC o GEN_REWRITE_RULE I [IN]) STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[relative_to; INTERSECTION_OF] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `t:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->bool`
        (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->
         bool)->bool` STRIP_ASSUME_TAC)
     (SUBST_ALL_TAC o SYM))) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN
     `?n. !g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N. g IN
         (kb:num->((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->bool) n
                      ==> g IN INTERS
          (c:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->bool)->
          bool)`
    MP_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      X_GEN_TAC `g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N` THEN
          DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)
          IN (kb:num->((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->
          bool) n` THEN
        EXPAND_TAC "kb" THEN SIMP_TAC[IN_ELIM_THM];
        ASM_SIMP_TAC[]]] THEN
    SUBGOAL_THEN
     `!w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->bool. w IN
         (c:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->bool)->bool)
          ==> ?n. !g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N. g IN
          (kb:num->((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->bool)
          n ==> g IN w`
    MP_TAC THENL
     [X_GEN_TAC `w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->bool`
         THEN DISCH_TAC THEN
      SUBGOAL_THEN `(ring_matrix_1 (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N) IN
          (w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->bool)`
      MP_TAC THENL
       [UNDISCH_TAC
         `(ring_matrix_1 (finite_adele_ring (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N) IN
          group_carrier(general_linear_group (finite_adele_ring
          (ring_of_integers (k:A ring)))) INTER
          INTERS (c:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->
          bool)->bool)` THEN
        REWRITE_TAC[IN_INTER; IN_INTERS] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
          `w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->bool`) THEN
          ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM IN] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `i:num`
       (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN
          `w0:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
        (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))))) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPEC `general_linear_group (finite_adele_ring (ring_of_integers
          (k:A ring))):(((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)group` GROUP_INV_ID) THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COND_ID] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `(ring_matrix_1 (finite_adele_ring
          (ring_of_integers (k:A
          ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)$i$j`;
                     `w0:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
          bool`] hx_trans) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      X_GEN_TAC `g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N` THEN
          DISCH_TAC THEN
      USE_THEN "entry" (MP_TAC o SPECL [`n:num`;
          `g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N`; `i:num`;
          `j:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      COND_CASES_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `FINITE(c:(((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)^N^N->bool)->bool)` THEN
    SPEC_TAC(`c:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->bool)->
        bool`,`c:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->bool)->
        bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[INTERS_0; IN_UNIV; NOT_IN_EMPTY];
      REWRITE_TAC[INTERS_INSERT; IN_INTER; FORALL_IN_INSERT]] THEN
    MAP_EVERY X_GEN_TAC [`w:((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)^N^N->bool`; `d:(((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)^N^N->bool)->bool`] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun ih -> DISCH_THEN(fun h ->
      MP_TAC(MATCH_MP ih (CONJUNCT2 h)) THEN MP_TAC(CONJUNCT1 h))) THEN
    DISCH_THEN(X_CHOOSE_THEN `n1:num` ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `n2:num` ASSUME_TAC) THEN
    EXISTS_TAC `MAX (n1:num) (n2:num)` THEN
    X_GEN_TAC `g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N` THEN
        DISCH_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN USE_THEN "mono" MATCH_MP_TAC THEN
    EXISTS_TAC `MAX (n1:num) (n2:num)` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC) in
  prove
 (`!k:A ring.
        number_field k
        ==> ?mf:(((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)measure_space.
                haar_measure (general_linear_group (finite_adele_ring
          (ring_of_integers (k:A ring))))
                  (general_linear_topology (finite_adele_ring (ring_of_integers
          (k:A ring))) (finite_adele_topology (ring_of_integers (k:A ring))))
          mf`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`general_linear_group (finite_adele_ring (ring_of_integers
      (k:A ring))):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)group`;
                 `general_linear_topology (finite_adele_ring (ring_of_integers
          (k:A ring))) (finite_adele_topology (ring_of_integers (k:A
          ring))):(((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)topology`;
                 `\n. {g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N |
          g IN group_carrier(general_linear_group (finite_adele_ring
          (ring_of_integers (k:A ring)))) /\
             !i l. 1 <= i /\ i <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
                   ==> ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) (g$i$l) ((ring_matrix_1 (finite_adele_ring (ring_of_integers
          (k:A ring))):((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)$i$l) IN
                       IMAGE (ring_mul (finite_adele_ring (ring_of_integers
          (k:A ring))) (ring_of_num (finite_adele_ring (ring_of_integers (k:A
          ring))) (FACT n))) (integral_finite_adeles (ring_of_integers (k:A
          ring))) /\
                       ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) ((ring_matrix_inv (finite_adele_ring (ring_of_integers (k:A
          ring))) g)$i$l)
                         ((ring_matrix_1 (finite_adele_ring (ring_of_integers
          (k:A ring))):((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)$i$l) IN
                       IMAGE (ring_mul (finite_adele_ring (ring_of_integers
          (k:A ring))) (ring_of_num (finite_adele_ring (ring_of_integers (k:A
          ring))) (FACT n))) (integral_finite_adeles (ring_of_integers (k:A
          ring)))}`] HAAR_MEASURE_INDEX_CONTENT) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[hx_h3basic] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL [`k:A ring`; `n:num`;
        `IMAGE (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
          (ring_of_num (finite_adele_ring (ring_of_integers (k:A ring))) (FACT
          n))) (integral_finite_adeles (ring_of_integers (k:A ring)))`;
        `{g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N | g IN
          group_carrier(general_linear_group (finite_adele_ring
          (ring_of_integers (k:A ring)))) /\
             !i l. 1 <= i /\ i <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
                   ==> ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) (g$i$l) ((ring_matrix_1 (finite_adele_ring (ring_of_integers
          (k:A ring))):((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)$i$l) IN
                       IMAGE (ring_mul (finite_adele_ring (ring_of_integers
          (k:A ring))) (ring_of_num (finite_adele_ring (ring_of_integers (k:A
          ring))) (FACT n))) (integral_finite_adeles (ring_of_integers (k:A
          ring))) /\
                       ring_sub (finite_adele_ring (ring_of_integers (k:A
          ring))) ((ring_matrix_inv (finite_adele_ring (ring_of_integers (k:A
          ring))) g)$i$l)
                         ((ring_matrix_1 (finite_adele_ring (ring_of_integers
          (k:A ring))):((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)^N^N)$i$l) IN
                       IMAGE (ring_mul (finite_adele_ring (ring_of_integers
          (k:A ring))) (ring_of_num (finite_adele_ring (ring_of_integers (k:A
          ring))) (FACT n))) (integral_finite_adeles (ring_of_integers (k:A
          ring)))}`] hx_uoc) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[hx_chain];
      X_GEN_TAC `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N->bool`
          THEN STRIP_TAC THEN
      MATCH_MP_TAC hx_nbhd THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `group_id(general_linear_group (finite_adele_ring
          (ring_of_integers (k:A
          ring))):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)group)
          IN v` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP]];
    DISCH_THEN(X_CHOOSE_THEN
        `m:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)measure_space`
        STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `m:(((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)^N^N)measure_space` THEN ASM_REWRITE_TAC[]]);;
