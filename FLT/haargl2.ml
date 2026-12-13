(* ========================================================================= *)
(* Haar measures on GL2(R) in coordinates.                                   *)
(*                                                                           *)
(* GL2(R) carries the topology general_linear_topology real_ring             *)
(* euclideanreal.                                                            *)
(*                                                                           *)
(* Contents:                                                                 *)
(*   - EXISTS_HAAR_MEASURE_GL2_REAL_EQ_SCALE_DET_SQ_INV:                     *)
(*     a Haar measure on GL2(R) is c > 0 times the image under               *)
(*     the entries map R^4 -> 2x2 matrices of inv(det^2) d(Lebesgue) on      *)
(*     {det <> 0};                                                           *)
(*   - EXISTS_HAAR_MEASURE_GL2_REAL_EQ_SCALE_IWASAWA:                        *)
(*     the same in Iwasawa coordinates, the image of the product             *)
(*     of inv(x2^2) * inv(x3) d(Lebesgue) on {x2 > 0, x3 > 0} in R^3 with a  *)
(*     Haar measure on the row isometries.                                   *)
(*   - INTEGRAL_IWASAWA_REGION_EQ_TWO_PI_MUL_THETA_FREE:                     *)
(*     the integral over the Iwasawa region of a function that is theta-free *)
(*     off y1 = 0 is 2 pi times the iterated integral over the other         *)
(*     coordinates.                                                          *)
(* Measure equalities are stated as agreement on the Borel sets.             *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "FLT/haarconstruct.ml";;
needs "FLT/gltopology.ml";;

(* ------------------------------------------------------------------------- *)
(* Both theorems in one binding: the Iwasawa form reuses the helpers of the  *)
(* determinant form (the unit group of R^4 under matrix multiplication, its  *)
(* Haar measure inv(det^2) d(Lebesgue) and the uniqueness of Haar measures). *)
(* ------------------------------------------------------------------------- *)

let [EXISTS_HAAR_MEASURE_GL2_REAL_EQ_SCALE_DET_SQ_INV;
     EXISTS_HAAR_MEASURE_GL2_REAL_EQ_SCALE_IWASAWA] =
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
  let hg_nzopen893 = prove
     (`!(l:real^M->real^N) (chi:real^N->real).
         linear l /\ continuous_map (euclidean,euclideanreal) chi
         ==> open {c | ~(chi(l c) = &0)}`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `{c | ~((chi:real^N->real)((l:real^M->real^N) c) = &0)} =
        {c | c IN (:real^M) /\ ((lift o chi) o l) c IN (:real^1) DIFF {vec 0}}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV; IN_DIFF; IN_SING; o_THM;
                    GSYM LIFT_NUM; LIFT_EQ];
        MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
        SIMP_TAC[OPEN_UNIV; OPEN_DIFF; CLOSED_SING] THEN REWRITE_TAC[ETA_AX]
          THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
        ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON] THEN
        UNDISCH_TAC `continuous_map (euclidean,euclideanreal)
          (chi:real^N->real)`
          THEN
        REWRITE_TAC[CONTINUOUS_MAP_EQ_LIFT; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN]
          THEN
        MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]]) in
  let hg_densm893 = prove
     (`!(l:real^M->real^N) (chi:real^N->real).
         linear l /\ continuous_map (euclidean,euclideanreal) chi
         ==> measure_measurable (pushforward_measure l (:real^N)
           lebesgue_measure)
                                (lift o (\x. inv(abs(chi x))))`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`l:real^M->real^N`; `(:real^N)`;
        `lebesgue_measure:(real^M)measure_space`;
        `lift o (\x:real^N. inv(abs((chi:real^N->real) x)))`]
        MEASURE_MEASURABLE_PUSHFORWARD) THEN
      REWRITE_TAC[IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[MEASURE_MEASURABLE_LEBESGUE] THEN
      SUBGOAL_THEN
       `(lift o (\x:real^N. inv(abs((chi:real^N->real) x)))) o
         (l:real^M->real^N) =
        (\c. if c IN {c | ~(chi(l c) = &0)} then lift(inv(abs(chi(l c))))
             else vec 0)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; IN_ELIM_THM] THEN X_GEN_TAC `c:real^M`
         THEN
        ASM_CASES_TAC `(chi:real^N->real)((l:real^M->real^N) c) = &0` THEN
        ASM_REWRITE_TAC[REAL_ABS_0; REAL_INV_0; LIFT_NUM];
        ALL_TAC] THEN
      REWRITE_TAC[MEASURABLE_ON_UNIV] THEN
      MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      ASM_SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; hg_nzopen893] THEN
      SUBGOAL_THEN
       `continuous_map
         (subtopology euclidean
           {c | ~((chi:real^N->real)((l:real^M->real^N) c) = &0)},euclideanreal)
         (\c. inv(abs(chi(l c))))` MP_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN
        REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM; REAL_ABS_ZERO]
          THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `euclidean:(real^N)topology` THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
        ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON];
        REWRITE_TAC[CONTINUOUS_MAP_EQ_LIFT; CONTINUOUS_MAP_EUCLIDEAN;
          o_DEF]]) in
  let hg_rr893 = prove
   (`!(m:A measure_space) s t.
       s IN measure_sets m /\ t IN measure_sets m /\ t SUBSET s
       ==> restrict_measure (restrict_measure m s) t = restrict_measure m t`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(t:A->bool) IN measure_sets(restrict_measure m s)` ASSUME_TAC
      THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SPACE_EQ THEN
    MP_TAC(ISPECL [`restrict_measure (m:A measure_space) s`; `t:A->bool`]
      RESTRICT_MEASURE) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `t:A->bool`] RESTRICT_MEASURE) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; FUN_EQ_THM] THEN
    REPEAT CONJ_TAC THEN GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SMT_TAC[SUBSET_TRANS]) in
  let hg_pfeq893 = prove
   (`!(m1:A measure_space) m2 u.
       measure_carrier m1 = measure_carrier m2 /\ measure_carrier m1 SUBSET u /\
       pushforward_measure (\x. x) u m1 = pushforward_measure (\x. x) u m2
       ==> m1 = m2`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
      THEN
    MP_TAC(ISPECL [`\x:A. x`; `u:A->bool`; `m1:A measure_space`]
      PUSHFORWARD_MEASURE) THEN
    MP_TAC(ISPECL [`\x:A. x`; `u:A->bool`; `m2:A measure_space`]
      PUSHFORWARD_MEASURE) THEN
    SUBGOAL_THEN `measure_carrier(m2:A measure_space) SUBSET u` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC(AP_TERM
      `measure_sets:(A)measure_space->(A->bool)->bool` th) THEN
                         MP_TAC(AP_TERM
                           `measure_finite:(A)measure_space->(A->bool)->bool`
                           th) THEN
                         MP_TAC(AP_TERM
                           `measure_value:(A)measure_space->(A->bool)->real`
                           th)) THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; FUN_EQ_THM] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `!s:A->bool. s SUBSET measure_carrier m2
                   ==> {x | x IN measure_carrier m2 /\ x IN s} = s` ASSUME_TAC
                     THENL
     [SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_finite(m1:A measure_space) = measure_finite m2`
      ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION] THEN
      ASM_MESON_TAC[MEASURE_FINITE_SUBSET_CARRIER; SUBSET_TRANS];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SPACE_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION] THEN
      ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER; SUBSET_TRANS];
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:A->bool` THEN
      ASM_CASES_TAC `(s:A->bool) IN measure_finite m2` THENL
       [ASM_MESON_TAC[MEASURE_FINITE_SUBSET_CARRIER; SUBSET_TRANS];
        ASM_SMT_TAC[MEASURE_VALUE_NOT_FINITE]]]) in
  let hg_pfd893 = prove
   (`!g:real^N->real.
       measure_measurable lebesgue_measure (lift o g) /\ (!x. &0 <= g x) /\
       lebesgue_measurable {x | &0 < g x}
       ==> pushforward_measure (\x. x) (:real^N)
             (density_measure (restrict_measure lebesgue_measure {x | &0 < g x})
               g) =
           density_measure lebesgue_measure g`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `{x:real^N | &0 < (g:real^N->real) x} IN measure_sets
      lebesgue_measure` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable (restrict_measure lebesgue_measure
      {x:real^N | &0 < g x})
                                     (lift o g)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT] THEN
      SUBGOAL_THEN `(\x:real^N. if x IN {x | &0 < (g:real^N->real) x} then g x
        else &0) = g`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM] THEN ASM_MESON_TAC[REAL_LT_LE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`lebesgue_measure:(real^N)measure_space`;
      `{x:real^N | &0 < (g:real^N->real) x}`]
      RESTRICT_MEASURE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`restrict_measure lebesgue_measure {x:real^N | &0 <
      (g:real^N->real) x}`; `g:real^N->real`]
      DENSITY_MEASURE) THEN ASM_SIMP_TAC[IN_ELIM_THM; REAL_LT_IMP_LE]
        THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`lebesgue_measure:(real^N)measure_space`; `g:real^N->real`]
      DENSITY_MEASURE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\x:real^N. x`; `(:real^N)`;
      `density_measure (restrict_measure lebesgue_measure {x:real^N | &0 < g x})
        g`]
      PUSHFORWARD_MEASURE) THEN REWRITE_TAC[IN_UNIV] THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_SPACE_EQ THEN
      ASM_REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS] THEN
    REWRITE_TAC[SET_RULE `!z t:A->bool. {x | x IN z /\ x IN t} = t INTER z`;
      IN_UNIV; SUBSET_UNIV;
                SET_RULE `!t z:A->bool. (t INTER z) INTER z = t INTER z`;
                  INTER_SUBSET; IN_ELIM_THM;
                SET_RULE `!z:A->bool. {x | x IN (:A) /\ x IN z} = z`] THEN
    REWRITE_TAC[EXTENSION; FUN_EQ_THM; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `t:real^N->bool` THEN
    ASM_CASES_TAC `lebesgue_measurable(t INTER {x:real^N | &0 < (g:real^N->real)
      x})` THEN
    ASM_SIMP_TAC[hg_rr893; LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
      INTER_SUBSET]) in
  let hg_gfun893 = `\x:real^4. inv(abs((x$1 * x$4 - x$2 * x$3) pow 2))` in
  let hg_g893 = prove
   (vsubst [hg_G0,`G0:(real^4)group`]
    `haar_measure (G0:(real^4)group) (subtopology euclidean (group_carrier G0))
       (density_measure
          (restrict_measure lebesgue_measure
            {x:real^4 | ~(det(vector[vector[x$1; x$2]; vector[x$3;
              x$4]]:real^2^2) = &0)})
          (\x:real^4. inv(det(vector[vector[x$1; x$2]; vector[x$3;
            x$4]]:real^2^2) pow 2)))`,
    SUBGOAL_THEN `(\x:real^4. inv(det(vector[vector[x$1; x$2]; vector[x$3;
      x$4]]:real^2^2) pow 2)) =
                  (\x. inv(abs((x$1 * x$4 - x$2 * x$3) pow 2)))` SUBST1_TAC
                    THENL
     [REWRITE_TAC[FUN_EQ_THM; DET_2; VECTOR_2; REAL_ABS_POW; REAL_POW2_ABS];
       ALL_TAC] THEN
    SUBGOAL_THEN `{x:real^4 | ~(det(vector[vector[x$1; x$2]; vector[x$3;
      x$4]]:real^2^2) = &0)} =
                  {x | &0 < inv(abs((x$1 * x$4 - x$2 * x$3) pow 2))}` SUBST1_TAC
                    THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; DET_2; VECTOR_2; REAL_LT_INV_EQ;
       GSYM REAL_ABS_NZ;
                  REAL_POW_EQ_0; ARITH]; ALL_TAC] THEN
    SUBGOAL_THEN `pushforward_measure (\x. x) (:real^4) lebesgue_measure =
      lebesgue_measure`
     ASSUME_TAC THENL
     [MP_TAC(ISPEC `lebesgue_measure:(real^4)measure_space`
       PUSHFORWARD_MEASURE_ID) THEN
      REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`\x:real^4. x`; hg_chi893] hg_densm893)) THEN
    ASM_REWRITE_TAC[LINEAR_ID] THEN ANTS_TAC THENL
     [MP_TAC hg_a893 THEN SIMP_TAC[]; DISCH_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`\x:real^4. x`; hg_chi893] hg_nzopen893)) THEN
    REWRITE_TAC[LINEAR_ID] THEN ANTS_TAC THENL
     [MP_TAC hg_a893 THEN SIMP_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `{x:real^4 | &0 < inv(abs((x$1 * x$4 - x$2 * x$3) pow 2))} =
                  {x | ~((x$1 * x$4 - x$2 * x$3) pow 2 = &0)}` ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; REAL_LT_INV_EQ; GSYM REAL_ABS_NZ];
       ALL_TAC] THEN
    MP_TAC(ISPEC hg_gfun893 hg_pfd893) THEN BETA_TAC THEN
    ASM_SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; REAL_LE_INV_EQ; REAL_ABS_POS]
      THEN DISCH_TAC THEN
    MP_TAC(MP hg_i893 hg_a893) THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `mu0:(real^4)measure_space` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `measure_carrier(mu0:(real^4)measure_space) =
                  {x:real^4 | ~((x$1 * x$4 - x$2 * x$3) pow 2 = &0)}` ASSUME_TAC
                    THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> fst(strip_comb(concl th)) =
    `haar_measure:(real^4)group->(real^4)topology->(real^4)measure_space->
      bool`)) THEN
      SIMP_TAC[haar_measure; radon_measure; TOPSPACE_EUCLIDEAN_SUBTOPOLOGY;
        hg_c893] THEN
      REWRITE_TAC[REAL_POW_EQ_0; ARITH]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable (restrict_measure lebesgue_measure
                    {x:real^4 | ~((x$1 * x$4 - x$2 * x$3) pow 2 = &0)})
                    (lift o (\x. inv(abs((x$1 * x$4 - x$2 * x$3) pow 2))))`
                      ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT; LEBESGUE_MEASURE_COMPONENTS;
       IN_ELIM_THM;
                   LEBESGUE_MEASURABLE_OPEN] THEN
      SUBGOAL_THEN `(\x:real^4. if ~((x$1 * x$4 - x$2 * x$3) pow 2 = &0)
                                then inv(abs((x$1 * x$4 - x$2 * x$3) pow 2))
                                  else &0) =
                    (\x. inv(abs((x$1 * x$4 - x$2 * x$3) pow 2)))`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_ABS_0; REAL_INV_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `mu0 = density_measure (restrict_measure lebesgue_measure
                    {x:real^4 | ~((x$1 * x$4 - x$2 * x$3) pow 2 = &0)})
                    (\x. inv(abs((x$1 * x$4 - x$2 * x$3) pow 2)))` (SUBST1_TAC o
                      SYM) THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC hg_pfeq893 THEN EXISTS_TAC `(:real^4)` THEN
    ASM_SIMP_TAC[SUBSET_UNIV; DENSITY_MEASURE; RESTRICT_MEASURE; REAL_LE_INV_EQ;
      REAL_ABS_POS;
                 LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
                   LEBESGUE_MEASURABLE_OPEN]) in
  let hg_huniq893 = prove
   (`!(G:A group) top mu nu.
       haar_measure G top mu /\ haar_measure G top nu /\ second_countable top
       ==> ?c. &0 < c /\
               !s. borel_in top s
                   ==> s IN measure_sets nu /\
                       (s IN measure_finite mu <=> s IN measure_finite nu) /\
                       measure_value mu s = c * measure_value nu s`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                   `mu:A measure_space`] HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE)
                     THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC)
      THEN
    EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->bool` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(s:A->bool) IN measure_sets nu /\ s IN measure_sets mu`
     STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure; radon_measure];
       ASM_SIMP_TAC[]]) in
  let hg_L893 = prove
   (`!mu:(real^2^2)measure_space.
         haar_measure (general_linear_group real_ring)
                      (general_linear_topology real_ring euclideanreal) mu
         ==> let nu = pushforward_measure
                       (\x:real^4. (vector[vector[x$1; x$2];
                                           vector[x$3; x$4]]:real^2^2))
                       (group_carrier(general_linear_group real_ring))
                       (density_measure
                         (restrict_measure lebesgue_measure
                           {x:real^4 | ~(det(vector[vector[x$1; x$2];
                                                    vector[x$3;
                                        x$4]]:real^2^2) =
                                         &0)})
                         (\x:real^4. inv(det(vector[vector[x$1; x$2];
                                                    vector[x$3; x$4]]:real^2^2)
                                         pow 2))) in
             ?c. &0 < c /\
                 !s. borel_in (general_linear_topology real_ring euclideanreal)
                   s
                     ==> s IN measure_sets nu /\
                         (s IN measure_finite mu <=> s IN measure_finite nu) /\
                         measure_value mu s = c * measure_value nu s`,
    GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
    MATCH_MP_TAC hg_huniq893 THEN
    EXISTS_TAC `general_linear_group real_ring:(real^2^2)group` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [hg_G0; vsubst [hg_G0,`G0:(real^4)group`]
        `subtopology euclidean (group_carrier (G0:(real^4)group))`] THEN
      REWRITE_TAC[hg_g893; hg_d893; hg_f893];
      SUBGOAL_THEN (vsubst [hg_G0,`G0:(real^4)group`]
                    `subtopology euclidean (group_carrier (G0:(real^4)group))
                      homeomorphic_space
                    (general_linear_topology real_ring
                      euclideanreal:(real^2^2)topology)`)
       MP_TAC THENL
       [REWRITE_TAC[homeomorphic_space] THEN SMT_TAC[hg_f893;
         HOMEOMORPHIC_MAP_MAPS];
        DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP
          HOMEOMORPHIC_SPACE_SECOND_COUNTABILITY) THEN
        MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN
        REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN]]]) in
  let hg_orth997 = prove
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
  let hg_k997 = prove
   (`(!k:real^2^2. k IN group_carrier(general_linear_group real_ring) <=>
                   ~(det k = &0)) /\
     {k:real^2^2 | k IN group_carrier(general_linear_group real_ring) /\
                   abs(det k) = &1 /\
                   !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                         (x * k$1$2 + y * k$2$2) pow 2 = x pow 2 + y pow 2} =
     {k | orthogonal_matrix k} /\
     {k:real^2^2 | orthogonal_matrix k} subgroup_of general_linear_group
       real_ring /\
     group_carrier(subgroup_generated (general_linear_group real_ring)
                    {k:real^2^2 | orthogonal_matrix k}) = {k | orthogonal_matrix
                      k}`,
    SUBGOAL_THEN `!k:real^2^2. k IN group_carrier(general_linear_group
      real_ring) <=>
                               ~(det k = &0)` ASSUME_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; hg_rm893]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_1 real_ring = mat 1:real^2^2` ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix_1; mat; REAL_RING_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN `!k:real^2^2. orthogonal_matrix k ==> ~(det k = &0)` ASSUME_TAC
      THENL
     [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP DET_ORTHOGONAL_MATRIX) THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `!k:real^2^2. orthogonal_matrix k
                   ==> group_inv (general_linear_group real_ring) k = transp k`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_RINV_EQ; ORTHOGONAL_MATRIX_TRANSP] THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; hg_rm893] THEN
      ASM_MESON_TAC[ORTHOGONAL_MATRIX]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ a /\ b /\ (b ==> c) ==> p /\ a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; hg_orth997] THEN ASM_REWRITE_TAC[]
        THEN
      X_GEN_TAC `k:real^2^2` THEN ASM_CASES_TAC `orthogonal_matrix(k:real^2^2)`
        THEN
      ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP DET_ORTHOGONAL_MATRIX) THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[subgroup_of; SUBSET; IN_ELIM_THM; ORTHOGONAL_MATRIX_TRANSP]
        THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; hg_rm893] THEN
      ASM_SIMP_TAC[ORTHOGONAL_MATRIX_ID; ORTHOGONAL_MATRIX_MUL];
      SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]]) in
  let hg_kc997 = prove
   (`compact_in (general_linear_topology real_ring euclideanreal)
                {k:real^2^2 | orthogonal_matrix k}`,
    let ctac = REPEAT(FIRST
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW;
      REWRITE_TAC[hg_comp4] THEN NO_TAC]) in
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
        {x:real^4 | x IN topspace euclidean /\ x$1 * x$3 + x$2 * x$4 IN {&0}})`
    SUBST1_TAC THENL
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
        DISCH_THEN(X_CHOOSE_THEN `x:real^4` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))
          THEN
        SIMP_TAC[CART_EQ; matrix_mul; transp; mat; LAMBDA_BETA; DIMINDEX_2;
                 FORALL_2; SUM_2; VECTOR_2] THEN
        CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RING];
      ALL_TAC] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC (vsubst [hg_G0,`G0:(real^4)group`]
      `subtopology euclidean (group_carrier (G0:(real^4)group))`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; hg_c893; COMPACT_IN_EUCLIDEAN] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED; CLOSED_IN] THEN CONJ_TAC THENL
         [REWRITE_TAC[BOUNDED_POS; IN_INTER; IN_ELIM_THM; IN_SING] THEN
          EXISTS_TAC `&2:real` THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
          X_GEN_TAC `x:real^4` THEN STRIP_TAC THEN
          REWRITE_TAC[NORM_LE_SQUARE; DOT_4] THEN ASM_REAL_ARITH_TAC;
          REPEAT(MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC) THEN ltac];
        REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_SING] THEN
        X_GEN_TAC `x:real^4` THEN STRIP_TAC THEN
        SUBGOAL_THEN `((x:real^4)$1 * x$4 - x$2 * x$3) pow 2 = &1` MP_TAC THENL
         [POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN CONV_TAC REAL_RING;
          CONV_TAC REAL_RING]];
      SMT_TAC[hg_f893; HOMEOMORPHIC_IMP_CONTINUOUS_MAP]]) in
  let hg_nu997 = prove
   (`second_countable (general_linear_topology real_ring
     euclideanreal:(real^2^2)topology) /\
     !nu. haar_measure (subgroup_generated (general_linear_group real_ring)
                          {k:real^2^2 | orthogonal_matrix k})
                       (subtopology (general_linear_topology real_ring
                         euclideanreal)
                          {k:real^2^2 | orthogonal_matrix k}) nu
          ==> right_invariant_measure (subgroup_generated (general_linear_group
            real_ring)
                                         {k:real^2^2 | orthogonal_matrix k})
                                        nu`,
    let kcar = el 3 (CONJUNCTS hg_k997) in
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [SUBGOAL_THEN (vsubst [hg_G0,`G0:(real^4)group`]
        `subtopology euclidean (group_carrier (G0:(real^4)group))
          homeomorphic_space
         (general_linear_topology real_ring euclideanreal:(real^2^2)topology)`)
      MP_TAC THENL
       [REWRITE_TAC[homeomorphic_space] THEN SMT_TAC[hg_f893;
         HOMEOMORPHIC_MAP_MAPS];
        DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP
          HOMEOMORPHIC_SPACE_SECOND_COUNTABILITY) THEN
        MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN
        REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN]];
      DISCH_TAC THEN GEN_TAC THEN DISCH_TAC] THEN
    MATCH_MP_TAC HAAR_MEASURE_RIGHT_INVARIANT_CENTRAL_COMPACT THEN
    MAP_EVERY EXISTS_TAC
     [`subtopology (general_linear_topology real_ring euclideanreal)
                   {k:real^2^2 | orthogonal_matrix k}`;
      `{group_id(subgroup_generated (general_linear_group real_ring)
                   {k:real^2^2 | orthogonal_matrix k})}`;
      `{k:real^2^2 | orthogonal_matrix k}`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SING_SUBSET; GROUP_ID];
      REWRITE_TAC[IN_SING] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID];
      REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; hg_kc997; SUBSET_REFL];
      X_GEN_TAC `g:real^2^2` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`group_id(subgroup_generated (general_linear_group real_ring)
                   {k:real^2^2 | orthogonal_matrix k})`; `g:real^2^2`] THEN
      ASM_SIMP_TAC[IN_SING; GROUP_MUL_LID] THEN ASM_MESON_TAC[kcar]]) in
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
  let hg_mu1997 = prove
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
    ASM_REWRITE_TAC[hg_d893; hg_f893]) in
  let hg_b997 = prove
   (`(!g:real^2^2. g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2
        ==> group_inv (general_linear_group real_ring) g =
            vector[vector[inv(g$1$1); --(g$1$2) / (g$1$1 * g$2$2)];
                   vector[&0; inv(g$2$2)]]) /\
     {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2}
       subgroup_of general_linear_group real_ring /\
     group_carrier(subgroup_generated (general_linear_group real_ring)
       {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2}) =
     {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2}`,
    let glc = el 0 (CONJUNCTS hg_k997) in
    let fin = REPEAT STRIP_TAC THEN ASM_SIMP_TAC[glc; DET_2; VECTOR_2] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; hg_rm893; ring_matrix_1;
        REAL_RING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[mat; matrix_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2; VECTOR_2]
        THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_INV; REAL_MUL_LZERO; REAL_MUL_RZERO;
                   REAL_ADD_LID; REAL_ADD_RID; REAL_SUB_RZERO; REAL_ENTIRE;
                   REAL_LT_IMP_NZ; REAL_LT_01] in
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ (b ==> c) ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `~((g:real^2^2)$1$1 = &0) /\ ~(g$2$2 = &0)` STRIP_ASSUME_TAC
        THENL
       [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_RINV_EQ; glc; DET_2; VECTOR_2; REAL_MUL_RZERO;
        REAL_SUB_RZERO;
                   REAL_ENTIRE; REAL_INV_EQ_0] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; hg_rm893; ring_matrix_1;
        REAL_RING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[CART_EQ; matrix_mul; mat; LAMBDA_BETA; DIMINDEX_2; FORALL_2;
        SUM_2;
               VECTOR_2] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
      POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN CONV_TAC REAL_FIELD;
      DISCH_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THEN fin;
      SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]]) in
  let hg_iwb997 = `\g:real^2^2.
    vector[vector[abs(det g) / sqrt(g$2$1 pow 2 + g$2$2 pow 2);
                  (g$1$1 * g$2$1 + g$1$2 * g$2$2) / sqrt(g$2$1 pow 2 + g$2$2 pow
                    2)];
           vector[&0; sqrt(g$2$1 pow 2 + g$2$2 pow 2)]]:real^2^2` in
  let hg_iwk997 = `\g:real^2^2.
    vector[vector[det g / abs(det g) * g$2$2 / sqrt(g$2$1 pow 2 + g$2$2 pow 2);
                  --(det g / abs(det g) * g$2$1) / sqrt(g$2$1 pow 2 + g$2$2 pow
                    2)];
           vector[g$2$1 / sqrt(g$2$1 pow 2 + g$2$2 pow 2);
                  g$2$2 / sqrt(g$2$1 pow 2 + g$2$2 pow 2)]]:real^2^2` in
  let hg_iwa997 = prove
   (vsubst [hg_iwb997,`bb:real^2^2->real^2^2`;
     hg_iwk997,`kk:real^2^2->real^2^2`]
    `!g:real^2^2. ~(det g = &0)
        ==> (bb g)$2$1 = &0 /\ &0 < (bb g)$1$1 /\ &0 < (bb g)$2$2 /\
            orthogonal_matrix(kk g) /\ bb g ** kk g = g`,
    GEN_TAC THEN BETA_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (g:real^2^2)$2$1 pow 2 + g$2$2 pow 2` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ARITH `&0 < (x:real) <=> &0 <= x /\ ~(x = &0)`;
       REAL_SOS_EQ_0] THEN
      SIMP_TAC[REAL_LE_ADD; REAL_LE_POW_2] THEN STRIP_TAC THEN
      UNDISCH_TAC `~(det(g:real^2^2) = &0)` THEN ASM_REWRITE_TAC[DET_2]
        THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < sqrt((g:real^2^2)$2$1 pow 2 + g$2$2 pow 2) /\
                  sqrt(g$2$1 pow 2 + g$2$2 pow 2) pow 2 = g$2$1 pow 2 + g$2$2
                    pow 2`
    MP_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SPEC_TAC(`sqrt((g:real^2^2)$2$1 pow 2 + g$2$2 pow 2)`,`t:real`) THEN
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((t:real) = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[VECTOR_2] THEN ASM_SIMP_TAC[REAL_LT_DIV; GSYM REAL_ABS_NZ] THEN
    REWRITE_TAC[ORTHOGONAL_MATRIX_2; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]
      THEN
    SIMP_TAC[matrix_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2; VECTOR_2] THEN
    UNDISCH_TAC `~(det(g:real^2^2) = &0)` THEN REWRITE_TAC[DET_2] THEN
    REWRITE_TAC[real_abs] THEN COND_CASES_TAC THEN
    UNDISCH_TAC `~((t:real) = &0)` THEN UNDISCH_TAC `t pow 2 = (g:real^2^2)$2$1
      pow 2 + g$2$2 pow 2` THEN
    CONV_TAC REAL_FIELD) in
  let hg_minvb997 = prove
   (`!p q t. ~(p = &0) /\ ~(t = &0)
       ==> ring_matrix_inv real_ring (vector[vector[p; q]; vector[&0;
         t]]:real^2^2) =
           vector[vector[inv p; --q / (p * t)]; vector[&0; inv t]]`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `vector[p; q; &0; t]:real^4` hg_minv893) THEN
    REWRITE_TAC[VECTOR_4; REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
    ASM_REWRITE_TAC[REAL_ENTIRE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    UNDISCH_TAC `~((p:real) = &0)` THEN UNDISCH_TAC `~((t:real) = &0)`
      THEN CONV_TAC REAL_FIELD) in
  let hg_iwc997 = prove
   (vsubst [hg_iwb997,`bb:real^2^2->real^2^2`]
    `continuous_map (general_linear_topology real_ring
      euclideanreal:(real^2^2)topology,
                     general_linear_topology real_ring euclideanreal)
                       (bb:real^2^2->real^2^2)`,
    let glc = el 0 (CONJUNCTS hg_k997) in
    let iwa = BETA_RULE hg_iwa997 in
    let iwp = prove
     (`!g:real^2^2. ~(g$1$1 * g$2$2 - g$1$2 * g$2$1 = &0)
         ==> ~(sqrt(g$2$1 pow 2 + g$2$2 pow 2) = &0) /\
             ~(abs(g$1$1 * g$2$2 - g$1$2 * g$2$1) = &0)`,
      GEN_TAC THEN REWRITE_TAC[SQRT_EQ_0; REAL_SOS_EQ_0; REAL_ABS_ZERO] THEN
      ASM_CASES_TAC `(g:real^2^2)$2$1 = &0 /\ g$2$2 = &0` THEN ASM_REWRITE_TAC[]
        THEN
      REAL_ARITH_TAC) in
    let sidetac = REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; glc; DET_2] THEN
      GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP iwp) THEN
      REWRITE_TAC[real_div; REAL_ENTIRE; REAL_INV_EQ_0] THEN SIMP_TAC[]
        THEN NO_TAC in
    let ctac = REPEAT(FIRST
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV THEN REPEAT CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_NEG;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS;
      MATCH_MP_TAC CONTINUOUS_MAP_SQRT;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC;
      REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV]
        THEN NO_TAC;
      SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY; TOPSPACE_EUCLIDEANREAL;
               REAL_RING_CLAUSES; DIMINDEX_2; ARITH] THEN NO_TAC;
      sidetac]) in
    let ijtac = SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; DISCH_THEN(CONJUNCTS_THEN (DISJ_CASES_THEN SUBST1_TAC))]
       THEN
     REWRITE_TAC[VECTOR_2; DET_2] THEN ctac in
    MP_TAC(ISPECL [`general_linear_topology real_ring
      euclideanreal:(real^2^2)topology`;
                   `real_ring`; `euclideanreal`; hg_iwb997]
      CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY) THEN
    BETA_TAC THEN REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; glc; DIMINDEX_2] THEN CONJ_TAC
      THENL
     [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP iwa) THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV) [DET_2] THEN
      REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_ENTIRE; REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ijtac;
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x:real^2^2. (vector[vector[inv(abs(det x) / sqrt(x$2$1 pow 2
        + x$2$2 pow 2));
           --((x$1$1 * x$2$1 + x$1$2 * x$2$2) / sqrt(x$2$1 pow 2 + x$2$2 pow 2))
             /
           (abs(det x) / sqrt(x$2$1 pow 2 + x$2$2 pow 2) * sqrt(x$2$1 pow 2 +
             x$2$2 pow 2))];
           vector[&0; inv(sqrt(x$2$1 pow 2 + x$2$2 pow 2))]]:real^2^2)$i$j` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; glc] THEN GEN_TAC
         THEN DISCH_TAC THEN
        BETA_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC
          THEN AP_TERM_TAC THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC hg_minvb997 THEN
        FIRST_X_ASSUM(MP_TAC o MATCH_MP iwa) THEN REWRITE_TAC[VECTOR_2] THEN
        SIMP_TAC[REAL_LT_IMP_NZ];
        ijtac]]) in
  let hg_tg997 = prove
   (`topological_group (general_linear_group real_ring:(real^2^2)group)
                       (general_linear_topology real_ring euclideanreal)`,
    MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES] THEN REPEAT CONJ_TAC
      THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN REWRITE_TAC[CONTINUOUS_MAP_FST;
       CONTINUOUS_MAP_SND];
      GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN MATCH_MP_TAC
        CONTINUOUS_MAP_REAL_NEG THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID];
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN REWRITE_TAC[CONTINUOUS_MAP_FST;
        CONTINUOUS_MAP_SND]]) in
  let hg_ikc997 = prove
   (vsubst [hg_iwk997,`kk:real^2^2->real^2^2`]
    `continuous_map (general_linear_topology real_ring
      euclideanreal:(real^2^2)topology,
                     general_linear_topology real_ring euclideanreal)
                       (kk:real^2^2->real^2^2)`,
    let glc = el 0 (CONJUNCTS hg_k997) in
    let iwa = BETA_RULE hg_iwa997 in
    let glinv = prove
     (`!G a b c:A. a IN group_carrier G /\ b IN group_carrier G
       /\ group_mul G a b = c
                   ==> group_mul G (group_inv G a) c = b`,
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
        GROUP_MUL_LID]) in
    let bbx = rhs(concl(BETA_CONV(mk_comb(hg_iwb997,`x:real^2^2`)))) in
    let kkx = rhs(concl(BETA_CONV(mk_comb(hg_iwk997,`x:real^2^2`)))) in
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC (vsubst [hg_iwb997,`bb:real^2^2->real^2^2`]
      `\x:real^2^2. group_mul (general_linear_group real_ring)
           (group_inv (general_linear_group real_ring) (bb x)) x`) THEN
    BETA_TAC THEN CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; glc]
       THEN DISCH_TAC THEN
      MATCH_MP_TAC glinv THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP iwa) THEN
      SPEC_TAC(kkx,`k:real^2^2`) THEN SPEC_TAC(bbx,`b:real^2^2`) THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; hg_rm893; IN_ELIM_THM]
        THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[DET_2] THEN ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO;
         REAL_ENTIRE] THEN
        ASM_SIMP_TAC[REAL_LT_IMP_NZ];
        FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP DET_ORTHOGONAL_MATRIX) THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[hg_tg997];
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN REWRITE_TAC[hg_tg997;
          hg_iwc997];
        REWRITE_TAC[CONTINUOUS_MAP_ID]]]) in
  let hg_iwu997 = prove
   (vsubst [hg_iwb997,`bb:real^2^2->real^2^2`;
     hg_iwk997,`kk:real^2^2->real^2^2`]
    `!(b:real^2^2) (k:real^2^2). b$2$1 = &0 /\ &0 < b$1$1 /\ &0 < b$2$2
      /\ orthogonal_matrix k
         ==> bb(b ** k) = b /\ kk(b ** k) = k`,
    REPEAT GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(k:real^2^2)$1$1 pow 2 + k$1$2 pow 2 = &1
      /\ k$2$1 pow 2 + k$2$2 pow 2 = &1 /\
                  k$1$1 * k$2$1 + k$1$2 * k$2$2 = &0` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `transp(k:real^2^2)` ORTHOGONAL_MATRIX_2) THEN
      ASM_REWRITE_TAC[ORTHOGONAL_MATRIX_TRANSP] THEN
      SIMP_TAC[transp; LAMBDA_BETA; DIMINDEX_2; ARITH];
      ALL_TAC] THEN
    SUBGOAL_THEN `((b:real^2^2) ** (k:real^2^2))$1$1 = b$1$1 * k$1$1 + b$1$2 *
      k$2$1 /\
                  (b ** k)$1$2 = b$1$1 * k$1$2 + b$1$2 * k$2$2 /\
                  (b ** k)$2$1 = b$2$2 * k$2$1 /\ (b ** k)$2$2 = b$2$2 * k$2$2`
    STRIP_ASSUME_TAC THENL
     [SIMP_TAC[matrix_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2] THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `det((b:real^2^2) ** (k:real^2^2)) = b$1$1 * b$2$2 * det k`
      SUBST1_TAC THENL
     [REWRITE_TAC[DET_MUL] THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [DET_2]
       THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_MUL_ASSOC];
      ALL_TAC] THEN
    SUBGOAL_THEN `sqrt(((b:real^2^2) ** (k:real^2^2))$2$1 pow 2 + (b ** k)$2$2
      pow 2) = b$2$2`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `((b:real^2^2)$2$2 * (k:real^2^2)$2$1) pow 2 + (b$2$2 *
        k$2$2) pow 2 =
                    b$2$2 pow 2` SUBST1_TAC THENL
       [UNDISCH_TAC `(k:real^2^2)$2$1 pow 2 + k$2$2 pow 2 = &1`
         THEN CONV_TAC REAL_RING;
        ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE]];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs((b:real^2^2)$1$1 * b$2$2 * det(k:real^2^2)) = b$1$1 *
      b$2$2` SUBST1_TAC THENL
     [FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP DET_ORTHOGONAL_MATRIX)
       THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NEG; REAL_ABS_NUM; REAL_MUL_RID] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) ==> abs x = x`];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    SUBGOAL_THEN `~((b:real^2^2)$1$1 = &0) /\ ~(b$2$2 = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
    FIRST_ASSUM(DISJ_CASES_THEN MP_TAC o MATCH_MP DET_ORTHOGONAL_MATRIX)
      THEN REWRITE_TAC[DET_2] THEN
    UNDISCH_TAC `(k:real^2^2)$2$1 pow 2 + k$2$2 pow 2 = &1` THEN
    UNDISCH_TAC `(k:real^2^2)$1$1 * k$2$1 + k$1$2 * k$2$2 = &0` THEN
    UNDISCH_TAC `(b:real^2^2)$2$1 = &0` THEN
    CONV_TAC REAL_FIELD) in
  let hg_iw997 = prove
   (`homeomorphic_map
      (prod_topology
        (subtopology (general_linear_topology real_ring euclideanreal)
                     {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2})
        (subtopology (general_linear_topology real_ring euclideanreal)
                     {k:real^2^2 | orthogonal_matrix k}),
       general_linear_topology real_ring euclideanreal)
      (\z. group_mul (general_linear_group real_ring) (FST z) (SND z))`,
    let glc = el 0 (CONJUNCTS hg_k997) in
    let iwa = BETA_RULE hg_iwa997 and iwu = BETA_RULE hg_iwu997 in
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
    EXISTS_TAC (vsubst [hg_iwb997,`bb:real^2^2->real^2^2`;
      hg_iwk997,`kk:real^2^2->real^2^2`]
      `\g:real^2^2. (bb g:real^2^2, kk g:real^2^2)`) THEN
    BETA_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN REWRITE_TAC[hg_tg997] THEN
      MESON_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND;
        CONTINUOUS_MAP_IN_SUBTOPOLOGY];
      REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF] THEN BETA_TAC THEN
      REWRITE_TAC[FST; SND; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
      REWRITE_TAC[hg_iwc997; hg_ikc997] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
        glc; IN_ELIM_THM] THEN
      SIMP_TAC[iwa];
      REWRITE_TAC[FORALL_PAIR_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS;
        TOPSPACE_SUBTOPOLOGY;
                  IN_INTER; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY; glc]
                    THEN
      MAP_EVERY X_GEN_TAC [`b:real^2^2`; `k:real^2^2`] THEN STRIP_TAC THEN
      REWRITE_TAC[FST; SND] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; hg_rm893;
        PAIR_EQ] THEN
      ASM_SIMP_TAC[iwu];
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; glc] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; hg_rm893; FST; SND]
        THEN SIMP_TAC[iwa]]) in
  let hg_mul997 = `\(x:real^3) (y:real^3). vector[x$2 * y$1 + x$1 * y$2;
    x$2 * y$2; x$3 * y$3]:real^3` in
  let hg_e997 = `vector[&0; &1; &1]:real^3` in
  let hg_chi997 = `\x:real^3. x$2 pow 2 * x$3` in
  let hg_i997 = BETA_RULE(ISPECL [hg_mul997; hg_e997; `\x:real^3. x`; hg_chi997]
                    EXISTS_HAAR_MEASURE_UNIT_SUBGROUP_PUSHFORWARD_EQ_DENSITY) in
  let hg_comp3 = BETA_RULE(MATCH_MP CONTINUOUS_MAP_EUCLIDEAN_COMPONENT
                     (ISPEC `euclidean:(real^3)topology` CONTINUOUS_MAP_ID)) in
  let hg_a997 = prove(lhand(concl hg_i997),
    let pq_tac = CONJ_TAC THENL
       [SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; matrix_vector_mul; LAMBDA_BETA;
                 ARITH; SUM_3; VECTOR_3] THEN REAL_ARITH_TAC;
        REWRITE_TAC[DET_3; VECTOR_3] THEN AP_TERM_TAC THEN CONV_TAC REAL_RING]
          in
    REWRITE_TAC[IMAGE_ID; IN_UNIV; LINEAR_ID] THEN REPEAT CONJ_TAC THEN
    FIRST
     [REWRITE_TAC[bilinear; linear; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
                  VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REPEAT STRIP_TAC THEN REAL_ARITH_TAC THEN NO_TAC;
      REPEAT GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3]
        THEN
      REPEAT CONJ_TAC THEN CONV_TAC REAL_RING THEN NO_TAC;
      MESON_TAC[] THEN NO_TAC;
      REWRITE_TAC[VECTOR_3] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN NO_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC THEN
      TRY(MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW) THEN REWRITE_TAC[hg_comp3]
        THEN NO_TAC;
      REPEAT STRIP_TAC THEN
      EXISTS_TAC `vector[vector[(g:real^3)$2; g$1; &0]; vector[&0; g$2; &0];
                         vector[&0; &0; g$3]]:real^3^3` THEN
      pq_tac THEN NO_TAC]) in
  let hg_G0997 = rand(rand(concl hg_i997)) in
  let hg_c997 = prove
   (vsubst [hg_G0997,`G0:(real^3)group`;
     hg_mul997,`mul0:real^3->real^3->real^3`]
     `group_carrier G0 = {x:real^3 | ~(x$2 = &0) /\ ~(x$3 = &0)} /\
      group_id G0 = vector[&0; &1; &1] /\ group_mul G0 = mul0`,
    MP_TAC(BETA_RULE(ISPECL [hg_mul997; hg_e997; `IMAGE (\x:real^3. x)
      (:real^3)`]
      hg_units_group)) THEN
    REWRITE_TAC[IMAGE_ID; IN_UNIV] THEN
    ANTS_TAC THENL [MP_TAC hg_a997 THEN SIMP_TAC[IMAGE_ID; IN_UNIV]; ALL_TAC]
      THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `g:real^3` THEN EQ_TAC
      THENL
     [DISCH_THEN(X_CHOOSE_THEN `h:real^3` MP_TAC) THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3]
        THEN CONV_TAC REAL_RING;
      STRIP_TAC THEN
      EXISTS_TAC `vector[--((g:real^3)$1) / (g$2 pow 2); inv(g$2);
        inv(g$3)]:real^3` THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
      UNDISCH_TAC `~((g:real^3)$2 = &0)` THEN UNDISCH_TAC `~((g:real^3)$3 = &0)`
        THEN
      CONV_TAC REAL_FIELD]) in
  let hg_rr997 = prove
   (`!(top:A topology) (m:A measure_space) u.
       radon_measure top m /\ open_in top u
       ==> radon_measure (subtopology top u) (restrict_measure m u)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_MESON_TAC[OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
    REWRITE_TAC[measure_null; TOPSPACE_SUBTOPOLOGY; COMPACT_IN_SUBTOPOLOGY] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RESTRICT_MEASURE th])
      THEN BETA_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[OPEN_IN_OPEN_SUBTOPOLOGY; ASSUME `open_in top (u:A->bool)`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[OPEN_IN_SUBSET; SET_RULE `(u:A->bool) SUBSET t
       ==> u = t INTER u`];
      REWRITE_TAC[BOREL_IN_SUBTOPOLOGY] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[INTER_SUBSET] THEN ASM_MESON_TAC[BOREL_IN_INTER;
        OPEN_IMP_BOREL_IN];
      X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `(s:A->bool) IN
        measure_sets m`))) THEN
      DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `t INTER u:A->bool` THEN REWRITE_TAC[BOREL_IN_SUBTOPOLOGY] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(s DIFF (t INTER u)) UNION ((t INTER u) DIFF s) SUBSET
                    (s DIFF t) UNION (t DIFF s) /\
                    (s DIFF (t INTER u)) UNION ((t INTER u) DIFF s) SUBSET
                      (u:A->bool)`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM measure_null] THEN
      ASM_MESON_TAC[MEASURE_NULL_SUBSET];
      ASM_MESON_TAC[];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th
        (CONJ (ASSUME `(s:A->bool) IN measure_finite m`) (ASSUME `&0 <
          (e:real)`)))) THEN
      DISCH_THEN(X_CHOOSE_THEN `v:A->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `v INTER u:A->bool` THEN ASM_REWRITE_TAC[INTER_SUBSET] THEN
      SUBGOAL_THEN `(v INTER u:A->bool) IN measure_sets m` ASSUME_TAC THENL
       [ASM_MESON_TAC[OPEN_IMP_BOREL_IN; OPEN_IN_INTER]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[OPEN_IN_INTER];
        ASM SET_TAC[];
        MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `v:A->bool` THEN
        ASM_REWRITE_TAC[INTER_SUBSET];
        MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `measure_value m
          (v:A->bool)` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_VALUE_MONO THEN
        ASM_REWRITE_TAC[INTER_SUBSET]];
      MAP_EVERY X_GEN_TAC [`v:A->bool`; `b:real`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[]
        THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`v:A->bool`; `b:real`] th) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `k:A->bool` THEN
        SUBGOAL_THEN `k SUBSET (u:A->bool)` ASSUME_TAC THENL [ASM SET_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[])]) in
  let hg_gfun997 = `\x:real^3. inv(abs(x$2 pow 2 * x$3))` in
  let hg_g997 = prove
   (vsubst [hg_G0997,`G0:(real^3)group`]
    `haar_measure (G0:(real^3)group) (subtopology euclidean (group_carrier G0))
       (density_measure
          (restrict_measure lebesgue_measure {x:real^3 | ~(x$2 pow 2 * x$3 =
            &0)})
          (\x:real^3. inv(abs(x$2 pow 2 * x$3))))`,
    SUBGOAL_THEN `pushforward_measure (\x. x) (:real^3) lebesgue_measure =
      lebesgue_measure`
     ASSUME_TAC THENL
     [MP_TAC(ISPEC `lebesgue_measure:(real^3)measure_space`
       PUSHFORWARD_MEASURE_ID) THEN
      REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`\x:real^3. x`; hg_chi997] hg_densm893)) THEN
    ASM_REWRITE_TAC[LINEAR_ID] THEN ANTS_TAC THENL
     [MP_TAC hg_a997 THEN SIMP_TAC[]; DISCH_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`\x:real^3. x`; hg_chi997] hg_nzopen893)) THEN
    REWRITE_TAC[LINEAR_ID] THEN ANTS_TAC THENL
     [MP_TAC hg_a997 THEN SIMP_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `{x:real^3 | &0 < inv(abs(x$2 pow 2 * x$3))} =
                  {x | ~(x$2 pow 2 * x$3 = &0)}` ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; REAL_LT_INV_EQ; GSYM REAL_ABS_NZ];
       ALL_TAC] THEN
    MP_TAC(ISPEC hg_gfun997 hg_pfd893) THEN BETA_TAC THEN
    ASM_SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; REAL_LE_INV_EQ; REAL_ABS_POS]
      THEN DISCH_TAC THEN
    MP_TAC(MP hg_i997 hg_a997) THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `mu0:(real^3)measure_space` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `measure_carrier(mu0:(real^3)measure_space) =
                  {x:real^3 | ~(x$2 pow 2 * x$3 = &0)}` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> fst(strip_comb(concl th)) =
    `haar_measure:(real^3)group->(real^3)topology->(real^3)measure_space->
      bool`)) THEN
      SIMP_TAC[haar_measure; radon_measure; TOPSPACE_EUCLIDEAN_SUBTOPOLOGY;
        hg_c997] THEN
      REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; ARITH; DE_MORGAN_THM]; ALL_TAC]
        THEN
    SUBGOAL_THEN `measure_measurable (restrict_measure lebesgue_measure
                    {x:real^3 | ~(x$2 pow 2 * x$3 = &0)})
                    (lift o (\x. inv(abs(x$2 pow 2 * x$3))))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT; LEBESGUE_MEASURE_COMPONENTS;
       IN_ELIM_THM;
                   LEBESGUE_MEASURABLE_OPEN] THEN
      SUBGOAL_THEN `(\x:real^3. if ~(x$2 pow 2 * x$3 = &0)
                                then inv(abs(x$2 pow 2 * x$3)) else &0) =
                    (\x. inv(abs(x$2 pow 2 * x$3)))`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_ABS_0; REAL_INV_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `mu0 = density_measure (restrict_measure lebesgue_measure
                    {x:real^3 | ~(x$2 pow 2 * x$3 = &0)})
                    (\x. inv(abs(x$2 pow 2 * x$3)))` (SUBST1_TAC o SYM) THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC hg_pfeq893 THEN EXISTS_TAC `(:real^3)` THEN
    ASM_SIMP_TAC[SUBSET_UNIV; DENSITY_MEASURE; RESTRICT_MEASURE; REAL_LE_INV_EQ;
      REAL_ABS_POS;
                 LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
                   LEBESGUE_MEASURABLE_OPEN]) in
  let hg_rd997 = prove
   (`!(m:A measure_space) (g:A->real) s.
       measure_measurable m (lift o g) /\ (!x. x IN measure_carrier m
         ==> &0 <= g x) /\
       s IN measure_sets m
       ==> restrict_measure (density_measure m g) s =
           density_measure (restrict_measure m s) g`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(s:A->bool) SUBSET measure_carrier m` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN s ==> &0 <= (g:A->real) x` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!r:real. {x:A | x IN measure_carrier m
      /\ r < g x} IN measure_sets m`
     ASSUME_TAC THENL [ASM_SMT_TAC[MEASURE_MEASURABLE_REAL]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable (restrict_measure m s) (lift o
      (g:A->real))`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL; RESTRICT_MEASURE; IN_ELIM_THM] THEN
      X_GEN_TAC `r:real` THEN
      SUBGOAL_THEN `{x:A | x IN s /\ (r:real) < g x} =
                    s INTER {x | x IN measure_carrier m /\ r < g x}` SUBST1_TAC
                      THENL
       [ASM SET_TAC[]; ASM_SIMP_TAC[MEASURE_SETS_INTER; INTER_SUBSET]]; ALL_TAC]
         THEN
    SUBGOAL_THEN `(s:A->bool) IN measure_sets(density_measure m g)` ASSUME_TAC
      THENL
     [ASM_SIMP_TAC[DENSITY_MEASURE; IN_ELIM_THM; MEASURE_SETS_INTER]; ALL_TAC]
       THEN
    SUBGOAL_THEN `!t. t SUBSET s
                      ==> t INTER {x:A | x IN measure_carrier m
                        /\ &0 < (g:A->real) x} =
                          t INTER {x | x IN s /\ &0 < g x}` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!t. t SUBSET s /\ t INTER {x:A | x IN s
      /\ &0 < (g:A->real) x} IN measure_sets m
                      ==> restrict_measure (restrict_measure m s)
                            (t INTER {x:A | x IN s /\ &0 < g x}) =
                          restrict_measure m (t INTER {x:A | x IN s
                            /\ &0 < g x})`
     ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC hg_rr893 THEN ASM SET_TAC[]; ALL_TAC]
       THEN
    MATCH_MP_TAC MEASURE_SPACE_EQ THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; DENSITY_MEASURE; IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `t:A->bool` THEN
      ASM_CASES_TAC `(t:A->bool) SUBSET s` THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[SUBSET_TRANS; INTER_SUBSET];
      DISCH_TAC] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `t:A->bool` THEN
      ASM_CASES_TAC `(t:A->bool) SUBSET s` THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[SUBSET_TRANS; INTER_SUBSET];
      DISCH_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:A->bool` THEN
    ASM_CASES_TAC `(t:A->bool) SUBSET s` THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[SUBSET_TRANS; INTER_SUBSET]) in
  let hg_dc997 = prove
   (`!(m:A measure_space) (f:A->real) g.
       measure_measurable m (lift o f) /\ (!x. x IN measure_carrier m
         ==> &0 <= f x) /\
       (!x. x IN measure_carrier m ==> f x = g x)
       ==> density_measure m f = density_measure m g`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!r:real. {x:A | x IN measure_carrier m /\ r < g x} =
                      {x | x IN measure_carrier m /\ r < f x}` ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable m (lift o (g:A->real))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
      ASM_SMT_TAC[MEASURE_MEASURABLE_REAL]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN measure_carrier m ==> &0 <= (g:A->real) x`
      ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SPACE_EQ THEN ASM_SIMP_TAC[DENSITY_MEASURE] THEN
    SUBGOAL_THEN
     `!s. s INTER {x:A | x IN measure_carrier m /\ &0 < f x} IN measure_sets m
          ==> (measure_real_integrable
                (restrict_measure m (s INTER {x:A | x IN measure_carrier m
                  /\ &0 < f x})) f <=>
               measure_real_integrable
                (restrict_measure m (s INTER {x:A | x IN measure_carrier m
                  /\ &0 < f x})) g) /\
              measure_real_integral
                (restrict_measure m (s INTER {x:A | x IN measure_carrier m
                  /\ &0 < f x})) f =
              measure_real_integral
                (restrict_measure m (s INTER {x:A | x IN measure_carrier m
                  /\ &0 < f x})) g`
     ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE] THEN ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; FUN_EQ_THM; IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `s:A->bool` THEN
    ASM_CASES_TAC `s INTER {x:A | x IN measure_carrier m
      /\ &0 < (f:A->real) x} IN measure_sets m` THEN
    ASM_SIMP_TAC[]) in
  let hg_db997 = prove
   (`restrict_measure
       (density_measure
          (restrict_measure lebesgue_measure {x:real^3 | ~(x$2 pow 2 * x$3 =
            &0)})
          (\x:real^3. inv(abs(x$2 pow 2 * x$3))))
       {x:real^3 | &0 < x$2 /\ &0 < x$3} =
     density_measure (restrict_measure lebesgue_measure {x:real^3 | &0 < x$2
       /\ &0 < x$3})
                     (\x:real^3. inv(x$2 pow 2) * inv(x$3))`,
    SUBGOAL_THEN `!(m:(real^3)measure_space) (g:real^3->real) s.
                    measure_measurable m (lift o g) /\ s IN measure_sets m
                    ==> measure_measurable (restrict_measure m s) (lift o g)`
                      ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(s:real^3->bool) SUBSET measure_carrier m` ASSUME_TAC THENL
       [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
      SUBGOAL_THEN `!r:real. {x:real^3 | x IN measure_carrier m
        /\ r < g x} IN measure_sets m`
       ASSUME_TAC THENL [ASM_SMT_TAC[MEASURE_MEASURABLE_REAL]; ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL; RESTRICT_MEASURE; IN_ELIM_THM] THEN
      X_GEN_TAC `r:real` THEN
      SUBGOAL_THEN `{x:real^3 | x IN s /\ (r:real) < g x} =
                    s INTER {x | x IN measure_carrier m /\ r < g x}` SUBST1_TAC
                      THENL
       [ASM SET_TAC[]; ASM_SIMP_TAC[MEASURE_SETS_INTER; INTER_SUBSET]]; ALL_TAC]
         THEN
    SUBGOAL_THEN `pushforward_measure (\x. x) (:real^3) lebesgue_measure =
      lebesgue_measure`
     ASSUME_TAC THENL
     [MP_TAC(ISPEC `lebesgue_measure:(real^3)measure_space`
       PUSHFORWARD_MEASURE_ID) THEN
      REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`\x:real^3. x`; hg_chi997] hg_densm893)) THEN
    ASM_REWRITE_TAC[LINEAR_ID] THEN ANTS_TAC THENL
     [MP_TAC hg_a997 THEN SIMP_TAC[]; DISCH_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`\x:real^3. x`; hg_chi997] hg_nzopen893)) THEN
    REWRITE_TAC[LINEAR_ID] THEN ANTS_TAC THENL
     [MP_TAC hg_a997 THEN SIMP_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `open {x:real^3 | &0 < x$2 /\ &0 < x$3}` ASSUME_TAC THENL
     [REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q
       x}`; GSYM real_gt] THEN
      SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
    SUBGOAL_THEN `{x:real^3 | &0 < x$2 /\ &0 < x$3} SUBSET {x | ~(x$2 pow 2 *
      x$3 = &0)}`
     ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[REAL_LT_MUL; REAL_POW_LT; REAL_LT_IMP_NZ]; ALL_TAC] THEN
    MP_TAC(ISPECL [`restrict_measure lebesgue_measure {x:real^3 | ~(x$2 pow 2 *
      x$3 = &0)}`;
                   `\x:real^3. inv(abs(x$2 pow 2 * x$3))`;
                   `{x:real^3 | &0 < x$2 /\ &0 < x$3}`] hg_rd997) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE; LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
                   LEBESGUE_MEASURABLE_OPEN; REAL_LE_INV_EQ; REAL_ABS_POS];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `restrict_measure (restrict_measure lebesgue_measure
                    {x:real^3 | ~(x$2 pow 2 * x$3 = &0)}) {x:real^3 | &0 < x$2
                      /\ &0 < x$3} =
                  restrict_measure lebesgue_measure {x:real^3 | &0 < x$2
                    /\ &0 < x$3}`
     SUBST1_TAC THENL
     [MATCH_MP_TAC hg_rr893 THEN
      ASM_SIMP_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
        LEBESGUE_MEASURABLE_OPEN];
      ALL_TAC] THEN
    MATCH_MP_TAC hg_dc997 THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
                 LEBESGUE_MEASURABLE_OPEN; REAL_LE_INV_EQ; REAL_ABS_POS] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_POW2_ABS; REAL_INV_MUL;
                 REAL_ARITH `&0 < (x:real) ==> abs x = x`]) in
  let hg_dbr997 = prove
   (`radon_measure (subtopology euclidean {x:real^3 | &0 < x$2 /\ &0 < x$3})
       (density_measure (restrict_measure lebesgue_measure {x:real^3 | &0 < x$2
         /\ &0 < x$3})
                        (\x:real^3. inv(x$2 pow 2) * inv(x$3)))`,
    MP_TAC hg_g997 THEN REWRITE_TAC[haar_measure; hg_c997] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM hg_db997] THEN
    SUBGOAL_THEN `subtopology euclidean {x:real^3 | &0 < x$2 /\ &0 < x$3} =
                  subtopology (subtopology euclidean {x:real^3 | ~(x$2 = &0)
                    /\ ~(x$3 = &0)})
                              {x:real^3 | &0 < x$2 /\ &0 < x$3}` SUBST1_TAC
                                THENL
     [REWRITE_TAC[SUBTOPOLOGY_SUBTOPOLOGY] THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
        MESON_TAC[REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    MATCH_MP_TAC hg_rr997 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC OPEN_SUBSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[REAL_LT_IMP_NZ];
      REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q
        x}`;
                  GSYM real_gt] THEN
      SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT]]) in
  let hg_dbf997 = prove
   (`measure_measurable (restrict_measure lebesgue_measure {x:real^3 | &0 < x$2
     /\ &0 < x$3})
       (lift o (\x:real^3. inv(x$2 pow 2) * inv(x$3)))`,
    SUBGOAL_THEN `!(m:(real^3)measure_space) (g:real^3->real) s.
                    measure_measurable m (lift o g) /\ s IN measure_sets m
                    ==> measure_measurable (restrict_measure m s) (lift o g)`
                      ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(s:real^3->bool) SUBSET measure_carrier m` ASSUME_TAC THENL
       [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
      SUBGOAL_THEN `!r:real. {x:real^3 | x IN measure_carrier m
        /\ r < g x} IN measure_sets m`
       ASSUME_TAC THENL [ASM_SMT_TAC[MEASURE_MEASURABLE_REAL]; ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL; RESTRICT_MEASURE; IN_ELIM_THM] THEN
      X_GEN_TAC `r:real` THEN
      SUBGOAL_THEN `{x:real^3 | x IN s /\ (r:real) < g x} =
                    s INTER {x | x IN measure_carrier m /\ r < g x}` SUBST1_TAC
                      THENL
       [ASM SET_TAC[]; ASM_SIMP_TAC[MEASURE_SETS_INTER; INTER_SUBSET]]; ALL_TAC]
         THEN
    SUBGOAL_THEN `!(m:(real^3)measure_space) (f:real^3->real) g.
                    (!x. x IN measure_carrier m ==> f x = g x)
                    ==> (measure_measurable m (lift o f) <=> measure_measurable
                      m (lift o g))`
     ASSUME_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN REPEAT STRIP_TAC THEN
      AP_TERM_TAC THEN ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `pushforward_measure (\x. x) (:real^3) lebesgue_measure =
      lebesgue_measure`
     ASSUME_TAC THENL
     [MP_TAC(ISPEC `lebesgue_measure:(real^3)measure_space`
       PUSHFORWARD_MEASURE_ID) THEN
      REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`\x:real^3. x`; hg_chi997] hg_densm893)) THEN
    ASM_REWRITE_TAC[LINEAR_ID] THEN ANTS_TAC THENL
     [MP_TAC hg_a997 THEN SIMP_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `open {x:real^3 | &0 < x$2 /\ &0 < x$3}` ASSUME_TAC THENL
     [REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q
       x}`;
                  GSYM real_gt] THEN
      SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable (restrict_measure lebesgue_measure
                    {x:real^3 | &0 < x$2 /\ &0 < x$3})
                    (lift o (\x:real^3. inv(abs(x$2 pow 2 * x$3))))` MP_TAC
                      THENL
     [FIRST_X_ASSUM(fun th -> if is_forall(concl th) then MATCH_MP_TAC th else
       NO_TAC) THEN
      ASM_SIMP_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
        LEBESGUE_MEASURABLE_OPEN];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SIMP_TAC[RESTRICT_MEASURE; LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
             LEBESGUE_MEASURABLE_OPEN; ASSUME `open {x:real^3 | &0 < x$2
               /\ &0 < x$3}`] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_POW2_ABS; REAL_INV_MUL;
                 REAL_ARITH `&0 < (x:real) ==> abs x = x`]) in
  let hg_dbt997 = prove
   (`!c:real^3. c$2 = &0 /\ c$3 = &0
       ==> pushforward_measure (\y. c + y) {x:real^3 | &0 < x$2
         /\ &0 < x$3} (density_measure (restrict_measure lebesgue_measure
         {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) *
         inv(x$3))) = (density_measure (restrict_measure lebesgue_measure
         {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) *
         inv(x$3)))`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `open {x:real^3 | &0 < x$2 /\ &0 < x$3}` ASSUME_TAC THENL
     [REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q
       x}`;
                  GSYM real_gt] THEN
      SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!X. X SUBSET {x:real^3 | &0 < x$2 /\ &0 < x$3}
          ==> (X IN measure_sets (density_measure (restrict_measure
            lebesgue_measure {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3.
            inv(x$2 pow 2) * inv(x$3))) <=> lebesgue_measurable X) /\
              (X IN measure_finite (density_measure (restrict_measure
                lebesgue_measure {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3.
                inv(x$2 pow 2) * inv(x$3))) <=>
               lebesgue_measurable X /\
               measure_real_integrable (restrict_measure lebesgue_measure X)
                 (\x:real^3. inv(x$2 pow 2) * inv(x$3))) /\
              measure_value (density_measure (restrict_measure lebesgue_measure
                {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) *
                inv(x$3))) X =
              (if lebesgue_measurable X /\
                  measure_real_integrable (restrict_measure lebesgue_measure X)
                    (\x:real^3. inv(x$2 pow 2) * inv(x$3))
               then measure_real_integral (restrict_measure lebesgue_measure X)
                 (\x:real^3. inv(x$2 pow 2) * inv(x$3))
               else &0)` ASSUME_TAC THENL
     [X_GEN_TAC `X:real^3->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`restrict_measure lebesgue_measure {x:real^3 | &0 < x$2
        /\ &0 < x$3}`; `(\x:real^3. inv(x$2 pow 2) * inv(x$3))`]
        DENSITY_MEASURE_POS) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[hg_dbf997] THEN
        ASM_SIMP_TAC[RESTRICT_MEASURE; LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
                     LEBESGUE_MEASURABLE_OPEN; REAL_LT_MUL; REAL_LT_INV_EQ;
                       REAL_POW_LT];
        DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
                   LEBESGUE_MEASURABLE_OPEN] THEN
      ASM_CASES_TAC `lebesgue_measurable (X:real^3->bool)` THEN
      ASM_SIMP_TAC[hg_rr893; LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
                   LEBESGUE_MEASURABLE_OPEN]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. lebesgue_measurable t
          ==> (measure_real_integrable
                (restrict_measure lebesgue_measure (IMAGE (\x:real^3. --c + x)
                  t)) (\x:real^3. inv(x$2 pow 2) * inv(x$3)) <=>
               measure_real_integrable (restrict_measure lebesgue_measure t)
                 (\x:real^3. inv(x$2 pow 2) * inv(x$3))) /\
              measure_real_integral
                (restrict_measure lebesgue_measure (IMAGE (\x:real^3. --c + x)
                  t)) (\x:real^3. inv(x$2 pow 2) * inv(x$3)) =
              measure_real_integral (restrict_measure lebesgue_measure t)
                (\x:real^3. inv(x$2 pow 2) * inv(x$3))`
     ASSUME_TAC THENL
     [X_GEN_TAC `t:real^3->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `lebesgue_measurable (IMAGE (\x:real^3. --c + x) t)`
        ASSUME_TAC THENL
       [ASM_REWRITE_TAC[LEBESGUE_MEASURABLE_TRANSLATION]; ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT; LEBESGUE_MEASURE_COMPONENTS;
        IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`\x:real^3. c + x`; `(:real^3)`;
        `lebesgue_measure:(real^3)measure_space`;
                     `\x:real^3. if x IN t then inv(x$2 pow 2) * inv(x$3) else
                       &0`]
                    MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
      REWRITE_TAC[IN_UNIV; LEBESGUE_MEASURE_TRANSLATION] THEN
      SUBGOAL_THEN `(\x:real^3. if x IN t then inv(x$2 pow 2) * inv(x$3) else
        &0) o
                    (\x:real^3. c + x) =
                    (\x. if x IN IMAGE (\x:real^3. --c + x) t
                         then inv(x$2 pow 2) * inv(x$3) else &0)` SUBST1_TAC
                           THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN BETA_TAC THEN X_GEN_TAC `y:real^3`
         THEN
        ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; REAL_ADD_LID; IN_IMAGE] THEN
        SUBGOAL_THEN `(?x:real^3. y = --c + x /\ x IN t) <=> c + y IN t`
         (fun th -> REWRITE_TAC[th]) THEN
        EQ_TAC THEN STRIP_TAC THENL
         [ASM_REWRITE_TAC[VECTOR_ARITH `c + --c + x:real^3 = x`];
          EXISTS_TAC `c + y:real^3` THEN ASM_REWRITE_TAC[]
            THEN VECTOR_ARITH_TAC];
        DISCH_THEN(fun th -> REWRITE_TAC[th])]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(density_measure (restrict_measure lebesgue_measure
      {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) *
      inv(x$3)))`; `\y:real^3. c + y`; `{x:real^3 | &0 < x$2
      /\ &0 < x$3}`] PUSHFORWARD_MEASURE_EQ_SELF) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`restrict_measure lebesgue_measure {x:real^3 | &0 < x$2
         /\ &0 < x$3}`; `(\x:real^3. inv(x$2 pow 2) * inv(x$3))`]
         DENSITY_MEASURE_POS) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[hg_dbf997] THEN
          ASM_SIMP_TAC[RESTRICT_MEASURE; LEBESGUE_MEASURE_COMPONENTS;
            IN_ELIM_THM;
                       LEBESGUE_MEASURABLE_OPEN; REAL_LT_MUL; REAL_LT_INV_EQ;
                         REAL_POW_LT];
          DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
        ASM_SIMP_TAC[RESTRICT_MEASURE; LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
                     LEBESGUE_MEASURABLE_OPEN];
        SIMP_TAC[IN_ELIM_THM; VECTOR_ADD_COMPONENT] THEN
          ASM_REWRITE_TAC[REAL_ADD_LID]];
      DISCH_THEN SUBST1_TAC] THEN
    BETA_TAC THEN X_GEN_TAC `t:real^3->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `{x:real^3 | x IN {x:real^3 | &0 < x$2 /\ &0 < x$3}
      /\ c + x IN t} = IMAGE (\x. --c + x) t`
     SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:real^3`
       THEN
      EQ_TAC THEN STRIP_TAC THENL
       [EXISTS_TAC `c + y:real^3` THEN ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC;
        ASM_REWRITE_TAC[VECTOR_ARITH `c + --c + x:real^3 = x`;
                        VECTOR_ADD_COMPONENT; VECTOR_NEG_COMPONENT; REAL_NEG_0;
                          REAL_ADD_LID] THEN
        ASM SET_TAC[]]; ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (\x:real^3. --c + x) t SUBSET {x:real^3 | &0 < x$2
      /\ &0 < x$3}` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_ADD_COMPONENT;
                  VECTOR_NEG_COMPONENT] THEN
      ASM_REWRITE_TAC[REAL_NEG_0; REAL_ADD_LID] THEN ASM SET_TAC[]; ALL_TAC]
        THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[LEBESGUE_MEASURABLE_TRANSLATION] THEN
    ASM_CASES_TAC `lebesgue_measurable (t:real^3->bool)` THEN ASM_SIMP_TAC[]) in
  let hg_dbg997 = prove
   (`!a2 a3. &0 < a2 /\ &0 < a3
       ==> pushforward_measure (\x:real^3. vector[a2 * x$1; a2 * x$2;
         a3 * x$3]) {x:real^3 | &0 < x$2 /\ &0 < x$3} (density_measure
         (restrict_measure lebesgue_measure {x:real^3 | &0 < x$2
         /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) * inv(x$3))) =
         (density_measure (restrict_measure lebesgue_measure {x:real^3 | &0 <
         x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) * inv(x$3)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `open {x:real^3 | &0 < x$2 /\ &0 < x$3}` ASSUME_TAC THENL
     [REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q
       x}`;
                  GSYM real_gt] THEN
      SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
    SUBGOAL_THEN `{x:real^3 | &0 < x$2 /\ &0 < x$3} SUBSET {x:real^3 | ~(x$2 =
      &0) /\ ~(x$3 = &0)}` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[REAL_LT_IMP_NZ]; ALL_TAC]
       THEN
    SUBGOAL_THEN `{x:real^3 | &0 < x$2 /\ &0 < x$3} IN measure_sets
      (density_measure (restrict_measure lebesgue_measure {x:real^3 | ~(x$2 pow
      2 * x$3 = &0)}) (\x:real^3. inv(abs(x$2 pow 2 * x$3))))` ASSUME_TAC THENL
     [MP_TAC hg_g997 THEN REWRITE_TAC[haar_measure; radon_measure; hg_c997] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `open_in (subtopology euclidean {x:real^3 | ~(x$2 = &0)
        /\ ~(x$3 = &0)}) {x:real^3 | &0 < x$2 /\ &0 < x$3}` MP_TAC THENL
       [MATCH_MP_TAC OPEN_SUBSET THEN ASM_REWRITE_TAC[];
         ASM_SMT_TAC[OPEN_IMP_BOREL_IN]];
      ALL_TAC] THEN
    MP_TAC hg_g997 THEN REWRITE_TAC[haar_measure;
      LEFT_INVARIANT_MEASURE_PREIMAGE] THEN
    REWRITE_TAC[hg_c997] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM hg_db997] THEN
    MP_TAC(ISPECL [`restrict_measure (density_measure (restrict_measure
      lebesgue_measure {x:real^3 | ~(x$2 pow 2 * x$3 = &0)}) (\x:real^3.
      inv(abs(x$2 pow 2 * x$3)))) {x:real^3 | &0 < x$2 /\ &0 < x$3}`;
      `\x:real^3. vector[a2 * x$1; a2 * x$2; a3 * x$3]:real^3`;
                   `{x:real^3 | &0 < x$2 /\ &0 < x$3}`]
                     PUSHFORWARD_MEASURE_EQ_SELF) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN SIMP_TAC[IN_ELIM_THM; VECTOR_3] THEN
      ASM_SIMP_TAC[REAL_LT_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    BETA_TAC THEN X_GEN_TAC `t:real^3->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`vector[&0; a2; a3]:real^3`;
      `t:real^3->bool`] o
      check (fun th -> is_forall(concl th) && is_forall(snd(dest_forall(concl
        th))))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; VECTOR_3] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN ASM SET_TAC[]; ALL_TAC] THEN
    BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_3; REAL_MUL_LZERO;
      REAL_ADD_RID] THEN
    SUBGOAL_THEN `{x:real^3 | (~(x$2 = &0) /\ ~(x$3 = &0)) /\ vector[a2 * x$1;
      a2 * x$2; a3 * x$3]:real^3 IN t} =
                  {x | (&0 < x$2 /\ &0 < x$3) /\ vector[a2 * x$1; a2 * x$2;
                    a3 * x$3]:real^3 IN t}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:real^3` THEN
      ASM_CASES_TAC `vector[a2 * (y:real^3)$1; a2 * (y:real^3)$2;
        a3 * (y:real^3)$3]:real^3 IN t` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 < a2 * (y:real^3)$2 /\ &0 < a3 * (y:real^3)$3` MP_TAC
        THENL
       [UNDISCH_TAC `t SUBSET {x:real^3 | &0 < x$2 /\ &0 < x$3}`
         THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `vector[a2 * (y:real^3)$1; a2 * (y:real^3)$2;
          a3 * (y:real^3)$3]:real^3`) THEN
        ASM_REWRITE_TAC[VECTOR_3];
        ASM_SIMP_TAC[REAL_LT_MUL_EQ] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `{x:real^3 | (&0 < x$2 /\ &0 < x$3) /\ vector[a2 * x$1;
      a2 * x$2; a3 * x$3]:real^3 IN t} SUBSET {x:real^3 | &0 < x$2
      /\ &0 < x$3}` ASSUME_TAC THENL
     [SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM]) in
  let hg_dbl997 = prove
   (`!x0:real^3. &0 < x0$2 /\ &0 < x0$3
       ==> pushforward_measure
             (\y:real^3. vector[x0$1 + x0$2 * y$1; x0$2 * y$2;
               x0$3 * y$3]:real^3) {x:real^3 | &0 < x$2 /\ &0 < x$3}
               (density_measure (restrict_measure lebesgue_measure {x:real^3 |
               &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) * inv(x$3))) =
               (density_measure (restrict_measure lebesgue_measure {x:real^3 |
               &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) * inv(x$3)))`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `open {x:real^3 | &0 < x$2 /\ &0 < x$3}` ASSUME_TAC THENL
     [REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q
       x}`;
                  GSYM real_gt] THEN
      SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (density_measure (restrict_measure
      lebesgue_measure {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2
      pow 2) * inv(x$3))) = {x:real^3 | &0 < x$2 /\ &0 < x$3}` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`restrict_measure lebesgue_measure {x:real^3 | &0 < x$2
       /\ &0 < x$3}`; `(\x:real^3. inv(x$2 pow 2) * inv(x$3))`]
       DENSITY_MEASURE_POS) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[hg_dbf997] THEN
        ASM_SIMP_TAC[RESTRICT_MEASURE; LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
                     LEBESGUE_MEASURABLE_OPEN; REAL_LT_MUL; REAL_LT_INV_EQ;
                       REAL_POW_LT];
        DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
                   LEBESGUE_MEASURABLE_OPEN]; ALL_TAC] THEN
    MP_TAC(ISPECL [`\y:real^3. vector[(x0:real^3)$2 * y$1; (x0:real^3)$2 * y$2;
      (x0:real^3)$3 * y$3]:real^3`;
                   `\y:real^3. vector[(x0:real^3)$1; &0; &0] + y:real^3`;
                   `\y:real^3. vector[(x0:real^3)$1 + (x0:real^3)$2 * y$1;
                     (x0:real^3)$2 * y$2; (x0:real^3)$3 * y$3]:real^3`;
                   `{x:real^3 | &0 < x$2 /\ &0 < x$3}`; `{x:real^3 | &0 < x$2
                     /\ &0 < x$3}`; `(density_measure (restrict_measure
                     lebesgue_measure {x:real^3 | &0 < x$2
                     /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) * inv(x$3)))`]
                     PUSHFORWARD_MEASURE_COMPOSE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SIMP_TAC[IN_ELIM_THM; VECTOR_3; VECTOR_ADD_COMPONENT; REAL_ADD_LID] THEN
      ASM_SIMP_TAC[REAL_LT_MUL] THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_3]
        THEN
      REAL_ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[hg_dbg997; hg_dbt997; VECTOR_3]) in
  let hg_ac997 = prove
   (`continuous_map (subtopology euclidean {x:real^3 | &0 < x$2 /\ &0 < x$3},
                     subtopology (general_linear_topology real_ring
                       euclideanreal) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
                       /\ &0 < g$2$2}) (\x:real^3. vector[vector[x$3 * x$2;
                       x$3 * x$1]; vector[&0; x$3]]:real^2^2)`,
    let ctac = REPEAT(FIRST
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV THEN REPEAT CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_NEG;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC;
      REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV]
        THEN NO_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN REWRITE_TAC[hg_comp3]
        THEN NO_TAC;
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM] THEN
      SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ; DE_MORGAN_THM] THEN NO_TAC]) in
    let ijtac = SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; DISCH_THEN(CONJUNCTS_THEN (DISJ_CASES_THEN SUBST1_TAC))]
       THEN
     REWRITE_TAC[VECTOR_2] THEN ctac in
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`subtopology euclidean {x:real^3 | &0 < x$2 /\ &0 < x$3}`;
       `real_ring`; `euclideanreal`; `(\x:real^3. vector[vector[x$3 * x$2;
       x$3 * x$1]; vector[&0; x$3]]:real^2^2)`]
        CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY) THEN
      BETA_TAC THEN REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; GENERAL_LINEAR_GROUP;
        hg_rm893;
                  IN_ELIM_THM; DET_2; VECTOR_2; DIMINDEX_2] THEN
      CONJ_TAC THENL
       [SIMP_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_ENTIRE; REAL_LT_IMP_NZ];
         ALL_TAC] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [ijtac;
        MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
        EXISTS_TAC `\x:real^3. (vector[vector[inv(x$3 * x$2);
                                              --(x$3 * x$1) / ((x$3 * x$2) *
                                        x$3)];
                                       vector[&0; inv(x$3)]]:real^2^2)$i$j` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM] THEN
          SIMP_TAC[hg_minvb997; REAL_ENTIRE; REAL_LT_IMP_NZ; DE_MORGAN_THM];
          ijtac]];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_EUCLIDEAN_SUBTOPOLOGY;
        IN_ELIM_THM;
                  VECTOR_2] THEN
      SIMP_TAC[REAL_LT_MUL]]) in
  let hg_ah997 = prove
   (`homeomorphic_maps (subtopology euclidean {x:real^3 | &0 < x$2 /\ &0 < x$3},
                        subtopology (general_linear_topology real_ring
                          euclideanreal) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
                          /\ &0 < g$2$2}) ((\x:real^3. vector[vector[x$3 * x$2;
                          x$3 * x$1]; vector[&0; x$3]]:real^2^2),(\g:real^2^2.
                          vector[g$1$2 / g$2$2; g$1$1 / g$2$2; g$2$2]:real^3))`,
    let ctac = REPEAT(FIRST
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_DIV THEN REPEAT CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY; TOPSPACE_EUCLIDEANREAL;
               REAL_RING_CLAUSES; DIMINDEX_2; ARITH] THEN NO_TAC;
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_ELIM_THM] THEN
      SIMP_TAC[REAL_LT_IMP_NZ] THEN NO_TAC]) in
    REWRITE_TAC[homeomorphic_maps; hg_ac997] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_3; FORALL_3;
         VECTOR_3] THEN
        REPEAT CONJ_TAC THEN ctac;
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY;
          TOPSPACE_EUCLIDEAN_SUBTOPOLOGY;
                    IN_INTER; IN_ELIM_THM; VECTOR_3] THEN
        SIMP_TAC[REAL_LT_DIV]];
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM] THEN
      SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_2;
               REAL_FIELD `!a c:real. ~(c = &0) ==> (c * a) / c = a`;
                 REAL_LT_IMP_NZ];
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_ELIM_THM] THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_3;
               REAL_DIV_LMUL; REAL_LT_IMP_NZ]]) in
  let hg_mtl997 = prove
   (`left_invariant_measure (subgroup_generated (general_linear_group real_ring)
     {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2})
       (pushforward_measure (\x:real^3. vector[vector[x$3 * x$2; x$3 * x$1];
         vector[&0; x$3]]:real^2^2) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
         /\ &0 < g$2$2} (density_measure (restrict_measure lebesgue_measure
         {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) *
         inv(x$3))))`,
    let mtac = SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_3;
      matrix_mul;
                        LAMBDA_BETA; ARITH; SUM_2] in
    SUBGOAL_THEN `open {x:real^3 | &0 < x$2 /\ &0 < x$3}` ASSUME_TAC THENL
     [REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q
       x}`;
                  GSYM real_gt] THEN
      SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (density_measure (restrict_measure
      lebesgue_measure {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2
      pow 2) * inv(x$3))) = {x:real^3 | &0 < x$2 /\ &0 < x$3}` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`restrict_measure lebesgue_measure {x:real^3 | &0 < x$2
       /\ &0 < x$3}`; `(\x:real^3. inv(x$2 pow 2) * inv(x$3))`]
       DENSITY_MEASURE_POS) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[hg_dbf997] THEN
        ASM_SIMP_TAC[RESTRICT_MEASURE; LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
                     LEBESGUE_MEASURABLE_OPEN; REAL_LT_MUL; REAL_LT_INV_EQ;
                       REAL_POW_LT];
        DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
                   LEBESGUE_MEASURABLE_OPEN]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:real^3. x IN {x:real^3 | &0 < x$2 /\ &0 < x$3}
      ==> (\x:real^3. vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0;
      x$3]]:real^2^2) x IN {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
      /\ &0 < g$2$2}` ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN SIMP_TAC[REAL_LT_MUL]; ALL_TAC]
       THEN
    SUBGOAL_THEN
     `!x0:real^3. x0 IN {x:real^3 | &0 < x$2 /\ &0 < x$3}
        ==> pushforward_measure (\g:real^2^2. (vector[vector[(x0:real^3)$3 *
          x0$2; x0$3 * x0$1]; vector[&0; x0$3]]:real^2^2) ** g) {g:real^2^2 |
          g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2} (pushforward_measure
          (\x:real^3. vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0;
          x$3]]:real^2^2) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
          /\ &0 < g$2$2} (density_measure (restrict_measure lebesgue_measure
          {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) *
          inv(x$3)))) =
            pushforward_measure (\x:real^3. vector[vector[x$3 * x$2; x$3 * x$1];
              vector[&0; x$3]]:real^2^2) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
              /\ &0 < g$2$2} (density_measure (restrict_measure lebesgue_measure
              {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) *
              inv(x$3)))`
     ASSUME_TAC THENL
     [X_GEN_TAC `x0:real^3` THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
      MP_TAC(ISPECL [`(\x:real^3. vector[vector[x$3 * x$2; x$3 * x$1];
        vector[&0; x$3]]:real^2^2)`; `\g:real^2^2. (vector[vector[(x0:real^3)$3
        * x0$2; x0$3 * x0$1]; vector[&0; x0$3]]:real^2^2) ** g`;
        `(\y:real^3. vector[vector[((x0:real^3)$3 * y$3) * (x0$2 * y$2);
        (x0$3 * y$3) * (x0$1 + x0$2 * y$1)]; vector[&0; x0$3 * y$3]]:real^2^2)`;
        `{g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2}`;
        `{g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2}`;
        `(density_measure (restrict_measure lebesgue_measure {x:real^3 | &0 <
        x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) * inv(x$3)))`]
        PUSHFORWARD_MEASURE_COMPOSE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC)
         THEN
        REWRITE_TAC[IN_ELIM_THM] THEN mtac THEN REPEAT STRIP_TAC THEN
        FIRST [ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_MUL_LZERO;
          REAL_ADD_LID;
                            REAL_LT_MUL] THEN NO_TAC; CONV_TAC REAL_RING];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`(\y:real^3. vector[(x0:real^3)$1 + x0$2 * y$1; x0$2 * y$2;
        x0$3 * y$3]:real^3)`; `(\x:real^3. vector[vector[x$3 * x$2; x$3 * x$1];
        vector[&0; x$3]]:real^2^2)`; `(\y:real^3. vector[vector[((x0:real^3)$3 *
        y$3) * (x0$2 * y$2); (x0$3 * y$3) * (x0$1 + x0$2 * y$1)]; vector[&0;
        x0$3 * y$3]]:real^2^2)`; `{x:real^3 | &0 < x$2 /\ &0 < x$3}`;
        `{g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2}`;
        `(density_measure (restrict_measure lebesgue_measure {x:real^3 | &0 <
        x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) * inv(x$3)))`]
        PUSHFORWARD_MEASURE_COMPOSE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC)
         THEN
        ASM_SIMP_TAC[IN_ELIM_THM; VECTOR_3; REAL_LT_MUL];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_SIMP_TAC[hg_dbl997]; ALL_TAC] THEN
    REWRITE_TAC[left_invariant_measure; el 2 (CONJUNCTS hg_b997)] THEN CONJ_TAC
      THENL
     [MP_TAC(ISPECL [`(\x:real^3. vector[vector[x$3 * x$2; x$3 * x$1];
       vector[&0; x$3]]:real^2^2)`; `{g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
       /\ &0 < g$2$2}`; `(density_measure (restrict_measure lebesgue_measure
       {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) *
       inv(x$3)))`] PUSHFORWARD_MEASURE) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM; VECTOR_2; REAL_LT_MUL];
                      DISCH_THEN(fun th -> REWRITE_TAC[th])]; ALL_TAC] THEN
    X_GEN_TAC `a:real^2^2` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
    SUBGOAL_THEN `group_mul (subgroup_generated (general_linear_group real_ring)
      {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2}) a =
                  (\g:real^2^2. a ** g)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; SUBGROUP_GENERATED; GENERAL_LINEAR_GROUP;
       hg_rm893];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[(a:real^2^2)$1$2 / a$2$2; a$1$1 / a$2$2;
      a$2$2]:real^3`) THEN
    REWRITE_TAC[IN_ELIM_THM; VECTOR_3] THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
    SUBGOAL_THEN `vector[vector[a$2$2 * a$1$1 / a$2$2; a$2$2 * a$1$2 / a$2$2];
                         vector[&0; a$2$2]]:real^2^2 = a` SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
      ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ]; SIMP_TAC[]]) in
  let hg_mtn997 = prove
   (`~measure_null (pushforward_measure (\x:real^3. vector[vector[x$3 * x$2;
     x$3 * x$1]; vector[&0; x$3]]:real^2^2) {g:real^2^2 | g$2$1 = &0
     /\ &0 < g$1$1 /\ &0 < g$2$2} (density_measure (restrict_measure
     lebesgue_measure {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow
     2) * inv(x$3)))) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2}`,
    SUBGOAL_THEN `!(f:real^3->real^2^2) u (m:(real^3)measure_space).
                    (!x. x IN measure_carrier m ==> f x IN u)
                    ==> (measure_null (pushforward_measure f u m) u <=>
                         measure_null m (measure_carrier m))` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `{x | x IN measure_carrier m /\ (f:real^3->real^2^2) x IN u}
        =
                    measure_carrier m` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[measure_null; PUSHFORWARD_MEASURE; IN_ELIM_THM; SUBSET_REFL];
        ALL_TAC] THEN
    SUBGOAL_THEN `open {x:real^3 | &0 < x$2 /\ &0 < x$3}` ASSUME_TAC THENL
     [REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q
       x}`; GSYM real_gt] THEN
      SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (density_measure (restrict_measure
      lebesgue_measure {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2
      pow 2) * inv(x$3))) = {x:real^3 | &0 < x$2 /\ &0 < x$3}` ASSUME_TAC THENL
     [MP_TAC(CONJUNCT1(REWRITE_RULE[radon_measure] hg_dbr997)) THEN
      SIMP_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEAN; INTER_UNIV]; ALL_TAC]
        THEN
    FIRST_X_ASSUM(MP_TAC o ISPECL [`(\x:real^3. vector[vector[x$3 * x$2;
      x$3 * x$1]; vector[&0; x$3]]:real^2^2)`; `{g:real^2^2 | g$2$1 = &0
      /\ &0 < g$1$1 /\ &0 < g$2$2}`; `(density_measure (restrict_measure
      lebesgue_measure {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2
      pow 2) * inv(x$3)))`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM; VECTOR_2; REAL_LT_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM hg_db997] THEN
    SUBGOAL_THEN (vsubst [hg_G0997,`G0:(real^3)group`]
      `open_in (subtopology euclidean (group_carrier (G0:(real^3)group)))
        {x:real^3 | &0 < x$2 /\ &0 < x$3}`) MP_TAC THENL
     [REWRITE_TAC[CONJUNCT1 hg_c997] THEN MATCH_MP_TAC OPEN_SUBSET THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[REAL_LT_IMP_NZ];
        ALL_TAC] THEN
    MP_TAC hg_g997 THEN SPEC_TAC(hg_G0997,`G0:(real^3)group`) THEN
    GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `{x:real^3 | &0 < x$2 /\ &0 < x$3} IN measure_sets
      (density_measure (restrict_measure lebesgue_measure {x:real^3 | ~(x$2 pow
      2 * x$3 = &0)}) (\x:real^3. inv(abs(x$2 pow 2 * x$3))))` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o el 3 o CONJUNCTS o REWRITE_RULE[haar_measure]) THEN
      REWRITE_TAC[radon_measure] THEN DISCH_THEN(MATCH_MP_TAC o el 1 o
        CONJUNCTS) THEN
      MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[measure_null; RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
    REWRITE_TAC[GSYM measure_null] THEN MATCH_MP_TAC HAAR_MEASURE_OPEN_POS THEN
    MAP_EVERY EXISTS_TAC [`G0:(real^3)group`;
                          `subtopology euclidean (group_carrier
                            (G0:(real^3)group))`] THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `vector[&0; &1;
      &1]:real^3` THEN
    REWRITE_TAC[IN_ELIM_THM; VECTOR_3] THEN REAL_ARITH_TAC) in
  let hg_mt997 = prove
   (`haar_measure (subgroup_generated (general_linear_group real_ring)
     {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2})
       (subtopology (general_linear_topology real_ring euclideanreal)
         {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2})
       (pushforward_measure (\x:real^3. vector[vector[x$3 * x$2; x$3 * x$1];
         vector[&0; x$3]]:real^2^2) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
         /\ &0 < g$2$2} (density_measure (restrict_measure lebesgue_measure
         {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) *
         inv(x$3))))`,
    SUBGOAL_THEN `open {x:real^3 | &0 < x$2 /\ &0 < x$3}` ASSUME_TAC THENL
     [REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q
       x}`; GSYM real_gt] THEN
      SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
    SUBGOAL_THEN `topological_group (subgroup_generated (general_linear_group
      real_ring) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2})
                    (subtopology (general_linear_topology real_ring
                      euclideanreal) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
                      /\ &0 < g$2$2})`
     ASSUME_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_GROUP_SUBGROUP THEN
      REWRITE_TAC[hg_tg997; el 1 (CONJUNCTS hg_b997)]; ALL_TAC] THEN
    SUBGOAL_THEN `subtopology euclidean {x:real^3 | &0 < x$2
      /\ &0 < x$3} homeomorphic_space
                  subtopology (general_linear_topology real_ring euclideanreal)
                    {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
                    /\ &0 < g$2$2}` ASSUME_TAC THENL
     [REWRITE_TAC[homeomorphic_space] THEN MAP_EVERY EXISTS_TAC [`(\x:real^3.
       vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2)`;
       `(\g:real^2^2. vector[g$1$2 / g$2$2; g$1$1 / g$2$2; g$2$2]:real^3)`] THEN
      REWRITE_TAC[hg_ah997]; ALL_TAC] THEN
    SUBGOAL_THEN `topspace (subtopology (general_linear_topology real_ring
      euclideanreal) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
      /\ &0 < g$2$2}) = {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2}`
     ASSUME_TAC THENL
     [UNDISCH_TAC `topological_group (subgroup_generated (general_linear_group
       real_ring) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2})
                    (subtopology (general_linear_topology real_ring
                      euclideanreal) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
                      /\ &0 < g$2$2})` THEN
      REWRITE_TAC[topological_group; el 2 (CONJUNCTS hg_b997)] THEN MESON_TAC[];
        ALL_TAC] THEN
    ASM_REWRITE_TAC[haar_measure; hg_mtl997; hg_mtn997; el 2 (CONJUNCTS
      hg_b997)] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`subtopology euclidean {x:real^3 | &0 < x$2 /\ &0 < x$3}`;
                     `subtopology (general_linear_topology real_ring
                       euclideanreal) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
                       /\ &0 < g$2$2}`]
                    HOMEOMORPHIC_LOCALLY_COMPACT_SPACE) THEN
      ASM_REWRITE_TAC[LOCALLY_COMPACT_SPACE_SUBTOPOLOGY_EUCLIDEAN] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[OPEN_IMP_LOCALLY_COMPACT];
      MP_TAC(ISPECL [`subtopology euclidean {x:real^3 | &0 < x$2 /\ &0 < x$3}`;
                     `subtopology (general_linear_topology real_ring
                       euclideanreal) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
                       /\ &0 < g$2$2}`]
                    HOMEOMORPHIC_HAUSDORFF_SPACE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC HAUSDORFF_SPACE_SUBTOPOLOGY THEN
        REWRITE_TAC[HAUSDORFF_SPACE_EUCLIDEAN];
      MP_TAC(ISPECL [`subtopology euclidean {x:real^3 | &0 < x$2 /\ &0 < x$3}`;
                     `subtopology (general_linear_topology real_ring
                       euclideanreal) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
                       /\ &0 < g$2$2}`;
                     `(\x:real^3. vector[vector[x$3 * x$2; x$3 * x$1];
                       vector[&0; x$3]]:real^2^2)`; `(\g:real^2^2. vector[g$1$2
                       / g$2$2; g$1$1 / g$2$2; g$2$2]:real^3)`;
                       `(density_measure (restrict_measure lebesgue_measure
                       {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2
                       pow 2) * inv(x$3)))`]
                       RADON_MEASURE_PUSHFORWARD_HOMEOMORPHIC) THEN
      ASM_REWRITE_TAC[hg_dbr997; hg_ah997]]) in
  let hg_sfd997 = prove
   (`sigma_finite_measure (density_measure (restrict_measure lebesgue_measure
     {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) *
     inv(x$3)))`,
    SUBGOAL_THEN `open {x:real^3 | &0 < x$2 /\ &0 < x$3}` ASSUME_TAC THENL
     [REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q
       x}`; GSYM real_gt] THEN
      SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
    MATCH_MP_TAC SIGMA_FINITE_COMPACTS_FINITE THEN
    EXISTS_TAC `subtopology euclidean {x:real^3 | &0 < x$2 /\ &0 < x$3}` THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[radon_measure] hg_dbr997) THEN
    ASM_SIMP_TAC[LOCALLY_COMPACT_SPACE_SUBTOPOLOGY_EUCLIDEAN;
      OPEN_IMP_LOCALLY_COMPACT;
                 HAUSDORFF_SPACE_SUBTOPOLOGY; HAUSDORFF_SPACE_EUCLIDEAN;
                 SECOND_COUNTABLE_SUBTOPOLOGY; SECOND_COUNTABLE_EUCLIDEAN]) in
  let hg_rho997 = prove
   (`!nu:(real^2^2)measure_space.
       sigma_finite_measure nu /\ measure_carrier nu = {k:real^2^2 |
         orthogonal_matrix k}
       ==> pushforward_measure (\z:real^2^2#real^2^2. group_mul
         (general_linear_group real_ring:(real^2^2)group) (FST z) (SND z))
         (group_carrier (general_linear_group real_ring:(real^2^2)group))
         (prod_measure (pushforward_measure (\x:real^3. vector[vector[x$3 * x$2;
         x$3 * x$1]; vector[&0; x$3]]:real^2^2) {g:real^2^2 | g$2$1 = &0
         /\ &0 < g$1$1 /\ &0 < g$2$2} (density_measure (restrict_measure
         lebesgue_measure {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2
         pow 2) * inv(x$3)))) nu) =
           pushforward_measure (\q:real^3#real^2^2. (vector[vector[FST q$3 * FST
             q$2; FST q$3 * FST q$1]; vector[&0; FST q$3]]:real^2^2) ** SND q)
             (group_carrier (general_linear_group real_ring:(real^2^2)group))
             (prod_measure (density_measure (restrict_measure lebesgue_measure
             {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) *
             inv(x$3))) nu)`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier (density_measure (restrict_measure
      lebesgue_measure {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2
      pow 2) * inv(x$3))) = {x:real^3 | &0 < x$2 /\ &0 < x$3}` ASSUME_TAC THENL
     [MP_TAC(CONJUNCT1(REWRITE_RULE[radon_measure] hg_dbr997)) THEN
      SIMP_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEAN; INTER_UNIV]; ALL_TAC]
        THEN
    MP_TAC(ISPECL [`(\x:real^3. vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0;
      x$3]]:real^2^2)`; `{g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2}`;
      `(density_measure (restrict_measure lebesgue_measure {x:real^3 | &0 < x$2
      /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) * inv(x$3)))`]
      PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM; VECTOR_2; REAL_LT_MUL];
                    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN `{g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
      /\ &0 < g$2$2} SUBSET group_carrier (general_linear_group
      real_ring:(real^2^2)group) /\ {k:real^2^2 | orthogonal_matrix k} SUBSET
      group_carrier (general_linear_group real_ring:(real^2^2)group)`
     STRIP_ASSUME_TAC THENL
     [MESON_TAC[subgroup_of; el 1 (CONJUNCTS hg_b997); el 2 (CONJUNCTS
       hg_k997)]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(density_measure (restrict_measure lebesgue_measure
      {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) *
      inv(x$3)))`; `(pushforward_measure (\x:real^3. vector[vector[x$3 * x$2;
      x$3 * x$1]; vector[&0; x$3]]:real^2^2) {g:real^2^2 | g$2$1 = &0
      /\ &0 < g$1$1 /\ &0 < g$2$2} (density_measure (restrict_measure
      lebesgue_measure {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2
      pow 2) * inv(x$3))))`; `nu:(real^2^2)measure_space`;
      `(\x:real^3. vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0;
      x$3]]:real^2^2)`; `(\g:real^2^2. vector[g$1$2 / g$2$2; g$1$1 / g$2$2;
      g$2$2]:real^3)`]
                  PROD_MEASURE_PUSHFORWARD_BIJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[hg_sfd997] THEN CONJ_TAC THEN
      SIMP_TAC[IN_ELIM_THM; VECTOR_2; VECTOR_3; CART_EQ; DIMINDEX_2; DIMINDEX_3;
        FORALL_2; FORALL_3] THEN
      SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; REAL_DIV_LMUL; REAL_LT_IMP_NZ;
               REAL_FIELD `!a b:real. &0 < a ==> (a * b) / a = b`];
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
    MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND; IN_ELIM_THM; VECTOR_2;
       REAL_LT_MUL];
      SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM SET_TAC[];
      SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND; GENERAL_LINEAR_GROUP;
        hg_rm893]]) in
  let hg_rset997 = prove
   (`!nu:(real^2^2)measure_space.
       haar_measure (subgroup_generated (general_linear_group
         real_ring:(real^2^2)group) {k:real^2^2 | orthogonal_matrix k})
         (subtopology (general_linear_topology real_ring
         euclideanreal:(real^2^2)topology) {k:real^2^2 | orthogonal_matrix k})
         nu
       ==> !s. borel_in (general_linear_topology real_ring
         euclideanreal:(real^2^2)topology) s
               ==> s IN measure_sets (pushforward_measure (\z:real^2^2#real^2^2.
                 group_mul (general_linear_group real_ring:(real^2^2)group) (FST
                 z) (SND z)) (group_carrier (general_linear_group
                 real_ring:(real^2^2)group))
                                        (prod_measure (pushforward_measure
                                        (\x:real^3. vector[vector[x$3 * x$2;
                                        x$3 * x$1]; vector[&0;
                                        x$3]]:real^2^2) {g:real^2^2 | g$2$1 = &0
                                        /\ &0 < g$1$1 /\ &0 < g$2$2}
                                        (density_measure (restrict_measure
                                        lebesgue_measure {x:real^3 | &0 < x$2
                                        /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2)
                                        * inv(x$3)))) nu))`,
    GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:real^2^2->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `second_countable (general_linear_topology real_ring
      euclideanreal:(real^2^2)topology)` ASSUME_TAC THENL
     [MATCH_ACCEPT_TAC(CONJUNCT1 hg_nu997); ALL_TAC] THEN
    SUBGOAL_THEN `topspace (subtopology (general_linear_topology real_ring
      euclideanreal:(real^2^2)topology) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
      /\ &0 < g$2$2}) = {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
      /\ &0 < g$2$2}` ASSUME_TAC THENL
     [MP_TAC(CONJUNCT1(REWRITE_RULE[haar_measure; topological_group] hg_mt997))
       THEN
      REWRITE_TAC[el 2 (CONJUNCTS hg_b997)] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `topspace (subtopology (general_linear_topology real_ring
      euclideanreal:(real^2^2)topology) {k:real^2^2 | orthogonal_matrix k}) =
      {k:real^2^2 | orthogonal_matrix k}` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT1 o REWRITE_RULE[haar_measure;
       topological_group]) THEN
      REWRITE_TAC[el 3 (CONJUNCTS hg_k997)] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `{g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
      /\ &0 < g$2$2} SUBSET group_carrier (general_linear_group
      real_ring:(real^2^2)group) /\ {k:real^2^2 | orthogonal_matrix k} SUBSET
      group_carrier (general_linear_group real_ring:(real^2^2)group)`
     STRIP_ASSUME_TAC THENL
     [MESON_TAC[subgroup_of; el 1 (CONJUNCTS hg_b997); el 2 (CONJUNCTS
       hg_k997)]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (pushforward_measure (\x:real^3.
      vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0; x$3]]:real^2^2)
      {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2} (density_measure
      (restrict_measure lebesgue_measure {x:real^3 | &0 < x$2
      /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) * inv(x$3)))) = {g:real^2^2 |
      g$2$1 = &0 /\ &0 < g$1$1 /\ &0 < g$2$2} /\
                  (!u. borel_in (subtopology (general_linear_topology real_ring
                    euclideanreal:(real^2^2)topology) {g:real^2^2 | g$2$1 = &0
                    /\ &0 < g$1$1 /\ &0 < g$2$2}) u ==> u IN measure_sets
                    (pushforward_measure (\x:real^3. vector[vector[x$3 * x$2;
                    x$3 * x$1]; vector[&0; x$3]]:real^2^2) {g:real^2^2 | g$2$1 =
                    &0 /\ &0 < g$1$1 /\ &0 < g$2$2} (density_measure
                    (restrict_measure lebesgue_measure {x:real^3 | &0 < x$2
                    /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) * inv(x$3))))) /\
                  sigma_finite_measure (pushforward_measure (\x:real^3.
                    vector[vector[x$3 * x$2; x$3 * x$1]; vector[&0;
                    x$3]]:real^2^2) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
                    /\ &0 < g$2$2} (density_measure (restrict_measure
                    lebesgue_measure {x:real^3 | &0 < x$2
                    /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) * inv(x$3))))`
                    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC hg_mt997 THEN REWRITE_TAC[haar_measure; radon_measure]
         THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[];
        MP_TAC hg_mt997 THEN REWRITE_TAC[haar_measure; radon_measure]
          THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
        MAP_EVERY EXISTS_TAC [`subgroup_generated (general_linear_group
          real_ring:(real^2^2)group) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
          /\ &0 < g$2$2}`; `subtopology (general_linear_topology real_ring
          euclideanreal:(real^2^2)topology) {g:real^2^2 | g$2$1 = &0
          /\ &0 < g$1$1 /\ &0 < g$2$2}`] THEN
        ASM_SIMP_TAC[hg_mt997; SECOND_COUNTABLE_SUBTOPOLOGY]]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier nu = {k:real^2^2 | orthogonal_matrix k} /\
                  (!u. borel_in (subtopology (general_linear_topology real_ring
                    euclideanreal:(real^2^2)topology) {k:real^2^2 |
                    orthogonal_matrix k}) u ==> u IN measure_sets nu) /\
                  sigma_finite_measure nu` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `haar_measure (subgroup_generated (general_linear_group
         real_ring:(real^2^2)group) {k:real^2^2 | orthogonal_matrix k})
         (subtopology (general_linear_topology real_ring
         euclideanreal:(real^2^2)topology) {k:real^2^2 | orthogonal_matrix k})
         nu` THEN
        REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC
          THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `haar_measure (subgroup_generated (general_linear_group
          real_ring:(real^2^2)group) {k:real^2^2 | orthogonal_matrix k})
          (subtopology (general_linear_topology real_ring
          euclideanreal:(real^2^2)topology) {k:real^2^2 | orthogonal_matrix k})
          nu` THEN
        REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC
          THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
        MAP_EVERY EXISTS_TAC [`subgroup_generated (general_linear_group
          real_ring:(real^2^2)group) {k:real^2^2 | orthogonal_matrix k}`;
          `subtopology (general_linear_topology real_ring
          euclideanreal:(real^2^2)topology) {k:real^2^2 | orthogonal_matrix k}`]
          THEN
        ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY]]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(\z:real^2^2#real^2^2. group_mul (general_linear_group
      real_ring:(real^2^2)group) (FST z) (SND z))`; `group_carrier
      (general_linear_group real_ring:(real^2^2)group)`;
      `prod_measure (pushforward_measure (\x:real^3. vector[vector[x$3 * x$2;
      x$3 * x$1]; vector[&0; x$3]]:real^2^2) {g:real^2^2 | g$2$1 = &0
      /\ &0 < g$1$1 /\ &0 < g$2$2} (density_measure (restrict_measure
      lebesgue_measure {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2
      pow 2) * inv(x$3)))) (nu:(real^2^2)measure_space)`] PUSHFORWARD_MEASURE)
      THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER] THEN SIMP_TAC[FORALL_PAIR_THM;
       IN_CROSS; FST; SND] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN ASM SET_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th; IN_ELIM_THM])] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`(general_linear_topology real_ring
       euclideanreal:(real^2^2)topology)`; `s:real^2^2->bool`]
       BOREL_IN_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[CONJUNCT1(REWRITE_RULE[topological_group] hg_tg997)];
      MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
      MAP_EVERY EXISTS_TAC [`subtopology (general_linear_topology real_ring
        euclideanreal:(real^2^2)topology) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
        /\ &0 < g$2$2}`; `subtopology (general_linear_topology real_ring
        euclideanreal:(real^2^2)topology) {k:real^2^2 | orthogonal_matrix k}`]
        THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; OPEN_IMP_BOREL_IN;
        PROD_MEASURE_CARRIER] THEN
      MP_TAC(ISPECL [`prod_topology (subtopology (general_linear_topology
        real_ring euclideanreal:(real^2^2)topology) {g:real^2^2 | g$2$1 = &0
        /\ &0 < g$1$1 /\ &0 < g$2$2}) (subtopology (general_linear_topology
        real_ring euclideanreal:(real^2^2)topology) {k:real^2^2 |
        orthogonal_matrix k})`; `(general_linear_topology real_ring
        euclideanreal:(real^2^2)topology)`;
                     `(\z:real^2^2#real^2^2. group_mul (general_linear_group
                       real_ring:(real^2^2)group) (FST z) (SND z))`;
                       `s:real^2^2->bool`] BOREL_IN_CONTINUOUS_MAP_PREIMAGE)
                       THEN
      ASM_SIMP_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP; hg_iw997;
        TOPSPACE_PROD_TOPOLOGY]]) in
  let hg_L997 = prove
   (`!(mu:(real^2^2)measure_space) (nu:(real^2^2)measure_space).
         let k0 = {k:real^2^2 | k IN group_carrier(general_linear_group
           real_ring) /\
                                abs(det k) = &1 /\
                                !x y. (x * k$1$1 + y * k$2$1) pow 2 +
                                      (x * k$1$2 + y * k$2$2) pow 2 =
                                      x pow 2 + y pow 2} in
         haar_measure (general_linear_group real_ring)
                      (general_linear_topology real_ring euclideanreal) mu /\
         haar_measure (subgroup_generated (general_linear_group real_ring) k0)
                      (subtopology (general_linear_topology real_ring
                        euclideanreal)
                                   k0) nu
         ==> let rho = pushforward_measure
                        (\q:real^3#real^2^2.
                           (vector[vector[FST q$3 * FST q$2; FST q$3 * FST q$1];
                                   vector[&0; FST q$3]]:real^2^2) ** SND q)
                        (group_carrier(general_linear_group real_ring))
                        (prod_measure
                          (density_measure
                            (restrict_measure lebesgue_measure
                              {x:real^3 | &0 < x$2 /\ &0 < x$3})
                            (\x:real^3. inv(x$2 pow 2) * inv(x$3)))
                          nu) in
             ?c. &0 < c /\
                 !s. borel_in (general_linear_topology real_ring euclideanreal)
                   s
                     ==> s IN measure_sets rho /\
                         (s IN measure_finite mu <=> s IN measure_finite rho) /\
                         measure_value mu s = c * measure_value rho s`,
    REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    REWRITE_TAC[el 1 (CONJUNCTS hg_k997)] THEN STRIP_TAC THEN
    SUBGOAL_THEN `second_countable (general_linear_topology real_ring
      euclideanreal:(real^2^2)topology)` ASSUME_TAC THENL
     [MATCH_ACCEPT_TAC(CONJUNCT1 hg_nu997); ALL_TAC] THEN
    SUBGOAL_THEN `topspace (subtopology (general_linear_topology real_ring
      euclideanreal:(real^2^2)topology) {k:real^2^2 | orthogonal_matrix k}) =
      {k:real^2^2 | orthogonal_matrix k}` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT1 o REWRITE_RULE[haar_measure;
       topological_group]) THEN
      REWRITE_TAC[el 3 (CONJUNCTS hg_k997)] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (nu:(real^2^2)measure_space) = {k:real^2^2 |
      orthogonal_matrix k} /\
                  radon_measure (subtopology (general_linear_topology real_ring
                    euclideanreal:(real^2^2)topology) {k:real^2^2 |
                    orthogonal_matrix k}) nu /\
                  sigma_finite_measure nu /\ ~measure_null nu {k:real^2^2 |
                    orthogonal_matrix k}` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `haar_measure (subgroup_generated (general_linear_group
         real_ring:(real^2^2)group) {k:real^2^2 | orthogonal_matrix k})
         (subtopology (general_linear_topology real_ring
         euclideanreal:(real^2^2)topology) {k:real^2^2 | orthogonal_matrix k})
         nu` THEN
        REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC
          THEN ASM_REWRITE_TAC[];
        ASM_MESON_TAC[haar_measure];
        MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
        MAP_EVERY EXISTS_TAC [`subgroup_generated (general_linear_group
          real_ring:(real^2^2)group) {k:real^2^2 | orthogonal_matrix k}`;
          `subtopology (general_linear_topology real_ring
          euclideanreal:(real^2^2)topology) {k:real^2^2 | orthogonal_matrix k}`]
          THEN
        ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY];
        UNDISCH_TAC `haar_measure (subgroup_generated (general_linear_group
          real_ring:(real^2^2)group) {k:real^2^2 | orthogonal_matrix k})
          (subtopology (general_linear_topology real_ring
          euclideanreal:(real^2^2)topology) {k:real^2^2 | orthogonal_matrix k})
          nu` THEN
        REWRITE_TAC[haar_measure; el 3 (CONJUNCTS hg_k997)] THEN MESON_TAC[]];
          ALL_TAC] THEN
    MP_TAC(SPEC `nu:(real^2^2)measure_space` hg_rho997) THEN ASM_REWRITE_TAC[]
      THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPEC `nu:(real^2^2)measure_space` hg_rset997) THEN ASM_REWRITE_TAC[]
      THEN DISCH_TAC THEN
    X_CHOOSE_THEN `m:(real^2^2)measure_space` STRIP_ASSUME_TAC hg_mu1997 THEN
    MP_TAC(ISPECL [`(general_linear_group real_ring:(real^2^2)group)`;
      `(general_linear_topology real_ring euclideanreal:(real^2^2)topology)`;
      `m:(real^2^2)measure_space`; `{g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
      /\ &0 < g$2$2}`; `{k:real^2^2 | orthogonal_matrix k}`;
      `(pushforward_measure (\x:real^3. vector[vector[x$3 * x$2; x$3 * x$1];
      vector[&0; x$3]]:real^2^2) {g:real^2^2 | g$2$1 = &0 /\ &0 < g$1$1
      /\ &0 < g$2$2} (density_measure (restrict_measure lebesgue_measure
      {x:real^3 | &0 < x$2 /\ &0 < x$3}) (\x:real^3. inv(x$2 pow 2) *
      inv(x$3))))`;
                   `nu:(real^2^2)measure_space`]
                     HAAR_MEASURE_PRODUCT_HOMEOMORPHISM_MULTIPLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[el 1 (CONJUNCTS hg_b997); el 2 (CONJUNCTS hg_k997);
       hg_mt997; hg_iw997] THEN
      ASM_SIMP_TAC[hg_nu997];
      DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`(general_linear_group real_ring:(real^2^2)group)`;
      `(general_linear_topology real_ring euclideanreal:(real^2^2)topology)`;
      `mu:(real^2^2)measure_space`; `m:(real^2^2)measure_space`]
                  hg_huniq893) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC)
      THEN
    EXISTS_TAC `a * c:real` THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN
    X_GEN_TAC `s:real^2^2->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC]) in
  CONJUNCTS(prove(mk_conj(concl hg_L893,concl hg_L997),
    CONJ_TAC THENL [ACCEPT_TAC hg_L893; ACCEPT_TAC hg_L997]));;
