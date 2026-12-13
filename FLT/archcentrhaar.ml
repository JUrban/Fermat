(* ========================================================================= *)
(* Haar measures on the centralizers of regular semisimple elements of       *)
(* GL_2(R): the centralizer of diag(a1,a2) (a1 <> a2) is the diagonal torus  *)
(* and that of an elliptic element r * rotation(th) is {[[p,q],[-q,p]]};     *)
(* every Haar measure on them is a positive multiple of an explicit          *)
(* pushforward measure (of inv(abs(x1 x2)) dx, and of inv(r) dr dt along the *)
(* polar chart).                                                             *)
(*                                                                           *)
(* Top-level copies of local lets: MONOID_UNITS_MUL and                      *)
(* GROUP_OF_MONOID_UNITS are unit_mul and units_group of                     *)
(* FLT/haarconstruct.ml; OPEN_NONZERO_CONTINUOUS_LINEAR_COMPOSE,             *)
(* MEASURE_MEASURABLE_PUSHFORWARD_LEBESGUE_INV_ABS,                          *)
(* RESTRICT_MEASURE_RESTRICT_SUBSET_EQ, PUSHFORWARD_ID_MEASURE_EQ_IMP_EQ,    *)
(* PUSHFORWARD_ID_DENSITY_RESTRICT_POSITIVE and                              *)
(* HAAR_MEASURE_UNIQUE_BOREL_MULTIPLE are hg_nzopen893, hg_densm893,         *)
(* hg_rr893, hg_pfeq893, hg_pfd893 and hg_huniq893 of FLT/haargl2.ml.        *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 40 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/determinants.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Library/card.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/matrix_groups.ml";;
needs "Algebra/completion.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/measureintegral.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/realmatrices.ml";;
needs "FLT/gltopology.ml";;
type_invention_error := true;;

let archcentrhaar_saved_interface = !the_interface;;

prioritize_real();;

let CENTRALIZER_DIAG_GL2_REAL = prove
 (`!a1 a2:real.
     ~(a1 * a2 = &0) /\ ~(a1 = a2)
     ==> group_centralizer (general_linear_group real_ring)
           {vector[vector[a1; &0]; vector[&0; a2]]:real^2^2} =
         IMAGE (\x:real^2. vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2)
               {x:real^2 | ~(x$1 * x$2 = &0)}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_centralizer; GENERAL_LINEAR_GROUP_REAL_RING; EXTENSION;
              IN_ELIM_THM; IN_IMAGE; IN_SING] THEN
  X_GEN_TAC `y:real^2^2` THEN
  REWRITE_TAC[MESON[]
   `(!z:real^2^2. P z /\ z = c ==> Q z) <=> (P c ==> Q c)`] THEN
  REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2; CART_EQ; DIMINDEX_2; FORALL_2;
              matrix_mul; LAMBDA_BETA; SUM_2; VECTOR_2; ARITH] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; VECTOR_2] THEN EQ_TAC THENL
   [STRIP_TAC THEN
    EXISTS_TAC `vector[(y:real^2^2)$1$1; y$2$2]:real^2` THEN
    REWRITE_TAC[VECTOR_2] THEN
    SUBGOAL_THEN `(y:real^2^2)$1$2 = &0 /\ y$2$1 = &0` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(REAL_RING
        `!a b u:real. ~(a = b) /\ u * b = a * u ==> u = &0`) THEN
      MAP_EVERY EXISTS_TAC [`a1:real`; `a2:real`] THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC
       `~((y:real^2^2)$1$1 * y$2$2 - y$1$2 * y$2$1 = &0)` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY REAL_ARITH_TAC THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC]);;

let EXISTS_HAAR_MEASURE_TORUS_REAL2 = prove
 (`let G =
         group
         ({g | g IN IMAGE (\x. x) (:real^2) /\
               (exists h.
                    vector
                    [g$1 * h$1; g$2 * h$2] =
                    (vector:(real)list->real^2) [&1; &1] /\
                    vector
                    [h$1 * g$1; (h:real^2)$2 * g$2] =
                    (vector:(real)list->real^2) [&1; &1])},
          vector [&1; &1],
          (\g.
               @h.
                   vector
                   [g$1 * h$1; g$2 * h$2] =
                   (vector:(real)list->real^2) [&1; &1] /\
                   vector
                   [h$1 * g$1; h$2 * g$2] =
                   (vector:(real)list->real^2) [&1; &1]),
          (\x y. vector [x$1 * y$1; x$2 * y$2])) in
     exists mu.
         haar_measure G (subtopology euclidean (group_carrier G)) mu /\
         right_invariant_measure G mu /\
         pushforward_measure (\x. x) (:real^2) mu =
         density_measure
         (pushforward_measure (\x. x) (:real^2) lebesgue_measure)
         (\x. inv (abs (x$1 * x$2)))`,
  ACCEPT_TAC(
   let torus_inst = BETA_RULE(ISPECL
     [`\(x:real^2) (y:real^2). vector[x$1 * y$1; x$2 * y$2]:real^2`;
      `vector[&1; &1]:real^2`; `\x:real^2. x`; `\x:real^2. x$1 * x$2`]
     EXISTS_HAAR_MEASURE_UNIT_SUBGROUP_PUSHFORWARD_EQ_DENSITY) in
   let torus_comp2 = BETA_RULE(MATCH_MP CONTINUOUS_MAP_EUCLIDEAN_COMPONENT
                        (ISPEC `euclidean:(real^2)topology` CONTINUOUS_MAP_ID))
                            in
   let torus_pq_tac =
     REPEAT STRIP_TAC THEN
     EXISTS_TAC `vector[vector[(g:real^2)$1; &0]; vector[&0; g$2]]:real^2^2`
         THEN
     REWRITE_TAC[DET_2; VECTOR_2; CART_EQ; DIMINDEX_2; FORALL_2;
                 matrix_vector_mul] THEN
     SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; VECTOR_2; SUM_2] THEN
     REAL_ARITH_TAC in
   prove
    (rand(concl torus_inst),
     MATCH_MP_TAC torus_inst THEN
     REWRITE_TAC[IMAGE_ID; IN_UNIV; LINEAR_ID] THEN REPEAT CONJ_TAC THEN
     TRY(REWRITE_TAC[bilinear; linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                     VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
         REPEAT STRIP_TAC THEN REAL_ARITH_TAC THEN NO_TAC) THEN
     TRY(REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
         REPEAT STRIP_TAC THEN REAL_ARITH_TAC THEN NO_TAC) THEN
     TRY(REWRITE_TAC[VECTOR_2] THEN REAL_ARITH_TAC THEN NO_TAC) THEN
     TRY(REPEAT GEN_TAC THEN REWRITE_TAC[VECTOR_2] THEN REAL_ARITH_TAC THEN
         NO_TAC)
     THEN TRY(MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN
              REWRITE_TAC[torus_comp2] THEN NO_TAC) THEN
     torus_pq_tac)));;

let TORUS_REAL2_UNITS = prove
 (`{g:real^2 | g IN IMAGE (\x:real^2. x) (:real^2) /\
               ?h:real^2. vector[g$1 * h$1; g$2 * h$2]:real^2 = vector[&1; &1]
                   /\
                          vector[h$1 * g$1; h$2 * g$2]:real^2 = vector[&1; &1]}
                              =
   {g:real^2 | ~(g$1 * g$2 = &0)}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IMAGE_ID; IN_UNIV; CART_EQ; DIMINDEX_2;
              FORALL_2; VECTOR_2] THEN
  X_GEN_TAC `g:real^2` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `h:real^2` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `(g:real^2)$1 * (h:real^2)$1 = &1` THEN
    UNDISCH_TAC `(g:real^2)$2 * (h:real^2)$2 = &1` THEN CONV_TAC REAL_RING;
    REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
    EXISTS_TAC `vector[inv((g:real^2)$1); inv(g$2)]:real^2` THEN
    REWRITE_TAC[VECTOR_2] THEN ASM_SIMP_TAC[REAL_MUL_RINV; REAL_MUL_LINV]]);;

(* top-level copies: local lets unit_mul
    and units_group of *)
(* EXISTS_HAAR_MEASURE_UNIT_SUBGROUP_PUSHFORWARD_EQ_DENSITY,
    FLT/haarconstruct.ml                     *)
let MONOID_UNITS_MUL = prove
   (`!(mul:A->A->A) e x y a b.
       (!x y z. mul x (mul y z) = mul (mul x y) z) /\
       (!x. mul e x = x /\ mul x e = x) /\
       mul x a = e /\ mul a x = e /\ mul y b = e /\ mul b y = e
       ==> mul (mul x y) (mul b a) = e /\ mul (mul b a) (mul x y) = e`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(mul:A->A->A) y (mul b a) = a /\ mul a (mul x y) = y`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `!x y z. (mul:A->A->A) x (mul y z) = mul (mul x y) z` THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[]);;

let GROUP_OF_MONOID_UNITS = prove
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
                           e,(\g. @h. mul g h = e /\ mul h g = e),mul)) = mul`,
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
          MATCH_MP_TAC MONOID_UNITS_MUL THEN ASM_REWRITE_TAC[]];
        REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
        USE_THEN "assoc" (fun th -> REWRITE_TAC[th]);
        REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
        USE_THEN "ident" (fun th -> REWRITE_TAC[th]);
        X_GEN_TAC `x:A` THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
        USE_THEN "sel" (fun th -> DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP th))
          THEN
        ASM_REWRITE_TAC[]];
      SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]);;

let TORUS_REAL2_GROUP = prove
 (`group_carrier
     (group
     ({g | ~(g$1 * g$2 = &0)},
      vector [&1; &1],
      (\g.
           @h.
               vector [g$1 * h$1; g$2 * h$2] =
               (vector:(real)list->real^2) [&1; &1] /\
               vector [h$1 * g$1; h$2 * g$2] =
               (vector:(real)list->real^2) [&1; &1]),
      (\x y. (vector:(real)list->real^2) [x$1 * y$1; x$2 * y$2]))) =
     {g | ~(g$1 * g$2 = &0)} /\
     group_id
     (group
     ({g | ~(g$1 * g$2 = &0)},
      vector [&1; &1],
      (\g.
           @h.
               vector [g$1 * h$1; g$2 * h$2] =
               (vector:(real)list->real^2) [&1; &1] /\
               vector [h$1 * g$1; h$2 * g$2] =
               (vector:(real)list->real^2) [&1; &1]),
      (\x y. vector [x$1 * y$1; x$2 * y$2]))) =
     (vector:(real)list->real^2) [&1; &1] /\
     group_inv
     (group
     ({g | ~(g$1 * g$2 = &0)},
      vector [&1; &1],
      (\g.
           @h.
               vector [g$1 * h$1; g$2 * h$2] =
               (vector:(real)list->real^2) [&1; &1] /\
               vector [h$1 * g$1; h$2 * g$2] =
               (vector:(real)list->real^2) [&1; &1]),
      (\x y. (vector:(real)list->real^2) [x$1 * y$1; x$2 * y$2]))) =
     (\g.
          @h.
              vector [g$1 * h$1; g$2 * h$2] =
              (vector:(real)list->real^2) [&1; &1] /\
              vector [h$1 * g$1; h$2 * g$2] =
              (vector:(real)list->real^2) [&1; &1]) /\
     group_mul
     (group
     ({g | ~(g$1 * g$2 = &0)},
      vector [&1; &1],
      (\g.
           @h.
               vector [g$1 * h$1; g$2 * h$2] =
               (vector:(real)list->real^2) [&1; &1] /\
               vector [h$1 * g$1; h$2 * g$2] =
               (vector:(real)list->real^2) [&1; &1]),
      (\x y. vector [x$1 * y$1; x$2 * y$2]))) =
     (\x y. (vector:(real)list->real^2) [x$1 * y$1; x$2 * y$2])`,
  ACCEPT_TAC(
   let th = BETA_RULE(ISPECL
       [`\(x:real^2) (y:real^2). vector[x$1 * y$1; x$2 * y$2]:real^2`;
        `vector[&1; &1]:real^2`; `IMAGE (\x:real^2. x) (:real^2)`]
       GROUP_OF_MONOID_UNITS) in
     let th' = MP th (prove(lhand(concl th),
       REWRITE_TAC[IMAGE_ID; IN_UNIV; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]
           THEN
       REPEAT STRIP_TAC THEN REAL_ARITH_TAC)) in
     REWRITE_RULE[TORUS_REAL2_UNITS] th'));;

(* copy of the local let hg_nzopen893 (FLT/haargl2.ml) *)
let OPEN_NONZERO_CONTINUOUS_LINEAR_COMPOSE = prove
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
      MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]]);;

(* copy of the local let hg_densm893 (FLT/haargl2.ml) *)
let MEASURE_MEASURABLE_PUSHFORWARD_LEBESGUE_INV_ABS = prove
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
    ASM_SIMP_TAC[LEBESGUE_MEASURABLE_OPEN;
        OPEN_NONZERO_CONTINUOUS_LINEAR_COMPOSE] THEN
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
        o_DEF]]);;

(* copy of the local let hg_rr893 (FLT/haargl2.ml) *)
let RESTRICT_MEASURE_RESTRICT_SUBSET_EQ = prove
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
  ASM_SMT_TAC[SUBSET_TRANS]);;

(* copy of the local let hg_pfeq893 (FLT/haargl2.ml) *)
let PUSHFORWARD_ID_MEASURE_EQ_IMP_EQ = prove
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
      ASM_SMT_TAC[MEASURE_VALUE_NOT_FINITE]]]);;

(* copy of the local let hg_pfd893 (FLT/haargl2.ml) *)
let PUSHFORWARD_ID_DENSITY_RESTRICT_POSITIVE = prove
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
  ASM_SIMP_TAC[RESTRICT_MEASURE_RESTRICT_SUBSET_EQ;
      LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
    INTER_SUBSET]);;

(* copy of the local let hg_huniq893 (FLT/haargl2.ml) *)
let HAAR_MEASURE_UNIQUE_BOREL_MULTIPLE = prove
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
     ASM_SIMP_TAC[]]);;

let HAAR_MEASURE_TORUS_REAL2_DENSITY =
  let torus_comp2 = BETA_RULE(MATCH_MP CONTINUOUS_MAP_EUCLIDEAN_COMPONENT
                       (ISPEC `euclidean:(real^2)topology` CONTINUOUS_MAP_ID))
                           in
  prove
   (`haar_measure
       (group({g:real^2 | ~(g$1 * g$2 = &0)}, vector[&1; &1]:real^2,
              (\g:real^2. @h:real^2.
                   vector[g$1 * h$1; g$2 * h$2]:real^2 = vector[&1; &1] /\
                   vector[h$1 * g$1; h$2 * g$2]:real^2 = vector[&1; &1]),
              (\(x:real^2) (y:real^2). vector[x$1 * y$1; x$2 * y$2]:real^2)))
       (subtopology euclidean {g:real^2 | ~(g$1 * g$2 = &0)})
       (density_measure
          (restrict_measure lebesgue_measure {x:real^2 | ~(x$1 * x$2 = &0)})
          (\x:real^2. inv(abs(x$1 * x$2))))`,
    SUBGOAL_THEN `pushforward_measure (\x. x) (:real^2) lebesgue_measure =
                  lebesgue_measure` ASSUME_TAC THENL
     [MP_TAC(ISPEC `lebesgue_measure:(real^2)measure_space`
        PUSHFORWARD_MEASURE_ID) THEN
      REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS]; ALL_TAC] THEN
    SUBGOAL_THEN `continuous_map (euclidean,euclideanreal)
                    (\x:real^2. x$1 * x$2)` ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN REWRITE_TAC[torus_comp2];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`\x:real^2. x`; `\x:real^2. x$1 * x$2`]
      MEASURE_MEASURABLE_PUSHFORWARD_LEBESGUE_INV_ABS)) THEN
    ASM_REWRITE_TAC[LINEAR_ID] THEN DISCH_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`\x:real^2. x`; `\x:real^2. x$1 * x$2`]
      OPEN_NONZERO_CONTINUOUS_LINEAR_COMPOSE)) THEN
    ASM_REWRITE_TAC[LINEAR_ID] THEN DISCH_TAC THEN
    SUBGOAL_THEN `{x:real^2 | &0 < inv(abs(x$1 * x$2))} =
                  {x | ~(x$1 * x$2 = &0)}` ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; REAL_LT_INV_EQ; GSYM REAL_ABS_NZ];
      ALL_TAC] THEN
    MP_TAC(ISPEC `\x:real^2. inv(abs(x$1 * x$2))`
      PUSHFORWARD_ID_DENSITY_RESTRICT_POSITIVE) THEN BETA_TAC THEN
    ASM_SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; REAL_LE_INV_EQ; REAL_ABS_POS] THEN
    DISCH_TAC THEN
    MP_TAC EXISTS_HAAR_MEASURE_TORUS_REAL2 THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF; TORUS_REAL2_UNITS; TORUS_REAL2_GROUP] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `mu0:(real^2)measure_space` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `measure_carrier(mu0:(real^2)measure_space) =
                  {x:real^2 | ~(x$1 * x$2 = &0)}` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> fst(strip_comb(concl th)) =
        `haar_measure:(real^2)group->(real^2)topology->(real^2)measure_space->
          bool`)) THEN
      SIMP_TAC[haar_measure; radon_measure; TOPSPACE_EUCLIDEAN_SUBTOPOLOGY];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable (restrict_measure lebesgue_measure
                    {x:real^2 | ~(x$1 * x$2 = &0)})
                    (lift o (\x:real^2. inv(abs(x$1 * x$2))))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT; LEBESGUE_MEASURE_COMPONENTS;
                   IN_ELIM_THM; LEBESGUE_MEASURABLE_OPEN] THEN
      SUBGOAL_THEN `(\x:real^2. if ~(x$1 * x$2 = &0) then inv(abs(x$1 * x$2))
                                else &0) = (\x. inv(abs(x$1 * x$2)))`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_ABS_0; REAL_INV_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `mu0 = density_measure (restrict_measure lebesgue_measure
                    {x:real^2 | ~(x$1 * x$2 = &0)})
                    (\x:real^2. inv(abs(x$1 * x$2)))` (SUBST1_TAC o SYM) THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC PUSHFORWARD_ID_MEASURE_EQ_IMP_EQ THEN
    EXISTS_TAC `(:real^2)` THEN
    ASM_SIMP_TAC[SUBSET_UNIV; DENSITY_MEASURE; RESTRICT_MEASURE; REAL_LE_INV_EQ;
                 REAL_ABS_POS; LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
                 LEBESGUE_MEASURABLE_OPEN]);;

let DIAG_GL2_REAL_SUBGROUP = prove
 (`IMAGE (\x:real^2. vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2)
         {x:real^2 | ~(x$1 * x$2 = &0)} subgroup_of
   general_linear_group real_ring`,
  MP_TAC(SPECL [`&1:real`; `&2:real`] CENTRALIZER_DIAG_GL2_REAL) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER]);;

let TORUS_REAL2_DIAG_ISOMORPHISM = prove
 (`group_isomorphism
     (group({g:real^2 | ~(g$1 * g$2 = &0)}, vector[&1; &1]:real^2,
            (\g:real^2. @h:real^2.
                 vector[g$1 * h$1; g$2 * h$2]:real^2 = vector[&1; &1] /\
                 vector[h$1 * g$1; h$2 * g$2]:real^2 = vector[&1; &1]),
            (\(x:real^2) (y:real^2). vector[x$1 * y$1; x$2 * y$2]:real^2)),
      subgroup_generated (general_linear_group real_ring)
        (IMAGE (\x:real^2. vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2)
               {x:real^2 | ~(x$1 * x$2 = &0)}))
     (\x:real^2. vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2)`,
  REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; TORUS_REAL2_GROUP;
              CONJUNCT2(CONJUNCT2(CONJUNCT2 SUBGROUP_GENERATED));
              MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
                DIAG_GL2_REAL_SUBGROUP;
              GENERAL_LINEAR_GROUP_REAL_RING; SUBSET_REFL] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; matrix_mul; LAMBDA_BETA; ARITH;
             SUM_2; VECTOR_2] THEN REAL_ARITH_TAC;
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN MESON_TAC[]]);;

let DIAG2_RING_MATRIX_INV_REAL = prove
 (`!x:real^2.
     ~(x$1 * x$2 = &0)
     ==> ring_matrix_inv real_ring
           (vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2) =
         vector[vector[inv(x$1); &0]; vector[&0; inv(x$2)]]`,
  GEN_TAC THEN REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `invertible(vector[vector[(x:real^2)$1; &0];
                                  vector[&0; x$2]]:real^2^2)`
   ASSUME_TAC THENL
   [REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2; VECTOR_2] THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO; REAL_ENTIRE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_REAL_RING] THEN
  MATCH_MP_TAC MATRIX_INV_UNIQUE THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; matrix_mul; mat; LAMBDA_BETA;
           ARITH; SUM_2; VECTOR_2] THEN
  ASM_SIMP_TAC[REAL_MUL_RINV; REAL_MUL_LINV] THEN REAL_ARITH_TAC);;

let DIAG2_CONTINUOUS_MAP_GENERAL_LINEAR =
  let torus_comp2 = BETA_RULE(MATCH_MP CONTINUOUS_MAP_EUCLIDEAN_COMPONENT
                       (ISPEC `euclidean:(real^2)topology` CONTINUOUS_MAP_ID))
                           in
  prove
   (`continuous_map
       (subtopology euclidean {x:real^2 | ~(x$1 * x$2 = &0)},
        general_linear_topology real_ring euclideanreal)
       (\x:real^2. vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2)`,
    MP_TAC(ISPECL [`subtopology euclidean {x:real^2 | ~(x$1 * x$2 = &0)}`;
                   `real_ring`; `euclideanreal`;
                   `\x:real^2. vector[vector[x$1; &0]; vector[&0;
                       x$2]]:real^2^2`]
      CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY) THEN
    BETA_TAC THEN REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; GENERAL_LINEAR_GROUP_REAL_RING;
                IN_ELIM_THM; DIMINDEX_2] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2; VECTOR_2] THEN
      SIMP_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN (DISJ_CASES_THEN SUBST1_TAC)) THEN
      REWRITE_TAC[VECTOR_2; CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL;
                  IN_UNIV] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[torus_comp2];
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x:real^2. (vector[vector[inv(x$1); &0];
                                    vector[&0; inv(x$2)]]:real^2^2)$i$j` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM] THEN
        SIMP_TAC[DIAG2_RING_MATRIX_INV_REAL];
        FIRST_X_ASSUM(CONJUNCTS_THEN (DISJ_CASES_THEN SUBST1_TAC)) THEN
        REWRITE_TAC[VECTOR_2; CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL;
                    IN_UNIV] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN
        REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM; REAL_ENTIRE;
                    DE_MORGAN_THM] THEN
        SIMP_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        REWRITE_TAC[torus_comp2]]]);;

let TORUS_REAL2_DIAG_HOMEOMORPHIC = prove
 (`homeomorphic_map
     (subtopology euclidean {x:real^2 | ~(x$1 * x$2 = &0)},
      subtopology (general_linear_topology real_ring euclideanreal)
        (IMAGE (\x:real^2. vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2)
               {x:real^2 | ~(x$1 * x$2 = &0)}))
     (\x:real^2. vector[vector[x$1; &0]; vector[&0; x$2]]:real^2^2)`,
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
  EXISTS_TAC `\m:real^2^2. vector[m$1$1; m$2$2]:real^2` THEN
  REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY;
              DIAG2_CONTINUOUS_MAP_GENERAL_LINEAR;
              TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; TOPSPACE_SUBTOPOLOGY;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET_REFL] THEN
  BETA_TAC THEN REPEAT CONJ_TAC THEN
  FIRST
   [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2;
                VECTOR_2] THEN
    SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY; TOPSPACE_EUCLIDEANREAL;
             REAL_RING_CLAUSES; DIMINDEX_2; ARITH] THEN NO_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_2] THEN NO_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN NO_TAC;
    REWRITE_TAC[IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN NO_TAC]);;

(* ------------------------------------------------------------------------- *)
(* For a1 a2 with a1 * a2 <> 0 and a1 <> a2, every Haar measure on the       *)
(* centralizer of diag(a1,a2) in GL_2(R) is a positive multiple of the       *)
(* pushforward of inv(abs(x1 * x2)) dx along the diagonal map, on the Borel  *)
(* sets.                                                                     *)
(* ------------------------------------------------------------------------- *)

let CENTRALIZER_ELLIPTIC_GL2_REAL = prove
 (`!r th:real.
     &0 < r /\ ~(sin th = &0)
     ==> group_centralizer (general_linear_group real_ring)
           {vector[vector[r * cos th; r * sin th];
                   vector[--(r * sin th); r * cos th]]:real^2^2} =
         IMAGE (\x:real^2. vector[vector[x$1; x$2]; vector[--(x$2);
             x$1]]:real^2^2)
               {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_centralizer; GENERAL_LINEAR_GROUP_REAL_RING; EXTENSION;
              IN_ELIM_THM; IN_IMAGE; IN_SING] THEN
  X_GEN_TAC `y:real^2^2` THEN
  REWRITE_TAC[MESON[]
   `(!z:real^2^2. P z /\ z = c ==> Q z) <=> (P c ==> Q c)`] THEN
  REWRITE_TAC[INVERTIBLE_DET_NZ; DET_2; CART_EQ; DIMINDEX_2; FORALL_2;
              matrix_mul; LAMBDA_BETA; SUM_2; VECTOR_2; ARITH] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; VECTOR_2] THEN EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `~(r * sin th = &0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `~((r * cos th) * r * cos th - (r * sin th) * --(r * sin th) = &0)`
     (fun th -> FIRST_X_ASSUM(MP_TAC o C MP th)) THENL
     [MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN
      SUBGOAL_THEN `~((r:real) = &0)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; CONV_TAC REAL_RING];
      STRIP_TAC] THEN
    EXISTS_TAC `vector[(y:real^2^2)$1$1; y$1$2]:real^2` THEN
    REWRITE_TAC[VECTOR_2] THEN
    SUBGOAL_THEN `(y:real^2^2)$2$1 = --(y$1$2) /\ y$2$2 = y$1$1`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC(REAL_RING `!b u v:real. ~(b = &0) /\ b * u = b * v ==> u =
          v`)
      THEN EXISTS_TAC `r * sin th` THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `~((y:real^2^2)$1$1 * y$2$2 - y$1$2 * y$2$1 = &0)` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `~((x:real^2)$1 pow 2 + x$2 pow 2 = &0)` THEN
      CONV_TAC REAL_RING;
      DISCH_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC REAL_RING]]);;

(* ------------------------------------------------------------------------- *)
(* The same for the elliptic element r * rotation(th) (r > 0, sin th <> 0),  *)
(* whose centralizer is the image of the chart (p,q) |-> [[p,q],[-q,p]],     *)
(* with the density inv(abs(p^2 + q^2)) (intermediate form).                 *)
(* ------------------------------------------------------------------------- *)

let MEASURE_MEASURABLE_RESTRICT_LEBESGUE_CONTINUOUS_OPEN = prove
 (`!(w:real^N->real) S.
     open S /\ continuous_map (subtopology euclidean S,euclideanreal) w
     ==> measure_measurable (restrict_measure lebesgue_measure S) (lift o w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(S:real^N->bool) IN measure_sets lebesgue_measure` ASSUME_TAC
  THENL [ASM_SIMP_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
                      LEBESGUE_MEASURABLE_OPEN]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT] THEN
  REWRITE_TAC[MEASURE_MEASURABLE_LEBESGUE] THEN
  SUBGOAL_THEN `lift o (\x:real^N. if x IN S then w x else &0) =
                (\x. if x IN S then (lift o w) x else vec 0)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[LIFT_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[MEASURABLE_ON_UNIV] THEN
  MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
  ASM_SIMP_TAC[LEBESGUE_MEASURABLE_OPEN] THEN
  UNDISCH_TAC `continuous_map (subtopology euclidean S,euclideanreal)
                 (w:real^N->real)` THEN
  REWRITE_TAC[CONTINUOUS_MAP_EQ_LIFT; CONTINUOUS_MAP_EUCLIDEAN; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* For r > 0 and sin th <> 0, every Haar measure on the centralizer of the   *)
(* elliptic element r * rotation(th) in GL_2(R) is a positive multiple of    *)
(* the pushforward of inv(r) dr dt along the polar chart, on the Borel sets. *)
(* ------------------------------------------------------------------------- *)

the_interface := archcentrhaar_saved_interface;;
