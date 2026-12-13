(* ========================================================================= *)
(* Haar measure constructions: Haar measures and moduli. Theorems:           *)
(* LEBESGUE_MEASURE_HAAR, HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM,              *)
(* HAAR_MODULUS_TRANSPORT, HAAR_MODULUS_LINEAR_DET, HAAR_MODULUS_REAL_MUL,   *)
(* HAAR_MODULUS_COMPLEX_MUL, RADON_MEASURE_POSITIVE_COMPACT,                 *)
(* RADON_MEASURE_PROD, HAAR_MEASURE_PROD_GROUP, HAAR_MODULUS_PROD,           *)
(* HAAR_MEASURE_PRODUCT_GROUP, HAAR_MODULUS_PRODUCT.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 22 theorems of this file are kept.  *)

needs "FLT/haarmeasure.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/localfieldhaar.ml";;
needs "FLT/adeles_topology.ml";;

(* ------------------------------------------------------------------------- *)
(* Lebesgue measure is a Haar measure on real^N.                             *)
(* ------------------------------------------------------------------------- *)

let LEBESGUE_MEASURE_HAAR =
  let radon_lemma = prove
   (`radon_measure (euclidean:(real^N)topology)
                   (lebesgue_measure:(real^N)measure_space)`,
    REWRITE_TAC[radon_measure; LEBESGUE_MEASURE_CARRIER; TOPSPACE_EUCLIDEAN;
                LEBESGUE_MEASURE_SETS; LEBESGUE_MEASURE_FINITE;
                LEBESGUE_MEASURE_NULL; BOREL_IN_EUCLIDEAN;
                COMPACT_IN_EUCLIDEAN; OPEN_IN_EUCLIDEAN] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_ACCEPT_TAC BOREL_IMP_LEBESGUE_MEASURABLE;
      X_GEN_TAC `s:real^N->bool` THEN
      DISCH_THEN(MP_TAC o MATCH_MP LEBESGUE_MEASURABLE_ALMOST_FSIGMA) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`c:real^N->bool`; `t:real^N->bool`] THEN
      STRIP_TAC THEN EXISTS_TAC `c:real^N->bool` THEN
      ASM_SIMP_TAC[FSIGMA_IMP_BOREL] THEN
      MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `t:real^N->bool` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(c:real^N->bool) UNION t = s` THEN SET_TAC[];
      MATCH_ACCEPT_TAC MEASURABLE_COMPACT;
      MAP_EVERY X_GEN_TAC [`s:real^N->bool`; `e:real`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`s:real^N->bool`; `e:real`] MEASURABLE_OUTER_OPEN) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      ASM_SIMP_TAC[LEBESGUE_MEASURE_VALUE];
      MAP_EVERY X_GEN_TAC [`u:real^N->bool`; `b:real`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ub")) THEN
      ASM_CASES_TAC `measurable(u:real^N->bool)` THENL
       [REMOVE_THEN "ub" MP_TAC THEN ASM_SIMP_TAC[LEBESGUE_MEASURE_VALUE] THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL [`u:real^N->bool`; `measure(u:real^N->bool) - b`]
          MEASURABLE_INNER_COMPACT) THEN
        ASM_REWRITE_TAC[REAL_SUB_LT] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:real^N->bool` THEN
        STRIP_TAC THEN ASM_SIMP_TAC[LEBESGUE_MEASURE_VALUE] THEN
        ASM_REAL_ARITH_TAC;
        REMOVE_THEN "ub" (K ALL_TAC)] THEN
      SUBGOAL_THEN
       `!n:num. measurable((u:real^N->bool) INTER ball(vec 0,&n))`
      ASSUME_TAC THENL
       [GEN_TAC THEN
        MATCH_MP_TAC MEASURABLE_LEBESGUE_MEASURABLE_INTER_MEASURABLE THEN
        ASM_SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; MEASURABLE_BALL];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!n:num. (u:real^N->bool) INTER ball(vec 0,&n) SUBSET
                u INTER ball(vec 0,&(SUC n))`
      ASSUME_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC(SET_RULE
         `(t:real^N->bool) SUBSET t' ==> u INTER t SUBSET u INTER t'`) THEN
        MATCH_MP_TAC SUBSET_BALL THEN
        REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `UNIONS {(u:real^N->bool) INTER ball(vec 0,&n) | n IN (:num)} = u`
      ASSUME_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN
        REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_INTER; IN_BALL_0]
          THEN
        X_GEN_TAC `x:real^N` THEN EQ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[REAL_ARCH_LT];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `?n:num. (b:real) + &1 < measure((u:real^N->bool) INTER ball(vec 0,&n))`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`\n:num. (u:real^N->bool) INTER ball(vec 0,&n)`;
                       `(b:real) + &1`] MEASURABLE_NESTED_UNIONS) THEN
        ASM_REWRITE_TAC[NOT_FORALL_THM; REAL_NOT_LE];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(u:real^N->bool) INTER ball(vec 0,&n)`; `&1:real`]
        MEASURABLE_INNER_COMPACT) THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:real^N->bool` THEN
      STRIP_TAC THEN ASM_SIMP_TAC[LEBESGUE_MEASURE_VALUE] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `(u:real^N->bool) INTER ball(vec 0,&n)` THEN
        ASM_REWRITE_TAC[INTER_SUBSET];
        ASM_REAL_ARITH_TAC]]) in
  prove
   (`haar_measure (group((:real^N),vec 0,(\x:real^N. --x),
                        (\x y:real^N. x + y)))
                 (euclidean:(real^N)topology)
                 (lebesgue_measure:(real^N)measure_space)`,
    ABBREV_TAC `G = group((:real^N),vec 0,(\x:real^N. --x),
                          (\x y:real^N. x + y))` THEN
    SUBGOAL_THEN
     `group_carrier G = (:real^N) /\ group_id G = vec 0 /\
      group_inv G = (\x:real^N. --x) /\
      group_mul G = (\x y:real^N. x + y)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(fst(EQ_IMP_RULE(ISPEC
       `((:real^N),(vec 0:real^N),(\x:real^N. --x),(\x y:real^N. x + y))`
       (CONJUNCT2 group_tybij)))) THEN
      ASM_REWRITE_TAC[IN_UNIV] THEN
      ANTS_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
      SIMP_TAC[group_carrier; group_id; group_inv; group_mul];
      ALL_TAC] THEN
    REWRITE_TAC[haar_measure] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[topological_group; TOPSPACE_EUCLIDEAN] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN
        REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
        REWRITE_TAC[VECTOR_ARITH `!x:real^N. --x = vec 0 - x`] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN
        REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID;
                    TOPSPACE_EUCLIDEAN; IN_UNIV]];
      REWRITE_TAC[LOCALLY_COMPACT_SPACE_EUCLIDEAN];
      REWRITE_TAC[HAUSDORFF_SPACE_EUCLIDEAN];
      REWRITE_TAC[radon_lemma];
      ASM_REWRITE_TAC[left_invariant_measure; LEBESGUE_MEASURE_CARRIER;
                      IN_UNIV; LEBESGUE_MEASURE_TRANSLATION];
      ASM_REWRITE_TAC[LEBESGUE_MEASURE_NULL; NEGLIGIBLE_EQ_MEASURE_0;
                      NOT_MEASURABLE_UNIV]]);;

(* ------------------------------------------------------------------------- *)
(* Pushforward of a Haar measure along an isomorphism that is a              *)
(* homeomorphism.                                                            *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM =
  let radon_lemma = prove
 (`!(top:A topology) (top':B topology) (f:A->B) (g:B->A)
    (m:A measure_space).
        radon_measure top m /\ homeomorphic_maps (top,top') (f,g)
        ==> radon_measure top' (pushforward_measure f (topspace top') m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure; measure_null] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
    ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HOMEOMORPHIC_MAPS_IMP_MAP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HOMEOMORPHIC_MAPS_IMP_MAP o
    GEN_REWRITE_RULE I [HOMEOMORPHIC_MAPS_SYM]) THEN
  SUBGOAL_THEN
   `(!x:A. x IN measure_carrier m ==> (f:A->B) x IN topspace top') /\
    (!t. t SUBSET topspace top'
         ==> {x:A | x IN measure_carrier m /\ (f:A->B) x IN t} =
             IMAGE g t) /\
    (!t. t SUBSET topspace top'
         ==> {x:A | x IN topspace top /\ (f:A->B) x IN t} =
             IMAGE g t) /\
    (!s. s SUBSET topspace top ==> IMAGE (g:B->A) (IMAGE f s) = s) /\
    (!s. s SUBSET topspace top ==> IMAGE (f:A->B) s SUBSET topspace top') /\
    (!s u. s SUBSET topspace top' /\ IMAGE (g:B->A) s SUBSET u
           ==> s SUBSET IMAGE (f:A->B) u) /\
    (!k u. u SUBSET topspace top' /\ k SUBSET IMAGE (g:B->A) u
           ==> IMAGE (f:A->B) k SUBSET u) /\
    (!s t. s SUBSET topspace top' /\ t SUBSET topspace top
           ==> (s DIFF IMAGE (f:A->B) t) UNION (IMAGE f t DIFF s) SUBSET
               topspace top' /\
               IMAGE (g:B->A) ((s DIFF IMAGE f t) UNION (IMAGE f t DIFF s)) =
               (IMAGE g s DIFF t) UNION (t DIFF IMAGE g s))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `top':B topology`; `f:A->B`]
      CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    MP_TAC(ISPECL [`top':B topology`; `top:A topology`; `g:B->A`]
      CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bor") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "app") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cpt") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "out") (LABEL_TAC "inn")) THEN
  REWRITE_TAC[MATCH_MP PUSHFORWARD_MEASURE (ASSUME
   `!x:A. x IN measure_carrier m ==> (f:A->B) x IN topspace top'`)] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:B->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[] THEN REMOVE_THEN "bor" MATCH_MP_TAC THEN
    MATCH_MP_TAC BOREL_IN_HOMEOMORPHIC_MAP_IMAGE THEN
    EXISTS_TAC `top':B topology` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `s:B->bool` THEN STRIP_TAC THEN
    UNDISCH_TAC
     `{x:A | x IN measure_carrier m /\ (f:A->B) x IN s} IN measure_sets m` THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "app" (MP_TAC o SPEC `IMAGE (g:B->A) s`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
    EXISTS_TAC `IMAGE (f:A->B) t` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC BOREL_IN_HOMEOMORPHIC_MAP_IMAGE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `k:B->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[] THEN REMOVE_THEN "cpt" MATCH_MP_TAC THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top':B topology` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`s:B->bool`; `e:real`] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `{x:A | x IN measure_carrier m /\ (f:A->B) x IN s} IN measure_finite m`
    THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "out" (MP_TAC o SPECL [`IMAGE (g:B->A) s`; `e:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    EXISTS_TAC `IMAGE (f:A->B) u` THEN
    ASM_SIMP_TAC[HOMEOMORPHIC_MAP_OPENNESS];
    MAP_EVERY X_GEN_TAC [`u:B->bool`; `b:real`] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "inn" (MP_TAC o SPECL [`IMAGE (g:B->A) u`; `b:real`]) THEN
    MP_TAC(ISPECL [`g:B->A`; `top':B topology`; `top:A topology`;
      `u:B->bool`] HOMEOMORPHIC_MAP_OPENNESS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    EXISTS_TAC `IMAGE (f:A->B) k` THEN
    ASM_SIMP_TAC[HOMEOMORPHIC_MAP_COMPACTNESS]]) in
  prove
   (`!(G:A group) (H:B group) (top:A topology) (top':B topology) (f:A->B)
   (m:A measure_space).
        haar_measure G top m /\ group_isomorphism (G,H) f /\
        homeomorphic_map (top,top') f
        ==> haar_measure H top' (pushforward_measure f (group_carrier H) m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `g:B->A` o
    GEN_REWRITE_RULE I [group_isomorphism]) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `h:B->A` o
    GEN_REWRITE_RULE I [HOMEOMORPHIC_MAP_MAPS]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN `topspace (top':B topology) = group_carrier H` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `top':B topology`; `f:A->B`]
    CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
  MP_TAC(ISPECL [`top':B topology`; `top:A topology`; `h:B->A`]
    CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_isomorphisms; group_homomorphism;
    homeomorphic_maps; homeomorphic_map]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `homeomorphic_maps (top,top') ((f:A->B),(g:B->A))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC HOMEOMORPHIC_MAPS_EQ THEN
  MAP_EVERY EXISTS_TAC [`f:A->B`; `h:B->A`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`top':B topology`; `top:A topology`; `h:B->A`]
    CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_isomorphisms; group_homomorphism;
    homeomorphic_maps]) THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_isomorphism (H,G) (g:B->A) /\
    homeomorphic_map (top',top) (g:B->A)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ISOMORPHISMS_SYM; group_isomorphism;
      HOMEOMORPHIC_MAPS_IMP_MAP; HOMEOMORPHIC_MAPS_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `(top:A topology) homeomorphic_space (top':B topology)`
    ASSUME_TAC THENL [ASM_SMT_TAC[homeomorphic_space]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TOPOLOGICAL_GROUP_HOMEOMORPHIC_ISOMORPHISM];
    ASM_MESON_TAC[HOMEOMORPHIC_LOCALLY_COMPACT_SPACE];
    ASM_MESON_TAC[HOMEOMORPHIC_HAUSDORFF_SPACE];
    REWRITE_TAC[GSYM(ASSUME
      `topspace (top':B topology) = group_carrier H`)] THEN
    MATCH_MP_TAC radon_lemma THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `g:B->A`] THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
   `measure_carrier (m:A measure_space) = group_carrier G /\
    (!x:A. x IN group_carrier G ==> (f:A->B) x IN group_carrier H) /\
    (!x:A. x IN measure_carrier m ==> (f:A->B) x IN group_carrier H) /\
    (!y:B. y IN group_carrier H ==> (g:B->A) y IN group_carrier G) /\
    (!y:B. y IN group_carrier H ==> (f:A->B) ((g:B->A) y) = y) /\
    (!x y:A. x IN group_carrier G /\ y IN group_carrier G
             ==> (f:A->B) (group_mul G x y) = group_mul H (f x) (f y))`
   STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[left_invariant_measure; group_isomorphisms;
      group_homomorphism]) THEN REPEAT CONJ_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
    REWRITE_TAC[LEFT_INVARIANT_MEASURE_PREIMAGE] THEN
  MP_TAC(ISPECL [`f:A->B`; `group_carrier H:B->bool`; `m:A measure_space`]
    PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th; BETA_THM])] THEN
  MAP_EVERY X_GEN_TAC [`b:B`; `t:B->bool`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
   [`(g:B->A) b`; `{x:A | x IN measure_carrier m /\ (f:A->B) x IN t}`] o
   CONJUNCT2 o GEN_REWRITE_RULE I [LEFT_INVARIANT_MEASURE_PREIMAGE]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
   `{y:B | y IN group_carrier H /\ group_mul H b y IN t} SUBSET
    group_carrier H /\
    {x:A | x IN measure_carrier m /\ (f:A->B) x IN group_carrier H /\
           group_mul H b (f x) IN t} =
    {x:A | x IN group_carrier G /\
           group_mul G ((g:B->A) b) x IN measure_carrier m /\
           f (group_mul G (g b) x) IN t}`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN group_carrier G` THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN
   `(!x:A. x IN measure_carrier m ==> (f:A->B) x IN group_carrier H) /\
    {x:A | x IN measure_carrier m /\ (f:A->B) x IN group_carrier H} =
    group_carrier G` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[left_invariant_measure; group_isomorphisms;
      group_homomorphism]) THEN CONJ_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
    UNDISCH_TAC `~measure_null (m:A measure_space) (group_carrier G)` THEN
  REWRITE_TAC[measure_null] THEN
  ASM_SIMP_TAC[PUSHFORWARD_MEASURE; SUBSET_REFL; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The Haar modulus is preserved by such a transport.                        *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_TRANSPORT =
  prove
   (`!(G:A group) (H:B group) (top:A topology) (top':B topology) (f:A->B)
   (g:B->A) (a:A->A) (m:A measure_space).
        haar_measure G top m /\ second_countable top /\
        group_isomorphisms (G,H) (f,g) /\
        homeomorphic_maps (top,top') (f,g) /\
        group_automorphism G a /\ homeomorphic_map (top,top) a
        ==> haar_modulus H top' (f o a o g) = haar_modulus G top a`,
   REPEAT STRIP_TAC THEN
   SUBGOAL_THEN
   `group_isomorphism (G,H) (f:A->B) /\ homeomorphic_map (top,top') f /\
    group_isomorphism (H,G) (g:B->A) /\ homeomorphic_map (top',top) g`
   STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ISOMORPHISMS_SYM; group_isomorphism;
      HOMEOMORPHIC_MAPS_IMP_MAP; HOMEOMORPHIC_MAPS_SYM]; ALL_TAC] THEN
   SUBGOAL_THEN
   `haar_measure H top'
      (pushforward_measure (f:A->B) (group_carrier H) (m:A measure_space)) /\
    second_countable (top':B topology) /\
    group_automorphism H ((f:A->B) o (a:A->A) o (g:B->A)) /\
    homeomorphic_map (top',top') ((f:A->B) o (a:A->A) o (g:B->A))`
   STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `H:B group`; `top:A topology`;
        `top':B topology`; `f:A->B`; `m:A measure_space`]
          HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SECOND_COUNTABLE_OPEN_MAP_IMAGE THEN
      MAP_EVERY EXISTS_TAC [`f:A->B`; `top:A topology`] THEN
      ASM_SMT_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP;
        HOMEOMORPHIC_IMP_OPEN_MAP; HOMEOMORPHIC_IMP_SURJECTIVE_MAP];
      RULE_ASSUM_TAC(REWRITE_RULE[group_automorphism]) THEN
      REWRITE_TAC[group_automorphism] THEN
      ASM_SMT_TAC[GROUP_ISOMORPHISM_COMPOSE];
      ASM_SMT_TAC[HOMEOMORPHIC_MAP_COMPOSE]];
    ALL_TAC] THEN
   SUBGOAL_THEN
   `topspace (top:A topology) = group_carrier G /\
    measure_carrier (m:A measure_space) = group_carrier G /\
    (!x:A. x IN group_carrier G ==> (f:A->B) x IN group_carrier H) /\
    (!x:A. x IN group_carrier G ==> (g:B->A) ((f:A->B) x) = x) /\
    (!x y:A. x IN group_carrier G /\ y IN group_carrier G /\
             (f:A->B) x = f y ==> x = y) /\
    (!x:A. x IN group_carrier G ==> (a:A->A) x IN group_carrier G)`
   STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`group_automorphism G (a:A->A)`;
      `group_isomorphisms (G,H) ((f:A->B),(g:B->A))`;
      `haar_measure G top (m:A measure_space)`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[haar_measure; topological_group; left_invariant_measure;
      group_isomorphisms; group_homomorphism; group_automorphism;
      GROUP_ISOMORPHISM] THEN
    REPEAT STRIP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
   MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`]
    HAAR_MEASURE_OPEN_FINITE_POS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(u:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
   SUBGOAL_THEN
   `IMAGE (g:B->A) (IMAGE (f:A->B) u) = u /\
    IMAGE (a:A->A) u SUBSET group_carrier G`
   STRIP_ASSUME_TAC THENL [CONJ_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((f:A->B) o (a:A->A) o (g:B->A)) (IMAGE f u) =
    IMAGE f (IMAGE a u) /\
    IMAGE f u SUBSET group_carrier H /\
    IMAGE f (IMAGE a u) SUBSET group_carrier H /\
    {x:A | x IN group_carrier G /\ f x IN IMAGE f u} = u /\
    {x:A | x IN group_carrier G /\ f x IN IMAGE f (IMAGE a u)} = IMAGE a u`
   STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_o] THEN REPEAT CONJ_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
   MP_TAC(ISPECL [`f:A->B`; `group_carrier H:B->bool`; `m:A measure_space`]
    PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC HAAR_MODULUS_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`pushforward_measure (f:A->B) (group_carrier H) m`;
    `IMAGE (f:A->B) u`] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
   MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
    `a:A->A`] HAAR_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `u:A->bool` o CONJUNCT2) THEN
  ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS; REAL_LT_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* Haar modulus of an invertible linear map of real^N: abs of its            *)
(* determinant.                                                              *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_LINEAR_DET = prove
 (`!f:real^N->real^N.
     linear f /\ ~(det(matrix f) = &0)
     ==> haar_modulus (group((:real^N),vec 0,(\x:real^N. --x),
                             (\x y:real^N. x + y)))
                      (euclidean:(real^N)topology) f =
         abs(det(matrix f))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?g:real^N->real^N. linear g /\ (!x. f(g x) = x) /\ (!x. g(f x) = x)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `f:real^N->real^N` MATRIX_INVERTIBLE) THEN
    ASM_REWRITE_TAC[INVERTIBLE_DET_NZ; FUN_EQ_THM; o_THM; I_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `G = group((:real^N),vec 0,(\x:real^N. --x),
                        (\x y:real^N. x + y))` THEN
  SUBGOAL_THEN
   `group_carrier G = (:real^N) /\ group_id G = vec 0 /\
    group_inv G = (\x:real^N. --x) /\
    group_mul G = (\x y:real^N. x + y)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(fst(EQ_IMP_RULE(ISPEC
     `((:real^N),(vec 0:real^N),(\x:real^N. --x),(\x y:real^N. x + y))`
     (CONJUNCT2 group_tybij)))) THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN
    ANTS_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[group_carrier; group_id; group_inv; group_mul];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:real^N->real^N. linear h ==> continuous_map (euclidean,euclidean) h`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real^N->real^N`; `(:real^N)`]
      CONTINUOUS_MAP_EUCLIDEAN) THEN
    REWRITE_TAC[SUBTOPOLOGY_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`G:(real^N)group`; `euclidean:(real^N)topology`;
    `lebesgue_measure:(real^N)measure_space`; `f:real^N->real^N`;
    `interval[vec 0:real^N,vec 1]`; `abs(det(matrix(f:real^N->real^N)))`]
   HAAR_MODULUS_UNIQUE) THEN
  REPEAT CONJ_TAC THENL
  [EXPAND_TAC "G" THEN REWRITE_TAC[LEBESGUE_MEASURE_HAAR];
   REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN];
   REWRITE_TAC[group_automorphism; GROUP_ISOMORPHISM; group_homomorphism] THEN
  ASM_SIMP_TAC[SUBSET_UNIV; IN_UNIV; LINEAR_0; LINEAR_NEG; LINEAR_ADD] THEN
   REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LINEAR_0];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN
    X_GEN_TAC `y:real^N` THEN EXISTS_TAC `(g:real^N->real^N) y` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:real^N`; `y:real^N`] THEN
    DISCH_THEN(MP_TAC o AP_TERM `g:real^N->real^N`) THEN
    ASM_REWRITE_TAC[]];
   REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
  EXISTS_TAC `g:real^N->real^N` THEN ASM_SIMP_TAC[];
   REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
              MEASURABLE_INTERVAL];
   SIMP_TAC[LEBESGUE_MEASURE_COMPONENTS; MEASURABLE_INTERVAL;
           MEASURE_INTERVAL; CONTENT_UNIT] THEN
  REAL_ARITH_TAC;
   ASM_SIMP_TAC[LEBESGUE_MEASURE_COMPONENTS; MEASURABLE_INTERVAL;
               MEASURABLE_LINEAR_IMAGE; MEASURE_LINEAR_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Haar measure on the units of a finite-dimensional real algebra: the       *)
(* density inv(abs(chi x)) against Lebesgue measure.                         *)
(* ------------------------------------------------------------------------- *)

(* EXISTS_HAAR_MEASURE_UNIT_SUBGROUP_PUSHFORWARD_EQ_DENSITY. Let
   mul be a bilinear associative product on real^N with unit e, let the
   image A of an injective linear l from real^M be a subalgebra holding e
   and the inverses of its units, and let chi be a continuous
   multiplicative map with chi e = &1 such that left and right
   multiplication by a unit g of A are, in the coordinates of l, linear
   maps with abs det = abs(chi g). Then the group G of units of A has a
   Haar measure mu, also right invariant, whose pushforward to real^N is
   the density inv(abs(chi x)) against the image of Lebesgue measure
   under l. Proof: mu is that density restricted to the units (an open
   set); invariance by the change of variables with abs det = abs(chi g);
   regularity by inner compact and outer open approximation. *)
let EXISTS_HAAR_MEASURE_UNIT_SUBGROUP_PUSHFORWARD_EQ_DENSITY =
  let unit_mul = prove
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
  let units_group = prove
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
          MATCH_MP_TAC unit_mul THEN ASM_REWRITE_TAC[]];
        REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
        USE_THEN "assoc" (fun th -> REWRITE_TAC[th]);
        REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
        USE_THEN "ident" (fun th -> REWRITE_TAC[th]);
        X_GEN_TAC `x:A` THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
        USE_THEN "sel" (fun th -> DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP th))
          THEN
        ASM_REWRITE_TAC[]];
      SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]) in
  let lmul_matrix = prove
   (`!(mul:real^N->real^N->real^N) (l:real^M->real^N) (l':real^N->real^M) a c.
       bilinear mul /\ linear l /\ linear l' /\ (!x. l'(l x) = x) /\
       (!x y. x IN IMAGE l (:real^M) /\ y IN IMAGE l (:real^M)
              ==> mul x y IN IMAGE l (:real^M)) /\
       a IN IMAGE l (:real^M)
       ==> l(matrix(\c. l'(mul a (l c))) ** c) = mul a (l c)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `linear(\c. (l':real^N->real^M)
                    ((mul:real^N->real^N->real^N) a ((l:real^M->real^N) c)))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(\c. (l':real^N->real^M)
                    ((mul:real^N->real^N->real^N) a ((l:real^M->real^N) c))) =
                    (l' o (\y. mul a y)) o l` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      REPEAT(MATCH_MP_TAC LINEAR_COMPOSE THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[bilinear];
      ASM_SIMP_TAC[MATRIX_WORKS] THEN
      SUBGOAL_THEN `(mul:real^N->real^N->real^N) a ((l:real^M->real^N) c)
                    IN IMAGE l (:real^M)` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
        REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN STRIP_TAC THEN
          ASM_REWRITE_TAC[]]]) in
  let lmul_matrix_mul = prove
   (`!(mul:real^N->real^N->real^N) e (l:real^M->real^N) (l':real^N->real^M) a b.
       bilinear mul /\ (!x y z. mul x (mul y z) = mul (mul x y) z) /\
       (!x. mul e x = x /\ mul x e = x) /\
       linear l /\ (!x y. l x = l y ==> x = y) /\
       linear l' /\ (!x. l'(l x) = x) /\
       (!x y. x IN IMAGE l (:real^M) /\ y IN IMAGE l (:real^M)
              ==> mul x y IN IMAGE l (:real^M)) /\
       a IN IMAGE l (:real^M) /\ b IN IMAGE l (:real^M)
       ==> matrix(\c. l'(mul (mul a b) (l c))) =
           matrix(\c. l'(mul a (l c))) ** matrix(\c. l'(mul b (l c))) /\
           matrix(\c. l'(mul e (l c))) = mat 1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[MATRIX_EQ] THEN X_GEN_TAC `c:real^M` THEN
      UNDISCH_TAC `!x y. (l:real^M->real^N) x = l y ==> x = y` THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[GSYM MATRIX_VECTOR_MUL_ASSOC] THEN
      ASM_SIMP_TAC[lmul_matrix];
      ASM_REWRITE_TAC[MATRIX_ID]]) in
  let unit_det = prove
   (`!(mul:real^N->real^N->real^N) e (l:real^M->real^N) (l':real^N->real^M) a.
       bilinear mul /\ (!x y z. mul x (mul y z) = mul (mul x y) z) /\
       (!x. mul e x = x /\ mul x e = x) /\
       linear l /\ (!x y. l x = l y ==> x = y) /\
       linear l' /\ (!x. l'(l x) = x) /\ e IN IMAGE l (:real^M) /\
       (!x y. x IN IMAGE l (:real^M) /\ y IN IMAGE l (:real^M)
              ==> mul x y IN IMAGE l (:real^M)) /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
              ==> h IN IMAGE l (:real^M)) /\
       a IN IMAGE l (:real^M)
       ==> ((?b. mul a b = e /\ mul b a = e) <=>
            ~(det(matrix(\c. l'(mul a (l c)))) = &0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(l:real^M->real^N)((l':real^N->real^M) e) = e` ASSUME_TAC
      THENL
     [ASM_SMT_TAC[IN_IMAGE; IN_UNIV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN IMAGE (l:real^M->real^N) (:real^M) /\
          matrix(\c. (l':real^N->real^M)((mul:real^N->real^N->real^N) z (l
            c))) =
          mat 1 ==> z = e`
    (LABEL_TAC "id") THENL
     [X_GEN_TAC `z:real^N` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `l:real^M->real^N`;
        `l':real^N->real^M`; `z:real^N`; `(l':real^N->real^M) e`]
        lmul_matrix) THEN
      ASM_REWRITE_TAC[MATRIX_VECTOR_MUL_LID] THEN MESON_TAC[];
      ALL_TAC] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `b:real^N` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(b:real^N) IN IMAGE (l:real^M->real^N) (:real^M)`
      ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
        `l:real^M->real^N`; `l':real^N->real^M`; `a:real^N`; `b:real^N`]
        lmul_matrix_mul) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o AP_TERM `det:real^M^M->real` o CONJUNCT1) THEN
      REWRITE_TAC[DET_MUL; MATRIX_ID; DET_I] THEN CONV_TAC REAL_RING;
      DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM INVERTIBLE_DET_NZ]) THEN
      REWRITE_TAC[invertible] THEN
      DISCH_THEN(X_CHOOSE_THEN `B:real^M^M` STRIP_ASSUME_TAC) THEN
      ABBREV_TAC `b = (l:real^M->real^N)((B:real^M^M) ** (l':real^N->real^M) e)`
        THEN
      SUBGOAL_THEN `(b:real^N) IN IMAGE (l:real^M->real^N) (:real^M)`
      ASSUME_TAC THENL [EXPAND_TAC "b" THEN SIMP_TAC[FUN_IN_IMAGE; IN_UNIV];
        ALL_TAC] THEN
      SUBGOAL_THEN `(mul:real^N->real^N->real^N) a b = e` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `l:real^M->real^N`;
          `l':real^N->real^M`; `a:real^N`; `(B:real^M^M) ** (l':real^N->real^M)
            e`]
          lmul_matrix) THEN
        ASM_REWRITE_TAC[MATRIX_VECTOR_MUL_ASSOC; MATRIX_VECTOR_MUL_LID] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      ABBREV_TAC `La = matrix(\c. (l':real^N->real^M)
                      ((mul:real^N->real^N->real^N) a ((l:real^M->real^N) c)))`
                        THEN
      ABBREV_TAC `Lb = matrix(\c. (l':real^N->real^M)
                      ((mul:real^N->real^N->real^N) b ((l:real^M->real^N) c)))`
                        THEN
      SUBGOAL_THEN `(La:real^M^M) ** (Lb:real^M^M) = mat 1` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
          `l:real^M->real^N`; `l':real^N->real^M`; `a:real^N`; `b:real^N`]
          lmul_matrix_mul) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[MATRIX_ID] THEN
        DISCH_THEN(ACCEPT_TAC o SYM);
        ALL_TAC] THEN
      SUBGOAL_THEN `(Lb:real^M^M) = (B:real^M^M)` ASSUME_TAC THENL
       [TRANS_TAC EQ_TRANS `((B:real^M^M) ** (La:real^M^M)) ** (Lb:real^M^M)`
         THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[MATRIX_MUL_LID];
          ASM_REWRITE_TAC[GSYM MATRIX_MUL_ASSOC; MATRIX_MUL_RID]];
        ALL_TAC] THEN
      EXISTS_TAC `b:real^N` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "id" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
        `l:real^M->real^N`; `l':real^N->real^M`; `b:real^N`; `a:real^N`]
        lmul_matrix_mul) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[]]) in
  let lmul_matrix_add = prove
   (`!(mul:real^N->real^N->real^N) e (l:real^M->real^N) (l':real^N->real^M) x t.
       bilinear mul /\ (!x. mul e x = x /\ mul x e = x) /\
       linear l /\ linear l' /\ (!x. l'(l x) = x)
       ==> matrix(\c. l'(mul (x + t % e) (l c))) =
           matrix(\c. l'(mul x (l c))) + t %% mat 1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!y. linear(\c. (l':real^N->real^M)
                    ((mul:real^N->real^N->real^N) y ((l:real^M->real^N) c)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:real^N` THEN
      SUBGOAL_THEN `(\c. (l':real^N->real^M)
                    ((mul:real^N->real^N->real^N) y ((l:real^M->real^N) c))) =
                    (l' o (\z. mul y z)) o l` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      REPEAT(MATCH_MP_TAC LINEAR_COMPOSE THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[bilinear];
      ALL_TAC] THEN
    REWRITE_TAC[MATRIX_EQ] THEN X_GEN_TAC `c:real^M` THEN
    ASM_SIMP_TAC[MATRIX_WORKS; MATRIX_VECTOR_MUL_ADD_RDISTRIB;
                 MATRIX_VECTOR_LMUL; MATRIX_VECTOR_MUL_LID] THEN
    ASM_SIMP_TAC[BILINEAR_LADD; BILINEAR_LMUL; LINEAR_ADD; LINEAR_CMUL]) in
  let abs_chi_det_unit = prove
   (`!(mul:real^N->real^N->real^N) e (l:real^M->real^N) (l':real^N->real^M)
      (chi:real^N->real) g h.
       bilinear mul /\ linear l /\ (!x y. l x = l y ==> x = y) /\
       linear l' /\ (!x. l'(l x) = x) /\
       (!x y. x IN IMAGE l (:real^M) /\ y IN IMAGE l (:real^M)
              ==> mul x y IN IMAGE l (:real^M)) /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
             ==> ?P:real^M^M. (!c. mul g (l c) = l(P ** c)) /\
                              abs(det P) = abs(chi g)) /\
       g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
       ==> abs(chi g) = abs(det(matrix(\c. l'(mul g (l c)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:real^N`; `h:real^N`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:real^M^M` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[MATRIX_EQ] THEN X_GEN_TAC `c:real^M` THEN
    UNDISCH_TAC `!x y. (l:real^M->real^N) x = l y ==> x = y` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[lmul_matrix]) in
  let finite_det_shift = prove
   (`!L:real^M^M. FINITE {t | det(L + t %% mat 1) = &0}`,
    GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{c | ?v. ~(v = vec 0) /\ (--(L:real^M^M)) ** v = c % v}` THEN
    REWRITE_TAC[FINITE_EIGENVALUES] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; EIGENVALUES_CHARACTERISTIC] THEN
    X_GEN_TAC `t:real` THEN
    SUBGOAL_THEN `t %% mat 1 - --(L:real^M^M) = L + t %% mat 1`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[CART_EQ; MATRIX_SUB_COMPONENT; MATRIX_NEG_COMPONENT;
                MATRIX_ADD_COMPONENT; MATRIX_CMUL_COMPONENT] THEN
    REAL_ARITH_TAC) in
  let abs_chi_det = prove
   (`!(mul:real^N->real^N->real^N) e (l:real^M->real^N) (l':real^N->real^M)
      (chi:real^N->real) x.
       bilinear mul /\ (!x y z. mul x (mul y z) = mul (mul x y) z) /\
       (!x. mul e x = x /\ mul x e = x) /\
       linear l /\ (!x y. l x = l y ==> x = y) /\
       linear l' /\ (!x. l'(l x) = x) /\ e IN IMAGE l (:real^M) /\
       (!x y. x IN IMAGE l (:real^M) /\ y IN IMAGE l (:real^M)
              ==> mul x y IN IMAGE l (:real^M)) /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
              ==> h IN IMAGE l (:real^M)) /\
       continuous_map (euclidean,euclideanreal) chi /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
             ==> ?P:real^M^M. (!c. mul g (l c) = l(P ** c)) /\
                              abs(det P) = abs(chi g)) /\
       x IN IMAGE l (:real^M)
       ==> abs(chi x) = abs(det(matrix(\c. l'(mul x (l c)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `L = matrix(\c. (l':real^N->real^M)
       ((mul:real^N->real^N->real^N) x ((l:real^M->real^N) c)))` THEN
    ABBREV_TAC `S = {t | det((L:real^M^M) + t %% mat 1) = &0}` THEN
    SUBGOAL_THEN `FINITE(S:real->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[finite_det_shift]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. ~(t IN S) ==> abs((chi:real^N->real)(x + t % e)) =
                        abs(det((L:real^M^M) + t %% mat 1))`
    ASSUME_TAC THENL
     [X_GEN_TAC `t:real` THEN EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(x:real^N) + t % e IN IMAGE (l:real^M->real^N) (:real^M)`
      ASSUME_TAC THENL
       [UNDISCH_TAC `(x:real^N) IN IMAGE (l:real^M->real^N) (:real^M)` THEN
        UNDISCH_TAC `(e:real^N) IN IMAGE (l:real^M->real^N) (:real^M)` THEN
        REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
        DISCH_THEN(X_CHOOSE_THEN `u:real^M` SUBST1_TAC) THEN
        DISCH_THEN(X_CHOOSE_THEN `v:real^M` SUBST1_TAC) THEN
        EXISTS_TAC `(v:real^M) + t % u` THEN ASM_SIMP_TAC[LINEAR_ADD;
          LINEAR_CMUL];
        ALL_TAC] THEN
      SUBGOAL_THEN `?b. (mul:real^N->real^N->real^N) (x + t % e) b = e /\
                        mul b (x + t % e) = e` STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
          `l:real^M->real^N`; `l':real^N->real^M`; `(x:real^N) + t % e`]
          unit_det) THEN
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[lmul_matrix_add];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
        `l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`;
        `(x:real^N) + t % e`; `b:real^N`] abs_chi_det_unit) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[lmul_matrix_add];
      ALL_TAC] THEN
    SUBGOAL_THEN `closure((:real^1) DIFF IMAGE lift S) = (:real^1)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CLOSURE_COMPLEMENT; EMPTY_INTERIOR_FINITE; FINITE_IMAGE;
                   DIFF_EMPTY];
      ALL_TAC] THEN
    SUBGOAL_THEN `(lift o (chi:real^N->real)) continuous_on (:real^N)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `continuous_map (euclidean,euclideanreal) (chi:real^N->real)`
       THEN
      REWRITE_TAC[CONTINUOUS_MAP_EQ_LIFT; GSYM CONTINUOUS_MAP_EUCLIDEAN;
                  SUBTOPOLOGY_UNIV];
      ALL_TAC] THEN
    MP_TAC(INST [`(:real^1) DIFF IMAGE lift S`,`s:real^1->bool`] (ISPECL
     [`\t. lift(abs((chi:real^N->real)(x + drop t % e)))`;
      `\t. lift(abs(det((L:real^M^M) + drop t %% mat 1)))`]
      CONTINUOUS_AGREE_ON_CLOSURE)) THEN
    ASM_REWRITE_TAC[IN_UNIV; IN_DIFF; IN_IMAGE_LIFT_DROP] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_LIFT_ABS THEN
        SUBGOAL_THEN `(\t. lift((chi:real^N->real)(x + drop t % e))) =
                      (lift o chi) o (\t:real^1. x + drop t % e)` SUBST1_TAC
                        THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST]
           THEN
          MATCH_MP_TAC CONTINUOUS_ON_VMUL THEN
          REWRITE_TAC[o_DEF; LIFT_DROP; CONTINUOUS_ON_ID];
          MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^N)` THEN
          ASM_REWRITE_TAC[SUBSET_UNIV]];
        MATCH_MP_TAC CONTINUOUS_ON_LIFT_ABS THEN
        MATCH_MP_TAC CONTINUOUS_ON_LIFT_DET THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[MATRIX_ADD_COMPONENT; MATRIX_CMUL_COMPONENT; LIFT_ADD;
                    LIFT_CMUL] THEN
        MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST]
          THEN
        MATCH_MP_TAC CONTINUOUS_ON_VMUL THEN
        REWRITE_TAC[o_DEF; LIFT_DROP; CONTINUOUS_ON_ID];
        X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN AP_TERM_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `vec 0:real^1`) THEN
      REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID;
                  MATRIX_CMUL_LZERO; MATRIX_ADD_RID; LIFT_EQ] THEN
      EXPAND_TAC "L" THEN REWRITE_TAC[]]) in
  let unit_chi = prove
   (`!(mul:real^N->real^N->real^N) e (l:real^M->real^N) (l':real^N->real^M)
      (chi:real^N->real) x.
       bilinear mul /\ (!x y z. mul x (mul y z) = mul (mul x y) z) /\
       (!x. mul e x = x /\ mul x e = x) /\
       linear l /\ (!x y. l x = l y ==> x = y) /\
       linear l' /\ (!x. l'(l x) = x) /\ e IN IMAGE l (:real^M) /\
       (!x y. x IN IMAGE l (:real^M) /\ y IN IMAGE l (:real^M)
              ==> mul x y IN IMAGE l (:real^M)) /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
              ==> h IN IMAGE l (:real^M)) /\
       (!x y. chi(mul x y) = chi x * chi y) /\ chi e = &1 /\
       continuous_map (euclidean,euclideanreal) chi /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
             ==> ?P:real^M^M. (!c. mul g (l c) = l(P ** c)) /\
                              abs(det P) = abs(chi g)) /\
       x IN IMAGE l (:real^M)
       ==> ((?h. mul x h = e /\ mul h x = e) <=> ~(chi x = &0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `h:real^N` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:real^N`; `h:real^N`] o
        check (fun th -> can (term_match [] `!x y. (chi:real^N->real)(mul x y) =
          chi x * chi y`) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
      DISCH_TAC THEN
      MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
        `l:real^M->real^N`; `l':real^N->real^M`; `x:real^N`] unit_det) THEN
      MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
        `l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`; `x:real^N`]
        abs_chi_det) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `~((chi:real^N->real) x = &0)` THEN
      ONCE_REWRITE_TAC[GSYM REAL_ABS_ZERO] THEN ASM_REWRITE_TAC[]]) in
  let units_open_in = prove
   (`!(mul:real^N->real^N->real^N) e (l:real^M->real^N) (l':real^N->real^M)
      (chi:real^N->real).
       bilinear mul /\ (!x y z. mul x (mul y z) = mul (mul x y) z) /\
       (!x. mul e x = x /\ mul x e = x) /\
       linear l /\ (!x y. l x = l y ==> x = y) /\
       linear l' /\ (!x. l'(l x) = x) /\ e IN IMAGE l (:real^M) /\
       (!x y. x IN IMAGE l (:real^M) /\ y IN IMAGE l (:real^M)
              ==> mul x y IN IMAGE l (:real^M)) /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
              ==> h IN IMAGE l (:real^M)) /\
       (!x y. chi(mul x y) = chi x * chi y) /\ chi e = &1 /\
       continuous_map (euclidean,euclideanreal) chi /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
             ==> ?P:real^M^M. (!c. mul g (l c) = l(P ** c)) /\
                              abs(det P) = abs(chi g))
       ==> open_in (subtopology euclidean (IMAGE l (:real^M)))
            {x | x IN IMAGE l (:real^M) /\ ?h. mul x h = e /\ mul h x = e}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{x | x IN IMAGE (l:real^M->real^N) (:real^M) /\
           ?h. (mul:real^N->real^N->real^N) x h = e /\ mul h x = e} =
      IMAGE l (:real^M) INTER
      {x | x IN (:real^N) /\ (lift o (chi:real^N->real)) x IN
           (:real^1) DIFF {vec 0}}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_UNIV; IN_DIFF; IN_SING;
                  o_THM; GSYM LIFT_NUM; LIFT_EQ] THEN
      X_GEN_TAC `y:real^N` THEN ASM_CASES_TAC `(y:real^N) IN IMAGE l (:real^M)`
        THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC unit_chi THEN
      MAP_EVERY EXISTS_TAC [`l:real^M->real^N`; `l':real^N->real^M`] THEN
        ASM_REWRITE_TAC[];
      MATCH_MP_TAC OPEN_IN_OPEN_INTER THEN
      MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
      SIMP_TAC[OPEN_UNIV; OPEN_DIFF; CLOSED_SING] THEN
      UNDISCH_TAC `continuous_map (euclidean,euclideanreal) (chi:real^N->real)`
        THEN
      REWRITE_TAC[CONTINUOUS_MAP_EQ_LIFT; GSYM CONTINUOUS_MAP_EUCLIDEAN;
                  SUBTOPOLOGY_UNIV; ETA_AX]]) in
  let units_locally_compact = prove
   (`!(mul:real^N->real^N->real^N) e (l:real^M->real^N) (l':real^N->real^M)
      (chi:real^N->real).
       bilinear mul /\ (!x y z. mul x (mul y z) = mul (mul x y) z) /\
       (!x. mul e x = x /\ mul x e = x) /\
       linear l /\ (!x y. l x = l y ==> x = y) /\
       linear l' /\ (!x. l'(l x) = x) /\ e IN IMAGE l (:real^M) /\
       (!x y. x IN IMAGE l (:real^M) /\ y IN IMAGE l (:real^M)
              ==> mul x y IN IMAGE l (:real^M)) /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
              ==> h IN IMAGE l (:real^M)) /\
       (!x y. chi(mul x y) = chi x * chi y) /\ chi e = &1 /\
       continuous_map (euclidean,euclideanreal) chi /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
             ==> ?P:real^M^M. (!c. mul g (l c) = l(P ** c)) /\
                              abs(det P) = abs(chi g))
       ==> locally_compact_space
            (subtopology euclidean
              {x | x IN IMAGE l (:real^M) /\ ?h. mul x h = e /\ mul h x = e}) /\
           hausdorff_space
            (subtopology euclidean
              {x | x IN IMAGE l (:real^M) /\ ?h. mul x h = e /\ mul h x = e})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SIMP_TAC[HAUSDORFF_SPACE_SUBTOPOLOGY; HAUSDORFF_SPACE_EUCLIDEAN] THEN
    REWRITE_TAC[LOCALLY_COMPACT_SPACE_SUBTOPOLOGY_EUCLIDEAN] THEN
    MATCH_MP_TAC LOCALLY_OPEN_SUBSET THEN
    EXISTS_TAC `IMAGE (l:real^M->real^N) (:real^M)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CLOSED_IMP_LOCALLY_COMPACT THEN
      MATCH_MP_TAC CLOSED_SUBSPACE THEN
      ASM_SIMP_TAC[SUBSPACE_LINEAR_IMAGE; SUBSPACE_UNIV];
      MATCH_MP_TAC units_open_in THEN
      MAP_EVERY EXISTS_TAC [`l':real^N->real^M`; `chi:real^N->real`] THEN
      ASM_REWRITE_TAC[]]) in
  let bilinear_continuous_map = prove
   (`!(mul:real^N->real^N->real^N).
       bilinear mul
       ==> continuous_map (prod_topology euclidean euclidean,euclidean)
                          (\z. mul (FST z) (SND z))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!x y. (mul:real^N->real^N->real^N) x y =
            vsum(1..dimindex(:N)) (\i. x$i % mul (basis i) y)`
    (fun th -> ONCE_REWRITE_TAC[th]) THENL
     [REPEAT GEN_TAC THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM BASIS_EXPANSION] THEN
      ASM_SIMP_TAC[BILINEAR_LSUM; FINITE_NUMSEG; BILINEAR_LMUL];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
      REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST];
      GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclidean:(real^N)topology` THEN
      REWRITE_TAC[CONTINUOUS_MAP_SND; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      FIRST_ASSUM(MP_TAC o SPEC `basis i:real^N` o CONJUNCT1 o
        GEN_REWRITE_RULE I [bilinear]) THEN
      REWRITE_TAC[ETA_AX]]) in
  let unit_inv_formula = prove
   (`!(mul:real^N->real^N->real^N) e (l:real^M->real^N) (l':real^N->real^M) g h.
       bilinear mul /\ (!x y z. mul x (mul y z) = mul (mul x y) z) /\
       (!x. mul e x = x /\ mul x e = x) /\
       linear l /\ (!x y. l x = l y ==> x = y) /\
       linear l' /\ (!x. l'(l x) = x) /\ e IN IMAGE l (:real^M) /\
       (!x y. x IN IMAGE l (:real^M) /\ y IN IMAGE l (:real^M)
              ==> mul x y IN IMAGE l (:real^M)) /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
              ==> h IN IMAGE l (:real^M)) /\
       g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
       ==> (@h. mul g h = e /\ mul h g = e) =
           l(matrix_inv(matrix(\c. l'(mul g (l c)))) ** l' e)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `~(det(matrix(\c. (l':real^N->real^M)
           ((mul:real^N->real^N->real^N) g ((l:real^M->real^N) c)))) = &0)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
        `l:real^M->real^N`; `l':real^N->real^M`; `g:real^N`] unit_det) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(mul:real^N->real^N->real^N) g
       ((l:real^M->real^N)(matrix_inv(matrix(\c. (l':real^N->real^M)
          (mul g (l c)))) ** l' e)) = e`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `l:real^M->real^N`;
        `l':real^N->real^M`; `g:real^N`;
        `matrix_inv(matrix(\c. (l':real^N->real^M)
           ((mul:real^N->real^N->real^N) g ((l:real^M->real^N) c)))) **
         (l':real^N->real^M) e`] lmul_matrix) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[MATRIX_VECTOR_MUL_ASSOC; MATRIX_INV; INVERTIBLE_DET_NZ;
                   MATRIX_VECTOR_MUL_LID] THEN
      ASM_SMT_TAC[IN_IMAGE; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u w. (mul:real^N->real^N->real^N) u g = e /\ mul g w = e ==> u = w`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`u:real^N`; `g:real^N`; `w:real^N`] (ASSUME
       `!x y z. (mul:real^N->real^N->real^N) x (mul y z) = mul (mul x y) z`))
      THEN
      REWRITE_TAC[ASSUME `(mul:real^N->real^N->real^N) u g = e`;
                  ASSUME `(mul:real^N->real^N->real^N) g w = e`;
                  ASSUME `!x. (mul:real^N->real^N->real^N) e x = x /\
                              mul x e = x`];
      ALL_TAC] THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[] THEN
    X_GEN_TAC `k:real^N` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]]) in
  let inv_continuous_on = prove
   (`!(mul:real^N->real^N->real^N) (l:real^M->real^N) (l':real^N->real^M)
      v s.
       bilinear mul /\ linear l /\ linear l' /\
       (!g. g IN s ==> ~(det(matrix(\c. l'(mul g (l c)))) = &0))
       ==> (\g. l(matrix_inv(matrix(\c. l'(mul g (l c)))) ** v))
           continuous_on s`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\g. (l:real^M->real^N)(matrix_inv(matrix(\c. (l':real^N->real^M)
             ((mul:real^N->real^N->real^N) g (l c)))) ** v)) =
      l o (\g. matrix_inv(matrix(\c. l'(mul g (l c)))) ** v)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON]
      THEN
    REWRITE_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; CONTINUOUS_WITHIN] THEN
    X_GEN_TAC `g0:real^N` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`at (g0:real^N) within s`;
      `\a. matrix(\c. (l':real^N->real^M)
             ((mul:real^N->real^N->real^N) a ((l:real^M->real^N) c)))`;
      `matrix(\c. (l':real^N->real^M)
         ((mul:real^N->real^N->real^N) g0 ((l:real^M->real^N) c)))`]
      LIM_MATRIX_INV) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `x:real^M`;
      DISCH_THEN(MP_TAC o SPEC `v:real^M`) THEN REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `!a. matrix(\c. (l':real^N->real^M)
            ((mul:real^N->real^N->real^N) a ((l:real^M->real^N) c))) ** x =
          l'(mul a (l x))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `linear(\c. (l':real^N->real^M)
                      ((mul:real^N->real^N->real^N) a ((l:real^M->real^N) c)))`
      ASSUME_TAC THENL
       [SUBGOAL_THEN `(\c. (l':real^N->real^M)
                      ((mul:real^N->real^N->real^N) a ((l:real^M->real^N) c))) =
                      (l' o (\y. mul a y)) o l` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        REPEAT(MATCH_MP_TAC LINEAR_COMPOSE THEN CONJ_TAC) THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[bilinear];
        ASM_SIMP_TAC[MATRIX_WORKS]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\a. (l':real^N->real^M)((mul:real^N->real^N->real^N) a
            ((l:real^M->real^N) x))) continuous (at g0 within s)`
    MP_TAC THENL
     [MATCH_MP_TAC LINEAR_CONTINUOUS_WITHIN THEN
      SUBGOAL_THEN `(\a. (l':real^N->real^M)((mul:real^N->real^N->real^N) a
                      ((l:real^M->real^N) x))) =
                    l' o (\a. mul a (l x))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC LINEAR_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o SPEC `(l:real^M->real^N) x` o CONJUNCT2 o
        GEN_REWRITE_RULE I [bilinear]);
      REWRITE_TAC[CONTINUOUS_WITHIN]]) in
  let units_topological_group = prove
   (`!(mul:real^N->real^N->real^N) e (l:real^M->real^N) (l':real^N->real^M).
       bilinear mul /\ (!x y z. mul x (mul y z) = mul (mul x y) z) /\
       (!x. mul e x = x /\ mul x e = x) /\
       linear l /\ (!x y. l x = l y ==> x = y) /\
       linear l' /\ (!x. l'(l x) = x) /\ e IN IMAGE l (:real^M) /\
       (!x y. x IN IMAGE l (:real^M) /\ y IN IMAGE l (:real^M)
              ==> mul x y IN IMAGE l (:real^M)) /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
              ==> h IN IMAGE l (:real^M))
       ==> topological_group
            (group({g | g IN IMAGE l (:real^M) /\
                        ?h. mul g h = e /\ mul h g = e},
                   e,(\g. @h. mul g h = e /\ mul h g = e),mul))
            (subtopology euclidean
              {g | g IN IMAGE l (:real^M) /\ ?h. mul g h = e /\ mul h g = e})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
                   `IMAGE (l:real^M->real^N) (:real^M)`] units_group) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[topological_group; TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM SUBTOPOLOGY_CROSS] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        ASM_SIMP_TAC[bilinear_continuous_map];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_PROD_TOPOLOGY;
                    TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; FORALL_PAIR_THM; IN_CROSS;
                    IN_ELIM_THM; FST; SND] THEN
        MAP_EVERY X_GEN_TAC [`x:real^N`; `y:real^N`] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `a:real^N`))
         (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `b:real^N`))) THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[];
          EXISTS_TAC `(mul:real^N->real^N->real^N) b a` THEN
          MATCH_MP_TAC unit_mul THEN ASM_REWRITE_TAC[]]];
      REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN2] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
        EXISTS_TAC
         `\g. (l:real^M->real^N)(matrix_inv(matrix(\c. (l':real^N->real^M)
                ((mul:real^N->real^N->real^N) g (l c)))) ** l' e)` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `g:real^N` THEN
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `h:real^N`)) THEN
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC unit_inv_formula THEN
          EXISTS_TAC `h:real^N` THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC inv_continuous_on THEN
          ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `g:real^N` THEN
          STRIP_TAC THEN
          MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
            `l:real^M->real^N`; `l':real^N->real^M`; `g:real^N`]
            unit_det) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
          ASM_SMT_TAC[]];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `g:real^N` THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `(mul:real^N->real^N->real^N) g (@h. mul g h = e /\ mul h g = e) = e /\
          mul (@h. mul g h = e /\ mul h g = e) g = e`
        STRIP_ASSUME_TAC THENL
         [CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[]; ALL_TAC] THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[];
          EXISTS_TAC `g:real^N` THEN ASM_REWRITE_TAC[]]]]) in
  let pushforward_id_restrict = prove
   (`!(nu:A measure_space) u.
       u IN measure_sets nu /\
       (!s. (s INTER u IN measure_sets nu <=> s IN measure_sets nu) /\
            (s INTER u IN measure_finite nu <=> s IN measure_finite nu) /\
            measure_value nu (s INTER u) = measure_value nu s)
       ==> pushforward_measure (\x. x) (:A) (restrict_measure nu u) = nu`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
    MP_TAC(ISPECL [`\x:A. x`; `(:A)`; `restrict_measure (nu:A measure_space) u`]
      PUSHFORWARD_MEASURE) THEN
    REWRITE_TAC[IN_UNIV] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
    REWRITE_TAC[SUBSET_UNIV; IN_ELIM_THM; INTER_SUBSET;
                SET_RULE `!u t. {x:A | x IN u /\ x IN t} = t INTER u`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ETA_AX; SET_RULE `!s:(A->bool)->bool. {x | x IN s} = s`]) in
  let nonzero_open = prove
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
      SIMP_TAC[OPEN_UNIV; OPEN_DIFF; CLOSED_SING] THEN REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON] THEN
      UNDISCH_TAC `continuous_map (euclidean,euclideanreal) (chi:real^N->real)`
        THEN
      REWRITE_TAC[CONTINUOUS_MAP_EQ_LIFT; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN]
        THEN
      MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]]) in
  let density_measurable = prove
   (`!(l:real^M->real^N) (chi:real^N->real).
       linear l /\ continuous_map (euclidean,euclideanreal) chi
       ==> measure_measurable (pushforward_measure l (:real^N) lebesgue_measure)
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
     [REWRITE_TAC[FUN_EQ_THM; o_THM; IN_ELIM_THM] THEN X_GEN_TAC `c:real^M` THEN
      ASM_CASES_TAC `(chi:real^N->real)((l:real^M->real^N) c) = &0` THEN
      ASM_REWRITE_TAC[REAL_ABS_0; REAL_INV_0; LIFT_NUM];
      ALL_TAC] THEN
    REWRITE_TAC[MEASURABLE_ON_UNIV] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    ASM_SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; nonzero_open] THEN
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
      REWRITE_TAC[CONTINUOUS_MAP_EQ_LIFT; CONTINUOUS_MAP_EUCLIDEAN; o_DEF]]) in
  let nu_components = prove
   (`!(l:real^M->real^N) (chi:real^N->real).
       linear l /\ continuous_map (euclidean,euclideanreal) chi
       ==> (!s. s IN measure_sets
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x)))) <=>
                lebesgue_measurable {c | l c IN s /\ ~(chi(l c) = &0)}) /\
           (!s. s IN measure_finite
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x)))) <=>
                lebesgue_measurable {c | l c IN s /\ ~(chi(l c) = &0)} /\
                (\c. if l c IN s then lift(inv(abs(chi(l c)))) else vec 0)
                absolutely_integrable_on (:real^M)) /\
           (!s. measure_value
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x)))) s =
                if s IN measure_finite
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x))))
                then drop(integral (:real^M)
                      (\c. if l c IN s then lift(inv(abs(chi(l c)))) else vec
                        0))
                else &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier(pushforward_measure (l:real^M->real^N) (:real^N)
                       lebesgue_measure) = (:real^N) /\
      (!t. t IN measure_sets(pushforward_measure l (:real^N) lebesgue_measure)
           <=> lebesgue_measurable {c | l c IN t})`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:real^M->real^N`; `(:real^N)`;
        `lebesgue_measure:(real^M)measure_space`] PUSHFORWARD_MEASURE) THEN
      REWRITE_TAC[IN_UNIV] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_UNIV; LEBESGUE_MEASURE_CARRIER;
                      IN_UNIV; LEBESGUE_MEASURE_SETS];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`pushforward_measure (l:real^M->real^N) (:real^N) lebesgue_measure`;
      `\x:real^N. inv(abs((chi:real^N->real) x))`] DENSITY_MEASURE) THEN
    ASM_SIMP_TAC[density_measurable; REAL_LE_INV_EQ; REAL_ABS_POS] THEN
    REWRITE_TAC[IN_UNIV; SUBSET_UNIV; REAL_LT_INV_EQ; GSYM REAL_ABS_NZ] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!s. lebesgue_measurable {c | (l:real^M->real^N) c IN s /\
                                   ~((chi:real^N->real)(l c) = &0)}
          ==> (measure_real_integrable
                (restrict_measure
                  (pushforward_measure l (:real^N) lebesgue_measure)
                  (s INTER {x | ~(chi x = &0)})) (\x. inv(abs(chi x))) <=>
               (\c. if l c IN s then lift(inv(abs(chi(l c)))) else vec 0)
               absolutely_integrable_on (:real^M)) /\
              (measure_real_integrable
                (restrict_measure
                  (pushforward_measure l (:real^N) lebesgue_measure)
                  (s INTER {x | ~(chi x = &0)})) (\x. inv(abs(chi x)))
               ==> measure_real_integral
                    (restrict_measure
                      (pushforward_measure l (:real^N) lebesgue_measure)
                      (s INTER {x | ~(chi x = &0)})) (\x. inv(abs(chi x))) =
                   drop(integral (:real^M)
                    (\c. if l c IN s then lift(inv(abs(chi(l c)))) else vec
                      0)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `s:real^N->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `s INTER {x | ~((chi:real^N->real) x = &0)} IN
        measure_sets(pushforward_measure (l:real^M->real^N) (:real^N)
                      lebesgue_measure)`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM]; ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
      MP_TAC(ISPECL [`l:real^M->real^N`; `(:real^N)`;
        `lebesgue_measure:(real^M)measure_space`;
        `\x. if x IN s INTER {x | ~((chi:real^N->real) x = &0)}
             then inv(abs(chi x)) else &0`] MEASURE_REAL_INTEGRAL_PUSHFORWARD)
               THEN
      REWRITE_TAC[IN_UNIV] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `lift o ((\x. if x IN s INTER {x | ~((chi:real^N->real) x = &0)}
                    then inv(abs(chi x)) else &0) o (l:real^M->real^N)) =
        (\c. if l c IN s then lift(inv(abs(chi(l c)))) else vec 0)`
      ASSUME_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; IN_INTER; IN_ELIM_THM] THEN
        X_GEN_TAC `c:real^M` THEN
        ASM_CASES_TAC `(chi:real^N->real)((l:real^M->real^N) c) = &0` THEN
        ASM_CASES_TAC `(l:real^M->real^N) c IN s` THEN
        ASM_REWRITE_TAC[REAL_ABS_0; REAL_INV_0; LIFT_NUM; COND_ID];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_LEBESGUE] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LEBESGUE;
                   MEASURE_REAL_INTEGRABLE_LEBESGUE];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `s:real^N->bool` THEN
    TRY COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]) in
  let nu_units = prove
   (`!(mul:real^N->real^N->real^N) e (l:real^M->real^N) (l':real^N->real^M)
      (chi:real^N->real).
       bilinear mul /\ (!x y z. mul x (mul y z) = mul (mul x y) z) /\
       (!x. mul e x = x /\ mul x e = x) /\
       linear l /\ (!x y. l x = l y ==> x = y) /\
       linear l' /\ (!x. l'(l x) = x) /\ e IN IMAGE l (:real^M) /\
       (!x y. x IN IMAGE l (:real^M) /\ y IN IMAGE l (:real^M)
              ==> mul x y IN IMAGE l (:real^M)) /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
              ==> h IN IMAGE l (:real^M)) /\
       (!x y. chi(mul x y) = chi x * chi y) /\ chi e = &1 /\
       continuous_map (euclidean,euclideanreal) chi /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
             ==> ?P:real^M^M. (!c. mul g (l c) = l(P ** c)) /\
                              abs(det P) = abs(chi g))
       ==> {x | x IN IMAGE l (:real^M) /\ ?h. mul x h = e /\ mul h x = e} IN
           measure_sets(density_measure
             (pushforward_measure l (:real^N) lebesgue_measure)
             (\x. inv(abs(chi x)))) /\
           (!s. (s INTER {x | x IN IMAGE l (:real^M) /\
                              ?h. mul x h = e /\ mul h x = e} IN
                 measure_sets(density_measure
                   (pushforward_measure l (:real^N) lebesgue_measure)
                   (\x. inv(abs(chi x)))) <=>
                 s IN measure_sets(density_measure
                   (pushforward_measure l (:real^N) lebesgue_measure)
                   (\x. inv(abs(chi x))))) /\
                (s INTER {x | x IN IMAGE l (:real^M) /\
                              ?h. mul x h = e /\ mul h x = e} IN
                 measure_finite(density_measure
                   (pushforward_measure l (:real^N) lebesgue_measure)
                   (\x. inv(abs(chi x)))) <=>
                 s IN measure_finite(density_measure
                   (pushforward_measure l (:real^N) lebesgue_measure)
                   (\x. inv(abs(chi x))))) /\
                measure_value(density_measure
                   (pushforward_measure l (:real^N) lebesgue_measure)
                   (\x. inv(abs(chi x))))
                 (s INTER {x | x IN IMAGE l (:real^M) /\
                              ?h. mul x h = e /\ mul h x = e}) =
                measure_value(density_measure
                   (pushforward_measure l (:real^N) lebesgue_measure)
                   (\x. inv(abs(chi x)))) s)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c. (l:real^M->real^N) c IN
          {x | x IN IMAGE l (:real^M) /\
               ?h. (mul:real^N->real^N->real^N) x h = e /\ mul h x = e} <=>
          ~((chi:real^N->real)(l c) = &0)`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `(l:real^M->real^N) c IN IMAGE l (:real^M)`
        (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
       [SIMP_TAC[FUN_IN_IMAGE; IN_UNIV]; ALL_TAC] THEN
      MATCH_MP_TAC unit_chi THEN
      MAP_EVERY EXISTS_TAC [`l:real^M->real^N`; `l':real^N->real^M`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s c. (if (l:real^M->real^N) c IN s /\ ~((chi:real^N->real)(l c) = &0)
             then lift(inv(abs(chi(l c)))) else vec 0) =
            (if l c IN s then lift(inv(abs(chi(l c)))) else vec 0)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      ASM_CASES_TAC `(chi:real^N->real)((l:real^M->real^N) c) = &0` THEN
      ASM_REWRITE_TAC[REAL_ABS_0; REAL_INV_0; LIFT_NUM; COND_ID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `chi:real^N->real`] nu_components)
      THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_INTER; GSYM CONJ_ASSOC] THEN
    ASM_SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; nonzero_open]) in
  let nu_not_null = prove
   (`!(mul:real^N->real^N->real^N) e (l:real^M->real^N) (l':real^N->real^M)
      (chi:real^N->real).
       bilinear mul /\ (!x y z. mul x (mul y z) = mul (mul x y) z) /\
       (!x. mul e x = x /\ mul x e = x) /\
       linear l /\ (!x y. l x = l y ==> x = y) /\
       linear l' /\ (!x. l'(l x) = x) /\ e IN IMAGE l (:real^M) /\
       (!x y. x IN IMAGE l (:real^M) /\ y IN IMAGE l (:real^M)
              ==> mul x y IN IMAGE l (:real^M)) /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
              ==> h IN IMAGE l (:real^M)) /\
       (!x y. chi(mul x y) = chi x * chi y) /\ chi e = &1 /\
       continuous_map (euclidean,euclideanreal) chi /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
             ==> ?P:real^M^M. (!c. mul g (l c) = l(P ** c)) /\
                              abs(det P) = abs(chi g))
       ==> ~measure_null
             (density_measure (pushforward_measure l (:real^N) lebesgue_measure)
               (\x. inv(abs(chi x))))
             {x | x IN IMAGE l (:real^M) /\ ?h. mul x h = e /\ mul h x = e}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c. (l:real^M->real^N) c IN
          {x | x IN IMAGE l (:real^M) /\
               ?h. (mul:real^N->real^N->real^N) x h = e /\ mul h x = e} <=>
          ~((chi:real^N->real)(l c) = &0)`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `(l:real^M->real^N) c IN IMAGE l (:real^M)`
        (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
       [SIMP_TAC[FUN_IN_IMAGE; IN_UNIV]; ALL_TAC] THEN
      MATCH_MP_TAC unit_chi THEN
      MAP_EVERY EXISTS_TAC [`l:real^M->real^N`; `l':real^N->real^M`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `chi:real^N->real`] nu_components)
      THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[measure_null] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `f = \c. if ~((chi:real^N->real)((l:real^M->real^N) c) = &0)
                        then lift(inv(abs(chi(l c)))) else vec 0` THEN
    SUBGOAL_THEN `((f:real^M->real^1) has_integral vec 0) (:real^M)` MP_TAC
      THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
      DISCH_THEN(MP_TAC o MATCH_MP INTEGRABLE_INTEGRAL) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[GSYM DROP_EQ; DROP_VEC] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:real^M->real^1`; `(:real^M)`] HAS_INTEGRAL_NEGLIGIBLE_EQ)
      THEN
    ANTS_TAC THENL
     [SIMP_TAC[DIMINDEX_1; ARITH_RULE `1 <= i /\ i <= 1 <=> i = 1`] THEN
      REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      EXPAND_TAC "f" THEN COND_CASES_TAC THEN
      REWRITE_TAC[GSYM drop; LIFT_DROP; DROP_VEC; REAL_LE_REFL; REAL_LE_INV_EQ;
                  REAL_ABS_POS];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN (:real^M) /\ ~((f:real^M->real^1) x = vec 0)} =
      {c | ~((chi:real^N->real)((l:real^M->real^N) c) = &0)}`
    SUBST1_TAC THENL
     [EXPAND_TAC "f" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV] THEN
      X_GEN_TAC `c:real^M` THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP; DROP_VEC; REAL_INV_EQ_0;
                      REAL_ABS_ZERO];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CLAUSES] THEN MATCH_MP_TAC OPEN_NOT_NEGLIGIBLE THEN
    ASM_SIMP_TAC[nonzero_open] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `(l':real^N->real^M) e` THEN
    SUBGOAL_THEN `(l:real^M->real^N)((l':real^N->real^M) e) = e`
      SUBST1_TAC THENL [ASM_SMT_TAC[IN_IMAGE; IN_UNIV]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC) in
  let nu_linear_pullback = prove
   (`!(l:real^M->real^N) (chi:real^N->real) (P:real^M^M) s t.
       linear l /\ continuous_map (euclidean,euclideanreal) chi /\
       ~(det P = &0) /\
       (!c. l c IN s <=> l(P ** c) IN t) /\
       (!c. l c IN s
            ==> ~(chi(l c) = &0) /\
                abs(chi(l(P ** c))) = abs(det P) * abs(chi(l c))) /\
       (!c. l c IN t ==> ~(chi(l c) = &0))
       ==> (s IN measure_sets
              (density_measure
                (pushforward_measure l (:real^N) lebesgue_measure)
                (\x. inv(abs(chi x)))) <=>
            t IN measure_sets
              (density_measure
                (pushforward_measure l (:real^N) lebesgue_measure)
                (\x. inv(abs(chi x))))) /\
           (s IN measure_finite
              (density_measure
                (pushforward_measure l (:real^N) lebesgue_measure)
                (\x. inv(abs(chi x)))) <=>
            t IN measure_finite
              (density_measure
                (pushforward_measure l (:real^N) lebesgue_measure)
                (\x. inv(abs(chi x))))) /\
           measure_value
              (density_measure
                (pushforward_measure l (:real^N) lebesgue_measure)
                (\x. inv(abs(chi x)))) s =
           measure_value
              (density_measure
                (pushforward_measure l (:real^N) lebesgue_measure)
                (\x. inv(abs(chi x)))) t`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `chi:real^N->real`]
      nu_components) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `!x y:real^M. (P:real^M^M) ** x = P ** y ==> x = y`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o
        AP_TERM `\v:real^M. matrix_inv(P:real^M^M) ** v`) THEN
      ASM_SIMP_TAC[MATRIX_VECTOR_MUL_ASSOC; MATRIX_INV; INVERTIBLE_DET_NZ;
                   MATRIX_VECTOR_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `!y:real^M. (P:real^M^M) ** (matrix_inv P ** y) = y`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[MATRIX_VECTOR_MUL_ASSOC; MATRIX_INV; INVERTIBLE_DET_NZ;
                   MATRIX_VECTOR_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (\c:real^M. (P:real^M^M) ** c) (:real^M) = (:real^M)`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (\c:real^M. (P:real^M^M) ** c)
            {c | (l:real^M->real^N)(P ** c) IN t} = {c | l c IN t}`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{c | (l:real^M->real^N) c IN s /\ ~((chi:real^N->real)(l c) = &0)} =
      {c | l((P:real^M^M) ** c) IN t}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{c | (l:real^M->real^N) c IN t /\ ~((chi:real^N->real)(l c) = &0)} = {c
       | l c IN t}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\c. if (l:real^M->real^N) c IN s then lift(inv(abs(chi(l c):real)))
           else vec 0) =
      (\c. abs(det(P:real^M^M)) %
           (if l(P ** c) IN t then lift(inv(abs(chi(l(P ** c)))))
            else vec 0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `c:real^M` THEN
      ASM_CASES_TAC `(l:real^M->real^N)((P:real^M^M) ** c) IN t` THEN
      ASM_REWRITE_TAC[VECTOR_MUL_RZERO] THEN
      SUBGOAL_THEN
       `abs(chi((l:real^M->real^N)((P:real^M^M) ** c))) =
        abs(det P) * abs(chi(l c))`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ; REAL_INV_MUL; REAL_MUL_ASSOC] THEN
      ASM_SIMP_TAC[REAL_MUL_RINV; REAL_ABS_ZERO; REAL_MUL_LID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\c:real^M. (P:real^M^M) ** c`;
                   `{c | (l:real^M->real^N)((P:real^M^M) ** c) IN t}`]
      LEBESGUE_MEASURABLE_LINEAR_IMAGE_EQ) THEN
    ASM_REWRITE_TAC[MATRIX_VECTOR_MUL_LINEAR] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\c. if (l:real^M->real^N) c IN t then lift(inv(abs(chi(l c):real)))
           else vec 0`;
      `\c:real^M. (P:real^M^M) ** c`; `(:real^M)`]
      ABSOLUTELY_INTEGRABLE_CHANGE_OF_VARIABLES_LINEAR) THEN
    MP_TAC(ISPECL
     [`\c. if (l:real^M->real^N) c IN t then lift(inv(abs(chi(l c):real)))
           else vec 0`;
      `\c:real^M. (P:real^M^M) ** c`; `(:real^M)`;
      `integral (:real^M)
        (\c. if (l:real^M->real^N) c IN t then lift(inv(abs(chi(l c):real)))
             else vec 0)`]
      HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_LINEAR) THEN
    ASM_REWRITE_TAC[MATRIX_VECTOR_MUL_LINEAR; MATRIX_OF_MATRIX_VECTOR_MUL] THEN
    ASM_CASES_TAC
     `(\c. if (l:real^M->real^N) c IN t then lift(inv(abs(chi(l c):real)))
           else vec 0) absolutely_integrable_on (:real^M)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]) in
  let tau_left_invariant = prove
   (`!(mul:real^N->real^N->real^N) e (l:real^M->real^N) (l':real^N->real^M)
      (chi:real^N->real).
       bilinear mul /\ (!x y z. mul x (mul y z) = mul (mul x y) z) /\
       (!x. mul e x = x /\ mul x e = x) /\
       linear l /\ (!x y. l x = l y ==> x = y) /\
       linear l' /\ (!x. l'(l x) = x) /\ e IN IMAGE l (:real^M) /\
       (!x y. x IN IMAGE l (:real^M) /\ y IN IMAGE l (:real^M)
              ==> mul x y IN IMAGE l (:real^M)) /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
              ==> h IN IMAGE l (:real^M)) /\
       (!x y. chi(mul x y) = chi x * chi y) /\ chi e = &1 /\
       continuous_map (euclidean,euclideanreal) chi /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
             ==> ?P:real^M^M. (!c. mul g (l c) = l(P ** c)) /\
                              abs(det P) = abs(chi g))
       ==> left_invariant_measure
            (group({g | g IN IMAGE l (:real^M) /\
                        ?h. mul g h = e /\ mul h g = e},
                   e,(\g. @h. mul g h = e /\ mul h g = e),mul))
            (restrict_measure
              (density_measure
                (pushforward_measure l (:real^N) lebesgue_measure)
                (\x. inv(abs(chi x))))
              {g | g IN IMAGE l (:real^M) /\ ?h. mul g h = e /\ mul h g = e})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
                   `IMAGE (l:real^M->real^N) (:real^M)`] units_group) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[left_invariant_measure] THEN
    MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
                   `l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      nu_units) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
                   `l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      unit_chi) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `U = {g | g IN IMAGE (l:real^M->real^N) (:real^M) /\
                         ?h. (mul:real^N->real^N->real^N) g h = e /\
                         mul h g = e}` THEN
    SUBGOAL_THEN
     `!x:real^N. x IN U
                 ==> x IN IMAGE l (:real^M) /\ ~((chi:real^N->real) x = &0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:real^N`
       THEN
      ASM_CASES_TAC `(x:real^N) IN IMAGE l (:real^M)` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:real^N. x IN IMAGE l (:real^M) /\ ~((chi:real^N->real) x = &0)
                 ==> x IN U`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:real^N`
       THEN
      ASM_CASES_TAC `(x:real^N) IN IMAGE l (:real^M)` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a:real^N.
        a IN U
        ==> ?P:real^M^M. (!c. mul a ((l:real^M->real^N) c) = l(P ** c)) /\
                         abs(det P) = abs(chi a)`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `h:real^N` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `nu = density_measure
                (pushforward_measure (l:real^M->real^N) (:real^N)
                  lebesgue_measure)
                (\x. inv(abs(chi x:real)))` THEN
    MP_TAC(ISPECL [`nu:(real^N)measure_space`; `U:real^N->bool`]
      RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:real^N` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`restrict_measure (nu:(real^N)measure_space) U`;
                   `(mul:real^N->real^N->real^N) a`; `U:real^N->bool`]
      PUSHFORWARD_MEASURE_EQ_SELF) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^N` THEN DISCH_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_ENTIRE; DE_MORGAN_THM];
      DISCH_THEN SUBST1_TAC] THEN
    X_GEN_TAC `t:real^N->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_RESTRICT] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:real^N` o
      check (is_exists o rand o snd o dest_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c. (l:real^M->real^N)((P:real^M^M) ** c) IN t ==> l c IN U`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:real^M` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(l:real^M->real^N)((P:real^M^M) ** c) IN U` ASSUME_TAC
      THENL
       [UNDISCH_TAC `(t:real^N->bool) SUBSET U` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `~((chi:real^N->real)((l:real^M->real^N)((P:real^M^M) ** c)) = &0)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o SPEC `c:real^M`) THEN
      ASM_REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. (chi:real^N->real)((l:real^M->real^N)((P:real^M^M) ** c)) =
          chi(a:real^N) * chi(l c)`
    ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_ASSUM(SUBST1_TAC o SYM o SPEC `c:real^M`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "nu" THEN
    MATCH_MP_TAC nu_linear_pullback THEN EXISTS_TAC `P:real^M^M` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~((chi:real^N->real) a = &0)` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ONCE_REWRITE_TAC[GSYM REAL_ABS_ZERO] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `c:real^M` THEN ASM_REWRITE_TAC[] THEN EQ_TAC THEN
      SIMP_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `c:real^M` THEN ASM_REWRITE_TAC[REAL_ABS_MUL] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `c:real^M` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(l:real^M->real^N) c IN U` ASSUME_TAC THENL
       [UNDISCH_TAC `(t:real^N->bool) SUBSET U` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]]) in
  let tau_right_invariant = prove
   (`!(mul:real^N->real^N->real^N) e (l:real^M->real^N) (l':real^N->real^M)
      (chi:real^N->real).
       bilinear mul /\ (!x y z. mul x (mul y z) = mul (mul x y) z) /\
       (!x. mul e x = x /\ mul x e = x) /\
       linear l /\ (!x y. l x = l y ==> x = y) /\
       linear l' /\ (!x. l'(l x) = x) /\ e IN IMAGE l (:real^M) /\
       (!x y. x IN IMAGE l (:real^M) /\ y IN IMAGE l (:real^M)
              ==> mul x y IN IMAGE l (:real^M)) /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
              ==> h IN IMAGE l (:real^M)) /\
       (!x y. chi(mul x y) = chi x * chi y) /\ chi e = &1 /\
       continuous_map (euclidean,euclideanreal) chi /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
             ==> ?P:real^M^M. (!c. mul g (l c) = l(P ** c)) /\
                              abs(det P) = abs(chi g)) /\
       (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
             ==> ?Q:real^M^M. (!c. mul (l c) g = l(Q ** c)) /\
                              abs(det Q) = abs(chi g))
       ==> right_invariant_measure
            (group({g | g IN IMAGE l (:real^M) /\
                        ?h. mul g h = e /\ mul h g = e},
                   e,(\g. @h. mul g h = e /\ mul h g = e),mul))
            (restrict_measure
              (density_measure
                (pushforward_measure l (:real^N) lebesgue_measure)
                (\x. inv(abs(chi x))))
              {g | g IN IMAGE l (:real^M) /\ ?h. mul g h = e /\ mul h g = e})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
                   `IMAGE (l:real^M->real^N) (:real^M)`] units_group) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[right_invariant_measure] THEN
    MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
                   `l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      nu_units) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
                   `l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      unit_chi) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `U = {g | g IN IMAGE (l:real^M->real^N) (:real^M) /\
                         ?h. (mul:real^N->real^N->real^N) g h = e /\
                         mul h g = e}` THEN
    SUBGOAL_THEN
     `!x:real^N. x IN U
                 ==> x IN IMAGE l (:real^M) /\ ~((chi:real^N->real) x = &0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:real^N`
       THEN
      ASM_CASES_TAC `(x:real^N) IN IMAGE l (:real^M)` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:real^N. x IN IMAGE l (:real^M) /\ ~((chi:real^N->real) x = &0)
                 ==> x IN U`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:real^N`
       THEN
      ASM_CASES_TAC `(x:real^N) IN IMAGE l (:real^M)` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a:real^N.
        a IN U
        ==> ?P:real^M^M. (!c. mul ((l:real^M->real^N) c) a = l(P ** c)) /\
                         abs(det P) = abs(chi a)`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `h:real^N` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `nu = density_measure
                (pushforward_measure (l:real^M->real^N) (:real^N)
                  lebesgue_measure)
                (\x. inv(abs(chi x:real)))` THEN
    MP_TAC(ISPECL [`nu:(real^N)measure_space`; `U:real^N->bool`]
      RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:real^N` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`restrict_measure (nu:(real^N)measure_space) U`;
                   `\x:real^N. (mul:real^N->real^N->real^N) x a`;
                   `U:real^N->bool`]
      PUSHFORWARD_MEASURE_EQ_SELF) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^N` THEN DISCH_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_ENTIRE; DE_MORGAN_THM];
      DISCH_THEN SUBST1_TAC] THEN
    X_GEN_TAC `t:real^N->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_RESTRICT] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:real^N` o
      check (is_exists o rand o snd o dest_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c. (l:real^M->real^N)((P:real^M^M) ** c) IN t ==> l c IN U`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:real^M` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(l:real^M->real^N)((P:real^M^M) ** c) IN U` ASSUME_TAC
      THENL
       [UNDISCH_TAC `(t:real^N->bool) SUBSET U` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `~((chi:real^N->real)((l:real^M->real^N)((P:real^M^M) ** c)) = &0)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o SPEC `c:real^M`) THEN
      ASM_REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. (chi:real^N->real)((l:real^M->real^N)((P:real^M^M) ** c)) =
          chi(a:real^N) * chi(l c)`
    ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_ASSUM(SUBST1_TAC o SYM o SPEC `c:real^M`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC REAL_MUL_SYM;
      ALL_TAC] THEN
    EXPAND_TAC "nu" THEN
    MATCH_MP_TAC nu_linear_pullback THEN EXISTS_TAC `P:real^M^M` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~((chi:real^N->real) a = &0)` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ONCE_REWRITE_TAC[GSYM REAL_ABS_ZERO] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `c:real^M` THEN ASM_REWRITE_TAC[] THEN EQ_TAC THEN
      SIMP_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `c:real^M` THEN ASM_REWRITE_TAC[REAL_ABS_MUL] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `c:real^M` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(l:real^M->real^N) c IN U` ASSUME_TAC THENL
       [UNDISCH_TAC `(t:real^N->bool) SUBSET U` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]]) in
  let tau_components = prove
   (`!(l:real^M->real^N) (l':real^N->real^M) (chi:real^N->real).
       linear l /\ linear l' /\ (!x. l'(l x) = x) /\
       continuous_map (euclidean,euclideanreal) chi
       ==> {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)} IN
           measure_sets(density_measure
             (pushforward_measure l (:real^N) lebesgue_measure)
             (\x. inv(abs(chi x)))) /\
           measure_carrier
            (restrict_measure
              (density_measure
                (pushforward_measure l (:real^N) lebesgue_measure)
                (\x. inv(abs(chi x))))
              {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) =
           {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)} /\
           (!s. s IN measure_sets
                  (restrict_measure
                    (density_measure
                      (pushforward_measure l (:real^N) lebesgue_measure)
                      (\x. inv(abs(chi x))))
                    {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) <=>
                s SUBSET {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)} /\
                lebesgue_measurable {c | l c IN s}) /\
           (!s. s IN measure_finite
                  (restrict_measure
                    (density_measure
                      (pushforward_measure l (:real^N) lebesgue_measure)
                      (\x. inv(abs(chi x))))
                    {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) <=>
                s SUBSET {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)} /\
                lebesgue_measurable {c | l c IN s} /\
                (\c. if l c IN s then lift(inv(abs(chi(l c)))) else vec 0)
                absolutely_integrable_on (:real^M)) /\
           (!s. measure_value
                  (restrict_measure
                    (density_measure
                      (pushforward_measure l (:real^N) lebesgue_measure)
                      (\x. inv(abs(chi x))))
                    {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) s =
                if s IN measure_finite
                  (restrict_measure
                    (density_measure
                      (pushforward_measure l (:real^N) lebesgue_measure)
                      (\x. inv(abs(chi x))))
                    {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)})
                then drop(integral (:real^M)
                      (\c. if l c IN s then lift(inv(abs(chi(l c)))) else vec
                        0))
                else &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `U = {x | x IN IMAGE (l:real^M->real^N) (:real^M) /\
                         ~((chi:real^N->real) x = &0)}` THEN
    ABBREV_TAC `nu = density_measure
       (pushforward_measure (l:real^M->real^N) (:real^N) lebesgue_measure)
       (\x. inv(abs((chi:real^N->real) x)))` THEN
    SUBGOAL_THEN
     `!c. (l:real^M->real^N) c IN U <=> ~((chi:real^N->real)(l c) = &0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN SIMP_TAC[IN_ELIM_THM; FUN_IN_IMAGE; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s SUBSET U
          ==> {c | (l:real^M->real^N) c IN s /\
                   ~((chi:real^N->real)(l c) = &0)} = {c | l c IN s}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `chi:real^N->real`]
      nu_components) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(U:real^N->bool) IN measure_sets nu` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; nonzero_open];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`nu:(real^N)measure_space`; `U:real^N->bool`]
      RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `s:real^N->bool` THEN
    ASM_CASES_TAC `(s:real^N->bool) SUBSET U` THEN ASM_SIMP_TAC[]) in
  let units_homeomorphic_maps = prove
   (`!(l:real^M->real^N) (l':real^N->real^M) (chi:real^N->real).
       linear l /\ linear l' /\ (!x. l'(l x) = x)
       ==> homeomorphic_maps
            (subtopology euclidean {c | ~(chi(l c) = &0)},
             subtopology euclidean
              {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)})
            (l,l')`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_EUCLIDEAN2;
                TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
    ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
    ASM_MESON_TAC[]) in
  let weight_compact_integrable = prove
   (`!(l:real^M->real^N) (chi:real^N->real) k.
       linear l /\ continuous_map (euclidean,euclideanreal) chi /\
       compact k /\ k SUBSET {c | ~(chi(l c) = &0)}
       ==> (\c. if c IN k then lift(inv(abs(chi(l c)))) else vec 0)
           absolutely_integrable_on (:real^M)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    SUBGOAL_THEN
     `(lift o inv o
       (\c. abs((chi:real^N->real)((l:real^M->real^N) c)))) continuous_on k`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_INV THEN CONJ_TAC THENL
       [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_ABS THEN
        SUBGOAL_THEN
         `(\c. lift((chi:real^N->real)((l:real^M->real^N) c))) =
          (lift o chi) o l`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
        ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON] THEN
        UNDISCH_TAC `continuous_map (euclidean,euclideanreal)
          (chi:real^N->real)`
          THEN
        REWRITE_TAC[CONTINUOUS_MAP_EQ_LIFT;
                    CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
        MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
        UNDISCH_TAC
         `k SUBSET {c | ~((chi:real^N->real)((l:real^M->real^N) c) = &0)}` THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; REAL_ABS_ZERO]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\c. lift(inv(abs((chi:real^N->real)((l:real^M->real^N) c))))) =
      lift o inv o (\c. abs(chi(l c)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`lift o inv o (\c. abs((chi:real^N->real)((l:real^M->real^N) c)))`;
      `k:real^M->bool`] COMPACT_CONTINUOUS_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED)
      THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC `(\c:real^M. lift B)` THEN
    ASM_SIMP_TAC[CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
                 LEBESGUE_MEASURABLE_COMPACT; INTEGRABLE_ON_CONST;
                 MEASURABLE_COMPACT; LIFT_DROP]) in
  let tau_borel_compact = prove
   (`!(l:real^M->real^N) (l':real^N->real^M) (chi:real^N->real).
       linear l /\ linear l' /\ (!x. l'(l x) = x) /\
       continuous_map (euclidean,euclideanreal) chi
       ==> (!s. borel_in (subtopology euclidean
                         {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) s
                ==> s IN measure_sets (restrict_measure
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x))))
                  {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)})) /\
           (!k. compact_in (subtopology euclidean
                         {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) k
                ==> k IN measure_finite (restrict_measure
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x))))
                  {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `U = {x | x IN IMAGE (l:real^M->real^N) (:real^M) /\
                         ~((chi:real^N->real) x = &0)}` THEN
    SUBGOAL_THEN
     `!c. (l:real^M->real^N) c IN U <=> ~((chi:real^N->real)(l c) = &0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN SIMP_TAC[IN_ELIM_THM; FUN_IN_IMAGE; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:real^N. x IN U ==> l((l':real^N->real^M) x) = x`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      units_homeomorphic_maps) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `chi:real^N->real`] nonzero_open) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      tau_components) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `mu = restrict_measure
       (density_measure
         (pushforward_measure (l:real^M->real^N) (:real^N) lebesgue_measure)
         (\x. inv(abs((chi:real^N->real) x)))) U` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:real^N->bool` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`subtopology euclidean
          {c | ~((chi:real^N->real)((l:real^M->real^N) c) = &0)}`;
        `subtopology euclidean (U:real^N->bool)`;
        `l:real^M->real^N`; `s:real^N->bool`]
        BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[homeomorphic_maps]; ALL_TAC] THEN
      SUBGOAL_THEN
       `{x | x IN topspace(subtopology euclidean
               {c | ~((chi:real^N->real)((l:real^M->real^N) c) = &0)}) /\
             l x IN s} = {c | l c IN s}`
      SUBST1_TAC THENL
       [REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; EXTENSION; IN_ELIM_THM] THEN
        ASM_SMT_TAC[SUBSET];
        ALL_TAC] THEN
      ASM_SIMP_TAC[BOREL_IN_SUBTOPOLOGY_EQ; BOREL_IN_EUCLIDEAN;
                   OPEN_IMP_BOREL] THEN
      SIMP_TAC[BOREL_IMP_LEBESGUE_MEASURABLE];
      X_GEN_TAC `k:real^N->bool` THEN
      REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; COMPACT_IN_EUCLIDEAN] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `!c. (l:real^M->real^N) c IN k <=> c IN IMAGE (l':real^N->real^M) k`
      ASSUME_TAC THENL
       [REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_REWRITE_TAC[SET_RULE `!s:real^M->bool. {x | x IN s} = s`] THEN
      ASM_SIMP_TAC[LEBESGUE_MEASURABLE_COMPACT; COMPACT_LINEAR_IMAGE] THEN
      MATCH_MP_TAC weight_compact_integrable THEN
      ASM_SIMP_TAC[COMPACT_LINEAR_IMAGE] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[SUBSET]]) in
  let tau_ae_borel = prove
   (`!(l:real^M->real^N) (l':real^N->real^M) (chi:real^N->real).
       linear l /\ linear l' /\ (!x. l'(l x) = x) /\
       continuous_map (euclidean,euclideanreal) chi
       ==> !s. s IN measure_sets (restrict_measure
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x))))
                  {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)})
               ==> ?t. borel_in (subtopology euclidean
                         {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) t /\
                       measure_null (restrict_measure
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x))))
                  {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)})
                  ((s DIFF t) UNION (t DIFF s))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `U = {x | x IN IMAGE (l:real^M->real^N) (:real^M) /\
                         ~((chi:real^N->real) x = &0)}` THEN
    SUBGOAL_THEN
     `!c. (l:real^M->real^N) c IN U <=> ~((chi:real^N->real)(l c) = &0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN SIMP_TAC[IN_ELIM_THM; FUN_IN_IMAGE; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:real^N. x IN U ==> l((l':real^N->real^M) x) = x`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      units_homeomorphic_maps) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `chi:real^N->real`] nonzero_open) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      tau_components) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `mu = restrict_measure
       (density_measure
         (pushforward_measure (l:real^M->real^N) (:real^N) lebesgue_measure)
         (\x. inv(abs((chi:real^N->real) x)))) U` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:real^N->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP LEBESGUE_MEASURABLE_ALMOST_FSIGMA) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:real^M->bool`; `n:real^M->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x y:real^M. (l:real^M->real^N) x = l y ==> x = y`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:real^M. x IN c ==> (l:real^M->real^N) x IN s`
    ASSUME_TAC THENL
     [UNDISCH_TAC `c UNION n = {x | (l:real^M->real^N) x IN s}` THEN
      REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:real^M. (l:real^M->real^N) x IN
                 (s DIFF IMAGE l c) UNION (IMAGE l c DIFF s) <=> x IN n`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:real^M` THEN REWRITE_TAC[IN_UNION; IN_DIFF; IN_IMAGE] THEN
      UNDISCH_TAC `c UNION n = {x | (l:real^M->real^N) x IN s}` THEN
      UNDISCH_TAC `DISJOINT (c:real^M->bool) n` THEN
      REWRITE_TAC[EXTENSION; DISJOINT; IN_UNION; IN_INTER; NOT_IN_EMPTY;
                  IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `IMAGE (l:real^M->real^N) c` THEN CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_IN_HOMEOMORPHIC_MAP_IMAGE THEN
      EXISTS_TAC `subtopology euclidean
          {c | ~((chi:real^N->real)((l:real^M->real^N) c) = &0)}` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[HOMEOMORPHIC_MAPS_MAP]; ALL_TAC] THEN
      ASM_SIMP_TAC[BOREL_IN_SUBTOPOLOGY_EQ; BOREL_IN_EUCLIDEAN; OPEN_IMP_BOREL;
                   FSIGMA_IMP_BOREL] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[measure_null] THEN
    ASM_REWRITE_TAC[SET_RULE `!s:real^M->bool. {x | x IN s} = s`] THEN
    SUBGOAL_THEN
     `integral (:real^M)
       (\x. if x IN n
            then lift(inv(abs((chi:real^N->real)((l:real^M->real^N) x))))
            else vec 0) = vec 0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INTEGRAL_UNIQUE THEN MATCH_MP_TAC HAS_INTEGRAL_NEGLIGIBLE
       THEN
      EXISTS_TAC `n:real^M->bool` THEN ASM_SIMP_TAC[IN_DIFF];
      ALL_TAC] THEN
    REWRITE_TAC[DROP_VEC; COND_ID] THEN
    ASM_SIMP_TAC[NEGLIGIBLE_IMP_LEBESGUE_MEASURABLE;
                 ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV;
                 ABSOLUTELY_INTEGRABLE_ON_NEGLIGIBLE] THEN
    UNDISCH_TAC `(s:real^N->bool) SUBSET U` THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_DIFF; IN_IMAGE] THEN ASM_SMT_TAC[]) in
  let tau_inner_open = prove
   (`!(l:real^M->real^N) (l':real^N->real^M) (chi:real^N->real).
       linear l /\ linear l' /\ (!x. l'(l x) = x) /\
       continuous_map (euclidean,euclideanreal) chi
       ==> !u b. open_in (subtopology euclidean
                            {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) u /\
                 (u IN measure_finite (restrict_measure
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x))))
                  {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)})
                  ==> b < measure_value (restrict_measure
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x))))
                  {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) u)
                 ==> ?k. compact_in (subtopology euclidean
                            {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) k /\
                         k SUBSET u /\ b < measure_value (restrict_measure
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x))))
                  {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `U = {x | x IN IMAGE (l:real^M->real^N) (:real^M) /\
                         ~((chi:real^N->real) x = &0)}` THEN
    SUBGOAL_THEN
     `!c. (l:real^M->real^N) c IN U <=> ~((chi:real^N->real)(l c) = &0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN SIMP_TAC[IN_ELIM_THM; FUN_IN_IMAGE; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:real^N. x IN U ==> l((l':real^N->real^M) x) = x`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      units_homeomorphic_maps) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `chi:real^N->real`] nonzero_open) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      tau_borel_compact) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `mu = restrict_measure
       (density_measure
         (pushforward_measure (l:real^M->real^N) (:real^N) lebesgue_measure)
         (\x. inv(abs((chi:real^N->real) x)))) U` THEN
    MAP_EVERY X_GEN_TAC [`u:real^N->bool`; `b:real`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN DISCH_TAC THEN
    SUBGOAL_THEN `open {c | (l:real^M->real^N) c IN u}` MP_TAC THENL
     [UNDISCH_TAC `open_in (subtopology euclidean U) (u:real^N->bool)` THEN
      REWRITE_TAC[OPEN_IN_OPEN] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:real^N->bool` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `{c | (l:real^M->real^N) c IN u} =
        {c | ~((chi:real^N->real)(l c) = &0)} INTER {c | l c IN t}`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER]; ALL_TAC] THEN
      MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
      ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP OPEN_UNION_COMPACT_SUBSETS) THEN
    DISCH_THEN(X_CHOOSE_THEN `f:num->real^M->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!n. compact_in (subtopology euclidean U)
            (IMAGE (l:real^M->real^N) (f(n:num))) /\
          IMAGE l (f(n:num)) SUBSET u`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; COMPACT_IN_EUCLIDEAN]
       THEN
      ASM_SIMP_TAC[COMPACT_LINEAR_IMAGE] THEN
      MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(x:real^M) IN {c | (l:real^M->real^N) c IN u}` MP_TAC
        THENL [ASM_SMT_TAC[SUBSET]; REWRITE_TAC[IN_ELIM_THM]];
        ASM_SMT_TAC[SUBSET_TRANS]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`mu:(real^N)measure_space`;
                   `\n. IMAGE (l:real^M->real^N) (f(n:num))`]
      MEASURE_INCREASING_UNIONS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[MEASURE_FINITE_IMP_SETS];
        GEN_TAC THEN MATCH_MP_TAC IMAGE_SUBSET THEN
        ASM_SMT_TAC[SUBSET_TRANS; INTERIOR_SUBSET; ADD1]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `UNIONS {IMAGE (l:real^M->real^N) (f(n:num)) | n IN (:num)} = u`
    SUBST1_TAC THENL
     [UNDISCH_TAC `UNIONS {f n | n IN (:num)} = {c | (l:real^M->real^N) c IN u}`
        THEN
      UNDISCH_TAC `(u:real^N->bool) SUBSET U` THEN
      UNDISCH_TAC `!x:real^N. x IN U ==> l((l':real^N->real^M) x) = x` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN
      REWRITE_TAC[EXTENSION; SIMPLE_IMAGE; UNIONS_IMAGE; IN_ELIM_THM; IN_UNIV;
                  IN_IMAGE; SUBSET] THEN
      REPEAT DISCH_TAC THEN X_GEN_TAC `y:real^N` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `n:num`
          (X_CHOOSE_THEN `x:real^M` STRIP_ASSUME_TAC)) THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN EXISTS_TAC `n:num` THEN
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        SUBGOAL_THEN `(l:real^M->real^N)((l':real^N->real^M) y) = y`
        ASSUME_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `?n. (l':real^N->real^M) y IN f(n:num)`
        (X_CHOOSE_TAC `n:num`) THENL
         [FIRST_X_ASSUM(MP_TAC o SPEC `(l':real^N->real^M) y`) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`n:num`; `(l':real^N->real^M) y`] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. IMAGE (l:real^M->real^N) (f(n:num)) IN measure_finite mu`
    ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(u:real^N->bool) IN measure_finite mu` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `b < measure_value mu (u:real^N->bool)` ASSUME_TAC THENL
       [UNDISCH_TAC `(u:real^N->bool) IN measure_finite mu
                     ==> b < measure_value mu u` THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `measure_value mu (u:real^N->bool) - b`) THEN
      ASM_REWRITE_TAC[REAL_SUB_LT] THEN
      DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
      REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
      EXISTS_TAC `IMAGE (l:real^M->real^N) (f(N:num))` THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[NOT_EXISTS_THM; NOT_FORALL_THM; REAL_NOT_LE] THEN
      DISCH_THEN(X_CHOOSE_TAC `n:num` o SPEC `b:real`) THEN
      EXISTS_TAC `IMAGE (l:real^M->real^N) (f(n:num))` THEN
      ASM_REWRITE_TAC[]]) in
  let weight_level_open = prove
   (`!(l:real^M->real^N) (chi:real^N->real) r.
       linear l /\ continuous_map (euclidean,euclideanreal) chi
       ==> open {c | r < abs(chi(l c))}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{c | r < abs((chi:real^N->real)((l:real^M->real^N) c))} =
      {c | c IN (:real^M) /\
           ((lift o chi) o l) c IN (:real^1) DIFF cball(vec 0,r)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV; IN_DIFF; IN_CBALL_0; o_THM;
                  NORM_LIFT; REAL_NOT_LE];
      MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
      SIMP_TAC[OPEN_UNIV; OPEN_DIFF; CLOSED_CBALL] THEN REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON] THEN
      UNDISCH_TAC `continuous_map (euclidean,euclideanreal) (chi:real^N->real)`
        THEN
      REWRITE_TAC[CONTINUOUS_MAP_EQ_LIFT; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN]
        THEN
      MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]]) in
  let open_in_units_preimage = prove
   (`!(l:real^M->real^N) (chi:real^N->real) u.
       linear l /\ continuous_map (euclidean,euclideanreal) chi /\
       open_in (subtopology euclidean
                  {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) u
       ==> open {c | l c IN u}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[OPEN_IN_OPEN] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `t:real^N->bool` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `{c | (l:real^M->real^N) c IN u} =
      {c | ~((chi:real^N->real)(l c) = &0)} INTER {c | l c IN t}`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; FUN_IN_IMAGE; IN_UNIV];
      ALL_TAC] THEN
    MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC THENL
     [MATCH_MP_TAC nonzero_open THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
      ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT]]) in
  let sums_half_bound = prove
   (`!(f:num->real) e.
       (!n. &0 <= f n /\ f n <= e / &4 * (&1 / &2) pow n)
       ==> ?l. (f real_sums l) (from 0) /\ l <= e / &2`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`0`; `&1 / &2`] REAL_SUMS_GP) THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `e / &4` o MATCH_MP REAL_SERIES_LMUL) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `real_summable (from 0) (f:num->real)` MP_TAC THENL
     [MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
      EXISTS_TAC `\k:num. e / &4 * (&1 / &2) pow k` THEN CONJ_TAC THENL
       [REWRITE_TAC[real_summable] THEN EXISTS_TAC `e / &4 * &2` THEN
        ASM_REWRITE_TAC[];
        EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_SUMS_INFSUM] THEN DISCH_TAC THEN
    EXISTS_TAC `real_infsum (from 0) (f:num->real)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= e / &4 * &2 ==> x <= e / &2`) THEN
    MATCH_MP_TAC REAL_SERIES_LE THEN
    MAP_EVERY EXISTS_TAC
     [`f:num->real`; `\k:num. e / &4 * (&1 / &2) pow k`; `from 0`] THEN
    ASM_REWRITE_TAC[]) in
  let weight_bounded_integral = prove
   (`!(l:real^M->real^N) (chi:real^N->real) d C.
       linear l /\ continuous_map (euclidean,euclideanreal) chi /\
       measurable d /\
       (!c. c IN d ==> ~(chi(l c) = &0) /\ inv(abs(chi(l c))) <= C)
       ==> (\c. if c IN d then lift(inv(abs(chi(l c)))) else vec 0)
           absolutely_integrable_on (:real^M) /\
           drop(integral (:real^M)
             (\c. if c IN d then lift(inv(abs(chi(l c)))) else vec 0))
           <= C * measure d`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV; INTEGRAL_RESTRICT_UNIV]
      THEN
    SUBGOAL_THEN
     `(lift o inv o
       (\c. abs((chi:real^N->real)((l:real^M->real^N) c)))) continuous_on d`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_INV THEN CONJ_TAC THENL
       [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_ABS THEN
        SUBGOAL_THEN
         `(\c. lift((chi:real^N->real)((l:real^M->real^N) c))) =
          (lift o chi) o l`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
        ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON] THEN
        UNDISCH_TAC `continuous_map (euclidean,euclideanreal)
          (chi:real^N->real)`
          THEN
        REWRITE_TAC[CONTINUOUS_MAP_EQ_LIFT;
                    CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
        MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
        X_GEN_TAC `c:real^M` THEN DISCH_TAC THEN
        REWRITE_TAC[REAL_ABS_ZERO] THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\c. lift(inv(abs((chi:real^N->real)((l:real^M->real^N) c))))) =
      lift o inv o (\c. abs(chi(l c)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE
       THEN
      EXISTS_TAC `(\c:real^M. lift C)` THEN
      ASM_SIMP_TAC[CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
                   MEASURABLE_IMP_LEBESGUE_MEASURABLE; INTEGRABLE_ON_CONST;
                   LIFT_DROP] THEN
      REWRITE_TAC[o_THM; NORM_LIFT; REAL_ABS_INV; REAL_ABS_ABS] THEN
      ASM_SIMP_TAC[];
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`lift o inv o (\c. abs((chi:real^N->real)((l:real^M->real^N) c)))`;
        `(\c:real^M. lift C)`; `d:real^M->bool`] INTEGRAL_DROP_LE) THEN
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; INTEGRABLE_ON_CONST;
                   INTEGRAL_CONST_GEN; DROP_CMUL; LIFT_DROP; o_THM] THEN
      REAL_ARITH_TAC]) in
  let tau_bounded_finite = prove
   (`!(l:real^M->real^N) (l':real^N->real^M) (chi:real^N->real).
       linear l /\ linear l' /\ (!x. l'(l x) = x) /\
       continuous_map (euclidean,euclideanreal) chi
       ==> !q C. q SUBSET {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)} /\
                 measurable {c | l c IN q} /\
                 (!c. l c IN q ==> inv(abs(chi(l c))) <= C)
                 ==> q IN measure_finite (restrict_measure
                       (density_measure
                         (pushforward_measure l (:real^N) lebesgue_measure)
                         (\x. inv(abs(chi x))))
                       {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) /\
                     measure_value (restrict_measure
                       (density_measure
                         (pushforward_measure l (:real^N) lebesgue_measure)
                         (\x. inv(abs(chi x))))
                       {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) q
                     <= C * measure {c | l c IN q}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      tau_components) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`q:real^N->bool`; `C:real`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `chi:real^N->real`;
                   `{c | (l:real^M->real^N) c IN q}`; `C:real`]
      weight_bounded_integral) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:real^M` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `(l:real^M->real^N) c` o
        REWRITE_RULE[SUBSET]) THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:real^N->bool`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:real^N->bool`) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[MEASURABLE_IMP_LEBESGUE_MEASURABLE] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]) in
  let tau_finite_parts = prove
   (`!(l:real^M->real^N) (l':real^N->real^M) (chi:real^N->real).
       linear l /\ linear l' /\ (!x. l'(l x) = x) /\
       continuous_map (euclidean,euclideanreal) chi
       ==> (!s. s IN measure_finite (restrict_measure
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x))))
                  {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)})
                ==> s SUBSET {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)} /\
                    lebesgue_measurable {c | l c IN s}) /\
           (!s. s SUBSET {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)} /\
                lebesgue_measurable {c | l c IN s}
                ==> s IN measure_sets (restrict_measure
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x))))
                  {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      tau_components) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]) in
  let tau_outer_piece = prove
   (`!(l:real^M->real^N) (l':real^N->real^M) (chi:real^N->real).
       linear l /\ linear l' /\ (!x. l'(l x) = x) /\
       continuous_map (euclidean,euclideanreal) chi
       ==> !s t r.
             s SUBSET {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)} /\
             open t /\ measurable(t DIFF {c | l c IN s}) /\ &0 < r
             ==> open_in (subtopology euclidean
                           {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)})
                   {y | y IN {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)} /\
                        l' y IN t /\ r < abs(chi y)} /\
                 ({y | y IN {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)} /\
                       l' y IN t /\ r < abs(chi y)} DIFF s) IN
                 measure_finite (restrict_measure
                   (density_measure
                     (pushforward_measure l (:real^N) lebesgue_measure)
                     (\x. inv(abs(chi x))))
                   {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) /\
                 measure_value (restrict_measure
                   (density_measure
                     (pushforward_measure l (:real^N) lebesgue_measure)
                     (\x. inv(abs(chi x))))
                   {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)})
                 ({y | y IN {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)} /\
                       l' y IN t /\ r < abs(chi y)} DIFF s)
                 <= inv r * measure(t DIFF {c | l c IN s})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `U = {x | x IN IMAGE (l:real^M->real^N) (:real^M) /\
                         ~((chi:real^N->real) x = &0)}` THEN
    SUBGOAL_THEN
     `!c. (l:real^M->real^N) c IN U <=> ~((chi:real^N->real)(l c) = &0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN SIMP_TAC[IN_ELIM_THM; FUN_IN_IMAGE; IN_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      tau_bounded_finite) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `mu = restrict_measure
       (density_measure
         (pushforward_measure (l:real^M->real^N) (:real^N) lebesgue_measure)
         (\x. inv(abs((chi:real^N->real) x)))) U` THEN
    MAP_EVERY X_GEN_TAC [`s:real^N->bool`; `t:real^M->bool`; `r:real`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `{c | (l:real^M->real^N) c IN
           {y | y IN U /\ (l':real^N->real^M) y IN t /\
                r < abs((chi:real^N->real) y)} DIFF s} =
      (t DIFF {c | l c IN s}) INTER {c | r < abs(chi(l c))}`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_INTER] THEN
      X_GEN_TAC `c:real^M` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(chi:real^N->real)((l:real^M->real^N) c) = &0` THEN
      ASM_REWRITE_TAC[REAL_ABS_0] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < (r:real) ==> ~(r < &0)`] THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measurable((t DIFF {c | (l:real^M->real^N) c IN s}) INTER
                 {c | r < abs((chi:real^N->real)(l c))})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURABLE_MEASURABLE_INTER_LEBESGUE_MEASURABLE THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      MATCH_MP_TAC weight_level_open THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[OPEN_IN_OPEN] THEN
      EXISTS_TAC `{y | (l':real^N->real^M) y IN t} INTER
                  {y | r < abs((chi:real^N->real) y)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
          ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT];
          MP_TAC(ISPECL [`\x:real^N. x`; `chi:real^N->real`; `r:real`]
            weight_level_open) THEN
          ASM_REWRITE_TAC[LINEAR_ID]];
        REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN MESON_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`{y | y IN U /\ (l':real^N->real^M) y IN t /\
            r < abs((chi:real^N->real) y)} DIFF s`; `inv(r:real)`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN X_GEN_TAC `c:real^M` THEN
      STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inv r * measure((t DIFF {c | (l:real^M->real^N) c IN s}) INTER
                                {c | r < abs((chi:real^N->real)(l c))})` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC MEASURE_SUBSET THEN ASM_REWRITE_TAC[INTER_SUBSET]) in
  let tau_outer_open = prove
   (`!(l:real^M->real^N) (l':real^N->real^M) (chi:real^N->real).
       linear l /\ linear l' /\ (!x. l'(l x) = x) /\
       continuous_map (euclidean,euclideanreal) chi
       ==> !s e. s IN measure_finite (restrict_measure
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x))))
                  {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) /\ &0 < e
                 ==> ?u. open_in (subtopology euclidean
                           {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) u /\
                         s SUBSET u /\
                         u IN measure_finite (restrict_measure
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x))))
                  {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) /\
                         measure_value (restrict_measure
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x))))
                  {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) u <
                         measure_value (restrict_measure
                  (density_measure
                    (pushforward_measure l (:real^N) lebesgue_measure)
                    (\x. inv(abs(chi x))))
                  {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)}) s + e`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `U = {x | x IN IMAGE (l:real^M->real^N) (:real^M) /\
                         ~((chi:real^N->real) x = &0)}` THEN
    SUBGOAL_THEN
     `!c. (l:real^M->real^N) c IN U <=> ~((chi:real^N->real)(l c) = &0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN SIMP_TAC[IN_ELIM_THM; FUN_IN_IMAGE; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:real^N. x IN U ==> l((l':real^N->real^M) x) = x`
    ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      tau_outer_piece) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      tau_finite_parts) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `mu = restrict_measure
       (density_measure
         (pushforward_measure (l:real^M->real^N) (:real^N) lebesgue_measure)
         (\x. inv(abs((chi:real^N->real) x)))) U` THEN
    MAP_EVERY X_GEN_TAC [`s:real^N->bool`; `e:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(s:real^N->bool) SUBSET U /\
      lebesgue_measurable {c | (l:real^M->real^N) c IN s}`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?t:num->real^M->bool.
        !n. open(t n) /\ {c | (l:real^M->real^N) c IN s} SUBSET t n /\
            measurable(t n DIFF {c | l c IN s}) /\
            measure(t n DIFF {c | l c IN s}) <
            (e / &4 * (&1 / &2) pow n) / (&n + &1)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN GEN_TAC THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_OUTER_OPEN THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC];
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. open_in (subtopology euclidean U)
            {y | y IN U /\ (l':real^N->real^M) y IN t(n:num) /\
                inv(&n + &1) < abs((chi:real^N->real) y)} /\
          ({y | y IN U /\ (l':real^N->real^M) y IN t(n:num) /\
                inv(&n + &1) < abs((chi:real^N->real) y)} DIFF s) IN
                    measure_finite mu /\
          &0 <= measure_value mu
            ({y | y IN U /\ (l':real^N->real^M) y IN t(n:num) /\
                inv(&n + &1) < abs((chi:real^N->real) y)} DIFF s) /\
          measure_value mu
            ({y | y IN U /\ (l':real^N->real^M) y IN t(n:num) /\
                inv(&n + &1) < abs((chi:real^N->real) y)} DIFF s) <= e / &4 *
                    (&1 / &2) pow n`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`s:real^N->bool`; `(t:num->real^M->bool) n`; `inv(&n + &1)`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_INV_INV] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[MEASURE_VALUE_POS] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&n + &1) * measure((t:num->real^M->bool) n DIFF
                                      {c | (l:real^M->real^N) c IN s})` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `measure((t:num->real^M->bool) n DIFF {c | (l:real^M->real^N) c IN s}) <
        (e / &4 * (&1 / &2) pow n) / (&n + &1)`
      MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH `(&0:real) < &n + &1`] THEN
        DISCH_TAC THEN
      GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\n. measure_value mu
             ({y | y IN U /\ (l':real^N->real^M) y IN t(n:num) /\
                inv(&n + &1) < abs((chi:real^N->real) y)} DIFF s)`; `e:real`]
                    sums_half_bound) THEN
    ANTS_TAC THENL [REWRITE_TAC[] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `L:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`mu:(real^N)measure_space`;
      `\n. {y | y IN U /\ (l':real^N->real^M) y IN t(n:num) /\
                inv(&n + &1) < abs((chi:real^N->real) y)} DIFF s`; `L:real`]
                    MEASURE_VALUE_COUNTABLE_SUBADDITIVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC
     `u = UNIONS {{y | y IN U /\ (l':real^N->real^M) y IN t(n:num) /\
                inv(&n + &1) < abs((chi:real^N->real) y)} | n IN (:num)}` THEN
    SUBGOAL_THEN `open_in (subtopology euclidean U) (u:real^N->bool)`
    ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN MATCH_MP_TAC OPEN_IN_UNIONS THEN
      REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:real^N->bool) SUBSET u` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN
      REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
      X_GEN_TAC `y:real^N` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:real^N) IN U` ASSUME_TAC THENL
       [UNDISCH_TAC `(s:real^N->bool) SUBSET U` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN(MP_TAC o SPEC `y:real^N`) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(l:real^M->real^N)((l':real^N->real^M) y) = y`
      ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < abs((chi:real^N->real) y)` MP_TAC THENL
       [REWRITE_TAC[GSYM REAL_ABS_NZ] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `(l':real^N->real^M) y`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o ONCE_REWRITE_RULE[REAL_ARCH_INV]) THEN
      DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `{c | (l:real^M->real^N) c IN s} SUBSET (t:num->real^M->bool) N`
        MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `(l':real^N->real^M) y`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `inv(&N)` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
        ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(u:real^N->bool) SUBSET
      s UNION UNIONS {{y | y IN U /\ (l':real^N->real^M) y IN t(n:num) /\
                inv(&n + &1) < abs((chi:real^N->real) y)} DIFF s | n IN (:num)}`
    ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN
      REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNION; IN_DIFF;
                  IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:real^N->bool) IN measure_sets mu` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
        REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY];
        MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
        MATCH_MP_TAC open_in_units_preimage THEN
        EXISTS_TAC `chi:real^N->real` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `s UNION UNIONS {{y | y IN U /\ (l':real^N->real^M) y IN t(n:num) /\
                inv(&n + &1) < abs((chi:real^N->real) y)} DIFF s | n IN (:num)}
                    IN measure_finite mu`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_UNION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(u:real^N->bool) IN measure_finite mu` ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `s UNION UNIONS {{y | y IN U /\ (l':real^N->real^M) y IN
          t(n:num) /\
                inv(&n + &1) < abs((chi:real^N->real) y)} DIFF s | n IN
                    (:num)}` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `u:real^N->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `measure_value mu
      (s UNION UNIONS {{y | y IN U /\ (l':real^N->real^M) y IN t(n:num) /\
                inv(&n + &1) < abs((chi:real^N->real) y)} DIFF s | n IN
                    (:num)})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_VALUE_MONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `measure_value mu s +
      measure_value mu (UNIONS {{y | y IN U /\ (l':real^N->real^M) y IN
          t(n:num) /\
                inv(&n + &1) < abs((chi:real^N->real) y)} DIFF s | n IN
                    (:num)})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_VALUE_SUBADDITIVE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_LT_LADD] THEN MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC `L:real` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]) in
  let tau_radon = prove
   (`!(l:real^M->real^N) (l':real^N->real^M) (chi:real^N->real).
       linear l /\ linear l' /\ (!x. l'(l x) = x) /\
       continuous_map (euclidean,euclideanreal) chi
       ==> radon_measure
             (subtopology euclidean
               {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)})
             (restrict_measure
               (density_measure
                 (pushforward_measure l (:real^N) lebesgue_measure)
                 (\x. inv(abs(chi x))))
               {x | x IN IMAGE l (:real^M) /\ ~(chi x = &0)})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[radon_measure; TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      tau_components) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      tau_borel_compact) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      tau_ae_borel) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      tau_outer_open) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`l:real^M->real^N`; `l':real^N->real^M`; `chi:real^N->real`]
      tau_inner_open) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  prove
   (`!(mul:real^N->real^N->real^N) (e:real^N)
     (l:real^M->real^N) (chi:real^N->real).
      bilinear mul /\
      (!x y z. mul x (mul y z) = mul (mul x y) z) /\
      (!x. mul e x = x /\ mul x e = x) /\
      linear l /\ (!x y. l x = l y ==> x = y) /\
      e IN IMAGE l (:real^M) /\
      (!x y. x IN IMAGE l (:real^M) /\ y IN IMAGE l (:real^M)
             ==> mul x y IN IMAGE l (:real^M)) /\
      (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
             ==> h IN IMAGE l (:real^M)) /\
      (!x y. chi(mul x y) = chi x * chi y) /\ chi e = &1 /\
      continuous_map (euclidean,euclideanreal) chi /\
      (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
             ==> ?P:real^M^M. (!c. mul g (l c) = l(P ** c)) /\
                              abs(det P) = abs(chi g)) /\
      (!g h. g IN IMAGE l (:real^M) /\ mul g h = e /\ mul h g = e
             ==> ?Q:real^M^M. (!c. mul (l c) g = l(Q ** c)) /\
                              abs(det Q) = abs(chi g))
      ==> let G = group({g | g IN IMAGE l (:real^M) /\
                             ?h. mul g h = e /\ mul h g = e},
                        e,(\g. @h. mul g h = e /\ mul h g = e),mul) in
          ?mu. haar_measure G (subtopology euclidean (group_carrier G)) mu /\
                right_invariant_measure G mu /\
                pushforward_measure (\x. x) (:real^N) mu =
                density_measure
                 (pushforward_measure l (:real^N) lebesgue_measure)
                 (\x. inv(abs(chi x)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `l:real^M->real^N` LINEAR_INJECTIVE_LEFT_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l':real^N->real^M` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!x. (l':real^N->real^M)((l:real^M->real^N) x) = x`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(l':real^N->real^M) o (l:real^M->real^N) = I` THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM];
      ALL_TAC] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[haar_measure] THEN
    SUBGOAL_THEN
     `{g | g IN IMAGE (l:real^M->real^N) (:real^M) /\
             ?h. (mul:real^N->real^N->real^N) g h = e /\ mul h g = e} =
      {x | x IN IMAGE (l:real^M->real^N) (:real^M) /\
           ~((chi:real^N->real) x = &0)}`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:real^N` THEN
      ASM_CASES_TAC `(x:real^N) IN IMAGE (l:real^M->real^N) (:real^M)` THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL
       [`mul:real^N->real^N->real^N`; `e:real^N`; `l:real^M->real^N`;
        `l':real^N->real^M`; `chi:real^N->real`; `x:real^N`] unit_chi) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN(fun th -> REWRITE_TAC[th])];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`;
                   `IMAGE (l:real^M->real^N) (:real^M)`] units_group) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`; `l:real^M->real^N`;
                   `l':real^N->real^M`] units_topological_group) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`; `l:real^M->real^N`;
       `l':real^N->real^M`; `chi:real^N->real`] units_locally_compact) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`; `l:real^M->real^N`;
       `l':real^N->real^M`; `chi:real^N->real`] tau_left_invariant) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`; `l:real^M->real^N`;
       `l':real^N->real^M`; `chi:real^N->real`] tau_right_invariant) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`; `l:real^M->real^N`;
       `l':real^N->real^M`; `chi:real^N->real`] nu_not_null) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`mul:real^N->real^N->real^N`; `e:real^N`; `l:real^M->real^N`;
       `l':real^N->real^M`; `chi:real^N->real`] nu_units) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN
     `radon_measure (subtopology euclidean {g | g IN IMAGE (l:real^M->real^N)
         (:real^M) /\
             ?h. (mul:real^N->real^N->real^N) g h = e /\ mul h g = e})
        (restrict_measure (density_measure
         (pushforward_measure (l:real^M->real^N) (:real^N) lebesgue_measure)
         (\x. inv(abs((chi:real^N->real) x)))) {g | g IN IMAGE
             (l:real^M->real^N) (:real^M) /\
             ?h. (mul:real^N->real^N->real^N) g h = e /\ mul h g = e})`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) then REWRITE_TAC[th] else failwith "") THEN
      MATCH_MP_TAC tau_radon THEN EXISTS_TAC `l':real^N->real^M` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `restrict_measure (density_measure
         (pushforward_measure (l:real^M->real^N) (:real^N) lebesgue_measure)
         (\x. inv(abs((chi:real^N->real) x)))) {g | g IN IMAGE
             (l:real^M->real^N) (:real^M) /\
             ?h. (mul:real^N->real^N->real^N) g h = e /\ mul h g = e}` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(MP_TAC o CONJUNCT1) THEN
      SIMP_TAC[MEASURE_NULL_RESTRICT; SUBSET_REFL] THEN DISCH_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC pushforward_id_restrict THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Haar modulus of multiplication by a nonzero real.                         *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_REAL_MUL = prove
 (`!c:real. ~(c = &0)
           ==> haar_modulus (ring_additive_group real_ring) euclideanreal
                            (\x. c * x) = abs c`,
  X_GEN_TAC `c:real` THEN DISCH_TAC THEN
  ABBREV_TAC `G = group((:real^1),vec 0,(\x:real^1. --x),
                        (\x y:real^1. x + y))` THEN
  SUBGOAL_THEN
   `group_carrier G = (:real^1) /\ group_id G = vec 0 /\
    group_inv G = (\x:real^1. --x) /\
    group_mul G = (\x y:real^1. x + y)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(fst(EQ_IMP_RULE(ISPEC
     `((:real^1),(vec 0:real^1),(\x:real^1. --x),(\x y:real^1. x + y))`
     (CONJUNCT2 group_tybij)))) THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN
    ANTS_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[group_carrier; group_id; group_inv; group_mul];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:real^1->real^1. linear h ==> continuous_map (euclidean,euclidean) h`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real^1->real^1`; `(:real^1)`]
      CONTINUOUS_MAP_EUCLIDEAN) THEN
    REWRITE_TAC[SUBTOPOLOGY_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real. (c:real) * x) = drop o (\x:real^1. (c:real) % x) o lift`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_CMUL; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `det(matrix(\x:real^1. (c:real) % x)) = (c:real)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\x:real^1. x`; `c:real`] MATRIX_CMUL) THEN
    REWRITE_TAC[LINEAR_ID; MATRIX_ID] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DET_CMUL; DET_I; DIMINDEX_1; REAL_POW_1; REAL_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(real^1)group`; `ring_additive_group real_ring`;
                 `euclidean:(real^1)topology`; `euclideanreal`;
                 `drop`; `lift`; `\x:real^1. (c:real) % x`;
                 `lebesgue_measure:(real^1)measure_space`]
                   HAAR_MODULUS_TRANSPORT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[LEBESGUE_MEASURE_HAAR];
      REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN];
      ASM_REWRITE_TAC[group_isomorphisms; group_homomorphism;
                      RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; SUBSET_UNIV;
                      IN_UNIV; LIFT_DROP; DROP_VEC; DROP_NEG; DROP_ADD;
                      LIFT_NUM; LIFT_NEG; LIFT_ADD];
      REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                  CONTINUOUS_MAP_DROP; LIFT_DROP];
      REWRITE_TAC[group_automorphism; GROUP_ISOMORPHISM;
                  group_homomorphism] THEN
      ASM_REWRITE_TAC[SUBSET_UNIV; IN_UNIV; VECTOR_MUL_RZERO;
                      VECTOR_MUL_RNEG; VECTOR_ADD_LDISTRIB;
                      VECTOR_MUL_LCANCEL] THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN
      X_GEN_TAC `y:real^1` THEN EXISTS_TAC `inv(c:real) % (y:real^1)` THEN
      ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_RINV; VECTOR_MUL_LID];
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
      EXISTS_TAC `\x:real^1. inv(c:real) % x` THEN
      ASM_SIMP_TAC[LINEAR_SCALING; VECTOR_MUL_ASSOC; REAL_MUL_RINV;
                   REAL_MUL_LINV; VECTOR_MUL_LID]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPEC `\x:real^1. (c:real) % x` HAAR_MODULUS_LINEAR_DET) THEN
  ASM_REWRITE_TAC[LINEAR_SCALING]);;

(* ------------------------------------------------------------------------- *)
(* Haar modulus of multiplication by a nonzero complex number.               *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_COMPLEX_MUL = prove
 (`!c:complex. ~(c = Cx(&0))
              ==> haar_modulus (group((:complex),vec 0,(\x:complex. --x),
                                      (\x y:complex. x + y)))
                               (euclidean:complex topology) (\z. c * z) =
                  norm c pow 2`,
  X_GEN_TAC `c:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `det(matrix(\z:complex. (c:complex) * z)) = norm(c:complex) pow 2`
  ASSUME_TAC THENL
   [SIMP_TAC[DET_2; MATRIX_COMPONENT; DIMINDEX_2; ARITH; COMPLEX_BASIS] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; COMPLEX_MUL_RID; RE_MUL_II;
                IM_MUL_II; COMPLEX_SQNORM] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(ISPEC `\z:complex. (c:complex) * z` HAAR_MODULUS_LINEAR_DET) THEN
  ASM_REWRITE_TAC[LINEAR_COMPLEX_MUL; REAL_ABS_POW; REAL_ABS_NORM;
                  REAL_POW_EQ_0; NORM_EQ_0; COMPLEX_VEC_0; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* A Radon measure that is not null has a compact set of positive finite     *)
(* measure.                                                                  *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_POSITIVE_COMPACT = prove
 (`!(top:A topology) (m:A measure_space).
     radon_measure top m /\ ~measure_null m (topspace top)
     ==> ?k. compact_in top k /\ k IN measure_finite m /\
             &0 < measure_value m k`,
  REWRITE_TAC[radon_measure; measure_null] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`topspace(top:A topology)`; `&0:real`]) THEN
  REWRITE_TAC[OPEN_IN_TOPSPACE] THEN ANTS_TAC THENL
   [DISCH_TAC THEN ASM_SIMP_TAC[REAL_LT_LE; MEASURE_VALUE_POS] THEN
    ASM_MESON_TAC[];
    STRIP_TAC THEN EXISTS_TAC `k:A->bool` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Product of two Radon measures on second countable locally compact         *)
(* Hausdorff spaces.                                                         *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_PROD =
  let ra_lemma = prove
   (`!(top:A topology) (top':B topology) (m1:A measure_space)
      (m2:B measure_space).
       radon_measure top m1 /\ radon_measure top' m2
       ==> measure_carrier (prod_measure m1 m2) =
           topspace (prod_topology top top')`,
    REWRITE_TAC[radon_measure] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; TOPSPACE_PROD_TOPOLOGY]) in
  let rb_lemma = prove
   (`!(top:A topology) (top':B topology) (m1:A measure_space)
      (m2:B measure_space) s.
       radon_measure top m1 /\ radon_measure top' m2 /\
       locally_compact_space top /\ hausdorff_space top /\
       second_countable top /\
       locally_compact_space top' /\ hausdorff_space top' /\
       second_countable top' /\
       borel_in (prod_topology top top') s
       ==> s IN measure_sets (prod_measure m1 m2)`,
    REWRITE_TAC[radon_measure] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `sigma_finite_measure (m1:A measure_space) /\
                  sigma_finite_measure (m2:B measure_space)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SIGMA_FINITE_COMPACTS_FINITE THENL
       [EXISTS_TAC `top:A topology`; EXISTS_TAC `top':B topology`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `top':B topology`] THEN
    ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]) in
  let rk_lemma = prove
   (`!(top:A topology) (m:A measure_space) k.
       radon_measure top m /\ compact_in top k ==> k IN measure_finite m`,
    REWRITE_TAC[radon_measure] THEN MESON_TAC[]) in
  let rc_lemma = prove
   (`!(top:A topology) (top':B topology) (m1:A measure_space)
      (m2:B measure_space) k.
       radon_measure top m1 /\ radon_measure top' m2 /\
       locally_compact_space top /\ hausdorff_space top /\
       second_countable top /\
       locally_compact_space top' /\ hausdorff_space top' /\
       second_countable top' /\
       compact_in (prod_topology top top') k
       ==> k IN measure_finite (prod_measure m1 m2)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `compact_in top (IMAGE FST (k:A#B->bool)) /\
                  compact_in top' (IMAGE SND (k:A#B->bool))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `prod_topology (top:A topology) (top':B topology)` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE FST (k:A#B->bool) IN measure_finite m1 /\
                  IMAGE SND (k:A#B->bool) IN measure_finite m2`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC rk_lemma THENL
       [EXISTS_TAC `top:A topology`; EXISTS_TAC `top':B topology`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE FST (k:A#B->bool) CROSS IMAGE SND k` THEN
    ASM_SIMP_TAC[PROD_MEASURE_RECTANGLE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC rb_lemma THEN
      MAP_EVERY EXISTS_TAC [`top:A topology`; `top':B topology`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
      ASM_REWRITE_TAC[HAUSDORFF_SPACE_PROD_TOPOLOGY];
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_IMAGE] THEN
      MESON_TAC[FST; SND]]) in
  let ar_lemma = REAL_ARITH `!x l b:real. abs(x - l) < l - b ==> b < x` in
  let re_lemma = prove
   (`!(top:A topology) (top':B topology) (m1:A measure_space)
      (m2:B measure_space) u (b:real).
       radon_measure top m1 /\ radon_measure top' m2 /\
       locally_compact_space top /\ hausdorff_space top /\
       second_countable top /\
       locally_compact_space top' /\ hausdorff_space top' /\
       second_countable top' /\
       open_in (prod_topology top top') u /\
       (u IN measure_finite (prod_measure m1 m2)
        ==> b < measure_value (prod_measure m1 m2) u)
       ==> ?k. compact_in (prod_topology top top') k /\ k SUBSET u /\
               b < measure_value (prod_measure m1 m2) k`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`prod_topology (top:A topology) (top':B topology)`;
                   `u:A#B->bool`] OPEN_IN_COMPACT_EXHAUSTION) THEN
    ASM_SIMP_TAC[LOCALLY_COMPACT_SPACE_PROD_TOPOLOGY;
       HAUSDORFF_SPACE_PROD_TOPOLOGY; SECOND_COUNTABLE_PROD_TOPOLOGY] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num->A#B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!n. (k:num->A#B->bool) n SUBSET u` ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "u" THEN
      REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. (k:num->A#B->bool) n IN
       measure_finite (prod_measure (m1:A measure_space) (m2:B measure_space))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC rc_lemma THEN
      MAP_EVERY EXISTS_TAC [`top:A topology`; `top':B topology`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. (k:num->A#B->bool) n IN
       measure_sets (prod_measure (m1:A measure_space) (m2:B measure_space))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC rb_lemma THEN
      MAP_EVERY EXISTS_TAC [`top:A topology`; `top':B topology`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
      ASM_REWRITE_TAC[HAUSDORFF_SPACE_PROD_TOPOLOGY];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
                   `k:num->A#B->bool`] MEASURE_INCREASING_UNIONS) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(u:A#B->bool) IN
       measure_finite (prod_measure (m1:A measure_space) (m2:B measure_space))`
    THEN ASM_REWRITE_TAC[] THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `(b:real) < measure_value
         (prod_measure (m1:A measure_space) (m2:B measure_space)) u`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REALLIM_SEQUENTIALLY]) THEN
      DISCH_THEN(MP_TAC o SPEC `measure_value (prod_measure (m1:A measure_space)
         (m2:B measure_space)) u - (b:real)`) THEN
      ASM_REWRITE_TAC[REAL_SUB_LT] THEN
      DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
      REWRITE_TAC[LE_REFL] THEN BETA_TAC THEN DISCH_TAC THEN
      EXISTS_TAC `(k:num->A#B->bool) N` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ar_lemma THEN
      EXISTS_TAC `measure_value (prod_measure (m1:A measure_space)
         (m2:B measure_space)) u` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[NOT_EXISTS_THM; NOT_FORALL_THM; REAL_NOT_LE] THEN
      DISCH_THEN(X_CHOOSE_TAC `N:num` o SPEC `b:real`) THEN
      EXISTS_TAC `(k:num->A#B->bool) N` THEN ASM_REWRITE_TAC[]]) in
  let gl_lemma = prove
   (`!x y a b d:real.
       &0 <= x /\ &0 <= y /\ &0 <= a /\ &0 <= b /\ &0 <= d /\ d <= &1 /\
       x <= a + d /\ y <= b + d
       ==> x * y <= a * b + d * (a + b + &1)`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `(a + d) * (b + d):real` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `&0 <= (d:real) * (&1 - d)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]) in
  let rd1_lemma = prove
   (`!(m1:A measure_space) (m2:B measure_space) (s:A#B->bool) (e:real).
       s IN measure_finite (prod_measure m1 m2) /\ &0 < e
       ==> ?(a:num->A->bool) (b:num->B->bool) (r:real).
             (!n. a n IN measure_finite m1 /\ b n IN measure_finite m2) /\
             s SUBSET UNIONS {a n CROSS b n | n IN (:num)} /\
             ((\n. measure_value m1 (a n) * measure_value m2 (b n)) real_sums r)
             (from 0) /\
             r < measure_value (prod_measure m1 m2) s + e`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`]
      PROD_MEASURE_CARA) THEN
    ABBREV_TAC `p = {z | ?s t. s IN measure_finite (m1:A measure_space) /\
                               t IN measure_finite (m2:B measure_space) /\
                               z = (s CROSS t,measure_value m1 s *
                                    measure_value m2 t)}` THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `s:A#B->bool` (CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
      MP_TAC(SPEC `s:A#B->bool` (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`covering_sums (p:(A#B->bool)#real->bool) s`;
                   `inf(covering_sums (p:(A#B->bool)#real->bool) s) + e`]
      INF_APPROACH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_ADDR] THEN EXISTS_TAC `&0:real` THEN
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL [`p:(A#B->bool)#real->bool`; `s:A#B->bool`]
        COVERING_SUMS_POS) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "p" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SND] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[MEASURE_VALUE_POS];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` (CONJUNCTS_THEN2
      (MP_TAC o REWRITE_RULE[covering_sums; IN_ELIM_THM]) ASSUME_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->(A#B->bool)#real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!n. ?(a:A->bool) (b:B->bool).
        a IN measure_finite m1 /\ b IN measure_finite m2 /\
        (c:num->(A#B->bool)#real) n =
        (a CROSS b,measure_value m1 a * measure_value m2 b)`
    MP_TAC THENL
     [X_GEN_TAC `n:num` THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o SPEC `n:num`) THENL
       [UNDISCH_TAC `(c:num->(A#B->bool)#real) n IN p` THEN
        EXPAND_TAC "p" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
        MAP_EVERY EXISTS_TAC [`{}:A->bool`; `{}:B->bool`] THEN
        ASM_REWRITE_TAC[MEASURE_FINITE_EMPTY; MEASURE_VALUE_EMPTY;
                        CROSS_EMPTY; REAL_MUL_LZERO]];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool`
        (X_CHOOSE_THEN `b:num->B->bool` STRIP_ASSUME_TAC))] THEN
    MAP_EVERY EXISTS_TAC [`a:num->A->bool`; `b:num->B->bool`; `r:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `s SUBSET UNIONS {FST((c:num->(A#B->bool)#real) n) |
                                     n IN (:num)}`;
      UNDISCH_TAC `((\n. SND((c:num->(A#B->bool)#real) n)) real_sums r)
                   (from 0)`] THEN
    ASM_REWRITE_TAC[FST; SND]) in
  let rd2_lemma = prove
   (`!(m1:A measure_space) (m2:B measure_space) (U:num->A->bool)
      (V:num->B->bool) (u:A#B->bool) (r:real).
       (!n. U n IN measure_finite m1 /\ V n IN measure_finite m2) /\
       u IN measure_sets (prod_measure m1 m2) /\
       u SUBSET UNIONS {U n CROSS V n | n IN (:num)} /\
       ((\n. measure_value m1 (U n) * measure_value m2 (V n)) real_sums r)
       (from 0)
       ==> u IN measure_finite (prod_measure m1 m2) /\
           measure_value (prod_measure m1 m2) u <= r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`]
      PROD_MEASURE_CARA) THEN
    ABBREV_TAC `p = {z | ?s t. s IN measure_finite (m1:A measure_space) /\
                               t IN measure_finite (m2:B measure_space) /\
                               z = (s CROSS t,measure_value m1 s *
                                    measure_value m2 t)}` THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `u:A#B->bool` (CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
      MP_TAC(SPEC `u:A#B->bool` (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))) THEN
    SUBGOAL_THEN `(r:real) IN covering_sums (p:(A#B->bool)#real->bool) u`
    ASSUME_TAC THENL
     [REWRITE_TAC[covering_sums; IN_ELIM_THM] THEN
      EXISTS_TAC `\n:num. ((U:num->A->bool) n CROSS (V:num->B->bool) n,
                   measure_value (m1:A measure_space) (U n) *
                   measure_value (m2:B measure_space) (V n))` THEN
      BETA_TAC THEN ASM_REWRITE_TAC[FST; SND] THEN
      X_GEN_TAC `n:num` THEN DISJ1_TAC THEN EXPAND_TAC "p" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`(U:num->A->bool) n`; `(V:num->B->bool) n`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(covering_sums (p:(A#B->bool)#real->bool) u = {})`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `r:real` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_INF_LE THEN
    MAP_EVERY EXISTS_TAC [`&0:real`; `r:real`] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`p:(A#B->bool)#real->bool`; `u:A#B->bool`]
      COVERING_SUMS_POS) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "p" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SND] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[MEASURE_VALUE_POS]) in
  let dm_lemma = prove
   (`!g w:real. &0 < g /\ &0 < w
       ==> &0 < min (&1) (g / w) /\ min (&1) (g / w) <= &1 /\
           min (&1) (g / w) * w <= g`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (g:real) / w` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:real) / w * w = g` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_DIV_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `g / w * w:real` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[REAL_LE_REFL]]]) in
  let rd3_lemma = prove
   (`!(top:A topology) (top':B topology) (m1:A measure_space)
      (m2:B measure_space) (a:A->bool) (b:B->bool) (g:real).
       radon_measure top m1 /\ radon_measure top' m2 /\
       a IN measure_finite m1 /\ b IN measure_finite m2 /\ &0 < g
       ==> ?(U:A->bool) (V:B->bool).
             open_in top U /\ a SUBSET U /\ U IN measure_finite m1 /\
             open_in top' V /\ b SUBSET V /\ V IN measure_finite m2 /\
             measure_value m1 U * measure_value m2 V <=
             measure_value m1 a * measure_value m2 b + g`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`g:real`; `measure_value (m1:A measure_space) a +
       measure_value (m2:B measure_space) b + &1`] dm_lemma) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`m1:A measure_space`; `a:A->bool`] MEASURE_VALUE_POS) THEN
      MP_TAC(ISPECL [`m2:B measure_space`; `b:B->bool`] MEASURE_VALUE_POS) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `d = min (&1) (g / (measure_value (m1:A measure_space) a +
       measure_value (m2:B measure_space) b + &1))` THEN
    STRIP_TAC THEN
    MP_TAC(ASSUME `radon_measure (top:A topology) (m1:A measure_space)`) THEN
    MP_TAC(ASSUME `radon_measure (top':B topology) (m2:B measure_space)`) THEN
    REWRITE_TAC[radon_measure] THEN
    DISCH_THEN(MP_TAC o SPECL [`b:B->bool`; `d:real`] o CONJUNCT1 o
      funpow 4 CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:B->bool` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(MP_TAC o SPECL [`a:A->bool`; `d:real`] o CONJUNCT1 o
      funpow 4 CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `U:A->bool` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`U:A->bool`; `V:B->bool`] THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
     `measure_value (m1:A measure_space) a *
      measure_value (m2:B measure_space) b +
      d * (measure_value m1 a + measure_value m2 b + &1)` THEN
    ASM_REWRITE_TAC[REAL_LE_LADD] THEN MATCH_MP_TAC gl_lemma THEN
    ASM_SIMP_TAC[MEASURE_VALUE_POS; REAL_LT_IMP_LE]) in
  let rd_lemma = prove
   (`!(top:A topology) (top':B topology) (m1:A measure_space)
      (m2:B measure_space) (s:A#B->bool) (e:real).
       radon_measure top m1 /\ radon_measure top' m2 /\
       locally_compact_space top /\ hausdorff_space top /\
       second_countable top /\
       locally_compact_space top' /\ hausdorff_space top' /\
       second_countable top' /\
       s IN measure_finite (prod_measure m1 m2) /\ &0 < e
       ==> ?u. open_in (prod_topology top top') u /\ s SUBSET u /\
               u IN measure_finite (prod_measure m1 m2) /\
               measure_value (prod_measure m1 m2) u <
               measure_value (prod_measure m1 m2) s + e`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
      `s:A#B->bool`; `(e:real) / &2`] rd1_lemma) THEN
    ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool` (X_CHOOSE_THEN `b:num->B->bool`
      (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `!n:num. &0 < (e:real) / &4 * inv(&2) pow n` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LT THEN CONV_TAC REAL_RAT_REDUCE_CONV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. ?(U:A->bool) (V:B->bool).
        open_in top U /\ (a:num->A->bool) n SUBSET U /\
        U IN measure_finite m1 /\
        open_in top' V /\ (b:num->B->bool) n SUBSET V /\
        V IN measure_finite m2 /\
        measure_value m1 U * measure_value m2 V <=
        measure_value m1 (a n) * measure_value m2 (b n) +
        (e:real) / &4 * inv(&2) pow n`
    MP_TAC THENL
     [X_GEN_TAC `n:num` THEN MATCH_MP_TAC rd3_lemma THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `U:num->A->bool`
        (X_CHOOSE_THEN `V:num->B->bool` STRIP_ASSUME_TAC))] THEN
    SUBGOAL_THEN
     `((\n. measure_value (m1:A measure_space) (a n) *
            measure_value (m2:B measure_space) (b n) +
            (e:real) / &4 * inv(&2) pow n) real_sums (r + e / &2)) (from 0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_SERIES_ADD THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(e:real) / &2 = e / &4 * (inv(&2) pow 0 / (&1 - inv(&2)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[real_pow] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_SERIES_LMUL THEN MATCH_MP_TAC REAL_SUMS_GP THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `real_summable (from 0) (\n. measure_value (m1:A measure_space)
       ((U:num->A->bool) n) * measure_value (m2:B measure_space)
       ((V:num->B->bool) n))` MP_TAC THENL
     [MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
      EXISTS_TAC `\n. measure_value (m1:A measure_space) (a n) *
        measure_value (m2:B measure_space) (b n) +
        (e:real) / &4 * inv(&2) pow n` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[real_summable] THEN EXISTS_TAC `r + (e:real) / &2` THEN
        ASM_REWRITE_TAC[];
        EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN BETA_TAC THEN
        SUBGOAL_THEN `!x:real. &0 <= x ==> abs x = x`
          (fun th -> ASM_SIMP_TAC[th; REAL_LE_MUL; MEASURE_VALUE_POS]) THEN
        REAL_ARITH_TAC];
      REWRITE_TAC[real_summable] THEN DISCH_THEN(X_CHOOSE_TAC `q:real`)] THEN
    SUBGOAL_THEN `q <= r + (e:real) / &2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_SERIES_LE THEN
      MAP_EVERY EXISTS_TAC [`\n. measure_value (m1:A measure_space)
        ((U:num->A->bool) n) * measure_value (m2:B measure_space)
        ((V:num->B->bool) n)`; `\n. measure_value (m1:A measure_space) (a n) *
        measure_value (m2:B measure_space) (b n) +
        (e:real) / &4 * inv(&2) pow n`; `from 0`] THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `u = UNIONS {(U:num->A->bool) n CROSS (V:num->B->bool) n |
                            n IN (:num)}` THEN
    SUBGOAL_THEN `open_in (prod_topology (top:A topology) (top':B topology)) u`
    ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN MATCH_MP_TAC OPEN_IN_UNIONS THEN
      REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV; OPEN_IN_CROSS] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
      `U:num->A->bool`; `V:num->B->bool`; `u:A#B->bool`; `q:real`] rd2_lemma)
        THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY(EXPAND_TAC "u" THEN REWRITE_TAC[SUBSET_REFL] THEN NO_TAC) THEN
      MATCH_MP_TAC rb_lemma THEN
      MAP_EVERY EXISTS_TAC [`top:A topology`; `top':B topology`] THEN
      ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
      STRIP_TAC] THEN
    EXISTS_TAC `u:A#B->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "u" THEN
      TRANS_TAC SUBSET_TRANS `UNIONS {(a:num->A->bool) n CROSS
                                      (b:num->B->bool) n | n IN (:num)}` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN
      X_GEN_TAC `n:num` THEN
      TRANS_TAC SUBSET_TRANS `(U:num->A->bool) n CROSS (V:num->B->bool) n` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[SUBSET_CROSS];
        REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[]];
      ASM_REAL_ARITH_TAC]) in
  let z_lemma = prove
   (`!x:real. &0 <= x /\ (!k:num. x <= inv(&k + &1)) ==> x = &0`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN
    ASM_REWRITE_TAC[GSYM REAL_NOT_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [REAL_ARCH_INV]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN
    MATCH_MP_TAC(REAL_ARITH
     `(y:real) <= inv(&(N:num)) /\ inv(&N) < (x:real) ==> x <= y ==> F`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1] THEN REAL_ARITH_TAC) in
  let rf1_lemma = prove
   (`!top top' (m1:A measure_space) (m2:B measure_space) (s:A#B->bool).
       radon_measure top m1 /\ radon_measure top' m2 /\
       locally_compact_space top /\ hausdorff_space top /\
       second_countable top /\
       locally_compact_space top' /\ hausdorff_space top' /\
       second_countable top' /\
       s IN measure_finite (prod_measure m1 m2)
       ==> ?t. borel_in (prod_topology top top') t /\ s SUBSET t /\
               measure_null (prod_measure m1 m2) (t DIFF s)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(s:A#B->bool) IN
      measure_sets (prod_measure (m1:A measure_space) (m2:B measure_space))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!k:num. ?u. open_in (prod_topology (top:A topology) (top':B topology)) u
       /\
       (s:A#B->bool) SUBSET u /\
       u IN measure_finite (prod_measure (m1:A measure_space) (m2:B
         measure_space)) /\
       measure_value (prod_measure m1 m2) u <
       measure_value (prod_measure m1 m2) s + inv(&k + &1)`
    MP_TAC THENL
     [X_GEN_TAC `k:num` THEN MATCH_MP_TAC rd_lemma THEN
      ASM_REWRITE_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN
      ARITH_TAC;
      REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `u:num->A#B->bool` THEN STRIP_TAC] THEN
    EXISTS_TAC `INTERS (IMAGE (u:num->A#B->bool) (:num))` THEN
    SUBGOAL_THEN
     `borel_in (prod_topology (top:A topology) (top':B topology))
        (INTERS (IMAGE (u:num->A#B->bool) (:num)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC BOREL_IN_INTERS THEN
      SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE; IMAGE_EQ_EMPTY; UNIV_NOT_EMPTY;
               FORALL_IN_IMAGE; IN_UNIV] THEN
      ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SUBSET_INTERS; FORALL_IN_IMAGE; IN_UNIV] THEN
    SUBGOAL_THEN
     `INTERS (IMAGE (u:num->A#B->bool) (:num)) IN
      measure_sets (prod_measure (m1:A measure_space) (m2:B measure_space))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC rb_lemma THEN
      MAP_EVERY EXISTS_TAC [`top:A topology`; `top':B topology`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `INTERS (IMAGE (u:num->A#B->bool) (:num)) IN
      measure_finite (prod_measure (m1:A measure_space) (m2:B measure_space))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `(u:num->A#B->bool) 0` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; INTERS_IMAGE; IN_ELIM_THM; IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[measure_null; MEASURE_FINITE_DIFF] THEN
    MATCH_MP_TAC z_lemma THEN REWRITE_TAC[MEASURE_VALUE_POS] THEN
    X_GEN_TAC `k:num` THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `measure_value (prod_measure (m1:A measure_space) (m2:B measure_space))
        ((u:num->A#B->bool) k DIFF (s:A#B->bool))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_VALUE_MONO THEN
      ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_FINITE_DIFF] THEN
      REWRITE_TAC[SUBSET; INTERS_IMAGE; IN_ELIM_THM; IN_UNIV; IN_DIFF] THEN
      MESON_TAC[];
      ASM_SIMP_TAC[MEASURE_VALUE_DIFF_SUBSET] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
      DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN REAL_ARITH_TAC]) in
  let rf_lemma = prove
   (`!top top' (m1:A measure_space) (m2:B measure_space) (s:A#B->bool).
       radon_measure top m1 /\ radon_measure top' m2 /\
       locally_compact_space top /\ hausdorff_space top /\
       second_countable top /\
       locally_compact_space top' /\ hausdorff_space top' /\
       second_countable top' /\
       s IN measure_sets (prod_measure m1 m2)
       ==> ?t. borel_in (prod_topology top top') t /\
               measure_null (prod_measure m1 m2) ((s DIFF t) UNION (t DIFF s))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`prod_topology (top:A topology) (top':B topology)`;
      `topspace (prod_topology (top:A topology) (top':B topology))`]
     OPEN_IN_COMPACT_EXHAUSTION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[OPEN_IN_TOPSPACE; SECOND_COUNTABLE_PROD_TOPOLOGY;
                   HAUSDORFF_SPACE_PROD_TOPOLOGY;
                   LOCALLY_COMPACT_SPACE_PROD_TOPOLOGY];
      DISCH_THEN(X_CHOOSE_THEN `c:num->A#B->bool` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `!z:A#B. z IN s ==> ?n:num. z IN (c:num->A#B->bool) n`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(s:A#B->bool) SUBSET UNIONS {(c:num->A#B->bool) n | n IN (:num)}`
      MP_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`top:A topology`; `top':B topology`;
                       `m1:A measure_space`; `m2:B measure_space`] ra_lemma)
                         THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC MEASURE_SETS_SUBSET_CARRIER THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n:num. (s:A#B->bool) INTER (c:num->A#B->bool) n IN
       measure_finite (prod_measure (m1:A measure_space) (m2:B measure_space))`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:num` THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `(c:num->A#B->bool) n` THEN REWRITE_TAC[INTER_SUBSET] THEN
      SUBGOAL_THEN
       `(c:num->A#B->bool) n IN
        measure_finite (prod_measure (m1:A measure_space) (m2:B measure_space))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC rc_lemma THEN
        MAP_EVERY EXISTS_TAC [`top:A topology`; `top':B topology`] THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[MEASURE_SETS_INTER; MEASURE_FINITE_IMP_SETS]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n:num. ?t. borel_in (prod_topology (top:A topology) (top':B topology)) t
       /\ (s:A#B->bool) INTER (c:num->A#B->bool) n SUBSET t /\
       measure_null (prod_measure (m1:A measure_space) (m2:B measure_space))
         (t DIFF (s INTER c n))`
    MP_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC rf1_lemma THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `t:num->A#B->bool` THEN STRIP_TAC] THEN
    EXISTS_TAC `UNIONS {(t:num->A#B->bool) n | n IN (:num)}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC BOREL_IN_UNIONS THEN
      SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE; FORALL_IN_IMAGE; IN_UNIV] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC `UNIONS {(t:num->A#B->bool) n DIFF ((s:A#B->bool) INTER
                         (c:num->A#B->bool) n) | n IN (:num)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n:num z:A#B. z IN s /\ z IN (c:num->A#B->bool) n
                    ==> z IN (t:num->A#B->bool) n`
    MP_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:A#B` o REWRITE_RULE[SUBSET] o
        CONJUNCT1 o CONJUNCT2 o SPEC `n:num`) THEN
      ASM_REWRITE_TAC[IN_INTER];
      ALL_TAC] THEN
    UNDISCH_TAC `!z:A#B. z IN s ==> ?n:num. z IN (c:num->A#B->bool) n` THEN
    REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_UNION;
                IN_DIFF; IN_INTER] THEN
    MESON_TAC[]) in
  prove
   (`!(top:A topology) (top':B topology) (m1:A measure_space)
     (m2:B measure_space).
       radon_measure top m1 /\ radon_measure top' m2 /\
       locally_compact_space top /\ hausdorff_space top /\
       second_countable top /\
       locally_compact_space top' /\ hausdorff_space top' /\
       second_countable top'
       ==> radon_measure (prod_topology top top') (prod_measure m1 m2)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[radon_measure] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ra_lemma THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC rb_lemma THEN
      MAP_EVERY EXISTS_TAC [`top:A topology`; `top':B topology`] THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC rf_lemma THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC rc_lemma THEN
      MAP_EVERY EXISTS_TAC [`top:A topology`; `top':B topology`] THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC rd_lemma THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC re_lemma THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Product of two Haar measures (second countable factors).                  *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_PROD_GROUP = prove
 (`!(G:A group) (H:B group) (top:A topology) (top':B topology)
   (m1:A measure_space) (m2:B measure_space).
        haar_measure G top m1 /\ haar_measure H top' m2 /\
        second_countable top /\ second_countable top'
        ==> haar_measure (prod_group G H) (prod_topology top top')
                         (prod_measure m1 m2)`,
  ASSUME_TAC RADON_MEASURE_PROD THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[haar_measure] THEN
  STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[left_invariant_measure]) THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_PROD_GROUP;
     LOCALLY_COMPACT_SPACE_PROD_TOPOLOGY; HAUSDORFF_SPACE_PROD_TOPOLOGY;
     left_invariant_measure; PROD_MEASURE_CARRIER; CONJUNCT1 PROD_GROUP] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`a1:A`; `a2:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (prod_group G H) (a1:A,a2:B) =
      (\z:A#B. group_mul G a1 (FST z),group_mul H a2 (SND z))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; PROD_GROUP] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
       `group_mul G (a1:A)`; `group_mul G (group_inv G (a1:A))`;
       `group_mul H (a2:B)`; `group_mul H (group_inv H (a2:B))`]
       PROD_PUSHFORWARD_INVARIANT) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                 GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (m1:A measure_space) = topspace top /\
                measure_carrier (m2:B measure_space) = topspace top'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM(fun th ->
      MATCH_ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I [radon_measure] th)));
    ALL_TAC] THEN
  SUBGOAL_THEN `topspace(top:A topology) = group_carrier G /\
                topspace(top':B topology) = group_carrier H`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `m1:A measure_space`]
    RADON_MEASURE_POSITIVE_COMPACT) THEN
  MP_TAC(ISPECL [`top':B topology`; `m2:B measure_space`]
    RADON_MEASURE_POSITIVE_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k2:B->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `k1:A->bool` STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
                 `(k1:A->bool) CROSS (k2:B->bool)`;
                 `group_carrier (G:A group) CROSS group_carrier (H:B group)`]
     MEASURE_NULL_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET_CROSS] THEN
  ASM_SIMP_TAC[measure_null; PROD_MEASURE_RECTANGLE; REAL_ENTIRE;
               REAL_LT_IMP_NZ] THEN
  ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE]);;

(* ------------------------------------------------------------------------- *)
(* Haar modulus of a pair of automorphisms of two factors.                   *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_PROD =
  let pm_lemma = prove
   (`!(f:A->A) (h:B->B). (\z:A#B. (f(FST z),h(SND z))) = (\(x,y). f x,h y)`,
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    REWRITE_TAC[FORALL_PAIR_THM]) in
  let hp_lemma = prove
   (`!(G:A group) (top:A topology) (m:A measure_space).
          haar_measure G top m
          ==> ?k. compact_in top k /\ k IN measure_finite m /\
                  &0 < measure_value m k`,
    REWRITE_TAC[haar_measure; topological_group] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RADON_MEASURE_POSITIVE_COMPACT THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(G:A group) (H:B group) (top:A topology) (top':B topology)
     (m1:A measure_space) (m2:B measure_space) (f:A->A) (h:B->B).
          haar_measure G top m1 /\ haar_measure H top' m2 /\
          second_countable top /\ second_countable top' /\
          group_automorphism G f /\ homeomorphic_map (top,top) f /\
          group_automorphism H h /\ homeomorphic_map (top',top') h
          ==> haar_modulus (prod_group G H) (prod_topology top top')
                           (\z:A#B. (f(FST z),h(SND z))) =
              haar_modulus G top f * haar_modulus H top' h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[pm_lemma] THEN
    SUBGOAL_THEN
     `haar_measure (prod_group (G:A group) (H:B group))
        (prod_topology (top:A topology) (top':B topology))
        (prod_measure (m1:A measure_space) (m2:B measure_space))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_automorphism (prod_group (G:A group) (H:B group))
        (\(x,y). (f:A->A) x,(h:B->B) y)`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_automorphism; GROUP_ISOMORPHISM_PAIRED2] THEN
      ASM_REWRITE_TAC[GSYM group_automorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `homeomorphic_map (prod_topology (top:A topology) (top':B topology),
                        prod_topology top top')
        (\(x,y). (f:A->A) x,(h:B->B) y)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `homeomorphic_map (top:A topology,top) (f:A->A)` THEN
      UNDISCH_TAC `homeomorphic_map (top':B topology,top') (h:B->B)` THEN
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
      DISCH_THEN(X_CHOOSE_TAC `h':B->B`) THEN
      DISCH_THEN(X_CHOOSE_TAC `f':A->A`) THEN
      EXISTS_TAC `\(x,y). (f':A->A) x,(h':B->B) y` THEN
      ASM_REWRITE_TAC[HOMEOMORPHIC_MAPS_PROD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m1:A measure_space`]
      hp_lemma) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k1:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`H:B group`; `top':B topology`; `m2:B measure_space`]
      hp_lemma) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k2:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m1:A measure_space`;
                   `f:A->A`] HAAR_MODULUS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `k1:A->bool` o CONJUNCT2) THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`H:B group`; `top':B topology`; `m2:B measure_space`;
                   `h:B->B`] HAAR_MODULUS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `k2:B->bool` o CONJUNCT2) THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN STRIP_TAC THEN
    MATCH_MP_TAC HAAR_MODULUS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
      `(k1:A->bool) CROSS (k2:B->bool)`] THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_PROD_TOPOLOGY; PROD_MEASURE_RECTANGLE;
                 IMAGE_PAIRED_CROSS; REAL_ENTIRE; REAL_LT_IMP_NZ] THEN
    REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Finite products: splitting off one factor (shared by the next two         *)
(* theorems).                                                                *)
(* ------------------------------------------------------------------------- *)

let extensional_arb_lemma = prove
 (`!(s:K->bool) (f:K->A). EXTENSIONAL s f <=> !x. ~(x IN s) ==> f x = ARB`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM IN] THEN
  REWRITE_TAC[IN_EXTENSIONAL]);;

let product_group_insert_lemma = prove
 (`!(G:K->A group) (top:K->A topology) (c:K) (k:K->bool).
     ~(c IN k)
     ==> group_isomorphisms
          (prod_group (G c) (product_group k G),product_group (c INSERT k) G)
          ((\p:A#(K->A). RESTRICTION (c INSERT k)
                           (\i. if i = c then FST p else SND p i)),
           (\x:K->A. (x c,RESTRICTION k x))) /\
         homeomorphic_maps
          (prod_topology (top c) (product_topology k top),
           product_topology (c INSERT k) top)
          ((\p:A#(K->A). RESTRICTION (c INSERT k)
                           (\i. if i = c then FST p else SND p i)),
           (\x:K->A. (x c,RESTRICTION k x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `continuous_map (prod_topology ((top:K->A topology) c)
                                  (product_topology k top),
                    product_topology (c INSERT k) top)
      (\p:A#(K->A). RESTRICTION (c INSERT k)
                      (\i. if i = c then FST p else SND p i)) /\
    continuous_map (product_topology (c INSERT k) top,
                    prod_topology (top c) (product_topology k top))
      (\x:K->A. (x c,RESTRICTION k x))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; CONTINUOUS_MAP_COMPONENTWISE;
                SUBSET; FORALL_IN_IMAGE; o_DEF; FST; SND;
                RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[RESTRICTION; IN_INSERT] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN ASM_CASES_TAC `i:K = c` THEN
      ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(\x:A#(K->A). SND x (i:K)) = (\y:K->A. y i) o SND`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `product_topology k (top:K->A topology)` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_SND; CONTINUOUS_MAP_PRODUCT_PROJECTION];
      MATCH_MP_TAC CONTINUOUS_MAP_PRODUCT_PROJECTION THEN
      REWRITE_TAC[IN_INSERT];
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_PRODUCT_PROJECTION THEN
      ASM_REWRITE_TAC[IN_INSERT]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_isomorphisms; homeomorphic_maps] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; PRODUCT_GROUP; PROD_GROUP;
              TOPSPACE_PROD_TOPOLOGY; TOPSPACE_PRODUCT_TOPOLOGY; SUBSET;
              FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
              IN_CARTESIAN_PRODUCT; extensional_arb_lemma; o_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[RESTRICTION; IN_INSERT; FST; SND; PAIR_EQ; FUN_EQ_THM] THEN
  REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

let insert_glue_tm = `\p:A#(K->A). RESTRICTION ((c:K) INSERT k)
                (\i:K. if i = c then FST p else SND p i)`;;

let insert_split_tm = `\x:K->A. (x (c:K),RESTRICTION k x)`;;

let insert_prod_tm = `prod_group ((G:K->A group) c) (product_group k G)`;;

let insert_product_tm = `product_group ((c:K) INSERT k) (G:K->A group)`;;

let insert_measure_tm = `prod_measure ((m:K->A measure_space) c)
  (mm:(K->A)measure_space)`;;

(* ------------------------------------------------------------------------- *)
(* Haar measure on a finite product of groups (induction on the index set).  *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_PRODUCT_GROUP =
  let re_lemma = prove
   (`!h:K->A. RESTRICTION {} h = (\i. ARB)`,
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; NOT_IN_EMPTY]) in
  let empty_lemma = prove
   (`!(G:K->A group) (top:K->A topology).
       haar_measure (product_group {} G) (product_topology {} top)
                    (counting_measure {(\i:K. ARB:A)}) /\
       !s:K->A->bool.
         cartesian_product {} s IN
         measure_finite (counting_measure {(\i:K. ARB:A)}) /\
         measure_value (counting_measure {(\i:K. ARB:A)})
                       (cartesian_product {} s) = &1`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[haar_measure; PRODUCT_TOPOLOGY_EMPTY_DISCRETE;
                CARTESIAN_PRODUCT_EMPTY; COUNTING_MEASURE; IN_ELIM_THM;
                SUBSET_REFL; FINITE_SING; CARD_SING;
                LOCALLY_COMPACT_SPACE_DISCRETE_TOPOLOGY;
                HAUSDORFF_SPACE_DISCRETE_TOPOLOGY] THEN
    REWRITE_TAC[topological_group; left_invariant_measure; measure_null;
                PRODUCT_GROUP; CARTESIAN_PRODUCT_EMPTY; COUNTING_MEASURE;
                TOPSPACE_DISCRETE_TOPOLOGY; re_lemma; CONTINUOUS_MAP_CONST;
                IN_SING; IN_ELIM_THM; SUBSET_REFL; FINITE_SING; CARD_SING;
                REAL_OF_NUM_EQ; ARITH_EQ] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[radon_measure; COUNTING_MEASURE; TOPSPACE_DISCRETE_TOPOLOGY;
                  OPEN_IN_DISCRETE_TOPOLOGY; IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THENL
       [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
        REWRITE_TAC[TOPSPACE_DISCRETE_TOPOLOGY];
        X_GEN_TAC `s:(K->A)->bool` THEN DISCH_TAC THEN
        EXISTS_TAC `s:(K->A)->bool` THEN
        REWRITE_TAC[DIFF_EQ_EMPTY; UNION_EMPTY; MEASURE_NULL_EMPTY] THEN
        FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o REWRITE_RULE[SET_RULE
          `!(s:(K->A)->bool) a. s SUBSET {a} <=> s = {} \/ s = {a}`]) THEN
        REWRITE_TAC[BOREL_IN_EMPTY] THEN
        MP_TAC(ISPEC `discrete_topology {(\i:K. ARB:A)}` BOREL_IN_TOPSPACE) THEN
        REWRITE_TAC[TOPSPACE_DISCRETE_TOPOLOGY];
        GEN_TAC THEN
        DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
        REWRITE_TAC[TOPSPACE_DISCRETE_TOPOLOGY] THEN
        MESON_TAC[FINITE_SUBSET; FINITE_SING];
        REPEAT STRIP_TAC THEN EXISTS_TAC `s:(K->A)->bool` THEN
        ASM_REWRITE_TAC[SUBSET_REFL; REAL_LT_ADDR];
        REPEAT STRIP_TAC THEN EXISTS_TAC `u:(K->A)->bool` THEN
        SUBGOAL_THEN `FINITE(u:(K->A)->bool)` ASSUME_TAC THENL
         [ASM_MESON_TAC[FINITE_SUBSET; FINITE_SING]; ALL_TAC] THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_IMP_COMPACT_IN THEN
          ASM_REWRITE_TAC[TOPSPACE_DISCRETE_TOPOLOGY];
          REWRITE_TAC[SUBSET_REFL];
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`counting_measure {(\i:K. ARB:A)}`;
                     `(\y:K->A. (\i:K. ARB:A))`; `{(\i:K. ARB:A)}`]
             PUSHFORWARD_MEASURE_EQ_SELF) THEN
      REWRITE_TAC[COUNTING_MEASURE; IN_SING] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `t:(K->A)->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[SET_RULE `!(a:K->A) t. t SUBSET {a}
                               ==> {x | x = a /\ a IN t} = t`]]) in
  let img_lemma = prove
   (`!(c:K) (k:K->bool) (s:K->A->bool).
       ~(c IN k)
       ==> IMAGE (\x:K->A. (x c,RESTRICTION k x))
                 (cartesian_product (c INSERT k) s) =
           s c CROSS cartesian_product k s`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_IMAGE; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`y:A`; `z:K->A`] THEN EQ_TAC THENL
     [REWRITE_TAC[LEFT_IMP_EXISTS_THM; PAIR_EQ] THEN X_GEN_TAC `x:K->A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)
        MP_TAC) THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; extensional_arb_lemma; RESTRICTION;
        IN_INSERT] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; extensional_arb_lemma] THEN STRIP_TAC
        THEN
      EXISTS_TAC
       `RESTRICTION (c INSERT k) (\i:K. if i = c then y else z i):K->A` THEN
      REWRITE_TAC[PAIR_EQ; FUN_EQ_THM; IN_CARTESIAN_PRODUCT;
        extensional_arb_lemma;
                  RESTRICTION; IN_INSERT] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[]]) in
  let pg_lemma = prove
   (`!(P:B group) (Q:C group) (g:B->C) (f:C->B) (t:C->bool).
       group_isomorphisms (P,Q) (g,f) /\ t SUBSET group_carrier Q
       ==> (!x. x IN group_carrier P ==> g x IN group_carrier Q) /\
           {x | x IN group_carrier P /\ g x IN t} = IMAGE f t`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[group_isomorphisms; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THEN STRIP_TAC THEN ASM_SMT_TAC[]) in
  let hc_lemma = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (s:A->bool).
       haar_measure G top m /\ s IN measure_finite m
       ==> s SUBSET group_carrier G`,
    REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure; left_invariant_measure] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC MEASURE_FINITE_SUBSET_CARRIER THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(k:K->bool) (G:K->A group) (top:K->A topology) (m:K->A measure_space).
          FINITE k /\
          (!i. i IN k
               ==> haar_measure (G i) (top i) (m i) /\ second_countable (top i))
          ==> ?mm. haar_measure (product_group k G) (product_topology k top) mm
            /\
                   !s:K->A->bool.
                       (!i. i IN k ==> s i IN measure_finite (m i))
                       ==> cartesian_product k s IN measure_finite mm /\
                           measure_value mm (cartesian_product k s) =
                           product k (\i. measure_value (m i) (s i))`,
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
      EXISTS_TAC `counting_measure {(\i:K. ARB:A)}` THEN
      REWRITE_TAC[empty_lemma; NOT_IN_EMPTY; CONJUNCT1 PRODUCT_CLAUSES];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:K`; `k:K->bool`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC
     [`G:K->A group`; `top:K->A topology`; `m:K->A measure_space`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`G:K->A group`; `top:K->A topology`; `m:K->A measure_space`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `mm:(K->A)measure_space` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `second_countable (product_topology k (top:K->A topology))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
      ASM_SIMP_TAC[FINITE_IMP_COUNTABLE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(G:K->A group) c`; `product_group k (G:K->A group)`;
      `(top:K->A topology) c`; `product_topology k (top:K->A topology)`;
      `(m:K->A measure_space) c`; `mm:(K->A)measure_space`]
      HAAR_MEASURE_PROD_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      ASSUME_TAC(CONJUNCT1(REWRITE_RULE[left_invariant_measure]
       (CONJUNCT1(funpow 4 CONJUNCT2 (REWRITE_RULE[haar_measure] th)))))) THEN
    MP_TAC(ISPECL [`G:K->A group`; `top:K->A topology`; `c:K`; `k:K->bool`]
      product_group_insert_lemma) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC
     `pushforward_measure
       (\p:A#(K->A). RESTRICTION (c INSERT k)
          (\i:K. if i = c then FST p else SND p i))
       (group_carrier (product_group (c INSERT k) (G:K->A group)))
       (prod_measure ((m:K->A measure_space) c) (mm:(K->A)measure_space))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN MAP_EVERY
       EXISTS_TAC
       [insert_prod_tm; `prod_topology ((top:K->A topology) c) (product_topology
         k top)`]
      THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_ISOMORPHISMS_IMP_ISOMORPHISM;
        MATCH_MP_TAC HOMEOMORPHIC_MAPS_IMP_MAP] THEN
      EXISTS_TAC insert_split_tm THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `s:K->A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:K->A->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `cartesian_product ((c:K) INSERT k) (s:K->A->bool) SUBSET
      group_carrier (product_group (c INSERT k) (G:K->A group))`
    ASSUME_TAC THENL
     [REWRITE_TAC[PRODUCT_GROUP; SUBSET_CARTESIAN_PRODUCT; FORALL_IN_INSERT]
       THEN
      DISJ2_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC hc_lemma THEN MAP_EVERY EXISTS_TAC
         [`(top:K->A topology) c`; `(m:K->A measure_space) c`] THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `i:K` THEN DISCH_TAC THEN MATCH_MP_TAC hc_lemma THEN
        MAP_EVERY EXISTS_TAC
         [`(top:K->A topology) i`; `(m:K->A measure_space) i`] THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [insert_prod_tm; insert_product_tm; insert_glue_tm;
      insert_split_tm;
      `cartesian_product ((c:K) INSERT k) (s:K->A->bool)`] pg_lemma) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE)] THEN
    MP_TAC(ISPECL [insert_glue_tm; `group_carrier (product_group ((c:K) INSERT
      k)
      (G:K->A group))`; insert_measure_tm] PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[img_lemma; PROD_MEASURE_RECTANGLE; PRODUCT_CLAUSES]);;

(* RADON_MEASURE_PUSHFORWARD_HOMEOMORPHIC: the transport of a Radon measure
   by a homeomorphism (pushforward onto the topological space). *)
let RADON_MEASURE_PUSHFORWARD_HOMEOMORPHIC = prove
 (`!(top:A topology) (top':B topology) (f:A->B) (g:B->A)
    (m:A measure_space).
        radon_measure top m /\ homeomorphic_maps (top,top') (f,g)
        ==> radon_measure top' (pushforward_measure f (topspace top') m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure; measure_null] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
    ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HOMEOMORPHIC_MAPS_IMP_MAP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HOMEOMORPHIC_MAPS_IMP_MAP o
    GEN_REWRITE_RULE I [HOMEOMORPHIC_MAPS_SYM]) THEN
  SUBGOAL_THEN
   `(!x:A. x IN measure_carrier m ==> (f:A->B) x IN topspace top') /\
    (!t. t SUBSET topspace top'
         ==> {x:A | x IN measure_carrier m /\ (f:A->B) x IN t} =
             IMAGE g t) /\
    (!t. t SUBSET topspace top'
         ==> {x:A | x IN topspace top /\ (f:A->B) x IN t} =
             IMAGE g t) /\
    (!s. s SUBSET topspace top ==> IMAGE (g:B->A) (IMAGE f s) = s) /\
    (!s. s SUBSET topspace top ==> IMAGE (f:A->B) s SUBSET topspace top') /\
    (!s u. s SUBSET topspace top' /\ IMAGE (g:B->A) s SUBSET u
           ==> s SUBSET IMAGE (f:A->B) u) /\
    (!k u. u SUBSET topspace top' /\ k SUBSET IMAGE (g:B->A) u
           ==> IMAGE (f:A->B) k SUBSET u) /\
    (!s t. s SUBSET topspace top' /\ t SUBSET topspace top
           ==> (s DIFF IMAGE (f:A->B) t) UNION (IMAGE f t DIFF s) SUBSET
               topspace top' /\
               IMAGE (g:B->A) ((s DIFF IMAGE f t) UNION (IMAGE f t DIFF s)) =
               (IMAGE g s DIFF t) UNION (t DIFF IMAGE g s))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `top':B topology`; `f:A->B`]
      CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    MP_TAC(ISPECL [`top':B topology`; `top:A topology`; `g:B->A`]
      CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bor") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "app") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cpt") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "out") (LABEL_TAC "inn")) THEN
  REWRITE_TAC[MATCH_MP PUSHFORWARD_MEASURE (ASSUME
   `!x:A. x IN measure_carrier m ==> (f:A->B) x IN topspace top'`)] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:B->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[] THEN REMOVE_THEN "bor" MATCH_MP_TAC THEN
    MATCH_MP_TAC BOREL_IN_HOMEOMORPHIC_MAP_IMAGE THEN
    EXISTS_TAC `top':B topology` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `s:B->bool` THEN STRIP_TAC THEN
    UNDISCH_TAC
     `{x:A | x IN measure_carrier m /\ (f:A->B) x IN s} IN measure_sets m` THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "app" (MP_TAC o SPEC `IMAGE (g:B->A) s`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
    EXISTS_TAC `IMAGE (f:A->B) t` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC BOREL_IN_HOMEOMORPHIC_MAP_IMAGE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `k:B->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[] THEN REMOVE_THEN "cpt" MATCH_MP_TAC THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top':B topology` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`s:B->bool`; `e:real`] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `{x:A | x IN measure_carrier m /\ (f:A->B) x IN s} IN measure_finite m`
    THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "out" (MP_TAC o SPECL [`IMAGE (g:B->A) s`; `e:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    EXISTS_TAC `IMAGE (f:A->B) u` THEN
    ASM_SIMP_TAC[HOMEOMORPHIC_MAP_OPENNESS];
    MAP_EVERY X_GEN_TAC [`u:B->bool`; `b:real`] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "inn" (MP_TAC o SPECL [`IMAGE (g:B->A) u`; `b:real`]) THEN
    MP_TAC(ISPECL [`g:B->A`; `top':B topology`; `top:A topology`;
      `u:B->bool`] HOMEOMORPHIC_MAP_OPENNESS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    EXISTS_TAC `IMAGE (f:A->B) k` THEN
    ASM_SIMP_TAC[HOMEOMORPHIC_MAP_COMPACTNESS]]);;

(* HAAR_MEASURE_PRODUCT_HOMEOMORPHISM_MULTIPLE (Radon for finite on compacts,
   nonzero for open positive). If multiplication is a homeomorphism from
   t x s onto a second countable G for subgroups t, s, m is a left and right
   invariant Haar measure on G, mt a Haar measure on t and ms a nonzero right
   invariant Radon measure on s, then m is a positive multiple of the
   pushforward of mt x ms by multiplication on the Borel sets. *)
let HAAR_MEASURE_PRODUCT_HOMEOMORPHISM_MULTIPLE =
  let hc_topopp = prove
   (`!(G:A group) (top:A topology).
       topological_group G top ==> topological_group (opposite_group G) top`,
    REPEAT GEN_TAC THEN REWRITE_TAC[topological_group; OPPOSITE_GROUP] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\z. group_mul (G:A group) (SND z) (FST z)) =
      (\z. group_mul G (FST z) (SND z)) o (\z:A#A. SND z,FST z)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology top top:(A#A)topology` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; ETA_AX] THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND]) in
  let hc_lr = prove
   (`!(G:A group) (m:A measure_space) a b.
       left_invariant_measure G m /\ right_invariant_measure G m /\
       a IN group_carrier G /\ b IN group_carrier G
       ==> !v. v SUBSET group_carrier G
               ==> ({x | x IN group_carrier G /\
                         group_mul G (group_mul G a x) b IN v}
                    IN measure_sets m <=> v IN measure_sets m) /\
                   ({x | x IN group_carrier G /\
                         group_mul G (group_mul G a x) b IN v}
                    IN measure_finite m <=> v IN measure_finite m) /\
                   measure_value m
                    {x | x IN group_carrier G /\
                         group_mul G (group_mul G a x) b IN v} =
                   measure_value m v`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[left_invariant_measure; right_invariant_measure] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `group_mul G (a:A)`;
                   `group_carrier G:A->bool`] PUSHFORWARD_MEASURE_EQ_SELF) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. group_mul G x b`;
                   `group_carrier G:A->bool`] PUSHFORWARD_MEASURE_EQ_SELF) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT DISCH_TAC THEN
    X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{x | x IN group_carrier (G:A group) /\
           group_mul G (group_mul G a x) b IN (v:A->bool)} =
      {x | x IN group_carrier G /\
           group_mul G a x IN
           {y | y IN group_carrier G /\ group_mul G y b IN v}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{y | y IN group_carrier G /\ group_mul G y b IN v} SUBSET
      group_carrier (G:A group)`
    ASSUME_TAC THENL [SET_TAC[]; ASM_SIMP_TAC[]]) in
  let hc_gmul = prove
   (`!(G:A group) (t:A->bool) (s:A->bool) (g:A->A#A) a1 a2 x.
       t subgroup_of G /\ s subgroup_of G /\ a1 IN t /\ a2 IN s /\
       x IN group_carrier G /\ FST(g x) IN t /\ SND(g x) IN s /\
       group_mul G (FST(g x)) (SND(g x)) = x /\
       (!z1 z2. z1 IN t /\ z2 IN s ==> g(group_mul G z1 z2) = (z1,z2))
       ==> g(group_mul G (group_mul G a1 x) a2) =
           (group_mul G a1 (FST(g x)),group_mul G (SND(g x)) a2)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(!y:A. y IN t ==> y IN group_carrier G) /\
                  (!y:A. y IN s ==> y IN group_carrier G)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!u v. u IN group_carrier (G:A group) /\ v IN group_carrier G
            ==> group_mul G (group_mul G a1 (group_mul G u v)) a2 =
                group_mul G (group_mul G a1 u) (group_mul G v a2)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(a1:A) IN group_carrier G /\ a2 IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G a1 x) a2 =
      group_mul G (group_mul G a1 (FST((g:A->A#A) x)))
                  (group_mul G (SND(g x)) a2)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL
        [`FST((g:A->A#A) x)`; `SND((g:A->A#A) x)`]) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBGROUP_MUL]]) in
  let hc_leftinv = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (t:A->bool)
      (s:A->bool) (g:A->A#A).
       left_invariant_measure G m /\ right_invariant_measure G m /\
       topspace top = group_carrier G /\ t subgroup_of G /\ s subgroup_of G /\
       homeomorphic_maps
        (prod_topology (subtopology top t) (subtopology top s),top)
        ((\z. group_mul G (FST z) (SND z)),g)
       ==> left_invariant_measure
            (prod_group (subgroup_generated G t)
                        (opposite_group (subgroup_generated G s)))
            (pushforward_measure g (t CROSS s) m)`,
    let hcross = prove
     (`!p:A#A s t. p IN s CROSS t <=> FST p IN s /\ SND p IN t`,
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(!y:A. y IN t ==> y IN group_carrier G) /\
                  (!y:A. y IN s ==> y IN group_carrier G)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `topspace (prod_topology (subtopology top t) (subtopology top s)) =
      (t:A->bool) CROSS s`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_SUBTOPOLOGY] THEN
      BINOP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!y. y IN group_carrier G ==> FST((g:A->A#A) y) IN t /\ SND(g y) IN s`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; hcross];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z1 z2. z1 IN t /\ z2 IN s ==> (g:A->A#A)(group_mul G z1 z2) = (z1,z2)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `(z1:A,z2:A)`) THEN
      ASM_REWRITE_TAC[IN_CROSS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`g:A->A#A`; `(t:A->bool) CROSS (s:A->bool)`;
                   `m:A measure_space`]
      PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[hcross]; STRIP_TAC] THEN
    REWRITE_TAC[left_invariant_measure] THEN
    ASM_SIMP_TAC[CONJUNCT1 PROD_GROUP; OPPOSITE_GROUP;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (prod_group (subgroup_generated G t)
                 (opposite_group (subgroup_generated (G:A group) s))) (a1,a2) =
      (\z:A#A. group_mul G a1 (FST z),group_mul G (SND z) a2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; PROD_GROUP] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
      REWRITE_TAC[OPPOSITE_GROUP_MUL; SUBGROUP_GENERATED];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`pushforward_measure (g:A->A#A) (t CROSS s) m`;
      `\z:A#A. group_mul G a1 (FST z),group_mul G (SND z) a2`;
      `(t:A->bool) CROSS (s:A->bool)`] PUSHFORWARD_MEASURE_EQ_SELF) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    X_GEN_TAC `w:A#A->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `{x | x IN group_carrier G /\ (g:A->A#A) x IN t CROSS s /\
           (group_mul G a1 (FST (g x)),group_mul G (SND (g x)) a2) IN w} =
      {x | x IN group_carrier G /\
           group_mul G (group_mul G a1 x) a2 IN
           {y | y IN group_carrier G /\ g y IN w}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `t:A->bool`; `s:A->bool`; `g:A->A#A`;
                     `a1:A`; `a2:A`; `x:A`] hc_gmul) THEN
      ASM_SIMP_TAC[hcross; GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{z | z IN (t:A->bool) CROSS s /\
           (group_mul G a1 (FST z),group_mul G (SND z) a2) IN w} SUBSET
      t CROSS s`
    (fun th -> REWRITE_TAC[th]) THENL [SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a1:A`; `a2:A`]
      hc_lr) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
      `{y | y IN group_carrier G /\ (g:A->A#A) y IN w}`) THEN
    ANTS_TAC THENL [SET_TAC[]; SIMP_TAC[]]) in
  let hc_pullhaar = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (t:A->bool)
      (s:A->bool) (g:A->A#A).
       haar_measure G top m /\ right_invariant_measure G m /\
       t subgroup_of G /\ s subgroup_of G /\
       homeomorphic_maps
        (prod_topology (subtopology top t) (subtopology top s),top)
        ((\z. group_mul G (FST z) (SND z)),g)
       ==> haar_measure
            (prod_group (subgroup_generated G t)
                        (opposite_group (subgroup_generated G s)))
            (prod_topology (subtopology top t) (subtopology top s))
            (pushforward_measure g (t CROSS s) m)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
    SUBGOAL_THEN
     `topspace (prod_topology (subtopology top t) (subtopology top s)) =
      (t:A->bool) CROSS (s:A->bool)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_SUBTOPOLOGY] THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET;
                   SET_RULE `(t:A->bool) SUBSET u ==> u INTER t = t`];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN group_carrier G ==> (g:A->A#A) x IN t CROSS s`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE o
        CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    REWRITE_TAC[haar_measure] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_GROUP_PROD_GROUP THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_SUBGROUP; hc_topopp];
      MP_TAC(ISPECL
       [`prod_topology (subtopology top t) (subtopology top s):(A#A)topology`;
        `top:A topology`] HOMEOMORPHIC_LOCALLY_COMPACT_SPACE) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[homeomorphic_space] THEN
        MAP_EVERY EXISTS_TAC
         [`\z:A#A. group_mul (G:A group) (FST z) (SND z)`; `g:A->A#A`] THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL
       [`prod_topology (subtopology top t) (subtopology top s):(A#A)topology`;
        `top:A topology`] HOMEOMORPHIC_HAUSDORFF_SPACE) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[homeomorphic_space] THEN
        MAP_EVERY EXISTS_TAC
         [`\z:A#A. group_mul (G:A group) (FST z) (SND z)`; `g:A->A#A`] THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`top:A topology`;
         `prod_topology (subtopology top t) (subtopology top s):(A#A)topology`;
         `g:A->A#A`; `\z:A#A. group_mul (G:A group) (FST z) (SND z)`;
         `m:A measure_space`] RADON_MEASURE_PUSHFORWARD_HOMEOMORPHIC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ONCE_REWRITE_TAC[HOMEOMORPHIC_MAPS_SYM] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC hc_leftinv THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`g:A->A#A`; `(t:A->bool) CROSS (s:A->bool)`;
                     `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[measure_null; CONJUNCT1 PROD_GROUP; OPPOSITE_GROUP;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP; IN_ELIM_THM;
                   SUBSET_REFL] THEN
      SUBGOAL_THEN
       `{x | x IN group_carrier G /\ (g:A->A#A) x IN t CROSS s} =
        group_carrier G`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(SET_RULE
         `(!x:A. x IN u ==> P x) ==> {x | x IN u /\ P x} = u`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `~measure_null m (group_carrier (G:A group))` THEN
      ASM_SIMP_TAC[measure_null]]) in
  prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (t:A->bool)
     (s:A->bool) (mt:A measure_space) (ms:A measure_space).
      haar_measure G top m /\ right_invariant_measure G m /\
      second_countable top /\ t subgroup_of G /\ s subgroup_of G /\
      haar_measure (subgroup_generated G t) (subtopology top t) mt /\
      radon_measure (subtopology top s) ms /\
      right_invariant_measure (subgroup_generated G s) ms /\
      ~measure_null ms s /\
      homeomorphic_map
       (prod_topology (subtopology top t) (subtopology top s),top)
       (\z. group_mul G (FST z) (SND z))
      ==> ?c. &0 < c /\
              !u. borel_in top u
                  ==> (u IN measure_finite m <=>
                       u IN measure_finite
                            (pushforward_measure
                              (\z. group_mul G (FST z) (SND z))
                              (group_carrier G) (prod_measure mt ms))) /\
                      measure_value m u =
                      c * measure_value
                           (pushforward_measure
                             (\z. group_mul G (FST z) (SND z))
                             (group_carrier G) (prod_measure mt ms)) u`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `g:A->A#A` o
      GEN_REWRITE_RULE I [HOMEOMORPHIC_MAP_MAPS]) THEN
    MP_TAC(ASSUME `haar_measure (G:A group) top (m:A measure_space)`) THEN
    REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `t:A->bool`; `s:A->bool`; `g:A->A#A`] hc_pullhaar) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [haar_measure] th)) THEN
    MP_TAC(ASSUME `homeomorphic_maps
        (prod_topology (subtopology (top:A topology) (t:A->bool))
                       (subtopology top (s:A->bool)),top)
        ((\z:A#A. group_mul (G:A group) (FST z) (SND z)),(g:A->A#A))`) THEN
    REWRITE_TAC[homeomorphic_maps] THEN STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [UNDISCH_TAC `topological_group (G:A group) top` THEN
      SIMP_TAC[topological_group];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `topspace (prod_topology (subtopology top t) (subtopology top s)) =
      (t:A->bool) CROSS (s:A->bool)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_SUBTOPOLOGY] THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET;
                   SET_RULE `(t:A->bool) SUBSET u ==> u INTER t = t`];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
    ASSUME_TAC THENL
     [UNDISCH_TAC `left_invariant_measure (G:A group) (m:A measure_space)` THEN
      SIMP_TAC[left_invariant_measure];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_carrier (prod_measure (mt:A measure_space) (ms:A measure_space)) =
      (t:A->bool) CROSS (s:A->bool)`
    ASSUME_TAC THENL
     [REWRITE_TAC[PROD_MEASURE_CARRIER] THEN
      MP_TAC(ASSUME `haar_measure (subgroup_generated G t)
        (subtopology top t) (mt:A measure_space)`) THEN
      MP_TAC(ASSUME `right_invariant_measure (subgroup_generated G s)
        (ms:A measure_space)`) THEN
      REWRITE_TAC[haar_measure; left_invariant_measure;
                  right_invariant_measure] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `haar_measure (opposite_group (subgroup_generated G s))
        (subtopology top s) (ms:A measure_space)`
    ASSUME_TAC THENL
     [REWRITE_TAC[haar_measure] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC hc_topopp THEN MATCH_MP_TAC TOPOLOGICAL_GROUP_SUBGROUP THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC `locally_compact_space
          (prod_topology (subtopology (top:A topology) (t:A->bool))
                         (subtopology top (s:A->bool)))` THEN
        ASM_REWRITE_TAC[LOCALLY_COMPACT_SPACE_PROD_TOPOLOGY;
                        CROSS_EQ_EMPTY] THEN
        SUBGOAL_THEN `~((t:A->bool) = {}) /\ ~((s:A->bool) = {})`
         (fun th -> REWRITE_TAC[th]) THENL
         [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN CONJ_TAC THEN
          EXISTS_TAC `group_id (G:A group)` THENL
           [UNDISCH_TAC `(t:A->bool) subgroup_of G`;
            UNDISCH_TAC `(s:A->bool) subgroup_of G`] THEN
          SIMP_TAC[subgroup_of];
          SIMP_TAC[]];
        ASM_SIMP_TAC[HAUSDORFF_SPACE_SUBTOPOLOGY];
        ASM_REWRITE_TAC[];
        UNDISCH_TAC `right_invariant_measure (subgroup_generated G s)
          (ms:A measure_space)` THEN
        REWRITE_TAC[left_invariant_measure; right_invariant_measure;
                    OPPOSITE_GROUP];
        ASM_SIMP_TAC[OPPOSITE_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subgroup_generated G (t:A->bool)`;
                   `opposite_group (subgroup_generated G (s:A->bool))`;
                   `subtopology top (t:A->bool)`; `subtopology top (s:A->bool)`;
                   `mt:A measure_space`; `ms:A measure_space`]
      HAAR_MEASURE_PROD_GROUP) THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`prod_group (subgroup_generated G (t:A->bool))
                     (opposite_group (subgroup_generated G (s:A->bool)))`;
                   `prod_topology (subtopology (top:A topology) (t:A->bool))
                      (subtopology top (s:A->bool))`;
                   `prod_measure (mt:A measure_space) (ms:A measure_space)`;
                   `pushforward_measure (g:A->A#A) ((t:A->bool) CROSS s)
                      (m:A measure_space)`]
      HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_PROD_TOPOLOGY;
                 SECOND_COUNTABLE_SUBTOPOLOGY] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uniq")))) THEN
    EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
        (fun th -> lhs(concl th) = `topspace (top:A topology)`)) THEN
      MATCH_MP_TAC BOREL_IN_SUBSET_TOPSPACE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `w = {z | z IN (t:A->bool) CROSS (s:A->bool) /\
                         group_mul (G:A group) (FST z) (SND z) IN u}` THEN
    SUBGOAL_THEN
     `borel_in (prod_topology (subtopology (top:A topology) (t:A->bool))
                  (subtopology top (s:A->bool))) (w:A#A->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`prod_topology (subtopology (top:A topology) (t:A->bool))
           (subtopology top (s:A->bool))`; `top:A topology`;
        `\z:A#A. group_mul (G:A group) (FST z) (SND z)`; `u:A->bool`]
       BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "w" THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:A#A->bool) SUBSET t CROSS s` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `{x | x IN group_carrier G /\ (g:A->A#A) x IN w} = u`
    ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN group_carrier G` THENL
       [SUBGOAL_THEN `(g:A->A#A) x IN t CROSS s /\
                      group_mul G (FST((g:A->A#A) x)) (SND(g x)) = x`
         (fun th -> REWRITE_TAC[th]) THEN
        UNDISCH_TAC `continuous_map
          (top,prod_topology (subtopology top (t:A->bool))
                             (subtopology top (s:A->bool))) (g:A->A#A)` THEN
        UNDISCH_TAC `!y:A. y IN topspace top
          ==> group_mul (G:A group) (FST((g:A->A#A) y)) (SND(g y)) = y` THEN
        ASM_REWRITE_TAC[continuous_map] THEN ASM_SIMP_TAC[];
        UNDISCH_TAC `(u:A->bool) SUBSET group_carrier G` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(w:A#A->bool) IN measure_sets (prod_measure (mt:A measure_space) ms) /\
      w IN measure_sets (pushforward_measure (g:A->A#A) (t CROSS s)
                          (m:A measure_space))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `haar_measure
          (prod_group (subgroup_generated G (t:A->bool))
                     (opposite_group (subgroup_generated G (s:A->bool))))
          (prod_topology (subtopology (top:A topology) t) (subtopology top s))
          (prod_measure (mt:A measure_space) ms)` THEN
        REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `radon_measure
          (prod_topology (subtopology (top:A topology) (t:A->bool))
                         (subtopology top (s:A->bool)))
          (pushforward_measure (g:A->A#A) (t CROSS s) (m:A measure_space))` THEN
        REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\z:A#A. group_mul (G:A group) (FST z) (SND z)`;
                   `group_carrier (G:A group)`;
                   `prod_measure (mt:A measure_space) (ms:A measure_space)`]
      PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL
     [MP_TAC(MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE (ASSUME
       `continuous_map
         (prod_topology (subtopology (top:A topology) (t:A->bool))
                        (subtopology top (s:A->bool)),top)
         (\z:A#A. group_mul (G:A group) (FST z) (SND z))`)) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`g:A->A#A`; `(t:A->bool) CROSS (s:A->bool)`;
                   `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL
     [MP_TAC(MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE (ASSUME
       `continuous_map
         (top,prod_topology (subtopology (top:A topology) (t:A->bool))
                            (subtopology top (s:A->bool))) (g:A->A#A)`)) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      STRIP_TAC] THEN
    REMOVE_THEN "uniq" (MP_TAC o SPEC `w:A#A->bool`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]
  );;

(* HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL (Haar measures on the factors
   are assumed to exist, and the real form for nonneg integrable g and f j).
   H is a second countable group with Haar measure nu, continuous homs
   q i : H -> A i (finitely many i IN a) and p j : H -> G j (j IN k) with
   compact open subgroups U j, such that H looks like the restricted
   product of the A i and the G j over the U j (the sets where p j b IN U j
   off a finite s are open, (q,p) hits every point of each such box, and
   the boxes of compact sets, equal to U j for almost all j, are compact).
   Then there are Haar measures nua on the product of the A i and nug j on
   G j with nug j (U j) = 1 such that the integral over H of
   g(q b) * product of f j (p j b) over j IN s, cut down to the box
   p j b IN U j off s, is the integral of g times the product of the
   integrals of the f j. *)
let HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL =
  let hr_agree = prove
   (`!(top:A topology) (m:A measure_space) (m':A measure_space) c.
       radon_measure top m /\
       (!s. borel_in top s
            ==> s IN measure_sets m' /\
                (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = c * measure_value m s)
       ==> !s. s IN measure_sets m
               ==> s IN measure_sets m' /\
                   (s IN measure_finite m' <=> s IN measure_finite m) /\
                   measure_value m' s = c * measure_value m s`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "B")) THEN
    X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    SUBGOAL_THEN
     `?t. borel_in top t /\
          measure_null (m:A measure_space) ((s DIFF t) UNION (t DIFF s))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?b. borel_in top b /\ ((s:A->bool) DIFF t) UNION (t DIFF s) SUBSET b /\
          measure_null (m:A measure_space) b`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC RADON_MEASURE_NULL_BOREL_HULL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "B" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `borel_in top (b:A->bool)`))) THEN
    USE_THEN "B" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (MATCH_MP BOREL_IN_DIFF
       (CONJ (ASSUME `borel_in top (t:A->bool)`)
             (ASSUME `borel_in top (b:A->bool)`))))) THEN
    SUBGOAL_THEN `measure_null (m':A measure_space) b` ASSUME_TAC THENL
     [UNDISCH_TAC `measure_null (m:A measure_space) b` THEN
      REWRITE_TAC[measure_null] THEN ASM_SIMP_TAC[REAL_MUL_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_null (m:A measure_space) (s INTER b) /\
                  measure_null (m':A measure_space) (s INTER b)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_NULL_SUBSET; INTER_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(t DIFF b:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_SMT_TAC[BOREL_IN_DIFF]; ALL_TAC] THEN
    SUBGOAL_THEN `s:A->bool = (t DIFF b) UNION (s INTER b)` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `DISJOINT (t DIFF b:A->bool) (s INTER b)` ASSUME_TAC THENL
     [SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_SETS_UNION; MEASURE_NULL_IMP_SETS;
                 MEASURE_FINITE_DISJOINT_UNION; MEASURE_NULL_IMP_FINITE] THEN
    ASM_CASES_TAC `(t DIFF b:A->bool) IN measure_finite m` THENL
     [ASM_SIMP_TAC[MEASURE_VALUE_DISJOINT_UNION; MEASURE_NULL_IMP_FINITE] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[measure_null]) THEN
      ASM_REWRITE_TAC[REAL_ADD_RID];
      SUBGOAL_THEN
       `~((t DIFF b) UNION (s INTER b) IN measure_finite (m:A measure_space)) /\
        ~((t DIFF b) UNION (s INTER b) IN measure_finite (m':A measure_space))`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[MEASURE_FINITE_DISJOINT_UNION; MEASURE_NULL_IMP_SETS];
        ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE; REAL_MUL_RZERO]]]) in
  let hr_agreeint = prove
   (`!(top:A topology) (m:A measure_space) (m':A measure_space) (f:A->real).
       radon_measure top m /\ measure_carrier m' = measure_carrier m /\
       (!s. borel_in top s
            ==> s IN measure_sets m' /\
                (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = measure_value m s) /\
       measure_real_integrable m f
       ==> measure_real_integrable m' f /\
           measure_real_integral m' f = measure_real_integral m f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`;
                   `m':A measure_space`; `&1:real`] hr_agree) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!t. {x | x IN measure_carrier m /\ t < (f:A->real) x}
          IN measure_sets m /\
          {x | x IN measure_carrier m /\ t < --f x} IN measure_sets m /\
          {x | x IN measure_carrier m /\ t < abs(f x)} IN measure_sets m`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN
      REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_SETS_LT_FROM_GT) THEN
      X_GEN_TAC `t:real` THEN
      SUBGOAL_THEN
       `{x | x IN measure_carrier m /\ t < --(f:A->real) x} =
        {x | x IN measure_carrier m /\ f x < --t}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM;
                    REAL_ARITH `!t y:real. t < --y <=> y < --t`];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `{x | x IN measure_carrier m /\ t < abs((f:A->real) x)} =
        {x | x IN measure_carrier m /\ t < f x} UNION
        {x | x IN measure_carrier m /\ f x < --t}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION;
                    REAL_ARITH `!t y:real. t < abs y <=> t < y \/ y < --t`] THEN
        GEN_TAC THEN CONV_TAC TAUT;
        ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_SETS_UNION];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable m' (f:A->real)` ASSUME_TAC THENL
     [UNDISCH_TAC `measure_real_integrable m (f:A->real)` THEN
      REWRITE_TAC[measure_real_integrable; MEASURE_MEASURABLE_REAL] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[measure_real_integral]) in
  let hr_haarscale = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) c.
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
  let hr_tensor2 =
    let measurable_real_mul = prove
     (`!(m:A measure_space) (f:A->real) (g:A->real).
          measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
          ==> measure_measurable m (lift o (\x. f x * g x))`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`m:A measure_space`;
        `\x:A. pastecart ((lift o (f:A->real)) x) ((lift o (g:A->real)) x)`;
        `\v:real^(1,1)finite_sum. lift(drop(fstcart v) * drop(sndcart v))`]
        MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC MEASURE_MEASURABLE_PASTECART THEN
          ASM_REWRITE_TAC[ETA_AX];
          GEN_TAC THEN REWRITE_TAC[LIFT_CMUL; LIFT_DROP] THEN
          MATCH_MP_TAC CONTINUOUS_MUL THEN
          REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
          SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]];
        REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]]) in
    let measurable_fst = prove
     (`!(m1:A measure_space) (m2:B measure_space) (f:A->real).
          sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
          measure_measurable m1 (lift o f)
          ==> measure_measurable (prod_measure m1 m2)
               (lift o (\w. f(FST w)))`,
      REWRITE_TAC[MEASURE_MEASURABLE_REAL; PROD_MEASURE_CARRIER] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `{w | w IN measure_carrier (m1:A measure_space) CROSS
                  measure_carrier (m2:B measure_space) /\
             t < (f:A->real)(FST w)} =
        {x | x IN measure_carrier m1 /\ t < f x} CROSS measure_carrier m2`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST] THEN
        MESON_TAC[];
        MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
        ASM_REWRITE_TAC[MEASURE_SETS_CARRIER]]) in
    let measurable_snd = prove
     (`!(m1:A measure_space) (m2:B measure_space) (f:B->real).
          sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
          measure_measurable m2 (lift o f)
          ==> measure_measurable (prod_measure m1 m2)
               (lift o (\w. f(SND w)))`,
      REWRITE_TAC[MEASURE_MEASURABLE_REAL; PROD_MEASURE_CARRIER] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `{w | w IN measure_carrier (m1:A measure_space) CROSS
                  measure_carrier (m2:B measure_space) /\
             t < (f:B->real)(SND w)} =
        measure_carrier m1 CROSS {y | y IN measure_carrier m2 /\ t < f y}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; SND] THEN
        MESON_TAC[];
        MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
        ASM_REWRITE_TAC[MEASURE_SETS_CARRIER]]) in
    let rmul = prove
     (`!m (f:Z->real) c.
         measure_real_integrable m f
         ==> measure_real_integrable m (\x. f x * c) /\
             measure_real_integral m (\x. f x * c) =
             measure_real_integral m f * c`,
      REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL]) in
    prove
     (`!(m1:A measure_space) (m2:B measure_space) (f:A->real) (h:B->real).
         sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
         (!x. x IN measure_carrier m1 ==> &0 <= f x) /\
         measure_real_integrable m1 f /\
         (!y. y IN measure_carrier m2 ==> &0 <= h y) /\
         measure_real_integrable m2 h
         ==> measure_real_integrable (prod_measure m1 m2)
               (\z. f(FST z) * h(SND z)) /\
             measure_real_integral (prod_measure m1 m2)
               (\z. f(FST z) * h(SND z)) =
             measure_real_integral m1 f * measure_real_integral m2 h`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                     `\z:A#B. (f:A->real)(FST z) * (h:B->real)(SND z)`]
        PROD_TONELLI_IFF) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
        BETA_TAC THEN REWRITE_TAC[FST; SND] THEN CONJ_TAC THENL
         [MATCH_MP_TAC measurable_real_mul THEN CONJ_TAC THENL
           [MATCH_MP_TAC measurable_fst; MATCH_MP_TAC measurable_snd] THEN
          ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE];
          ASM_SIMP_TAC[REAL_LE_MUL]];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o REWRITE_RULE[FST; SND] o BETA_RULE) THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; rmul; MEASURE_AE_TRIVIAL] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC) in
  let hr_tstep = prove
   (`!(G:K->A group) (top:K->A topology) (m:K->A measure_space)
      (mm:(K->A)measure_space) (c:K) (k:K->bool) (f:K->A->real).
       FINITE k /\ ~(c IN k) /\
       haar_measure (G c) (top c) (m c) /\ second_countable (top c) /\
       haar_measure (product_group k G) (product_topology k top) mm /\
       second_countable (product_topology k top) /\
       (!i. i IN c INSERT k
            ==> (!x. x IN group_carrier (G i) ==> &0 <= f i x) /\
                measure_real_integrable (m i) (f i)) /\
       measure_real_integrable mm (\z. product k (\i. f i (z i))) /\
       measure_real_integral mm (\z. product k (\i. f i (z i))) =
       product k (\i. measure_real_integral (m i) (f i))
       ==> measure_real_integrable
            (pushforward_measure
              (\p:A#(K->A). RESTRICTION (c INSERT k)
                 (\i:K. if i = c then FST p else SND p i))
              (group_carrier (product_group (c INSERT k) G))
              (prod_measure (m c) mm))
            (\z. product (c INSERT k) (\i. f i (z i))) /\
           measure_real_integral
            (pushforward_measure
              (\p:A#(K->A). RESTRICTION (c INSERT k)
                 (\i:K. if i = c then FST p else SND p i))
              (group_carrier (product_group (c INSERT k) G))
              (prod_measure (m c) mm))
            (\z. product (c INSERT k) (\i. f i (z i))) =
           product (c INSERT k) (\i. measure_real_integral (m i) (f i))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier ((m:K->A measure_space) c) = group_carrier (G c) /\
      measure_carrier (mm:(K->A)measure_space) =
      group_carrier (product_group k (G:K->A group))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
    MP_TAC(ISPECL [insert_glue_tm;
      `group_carrier (product_group ((c:K) INSERT k) (G:K->A group))`;
      `prod_measure ((m:K->A measure_space) c) (mm:(K->A)measure_space)`;
      `\z:K->A. product (c INSERT k) (\i. (f:K->A->real) i (z i))`]
      MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`G:K->A group`; `top:K->A topology`; `c:K`; `k:K->bool`]
        product_group_insert_lemma) THEN
      ASM_REWRITE_TAC[group_isomorphisms; group_homomorphism; SUBSET;
        FORALL_IN_IMAGE; CONJUNCT1 PROD_GROUP; PROD_MEASURE_CARRIER] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    MP_TAC(ISPECL
     [`prod_measure ((m:K->A measure_space) c) (mm:(K->A)measure_space)`;
      `(\z:K->A. product (c INSERT k) (\i. (f:K->A->real) i (z i))) o
       (\p:A#(K->A). RESTRICTION ((c:K) INSERT k)
                  (\i:K. if i = c then FST p else SND p i))`;
      `\p:A#(K->A). (f:K->A->real) c (FST p) * product k (\i. f i (SND p i))`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; o_THM] THEN
      BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
        ASM_SIMP_TAC[PRODUCT_CLAUSES] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `z:K->A`] THEN STRIP_TAC THEN BETA_TAC THEN
      REWRITE_TAC[RESTRICTION; IN_INSERT] THEN BETA_TAC THEN REWRITE_TAC[] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `~(i:K = c)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    MP_TAC(ISPECL [`(m:K->A measure_space) c`; `mm:(K->A)measure_space`;
                   `(f:K->A->real) c`;
                   `\z:K->A. product k (\i. (f:K->A->real) i (z i))`]
      hr_tensor2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN BETA_TAC THEN
      REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN ASM_SMT_TAC[]) THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN ASM_SMT_TAC[];
      DISCH_THEN(MP_TAC o BETA_RULE)] THEN
    ASM_SIMP_TAC[PRODUCT_CLAUSES] THEN BETA_TAC THEN ASM_SIMP_TAC[]) in
  let hr_tensor =
    let re_lemma = prove
     (`!h:K->A. RESTRICTION {} h = (\i. ARB)`,
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION; NOT_IN_EMPTY]) in
    let empty_lemma = prove
     (`!(G:K->A group) (top:K->A topology).
         haar_measure (product_group {} G) (product_topology {} top)
                      (counting_measure {(\i:K. ARB:A)}) /\
         !s:K->A->bool.
           cartesian_product {} s IN
           measure_finite (counting_measure {(\i:K. ARB:A)}) /\
           measure_value (counting_measure {(\i:K. ARB:A)})
                         (cartesian_product {} s) = &1`,
      REPEAT GEN_TAC THEN
      REWRITE_TAC[haar_measure; PRODUCT_TOPOLOGY_EMPTY_DISCRETE;
                  CARTESIAN_PRODUCT_EMPTY; COUNTING_MEASURE; IN_ELIM_THM;
                  SUBSET_REFL; FINITE_SING; CARD_SING;
                  LOCALLY_COMPACT_SPACE_DISCRETE_TOPOLOGY;
                  HAUSDORFF_SPACE_DISCRETE_TOPOLOGY] THEN
      REWRITE_TAC[topological_group; left_invariant_measure; measure_null;
                  PRODUCT_GROUP; CARTESIAN_PRODUCT_EMPTY; COUNTING_MEASURE;
                  TOPSPACE_DISCRETE_TOPOLOGY; re_lemma; CONTINUOUS_MAP_CONST;
                  IN_SING; IN_ELIM_THM; SUBSET_REFL; FINITE_SING; CARD_SING;
                  REAL_OF_NUM_EQ; ARITH_EQ] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[radon_measure; COUNTING_MEASURE; TOPSPACE_DISCRETE_TOPOLOGY;
                    OPEN_IN_DISCRETE_TOPOLOGY; IN_ELIM_THM] THEN
        REPEAT CONJ_TAC THENL
         [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE)
           THEN
          REWRITE_TAC[TOPSPACE_DISCRETE_TOPOLOGY];
          X_GEN_TAC `s:(K->A)->bool` THEN DISCH_TAC THEN
          EXISTS_TAC `s:(K->A)->bool` THEN
          REWRITE_TAC[DIFF_EQ_EMPTY; UNION_EMPTY; MEASURE_NULL_EMPTY] THEN
          FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o REWRITE_RULE[SET_RULE
            `!(s:(K->A)->bool) a. s SUBSET {a} <=> s = {} \/ s = {a}`]) THEN
          REWRITE_TAC[BOREL_IN_EMPTY] THEN
          MP_TAC(ISPEC `discrete_topology {(\i:K. ARB:A)}` BOREL_IN_TOPSPACE)
            THEN
          REWRITE_TAC[TOPSPACE_DISCRETE_TOPOLOGY];
          GEN_TAC THEN
          DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
          REWRITE_TAC[TOPSPACE_DISCRETE_TOPOLOGY] THEN
          MESON_TAC[FINITE_SUBSET; FINITE_SING];
          REPEAT STRIP_TAC THEN EXISTS_TAC `s:(K->A)->bool` THEN
          ASM_REWRITE_TAC[SUBSET_REFL; REAL_LT_ADDR];
          REPEAT STRIP_TAC THEN EXISTS_TAC `u:(K->A)->bool` THEN
          SUBGOAL_THEN `FINITE(u:(K->A)->bool)` ASSUME_TAC THENL
           [ASM_MESON_TAC[FINITE_SUBSET; FINITE_SING]; ALL_TAC] THEN
          REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC FINITE_IMP_COMPACT_IN THEN
            ASM_REWRITE_TAC[TOPSPACE_DISCRETE_TOPOLOGY];
            REWRITE_TAC[SUBSET_REFL];
            FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
        REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`counting_measure {(\i:K. ARB:A)}`;
                       `(\y:K->A. (\i:K. ARB:A))`; `{(\i:K. ARB:A)}`]
               PUSHFORWARD_MEASURE_EQ_SELF) THEN
        REWRITE_TAC[COUNTING_MEASURE; IN_SING] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        X_GEN_TAC `t:(K->A)->bool` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[SET_RULE `!(a:K->A) t. t SUBSET {a}
                                 ==> {x | x = a /\ a IN t} = t`]]) in
    let img_lemma = prove
     (`!(c:K) (k:K->bool) (s:K->A->bool).
         ~(c IN k)
         ==> IMAGE (\x:K->A. (x c,RESTRICTION k x))
                   (cartesian_product (c INSERT k) s) =
             s c CROSS cartesian_product k s`,
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_IMAGE; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`y:A`; `z:K->A`] THEN EQ_TAC THENL
       [REWRITE_TAC[LEFT_IMP_EXISTS_THM; PAIR_EQ] THEN X_GEN_TAC `x:K->A` THEN
        DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)
          MP_TAC) THEN
        REWRITE_TAC[IN_CARTESIAN_PRODUCT; extensional_arb_lemma; RESTRICTION;
          IN_INSERT] THEN
        REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[];
        REWRITE_TAC[IN_CARTESIAN_PRODUCT; extensional_arb_lemma] THEN STRIP_TAC
          THEN
        EXISTS_TAC
         `RESTRICTION (c INSERT k) (\i:K. if i = c then y else z i):K->A` THEN
        REWRITE_TAC[PAIR_EQ; FUN_EQ_THM; IN_CARTESIAN_PRODUCT;
          extensional_arb_lemma;
                    RESTRICTION; IN_INSERT] THEN
        REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[]]) in
    let pg_lemma = prove
     (`!(P:B group) (Q:C group) (g:B->C) (f:C->B) (t:C->bool).
         group_isomorphisms (P,Q) (g,f) /\ t SUBSET group_carrier Q
         ==> (!x. x IN group_carrier P ==> g x IN group_carrier Q) /\
             {x | x IN group_carrier P /\ g x IN t} = IMAGE f t`,
      REPEAT GEN_TAC THEN
      REWRITE_TAC[group_isomorphisms; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      STRIP_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `x:B` THEN EQ_TAC THEN STRIP_TAC THEN ASM_SMT_TAC[]) in
    let hc_lemma = prove
     (`!(G:A group) (top:A topology) (m:A measure_space) (s:A->bool).
         haar_measure G top m /\ s IN measure_finite m
         ==> s SUBSET group_carrier G`,
      REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure; left_invariant_measure] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      MATCH_MP_TAC MEASURE_FINITE_SUBSET_CARRIER THEN ASM_REWRITE_TAC[]) in
    prove
     (`!(k:K->bool) (G:K->A group) (top:K->A topology) (m:K->A measure_space).
            FINITE k /\
            (!i. i IN k
                 ==> haar_measure (G i) (top i) (m i)
                   /\ second_countable (top i))
            ==> ?mm. haar_measure (product_group k G) (product_topology k top)
              mm
              /\
                     (!s:K->A->bool.
                         (!i. i IN k ==> s i IN measure_finite (m i))
                         ==> cartesian_product k s IN measure_finite mm /\
                             measure_value mm (cartesian_product k s) =
                             product k (\i. measure_value (m i) (s i))) /\
                     (!f:K->A->real.
                         (!i. i IN k
                              ==> (!x. x IN group_carrier (G i) ==> &0 <= f i x)
                                /\
                                  measure_real_integrable (m i) (f i))
                         ==> measure_real_integrable mm
                              (\z. product k (\i. f i (z i))) /\
                             measure_real_integral mm
                              (\z. product k (\i. f i (z i))) =
                             product k (\i. measure_real_integral (m i) (f
                               i)))`,
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
       [REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
        EXISTS_TAC `counting_measure {(\i:K. ARB:A)}` THEN
        REWRITE_TAC[empty_lemma; NOT_IN_EMPTY; CONJUNCT1 PRODUCT_CLAUSES] THEN
        MP_TAC(ISPECL [`counting_measure {(\i:K. ARB:A)}`; `&1:real`]
          MEASURE_REAL_INTEGRAL_CONST) THEN
        MP_TAC(ISPECL [`G:K->A group`; `top:K->A topology`] empty_lemma) THEN
        REWRITE_TAC[CARTESIAN_PRODUCT_EMPTY; COUNTING_MEASURE] THEN
        SIMP_TAC[REAL_MUL_LID];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`c:K`; `k:K->bool`] THEN STRIP_TAC THEN
      MAP_EVERY X_GEN_TAC
       [`G:K->A group`; `top:K->A topology`; `m:K->A measure_space`] THEN
      REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`G:K->A group`; `top:K->A topology`; `m:K->A measure_space`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `mm:(K->A)measure_space` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `second_countable (product_topology k (top:K->A topology))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
        ASM_SIMP_TAC[FINITE_IMP_COUNTABLE];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(G:K->A group) c`; `product_group k (G:K->A group)`;
        `(top:K->A topology) c`; `product_topology k (top:K->A topology)`;
        `(m:K->A measure_space) c`; `mm:(K->A)measure_space`]
        HAAR_MEASURE_PROD_GROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASSUME_TAC th THEN
        ASSUME_TAC(CONJUNCT1(REWRITE_RULE[left_invariant_measure]
         (CONJUNCT1(funpow 4 CONJUNCT2 (REWRITE_RULE[haar_measure] th)))))) THEN
      MP_TAC(ISPECL [`G:K->A group`; `top:K->A topology`; `c:K`; `k:K->bool`]
        product_group_insert_lemma) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      EXISTS_TAC
       `pushforward_measure
         (\p:A#(K->A). RESTRICTION (c INSERT k)
            (\i:K. if i = c then FST p else SND p i))
         (group_carrier (product_group (c INSERT k) (G:K->A group)))
         (prod_measure ((m:K->A measure_space) c) (mm:(K->A)measure_space))`
           THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN MAP_EVERY
         EXISTS_TAC
         [insert_prod_tm; `prod_topology ((top:K->A topology) c)
           (product_topology
           k top)`]
        THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_ISOMORPHISMS_IMP_ISOMORPHISM;
          MATCH_MP_TAC HOMEOMORPHIC_MAPS_IMP_MAP] THEN
        EXISTS_TAC insert_split_tm THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [ALL_TAC;
        X_GEN_TAC `f:K->A->real` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
        STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `f:K->A->real`) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MATCH_MP_TAC hr_tstep THEN EXISTS_TAC `top:K->A topology` THEN
        ASM_REWRITE_TAC[FORALL_IN_INSERT]] THEN
      X_GEN_TAC `s:K->A->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:K->A->bool`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `cartesian_product ((c:K) INSERT k) (s:K->A->bool) SUBSET
        group_carrier (product_group (c INSERT k) (G:K->A group))`
      ASSUME_TAC THENL
       [REWRITE_TAC[PRODUCT_GROUP; SUBSET_CARTESIAN_PRODUCT; FORALL_IN_INSERT]
         THEN
        DISJ2_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC hc_lemma THEN MAP_EVERY EXISTS_TAC
           [`(top:K->A topology) c`; `(m:K->A measure_space) c`] THEN
          ASM_REWRITE_TAC[];
          X_GEN_TAC `i:K` THEN DISCH_TAC THEN MATCH_MP_TAC hc_lemma THEN
          MAP_EVERY EXISTS_TAC
           [`(top:K->A topology) i`; `(m:K->A measure_space) i`] THEN
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [insert_prod_tm; insert_product_tm; insert_glue_tm;
        insert_split_tm;
        `cartesian_product ((c:K) INSERT k) (s:K->A->bool)`] pg_lemma) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE)] THEN
      MP_TAC(ISPECL [insert_glue_tm; `group_carrier (product_group ((c:K) INSERT
        k)
        (G:K->A group))`; insert_measure_tm] PUSHFORWARD_MEASURE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[img_lemma; PROD_MEASURE_RECTANGLE; PRODUCT_CLAUSES]) in
  let hr_push = prove
   (`!(H:B group) (toph:B topology) (nu:B measure_space) (X:Z group)
      (tx:Z topology) (fh:B->Z) (S:B->bool).
       haar_measure H toph nu /\ hausdorff_space tx /\
       topspace tx = group_carrier X /\
       group_homomorphism (H,X) fh /\ continuous_map (toph,tx) fh /\
       S subgroup_of H /\ open_in toph S /\
       (!x. x IN group_carrier X ==> ?b. b IN S /\ fh b = x) /\
       (!C. compact_in tx C
            ==> ?K. compact_in toph K /\ {b | b IN S /\ fh b IN C} SUBSET K)
       ==> left_invariant_measure X
            (pushforward_measure fh (group_carrier X) (restrict_measure nu S))
              /\
           (!t. borel_in tx t
                ==> t IN measure_sets
                     (pushforward_measure fh (group_carrier X)
                       (restrict_measure nu S))) /\
           (!C. compact_in tx C
                ==> C IN measure_finite
                     (pushforward_measure fh (group_carrier X)
                       (restrict_measure nu S)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [left_invariant_measure])
      THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `topspace toph = group_carrier (H:B group)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(S:B->bool) IN measure_sets nu` ASSUME_TAC THENL
     [ASM_SMT_TAC[OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
    MP_TAC(ISPECL [`nu:B measure_space`; `S:B->bool`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier (pushforward_measure (fh:B->Z) (group_carrier X)
         (restrict_measure nu S)) = group_carrier X /\
      !t. t SUBSET group_carrier X
          ==> (t IN measure_sets (pushforward_measure fh (group_carrier X)
                  (restrict_measure nu S)) <=>
               {b:B | b IN S /\ fh b IN t} IN measure_sets nu) /\
              (t IN measure_finite (pushforward_measure fh (group_carrier X)
                  (restrict_measure nu S)) <=>
               {b | b IN S /\ fh b IN t} IN measure_finite nu) /\
              measure_value (pushforward_measure fh (group_carrier X)
                  (restrict_measure nu S)) t =
              measure_value nu {b | b IN S /\ fh b IN t}`
    (LABEL_TAC "F1") THENL
     [MP_TAC(ISPECL [`fh:B->Z`; `group_carrier X:Z->bool`;
                     `restrict_measure (nu:B measure_space) S`]
        PUSHFORWARD_MEASURE) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      ASM_SIMP_TAC[IN_ELIM_THM; SUBSET_RESTRICT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. borel_in tx t ==> {b:B | b IN S
       /\ (fh:B->Z) b IN t} IN measure_sets nu`
    (LABEL_TAC "B2") THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `{b:B | b IN S /\ (fh:B->Z) b IN t} =
                    S INTER {b | b IN topspace toph /\ fh b IN t}`
      SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC BOREL_IN_INTER THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
      MATCH_MP_TAC BOREL_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `tx:Z topology` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[LEFT_INVARIANT_MEASURE_PREIMAGE] THEN
      CONJ_TAC THENL [USE_THEN "F1" (ACCEPT_TAC o CONJUNCT1); ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`a:Z`; `t:Z->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `?b0:B. b0 IN S /\ (fh:B->Z) b0 = a` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(b0:B) IN group_carrier H /\ group_inv H b0 IN S`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN
       `{b:B | b IN S /\
               (fh:B->Z) b IN {x | x IN group_carrier X
                 /\ group_mul X a x IN t}} =
        left_coset H (group_inv H b0) {b | b IN S /\ fh b IN t}`
      ASSUME_TAC THENL
       [REWRITE_TAC[LEFT_COSET_AS_IMAGE; EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
        X_GEN_TAC `b:B` THEN EQ_TAC THENL
         [STRIP_TAC THEN
          SUBGOAL_THEN `(b:B) IN group_carrier H` ASSUME_TAC THENL
           [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
          EXISTS_TAC `group_mul H b0 (b:B)` THEN
          ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
            GROUP_INV;
                       GROUP_MUL];
          DISCH_THEN(X_CHOOSE_THEN `b':B` (CONJUNCTS_THEN2 SUBST1_TAC
            STRIP_ASSUME_TAC)) THEN
          SUBGOAL_THEN `(b':B) IN group_carrier H` ASSUME_TAC THENL
           [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
          ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID;
            GROUP_INV;
                       GROUP_MUL]];
        ALL_TAC] THEN
      USE_THEN "F1" (fun th ->
        MP_TAC(MP (SPEC `t:Z->bool` (CONJUNCT2 th))
          (ASSUME `(t:Z->bool) SUBSET group_carrier X`)) THEN
        MP_TAC(REWRITE_RULE[SUBSET_RESTRICT]
         (SPEC `{x:Z | x IN group_carrier (X:Z group) /\
                       group_mul X (a:Z) x IN (t:Z->bool)}`
          (CONJUNCT2 th)))) THEN
      DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> REWRITE_TAC[th1; th2])) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LEFT_INVARIANT_MEASURE_TRANSLATE THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      X_GEN_TAC `t:Z->bool` THEN DISCH_TAC THEN
      USE_THEN "F1" (MP_TAC o SPEC `t:Z->bool` o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[BOREL_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN USE_THEN "B2" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `C:Z->bool` THEN DISCH_TAC THEN
      USE_THEN "F1" (MP_TAC o SPEC `C:Z->bool` o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      SUBGOAL_THEN `?K:B->bool. compact_in toph K /\
                    {b | b IN S /\ (fh:B->Z) b IN C} SUBSET K`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `K:B->bool` THEN
      ASM_SIMP_TAC[] THEN USE_THEN "B2" MATCH_MP_TAC THEN
      ASM_SMT_TAC[COMPACT_IN_IMP_CLOSED_IN; CLOSED_IMP_BOREL_IN]]) in
  let hr_fhs1 = prove
   (`!(H:B group) (toph:B topology) (a:I->bool) (A:I->A group)
      (topa:I->A topology) (q:I->B->A) (k:K->bool) (G:K->C group)
      (topg:K->C topology) (p:K->B->C) (U:K->C->bool) (s:K->bool).
       s SUBSET k /\
       (!i. i IN a
            ==> group_homomorphism (H,A i) (q i) /\
                continuous_map (toph,topa i) (q i)) /\
       (!j. j IN k
            ==> group_homomorphism (H,G j) (p j) /\
                continuous_map (toph,topg j) (p j) /\
                (U j) subgroup_of (G j))
       ==> group_homomorphism
            (H,prod_group (product_group a A) (product_group s G))
            (\b. RESTRICTION a (\i. q i b),RESTRICTION s (\j. p j b)) /\
           continuous_map
            (toph,prod_topology (product_topology a topa)
                                (product_topology s topg))
            (\b. RESTRICTION a (\i. q i b),RESTRICTION s (\j. p j b)) /\
           {b | b IN group_carrier H /\ !j. j IN k DIFF s ==> p j b IN U j}
           subgroup_of H`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "hq") (LABEL_TAC "hp"))) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_PAIRED; GROUP_HOMOMORPHISM_COMPONENTWISE;
                CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_COMPONENTWISE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    SIMP_TAC[RESTRICTION; ETA_AX] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      ASM_MESON_TAC[SUBSET];
      ASM_MESON_TAC[];
      ASM_MESON_TAC[SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM; IN_DIFF] THEN
    SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
    REPEAT STRIP_TAC THEN
    REMOVE_THEN "hp" (MP_TAC o SPEC `j:K`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_homomorphism; subgroup_of; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SMT_TAC[]) in
  let hr_fhs2 = prove
   (`!(H:B group) (toph:B topology) (a:I->bool) (A:I->A group)
      (topa:I->A topology) (q:I->B->A) (k:K->bool) (G:K->C group)
      (topg:K->C topology) (p:K->B->C) (U:K->C->bool) (s:K->bool).
       FINITE s /\ s SUBSET k /\
       (!j. j IN k ==> (U j) subgroup_of (G j) /\ compact_in (topg j) (U j)) /\
       (!y x. (!i. i IN a ==> y i IN group_carrier (A i)) /\
              (!j. j IN k ==> x j IN group_carrier (G j)) /\
              (!j. j IN k DIFF s ==> x j IN U j)
              ==> ?b. b IN group_carrier H /\
                      (!i. i IN a ==> q i b = y i) /\
                      (!j. j IN k ==> p j b = x j)) /\
       (!d c. (!i. i IN a ==> compact_in (topa i) (d i)) /\
              (!j. j IN k ==> compact_in (topg j) (c j)) /\
              FINITE {j | j IN k /\ ~(c j = U j)}
              ==> compact_in toph
                   {b | b IN group_carrier H /\
                        (!i. i IN a ==> q i b IN d i) /\
                        (!j. j IN k ==> p j b IN c j)})
       ==> (!x. x IN group_carrier
                      (prod_group (product_group a A) (product_group s G))
                ==> ?b. b IN {b | b IN group_carrier H /\
                                  !j. j IN k DIFF s ==> p j b IN U j} /\
                        (\b. RESTRICTION a (\i. q i b),
                             RESTRICTION s (\j. p j b)) b = x) /\
           (!C. compact_in (prod_topology (product_topology a topa)
                                          (product_topology s topg)) C
                ==> ?K. compact_in toph K /\
                        {b | b IN {b | b IN group_carrier H /\
                                       !j. j IN k DIFF s ==> p j b IN U j} /\
                             (\b. RESTRICTION a (\i. q i b),
                                  RESTRICTION s (\j. p j b)) b IN C}
                        SUBSET K)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "hs") (LABEL_TAC "hb"))))) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; PRODUCT_GROUP; IN_CROSS;
                  cartesian_product; IN_ELIM_THM; EXTENSIONAL; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`y:I->A`; `z:K->C`] THEN STRIP_TAC THEN
      REMOVE_THEN "hs" (MP_TAC o SPECL
       [`y:I->A`;
        `\j. if j IN s then (z:K->C) j else group_id((G:K->C group) j)`]) THEN
      BETA_TAC THEN ANTS_TAC THENL
       [REWRITE_TAC[IN_DIFF] THEN REPEAT STRIP_TAC THEN
        TRY COND_CASES_TAC THEN ASM_SMT_TAC[GROUP_ID; subgroup_of];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `b:B` THEN
      ASM_REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_DIFF] THEN
      REPEAT STRIP_TAC THEN TRY COND_CASES_TAC THEN
      ASM_SMT_TAC[subgroup_of; SUBSET];
      ALL_TAC] THEN
    X_GEN_TAC `C:(I->A)#(K->C)->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "hb" (MP_TAC o SPECL
     [`\i. IMAGE (\w:(I->A)#(K->C). FST w i) C`;
      `\j. if j IN s then IMAGE (\w:(I->A)#(K->C). SND w j) C
           else (U:K->C->bool) j`]) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(\w:(I->A)#(K->C). FST w i) = (\x. x i) o FST`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC IMAGE_COMPACT_IN THEN
        EXISTS_TAC `prod_topology (product_topology a (topa:I->A topology))
                                  (product_topology s (topg:K->C topology))`
                                    THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `product_topology a (topa:I->A topology)` THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_PRODUCT_PROJECTION];
        X_GEN_TAC `j:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN `(\w:(I->A)#(K->C). SND w j) = (\x. x j) o SND`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC IMAGE_COMPACT_IN THEN
        EXISTS_TAC `prod_topology (product_topology a (topa:I->A topology))
                                  (product_topology s (topg:K->C topology))`
                                    THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `product_topology s (topg:K->C topology)` THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_SND; CONTINUOUS_MAP_PRODUCT_PROJECTION];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:K->bool` THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> EXISTS_TAC (rand(concl th)) THEN REWRITE_TAC[th]) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `b:B` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [X_GEN_TAC `i:I`; X_GEN_TAC `j:K`] THEN
    DISCH_TAC THEN TRY COND_CASES_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    TRY(EXISTS_TAC `(RESTRICTION a (\i. (q:I->B->A) i b),
                     RESTRICTION s (\j. (p:K->B->C) j b))` THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN NO_TAC) THEN
    ASM_SMT_TAC[IN_DIFF]) in
  let hr_cs = prove
   (`!(H:B group) (toph:B topology) (nu:B measure_space) (a:I->bool)
      (A:I->A group) (topa:I->A topology) (q:I->B->A) (k:K->bool)
      (G:K->C group) (topg:K->C topology) (p:K->B->C) (U:K->C->bool)
      (s:K->bool) (N:(I->A)measure_space) (mm:(K->C)measure_space).
       haar_measure H toph nu /\ FINITE a /\ FINITE s /\ s SUBSET k /\
       (!i. i IN a
            ==> second_countable (topa i) /\
                group_homomorphism (H,A i) (q i) /\
                continuous_map (toph,topa i) (q i)) /\
       (!j. j IN k
            ==> second_countable (topg j) /\
                group_homomorphism (H,G j) (p j) /\
                continuous_map (toph,topg j) (p j) /\
                (U j) subgroup_of (G j) /\ compact_in (topg j) (U j)) /\
       open_in toph
        {b | b IN group_carrier H /\ !j. j IN k DIFF s ==> p j b IN U j} /\
       (!y x. (!i. i IN a ==> y i IN group_carrier (A i)) /\
              (!j. j IN k ==> x j IN group_carrier (G j)) /\
              (!j. j IN k DIFF s ==> x j IN U j)
              ==> ?b. b IN group_carrier H /\
                      (!i. i IN a ==> q i b = y i) /\
                      (!j. j IN k ==> p j b = x j)) /\
       (!d c. (!i. i IN a ==> compact_in (topa i) (d i)) /\
              (!j. j IN k ==> compact_in (topg j) (c j)) /\
              FINITE {j | j IN k /\ ~(c j = U j)}
              ==> compact_in toph
                   {b | b IN group_carrier H /\
                        (!i. i IN a ==> q i b IN d i) /\
                        (!j. j IN k ==> p j b IN c j)}) /\
       haar_measure (product_group a A) (product_topology a topa) N /\
       haar_measure (product_group s G) (product_topology s topg) mm
       ==> (!t. borel_in (prod_topology (product_topology a topa)
                                        (product_topology s topg)) t
                ==> t IN measure_sets
                     (pushforward_measure
                       (\b. RESTRICTION a (\i. q i b),RESTRICTION s (\j. p j b))
                       (group_carrier
                         (prod_group (product_group a A) (product_group s G)))
                       (restrict_measure nu
                         {b | b IN group_carrier H /\
                              !j. j IN k DIFF s ==> p j b IN U j}))) /\
           ?e. &0 <= e /\
               !t. borel_in (prod_topology (product_topology a topa)
                                           (product_topology s topg)) t
                   ==> (t IN measure_finite
                         (pushforward_measure
                          (\b. RESTRICTION a (\i. q i b),
                               RESTRICTION s (\j. p j b))
                          (group_carrier
                            (prod_group (product_group a A) (product_group s
                              G)))
                          (restrict_measure nu
                            {b | b IN group_carrier H /\
                                 !j. j IN k DIFF s ==> p j b IN U j})) <=>
                        e = &0 \/ t IN measure_finite (prod_measure N mm)) /\
                       measure_value
                        (pushforward_measure
                          (\b. RESTRICTION a (\i. q i b),
                               RESTRICTION s (\j. p j b))
                          (group_carrier
                            (prod_group (product_group a A) (product_group s
                              G)))
                          (restrict_measure nu
                            {b | b IN group_carrier H /\
                                 !j. j IN k DIFF s ==> p j b IN U j})) t =
                       e * measure_value (prod_measure N mm) t`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `second_countable (product_topology a (topa:I->A topology)) /\
      second_countable (product_topology s (topg:K->C topology))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
      ASM_SIMP_TAC[FINITE_IMP_COUNTABLE] THEN ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `haar_measure (prod_group (product_group a (A:I->A group))
                               (product_group s (G:K->C group)))
                   (prod_topology (product_topology a (topa:I->A topology))
                                  (product_topology s (topg:K->C topology)))
                   (prod_measure (N:(I->A)measure_space)
                                 (mm:(K->C)measure_space))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[haar_measure;
      topological_group]) THEN
    MP_TAC(ISPECL [`H:B group`; `toph:B topology`; `a:I->bool`; `A:I->A group`;
                   `topa:I->A topology`; `q:I->B->A`; `k:K->bool`;
                   `G:K->C group`; `topg:K->C topology`; `p:K->B->C`;
                   `U:K->C->bool`; `s:K->bool`] hr_fhs1) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`H:B group`; `toph:B topology`; `a:I->bool`; `A:I->A group`;
                   `topa:I->A topology`; `q:I->B->A`; `k:K->bool`;
                   `G:K->C group`; `topg:K->C topology`; `p:K->B->C`;
                   `U:K->C->bool`; `s:K->bool`] hr_fhs2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`H:B group`; `toph:B topology`; `nu:B measure_space`;
      `prod_group (product_group a (A:I->A group))
                  (product_group s (G:K->C group))`;
      `prod_topology (product_topology a (topa:I->A topology))
                     (product_topology s (topg:K->C topology))`;
      `\b. RESTRICTION a (\i. (q:I->B->A) i b),
           RESTRICTION s (\j. (p:K->B->C) j b)`;
      `{b | b IN group_carrier (H:B group) /\
            !j. j IN k DIFF s ==> (p:K->B->C) j b IN U j}`] hr_push) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE
      THEN
    EXISTS_TAC `prod_group (product_group a (A:I->A group))
                           (product_group s (G:K->C group))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SECOND_COUNTABLE_PROD_TOPOLOGY THEN
    ASM_REWRITE_TAC[]) in
  let hr_pv = prove
   (`!(f:B->Z) (u:Z->bool) (m:B measure_space) (S:B->bool) (t:Z->bool).
       S IN measure_sets m /\ (!x. x IN S ==> f x IN u) /\ t SUBSET u
       ==> (t IN measure_finite (pushforward_measure f u (restrict_measure m S))
            <=> {x | x IN S /\ f x IN t} IN measure_finite m) /\
           measure_value (pushforward_measure f u (restrict_measure m S)) t =
           measure_value m {x | x IN S /\ f x IN t}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RESTRICT_MEASURE) THEN
    MP_TAC(ISPECL [`f:B->Z`; `u:Z->bool`;
                   `restrict_measure (m:B measure_space) S`]
                  PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
    SUBGOAL_THEN `{x | x IN S /\ (f:B->Z) x IN t} SUBSET S`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    SET_TAC[]) in
  let hr_pvu = prove
   (`!(f:B->Z) (u:Z->bool) (m:B measure_space) (S:B->bool).
       S IN measure_sets m /\ (!x. x IN S ==> f x IN u)
       ==> (u IN measure_finite (pushforward_measure f u (restrict_measure m S))
            <=> S IN measure_finite m) /\
           measure_value (pushforward_measure f u (restrict_measure m S)) u =
           measure_value m S`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:B->Z`; `u:Z->bool`; `m:B measure_space`; `S:B->bool`;
                   `u:Z->bool`] hr_pv) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    SUBGOAL_THEN `{x | x IN S /\ (f:B->Z) x IN u} = S`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM SET_TAC[]) in
  let hr_kd = prove
   (`!(H:B group) (a:I->bool) (q:I->B->A) (k:K->bool) (p:K->B->C)
      (U:K->C->bool) (s:K->bool) (d:I->A->bool).
       s SUBSET k
       ==> {b | b IN {b | b IN group_carrier H /\
                          !j. j IN k DIFF s ==> p j b IN U j} /\
                (\b. RESTRICTION a (\i. q i b),RESTRICTION s (\j. p j b)) b IN
                cartesian_product a d CROSS cartesian_product s U} =
           {b | b IN group_carrier H /\
                (!i. i IN a ==> q i b IN d i) /\
                (!j. j IN k ==> p j b IN U j)}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_CROSS; cartesian_product;
                RESTRICTION_IN_EXTENSIONAL; IN_DIFF] THEN
    SIMP_TAC[RESTRICTION; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_MESON_TAC[]) in
  let hr_cs2 =
    let fhs_tm = `\b. RESTRICTION a (\i. (q:I->B->A) i b),
                      RESTRICTION s (\j. (p:K->B->C) j b)`
    and hs_tm = `{b | b IN group_carrier (H:B group) /\
                      !j. j IN k DIFF s ==> (p:K->B->C) j b IN (U:K->C->bool)
                        j}`
    and xs_tm = `group_carrier (prod_group (product_group a (A:I->A group))
                                           (product_group s (G:K->C group)))`
    and ts_top = `topspace (prod_topology (product_topology a (topa:I->A
      topology))
                                          (product_topology s (topg:K->C
                                            topology)))`
    and t0_tm = `cartesian_product a (d:I->A->bool) CROSS
                 cartesian_product s (U:K->C->bool)` in
    prove
   (`!(H:B group) (toph:B topology) (nu:B measure_space) (a:I->bool)
      (A:I->A group) (topa:I->A topology) (q:I->B->A) (k:K->bool)
      (G:K->C group) (topg:K->C topology) (p:K->B->C) (U:K->C->bool)
      (s:K->bool) (N:(I->A)measure_space) (mm:(K->C)measure_space)
      (d:I->A->bool).
       haar_measure H toph nu /\ FINITE a /\ FINITE s /\ s SUBSET k /\
       (!i. i IN a
            ==> second_countable (topa i) /\
                group_homomorphism (H,A i) (q i) /\
                continuous_map (toph,topa i) (q i)) /\
       (!j. j IN k
            ==> second_countable (topg j) /\
                group_homomorphism (H,G j) (p j) /\
                continuous_map (toph,topg j) (p j) /\
                (U j) subgroup_of (G j) /\ compact_in (topg j) (U j)) /\
       open_in toph
        {b | b IN group_carrier H /\ !j. j IN k DIFF s ==> p j b IN U j} /\
       (!y x. (!i. i IN a ==> y i IN group_carrier (A i)) /\
              (!j. j IN k ==> x j IN group_carrier (G j)) /\
              (!j. j IN k DIFF s ==> x j IN U j)
              ==> ?b. b IN group_carrier H /\
                      (!i. i IN a ==> q i b = y i) /\
                      (!j. j IN k ==> p j b = x j)) /\
       (!d c. (!i. i IN a ==> compact_in (topa i) (d i)) /\
              (!j. j IN k ==> compact_in (topg j) (c j)) /\
              FINITE {j | j IN k /\ ~(c j = U j)}
              ==> compact_in toph
                   {b | b IN group_carrier H /\
                        (!i. i IN a ==> q i b IN d i) /\
                        (!j. j IN k ==> p j b IN c j)}) /\
       haar_measure (product_group a A) (product_topology a topa) N /\
       haar_measure (product_group s G) (product_topology s topg) mm /\
       (!i. i IN a ==> compact_in (topa i) (d i)) /\
       cartesian_product a d IN measure_finite N /\
       cartesian_product s U IN measure_finite mm /\
       measure_value mm (cartesian_product s U) = &1
       ==> (!t. borel_in (prod_topology (product_topology a topa)
         (product_topology s topg)) t
                ==> t IN measure_sets
                    (pushforward_measure
                      (\b. RESTRICTION a (\i. q i b),RESTRICTION s (\j. p j b))
                      (group_carrier
                        (prod_group (product_group a A) (product_group s G)))
                      (restrict_measure nu
                        {b | b IN group_carrier H /\
                             !j. j IN k DIFF s ==> p j b IN U j}))) /\
           ?e. &0 < e /\
               (!t. borel_in (prod_topology (product_topology a topa)
                 (product_topology s topg)) t
                    ==> (t IN measure_finite
                    (pushforward_measure
                      (\b. RESTRICTION a (\i. q i b),RESTRICTION s (\j. p j b))
                      (group_carrier
                        (prod_group (product_group a A) (product_group s G)))
                      (restrict_measure nu
                        {b | b IN group_carrier H /\
                             !j. j IN k DIFF s ==> p j b IN U j})) <=>
                         t IN measure_finite (prod_measure N mm)) /\
                        measure_value
                    (pushforward_measure
                      (\b. RESTRICTION a (\i. q i b),RESTRICTION s (\j. p j b))
                      (group_carrier
                        (prod_group (product_group a A) (product_group s G)))
                      (restrict_measure nu
                        {b | b IN group_carrier H /\
                             !j. j IN k DIFF s ==> p j b IN U j})) t =
                        e * measure_value (prod_measure N mm) t) /\
               measure_value nu
                {b | b IN group_carrier H /\
                     (!i. i IN a ==> q i b IN d i) /\
                     (!j. j IN k ==> p j b IN U j)} =
               e * measure_value N (cartesian_product a d)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`H:B group`; `toph:B topology`; `nu:B measure_space`;
                   `a:I->bool`; `A:I->A group`; `topa:I->A topology`;
                   `q:I->B->A`; `k:K->bool`; `G:K->C group`;
                   `topg:K->C topology`; `p:K->B->C`; `U:K->C->bool`;
                   `s:K->bool`; `N:(I->A)measure_space`;
                   `mm:(K->C)measure_space`] hr_cs) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `e:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "he")))) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `e:real` THEN
    SUBGOAL_THEN
     `second_countable (product_topology a (topa:I->A topology)) /\
      second_countable (product_topology s (topg:K->C topology))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
      ASM_SIMP_TAC[FINITE_IMP_COUNTABLE] THEN ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `haar_measure (prod_group (product_group a (A:I->A group))
                               (product_group s (G:K->C group)))
                   (prod_topology (product_topology a (topa:I->A topology))
                                  (product_topology s (topg:K->C topology)))
                   (prod_measure (N:(I->A)measure_space)
                                 (mm:(K->C)measure_space))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[haar_measure;
      topological_group]) THEN
    MP_TAC(ISPECL [`H:B group`; `toph:B topology`; `a:I->bool`; `A:I->A group`;
                   `topa:I->A topology`; `q:I->B->A`; `k:K->bool`;
                   `G:K->C group`; `topg:K->C topology`; `p:K->B->C`;
                   `U:K->C->bool`; `s:K->bool`] hr_fhs1) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `{b | b IN group_carrier (H:B group) /\
           !j. j IN k DIFF s ==> (p:K->B->C) j b IN U j} IN
      measure_sets (nu:B measure_space)` ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (H:B group) toph (nu:B measure_space)` THEN
      REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN {b | b IN group_carrier (H:B group) /\
                    !j. j IN k DIFF s ==> (p:K->B->C) j b IN U j}
          ==> (\b. RESTRICTION a (\i. (q:I->B->A) i b),
                   RESTRICTION s (\j. p j b)) x IN
              group_carrier (prod_group (product_group a (A:I->A group))
                                        (product_group s (G:K->C group)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
        THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN BETA_TAC THEN SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (e:real)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_LE] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      REMOVE_THEN "he" (MP_TAC o SPEC ts_top) THEN
      REWRITE_TAC[BOREL_IN_TOPSPACE] THEN ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
      MP_TAC(ISPECL [fhs_tm; xs_tm; `nu:B measure_space`; hs_tm] hr_pvu) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[GSYM measure_null] THEN
        MATCH_MP_TAC HAAR_MEASURE_OPEN_POS THEN
      MAP_EVERY EXISTS_TAC [`H:B group`; `toph:B topology`] THEN
      ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
        [subgroup_of]) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:(I->A)#(K->C)->bool` THEN DISCH_TAC THEN
      REMOVE_THEN "he" (MP_TAC o SPEC `t:(I->A)#(K->C)->bool`) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_comb(mk_comb(
      `compact_in:((I->A)#(K->C))topology->((I->A)#(K->C)->bool)->bool`,
       rand ts_top), t0_tm)) ASSUME_TAC THENL
     [REWRITE_TAC[COMPACT_IN_CROSS; COMPACT_IN_CARTESIAN_PRODUCT] THEN
      ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    REMOVE_THEN "he" (MP_TAC o SPEC t0_tm) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[CLOSED_IMP_BOREL_IN; COMPACT_IN_IMP_CLOSED_IN];
       ALL_TAC] THEN
    MP_TAC(ISPECL [`N:(I->A)measure_space`; `mm:(K->C)measure_space`;
                   `cartesian_product a (d:I->A->bool)`;
                   `cartesian_product s (U:K->C->bool)`] PROD_MEASURE_RECTANGLE)
                     THEN
    ASM_REWRITE_TAC[REAL_MUL_RID] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [fhs_tm; xs_tm; `nu:B measure_space`; hs_tm;
      t0_tm] hr_pv) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN (mk_comb(mk_comb(
        `(SUBSET):((I->A)#(K->C)->bool)->((I->A)#(K->C)->bool)->bool`,
         t0_tm), ts_top)) MP_TAC THENL
       [ASM_SIMP_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`H:B group`; `a:I->bool`; `q:I->B->A`; `k:K->bool`;
                   `p:K->B->C`; `U:K->C->bool`; `s:K->bool`; `d:I->A->bool`]
                  hr_kd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SMT_TAC[]) in
  let hr_int =
    let hc = prove
     (`!(G:Z group) (top:Z topology) m.
         haar_measure G top m ==> measure_carrier m = group_carrier G`,
      REWRITE_TAC[haar_measure; radon_measure; topological_group] THEN
      SMT_TAC[]) in
    let fhs_tm = `\b. RESTRICTION a (\i. (q:I->B->A) i b),
                      RESTRICTION s (\j. (p:K->B->C) j b)`
    and hs_tm = `{b | b IN group_carrier (H:B group) /\
                      !j. j IN k DIFF s ==> (p:K->B->C) j b IN (U:K->C->bool)
                        j}`
    and xs_tm = `group_carrier (prod_group (product_group a (A:I->A group))
                                           (product_group s (G:K->C group)))`
    and fw_tm = `\z:(I->A)#(K->C). (g:(I->A)->real) (FST z) *
                   product s (\i. (f:K->C->real) i (SND z i))` in
    let rs_tm = `restrict_measure (nu:B measure_space)
                      {b | b IN group_carrier (H:B group) /\
                       !j. j IN k DIFF s ==> (p:K->B->C) j b IN (U:K->C->bool)
                         j}`
    and fwo_tm = `(\z:(I->A)#(K->C). (g:(I->A)->real) (FST z) *
                    product s (\i. (f:K->C->real) i (SND z i))) o
                  (\b. RESTRICTION a (\i. (q:I->B->A) i b),
                        RESTRICTION s (\j. (p:K->B->C) j b))`
    and m_tm = `pushforward_measure
                  (\b. RESTRICTION a (\i. (q:I->B->A) i b),
                        RESTRICTION s (\j. (p:K->B->C) j b))
                  (group_carrier (prod_group (product_group a (A:I->A group))
                                             (product_group s (G:K->C group))))
                  (restrict_measure (nu:B measure_space)
                      {b | b IN group_carrier (H:B group) /\
                       !j. j IN k DIFF s ==> (p:K->B->C) j b IN (U:K->C->bool)
                         j})` in
    prove
   (`!(H:B group) (toph:B topology) (nu:B measure_space) (a:I->bool)
      (A:I->A group) (topa:I->A topology) (q:I->B->A) (k:K->bool)
      (G:K->C group) (topg:K->C topology) (p:K->B->C) (U:K->C->bool)
      (s:K->bool) (nua:(I->A)measure_space) (mm:(K->C)measure_space)
      (nug:K->C measure_space) (g:(I->A)->real) (f:K->C->real).
       haar_measure H toph nu /\ FINITE a /\ FINITE s /\ s SUBSET k /\
       (!i. i IN a ==> second_countable (topa i)) /\
       (!j. j IN k ==> second_countable (topg j)) /\
       haar_measure (product_group a A) (product_topology a topa) nua /\
       haar_measure (product_group s G) (product_topology s topg) mm /\
       (!ff. (!i. i IN s
                  ==> (!x. x IN group_carrier (G i) ==> &0 <= ff i x) /\
                      measure_real_integrable (nug i) (ff i))
             ==> measure_real_integrable mm (\z. product s (\i. ff i (z i))) /\
                 measure_real_integral mm (\z. product s (\i. ff i (z i))) =
                 product s (\i. measure_real_integral (nug i) (ff i))) /\
       {b | b IN group_carrier H /\ !j. j IN k DIFF s ==> p j b IN U j} IN
       measure_sets nu /\
       (!x. x IN {b | b IN group_carrier H /\ !j. j IN k DIFF s
         ==> p j b IN U j}
            ==> (\b. RESTRICTION a (\i. q i b),RESTRICTION s (\j. p j b)) x IN
                group_carrier (prod_group (product_group a A) (product_group s
                  G))) /\
       (!t. borel_in (prod_topology (product_topology a topa) (product_topology
         s topg)) t
            ==> t IN measure_sets
            (pushforward_measure
              (\b. RESTRICTION a (\i. q i b),RESTRICTION s (\j. p j b))
              (group_carrier (prod_group (product_group a A) (product_group s
                G)))
              (restrict_measure nu
                {b | b IN group_carrier H /\ !j. j IN k DIFF s
                  ==> p j b IN U j})) /\
                (t IN measure_finite
            (pushforward_measure
              (\b. RESTRICTION a (\i. q i b),RESTRICTION s (\j. p j b))
              (group_carrier (prod_group (product_group a A) (product_group s
                G)))
              (restrict_measure nu
                {b | b IN group_carrier H /\ !j. j IN k DIFF s
                  ==> p j b IN U j})) <=>
                 t IN measure_finite (prod_measure nua mm)) /\
                measure_value
            (pushforward_measure
              (\b. RESTRICTION a (\i. q i b),RESTRICTION s (\j. p j b))
              (group_carrier (prod_group (product_group a A) (product_group s
                G)))
              (restrict_measure nu
                {b | b IN group_carrier H /\ !j. j IN k DIFF s
                  ==> p j b IN U j})) t =
                measure_value (prod_measure nua mm) t) /\
       (!y. y IN group_carrier (product_group a A) ==> &0 <= g y) /\
       measure_real_integrable nua g /\
       (!j. j IN s
            ==> (!x. x IN group_carrier (G j) ==> &0 <= f j x) /\
                measure_real_integrable (nug j) (f j))
       ==> measure_real_integrable nu
            (\b. g (RESTRICTION a (\i. q i b)) * product s (\j. f j (p j b)) *
                 (if !j. j IN k DIFF s ==> p j b IN U j then &1 else &0)) /\
           measure_real_integral nu
            (\b. g (RESTRICTION a (\i. q i b)) * product s (\j. f j (p j b)) *
                 (if !j. j IN k DIFF s ==> p j b IN U j then &1 else &0)) =
           measure_real_integral nua g *
           product s (\j. measure_real_integral (nug j) (f j))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN RULE_ASSUM_TAC BETA_RULE THEN
    SUBGOAL_THEN
     `second_countable (product_topology a (topa:I->A topology)) /\
      second_countable (product_topology s (topg:K->C topology))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
      ASM_SIMP_TAC[FINITE_IMP_COUNTABLE] THEN ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `haar_measure (prod_group (product_group a (A:I->A group))
                               (product_group s (G:K->C group)))
                   (prod_topology (product_topology a (topa:I->A topology))
                                  (product_topology s (topg:K->C topology)))
                   (prod_measure (nua:(I->A)measure_space)
                                 (mm:(K->C)measure_space))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[haar_measure;
      topological_group]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure])
      THEN
    MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP hc o check
      (fun th -> rand(concl th) = t)))
     [`nu:B measure_space`; `nua:(I->A)measure_space`;
       `mm:(K->C)measure_space`] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:K->C->real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ht")) THEN
    MP_TAC(ISPECL [`nua:(I->A)measure_space`; `mm:(K->C)measure_space`;
                   `g:(I->A)->real`;
                   `\z:K->C. product s (\i. (f:K->C->real) i (z i))`]
                  hr_tensor2) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      FIRST [REWRITE_TAC[PRODUCT_GROUP; cartesian_product; IN_ELIM_THM] THEN
             REPEAT STRIP_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE THEN
             ASM_SMT_TAC[] THEN NO_TAC;
             ASM_SMT_TAC[HAAR_MEASURE_SIGMA_FINITE]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ht2")) THEN
    MP_TAC(ISPECL [`nu:B measure_space`; hs_tm] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [fhs_tm; xs_tm; rs_tm] PUSHFORWARD_MEASURE) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`prod_topology (product_topology a (topa:I->A topology))
                                  (product_topology s (topg:K->C topology))`;
                   `prod_measure (nua:(I->A)measure_space)
                   (mm:(K->C)measure_space)`;
                   m_tm;
                   fw_tm] hr_agreeint) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ha")) THEN
    MP_TAC(ISPECL [fhs_tm; xs_tm; rs_tm;
      fw_tm] MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pi") (LABEL_TAC "hp")) THEN
    MP_TAC(ISPECL [`nu:B measure_space`; hs_tm;
      fwo_tm] MEASURE_REAL_INTEGRAL_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ri") (LABEL_TAC "hr")) THEN
    REMOVE_THEN "ht" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REMOVE_THEN "ht2" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REMOVE_THEN "ha" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REMOVE_THEN "hp" (fun th -> REWRITE_TAC[th]) THEN
    REMOVE_THEN "hr" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_OFF_NULL THEN
    EXISTS_TAC `{}:B->bool` THEN REWRITE_TAC[MEASURE_NULL_EMPTY;
      NOT_IN_EMPTY] THEN
    CONJ_TAC THENL
     [REMOVE_THEN "ri" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REMOVE_THEN "pi" (fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; IN_ELIM_THM; FST; SND] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_RID] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN SIMP_TAC[RESTRICTION]) in
  prove
   (`!(H:B group) (toph:B topology) (nu:B measure_space)
     (a:I->bool) (A:I->A group) (topa:I->A topology) (q:I->B->A)
     (k:K->bool) (G:K->C group) (topg:K->C topology) (p:K->B->C)
     (U:K->C->bool).
      haar_measure H toph nu /\ second_countable toph /\ FINITE a /\
      (!i. i IN a
           ==> (?m. haar_measure (A i) (topa i) m) /\
               second_countable (topa i) /\
               group_homomorphism (H,A i) (q i) /\
               continuous_map (toph,topa i) (q i)) /\
      (!j. j IN k
           ==> (?m. haar_measure (G j) (topg j) m) /\
               second_countable (topg j) /\
               group_homomorphism (H,G j) (p j) /\
               continuous_map (toph,topg j) (p j) /\
               (U j) subgroup_of (G j) /\
               compact_in (topg j) (U j) /\ open_in (topg j) (U j)) /\
      (!s. FINITE s /\ s SUBSET k
           ==> open_in toph
                {b | b IN group_carrier H /\
                     !j. j IN k DIFF s ==> p j b IN U j}) /\
      (!s y x. FINITE s /\ s SUBSET k /\
               (!i. i IN a ==> y i IN group_carrier (A i)) /\
               (!j. j IN k ==> x j IN group_carrier (G j)) /\
               (!j. j IN k DIFF s ==> x j IN U j)
               ==> ?b. b IN group_carrier H /\
                       (!i. i IN a ==> q i b = y i) /\
                       (!j. j IN k ==> p j b = x j)) /\
      (!d c. (!i. i IN a ==> compact_in (topa i) (d i)) /\
             (!j. j IN k ==> compact_in (topg j) (c j)) /\
             FINITE {j | j IN k /\ ~(c j = U j)}
             ==> compact_in toph
                  {b | b IN group_carrier H /\
                       (!i. i IN a ==> q i b IN d i) /\
                       (!j. j IN k ==> p j b IN c j)})
      ==> ?(nua:(I->A)measure_space) (nug:K->C measure_space).
            haar_measure (product_group a A) (product_topology a topa) nua /\
            (!j. j IN k
                 ==> haar_measure (G j) (topg j) (nug j) /\
                     U j IN measure_finite (nug j) /\
                     measure_value (nug j) (U j) = &1) /\
            !s g f.
              FINITE s /\ s SUBSET k /\
              (!y. y IN group_carrier (product_group a A) ==> &0 <= g y) /\
              measure_real_integrable nua g /\
              (!j. j IN s
                   ==> (!x. x IN group_carrier (G j) ==> &0 <= f j x) /\
                       measure_real_integrable (nug j) (f j))
              ==> measure_real_integrable nu
                   (\b. (g:(I->A)->real) (RESTRICTION a (\i. (q:I->B->A) i b)) *
                      product s (\j. (f:K->C->real) j ((p:K->B->C) j b)) *
                      (if !j. j IN k DIFF s ==> p j b IN U j
                       then &1 else &0)) /\
                  measure_real_integral nu
                   (\b. (g:(I->A)->real) (RESTRICTION a (\i. (q:I->B->A) i b)) *
                      product s (\j. (f:K->C->real) j ((p:K->B->C) j b)) *
                      (if !j. j IN k DIFF s ==> p j b IN U j
                       then &1 else &0)) =
                  measure_real_integral nua g *
                  product s (\j. measure_real_integral (nug j) (f j))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hi")
     (CONJUNCTS_THEN2 (LABEL_TAC "hj") (CONJUNCTS_THEN2 (LABEL_TAC "ho")
     (CONJUNCTS_THEN2 (LABEL_TAC "hs") (LABEL_TAC "hb")))))))) THEN
    SUBGOAL_THEN
     `?nug:K->C measure_space. !j. j IN k
         ==> haar_measure ((G:K->C group) j) ((topg:K->C topology) j) (nug j) /\
             (U:K->C->bool) j IN measure_finite (nug j) /\
             measure_value (nug j) (U j) = &1`
    (X_CHOOSE_TAC `nug:K->C measure_space`) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:K` THEN
      ASM_CASES_TAC `(j:K) IN k` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "hj" (fun th -> MP_TAC(MP (SPEC `j:K` th) (ASSUME `(j:K) IN k`)))
        THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:C measure_space`)
        STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(U:K->C->bool) j IN measure_finite (m:C measure_space) /\
                    ~measure_null m (U j)` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `haar_measure ((G:K->C group) j) ((topg:K->C topology) j)
                                    (m:C measure_space)` THEN
          REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
          ASM_SIMP_TAC[];
          MATCH_MP_TAC HAAR_MEASURE_OPEN_POS THEN
          MAP_EVERY EXISTS_TAC [`(G:K->C group) j`;
            `(topg:K->C topology) j`] THEN
          ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
          EXISTS_TAC `group_id((G:K->C group) j)` THEN
            ASM_SMT_TAC[subgroup_of]];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < measure_value (m:C measure_space) ((U:K->C->bool) j)`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[measure_null; MEASURE_VALUE_POS; REAL_LT_LE];
         ALL_TAC] THEN
      EXISTS_TAC `measure_scale (inv(measure_value (m:C measure_space)
                                       ((U:K->C->bool) j))) m` THEN
      ASM_SIMP_TAC[hr_haarscale; REAL_LT_INV; MEASURE_SCALE_COMPONENTS] THEN
      ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?ma:I->A measure_space. !i. i IN a
         ==> haar_measure ((A:I->A group) i) ((topa:I->A topology) i) (ma i)`
    (X_CHOOSE_TAC `ma:I->A measure_space`) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?d:I->A->bool. !i. i IN a
         ==> compact_in ((topa:I->A topology) i) (d i) /\
             d i IN measure_finite ((ma:I->A measure_space) i) /\
             &0 < measure_value (ma i) (d i)`
    (X_CHOOSE_TAC `d:I->A->bool`) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `i:I` THEN
      ASM_CASES_TAC `(i:I) IN a` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `haar_measure ((A:I->A group) i) ((topa:I->A topology) i)
                                 ((ma:I->A measure_space) i)` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[haar_measure; topological_group] THEN STRIP_TAC THEN
      MATCH_MP_TAC RADON_MEASURE_POSITIVE_COMPACT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:I->bool`; `A:I->A group`; `topa:I->A topology`;
                   `ma:I->A measure_space`] hr_tensor) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `nua0:(I->A)measure_space` (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 (MP_TAC o SPEC `d:I->A->bool`) (K ALL_TAC))))
        THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `&0 < measure_value (nua0:(I->A)measure_space)
                                     (cartesian_product a (d:I->A->bool))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PRODUCT_POS_LT THEN BETA_TAC THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`{}:K->bool`; `G:K->C group`; `topg:K->C topology`;
                   `nug:K->C measure_space`] hr_tensor) THEN
    REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_THEN `mm0:(K->C)measure_space` (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 (MP_TAC o SPEC `U:K->C->bool`) (K ALL_TAC))))
        THEN
    REWRITE_TAC[NOT_IN_EMPTY; PRODUCT_CLAUSES] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`H:B group`; `toph:B topology`; `nu:B measure_space`;
                   `a:I->bool`; `A:I->A group`; `topa:I->A topology`;
                   `q:I->B->A`; `k:K->bool`; `G:K->C group`;
                   `topg:K->C topology`; `p:K->B->C`; `U:K->C->bool`;
                   `{}:K->bool`; `nua0:(I->A)measure_space`;
                   `mm0:(K->C)measure_space`; `d:I->A->bool`] hr_cs2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET] THEN REPEAT CONJ_TAC THEN
      FIRST [REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "hs" MATCH_MP_TAC THEN
             EXISTS_TAC `{}:K->bool` THEN
             ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET] THEN NO_TAC;
             ASM_SMT_TAC[FINITE_EMPTY; EMPTY_SUBSET]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `e0:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC
        "k0"))))) THEN
    SUBGOAL_THEN
     `?nua:(I->A)measure_space.
        haar_measure (product_group a (A:I->A group))
                     (product_topology a (topa:I->A topology)) nua /\
        cartesian_product a (d:I->A->bool) IN measure_finite nua /\
        measure_value nua (cartesian_product a d) =
        e0 * measure_value (nua0:(I->A)measure_space) (cartesian_product a d)`
    (X_CHOOSE_THEN `nua:(I->A)measure_space` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "k2")))) THENL
     [EXISTS_TAC `measure_scale e0 (nua0:(I->A)measure_space)` THEN
      ASM_SIMP_TAC[hr_haarscale; MEASURE_SCALE_COMPONENTS];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`nua:(I->A)measure_space`;
      `nug:K->C measure_space`] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`s:K->bool`; `g:(I->A)->real`; `f:K->C->real`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`s:K->bool`; `G:K->C group`; `topg:K->C topology`;
                   `nug:K->C measure_space`] hr_tensor) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `mm:(K->C)measure_space` (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 (MP_TAC o SPEC `U:K->C->bool`) ASSUME_TAC)))
        THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; STRIP_TAC] THEN
    SUBGOAL_THEN `measure_value (mm:(K->C)measure_space)
                    (cartesian_product s (U:K->C->bool)) = &1` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PRODUCT_EQ_1 THEN BETA_TAC THEN
      ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`H:B group`; `toph:B topology`; `nu:B measure_space`;
                   `a:I->bool`; `A:I->A group`; `topa:I->A topology`;
                   `q:I->B->A`; `k:K->bool`; `G:K->C group`;
                   `topg:K->C topology`; `p:K->B->C`; `U:K->C->bool`;
                   `s:K->bool`; `nua:(I->A)measure_space`;
                   `mm:(K->C)measure_space`; `d:I->A->bool`] hr_cs2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      FIRST [REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "hs" MATCH_MP_TAC THEN
             EXISTS_TAC `s:K->bool` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
             ASM_SMT_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `e:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
        "k1"))))) THEN
    SUBGOAL_THEN `(e:real) = &1` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC(REAL_FIELD `!x:real. x = e * x /\ ~(x = &0) ==> e = &1`) THEN
      EXISTS_TAC `e0 * measure_value (nua0:(I->A)measure_space)
                                     (cartesian_product a (d:I->A->bool))` THEN
      CONJ_TAC THENL
       [USE_THEN "k0" (fun t0 -> USE_THEN "k1" (fun t1 -> USE_THEN
         "k2" (fun t2 ->
          ACCEPT_TAC(TRANS (SYM t0) (TRANS t1 (AP_TERM `(*) (e:real)` t2))))));
        ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ]];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[REAL_MUL_LID]) THEN
    SUBGOAL_THEN
     `{b | b IN group_carrier (H:B group) /\
           !j. j IN k DIFF s ==> (p:K->B->C) j b IN U j} IN
      measure_sets (nu:B measure_space)` ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (H:B group) toph (nu:B measure_space)` THEN
      REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`H:B group`; `toph:B topology`; `a:I->bool`; `A:I->A group`;
                   `topa:I->A topology`; `q:I->B->A`; `k:K->bool`;
                   `G:K->C group`; `topg:K->C topology`; `p:K->B->C`;
                   `U:K->C->bool`; `s:K->bool`] hr_fhs1) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN {b | b IN group_carrier (H:B group) /\
                    !j. j IN k DIFF s ==> (p:K->B->C) j b IN U j}
          ==> (\b. RESTRICTION a (\i. (q:I->B->A) i b),
                   RESTRICTION s (\j. p j b)) x IN
              group_carrier (prod_group (product_group a (A:I->A group))
                                        (product_group s (G:K->C group)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
        THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN BETA_TAC THEN SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`H:B group`; `toph:B topology`; `nu:B measure_space`;
                   `a:I->bool`; `A:I->A group`; `topa:I->A topology`;
                   `q:I->B->A`; `k:K->bool`; `G:K->C group`;
                   `topg:K->C topology`; `p:K->B->C`; `U:K->C->bool`;
                   `s:K->bool`; `nua:(I->A)measure_space`;
                   `mm:(K->C)measure_space`; `nug:K->C measure_space`;
                   `g:(I->A)->real`; `f:K->C->real`] hr_int) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN ASM_MESON_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* Haar modulus of a finite product of automorphisms.                        *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_PRODUCT =
  let aut_lemma = prove
   (`!(k:K->bool) (G:K->A group) (f:K->A->A).
       (!i. i IN k ==> group_automorphism (G i) (f i))
       ==> group_automorphism (product_group k G)
             (\x. RESTRICTION k (\i. f i (x i)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[group_automorphism; group_isomorphism] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `g:K->A->A`) THEN
    EXISTS_TAC `\x:K->A. RESTRICTION k (\i. (g:K->A->A) i (x i))` THEN
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[group_isomorphisms; GROUP_HOMOMORPHISM; PRODUCT_GROUP;
                SUBSET; FORALL_IN_IMAGE; IN_CARTESIAN_PRODUCT;
                  extensional_arb_lemma] THEN
    REWRITE_TAC[RESTRICTION; FUN_EQ_THM] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[]) in
  let hom_lemma = prove
   (`!(k:K->bool) (top:K->A topology) (f:K->A->A).
       (!i. i IN k ==> homeomorphic_map (top i,top i) (f i))
       ==> homeomorphic_map (product_topology k top,product_topology k top)
             (\x. RESTRICTION k (\i. f i (x i)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `g:K->A->A`) THEN
    EXISTS_TAC `\x:K->A. RESTRICTION k (\i. (g:K->A->A) i (x i))` THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[homeomorphic_maps] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!h:K->A->A. (!i. i IN k ==> continuous_map (top i,top i) (h i))
        ==> continuous_map (product_topology k top,product_topology k top)
              (\x:K->A. RESTRICTION k (\i. h i (x i)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      SUBGOAL_THEN `(\x:K->A. (h:K->A->A) j (x j)) = h j o (\x. x j)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `(top:K->A topology) j` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC) THEN
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; IN_CARTESIAN_PRODUCT; o_THM;
                extensional_arb_lemma] THEN
    REWRITE_TAC[RESTRICTION; FUN_EQ_THM] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[]) in
  let paut_lemma = prove
   (`!(G:A group) (H:B group) (f:A->A) (h:B->B).
       group_automorphism G f /\ group_automorphism H h
       ==> group_automorphism (prod_group G H) (\z. f (FST z),h (SND z))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[group_automorphism; group_isomorphism] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_TAC `f':A->A`) (X_CHOOSE_TAC `h':B->B`)) THEN
    EXISTS_TAC `\z:A#B. (f':A->A) (FST z),(h':B->B) (SND z)` THEN
    REPEAT(POP_ASSUM MP_TAC) THEN
    REWRITE_TAC[group_isomorphisms; GROUP_HOMOMORPHISM; PROD_GROUP; SUBSET;
                FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; PAIR_EQ; FST; SND]
                  THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]) in
  let phom_lemma = prove
   (`!(top:A topology) (top':B topology) (f:A->A) (h:B->B).
       homeomorphic_map (top,top) f /\ homeomorphic_map (top',top') h
       ==> homeomorphic_map (prod_topology top top',prod_topology top top')
             (\z. f (FST z),h (SND z))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_TAC `f':A->A`) (X_CHOOSE_TAC `h':B->B`)) THEN
    EXISTS_TAC `\z:A#B. (f':A->A) (FST z),(h':B->B) (SND z)` THEN
    REPEAT(POP_ASSUM MP_TAC) THEN
    REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_OF_FST;
                CONTINUOUS_MAP_OF_SND; TOPSPACE_PROD_TOPOLOGY; FORALL_PAIR_THM;
                IN_CROSS; PAIR_EQ; FST; SND] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]) in
  let ht_tm = `\x:K->A. RESTRICTION k (\i:K. (f:K->A->A) i (x i))` in
  let at_tm =
    `\z:A#(K->A). (f:K->A->A) c (FST z),RESTRICTION k (\i:K. f i (SND z i))` in
  prove
   (`!(k:K->bool) (G:K->A group) (top:K->A topology) (m:K->A measure_space)
     (f:K->A->A).
          FINITE k /\
          (!i. i IN k
               ==> haar_measure (G i) (top i) (m i) /\ second_countable (top i)
                 /\
                   group_automorphism (G i) (f i) /\
                   homeomorphic_map (top i,top i) (f i))
          ==> haar_modulus (product_group k G) (product_topology k top)
                           (\x. RESTRICTION k (\i. f i (x i))) =
              product k (\i. haar_modulus (G i) (top i) (f i))`,
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
      REWRITE_TAC[CONJUNCT1 PRODUCT_CLAUSES] THEN
      MP_TAC(ISPECL [`{}:K->bool`; `G:K->A group`; `top:K->A topology`;
        `m:K->A measure_space`] HAAR_MEASURE_PRODUCT_GROUP) THEN
      REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; CONJUNCT1 PRODUCT_CLAUSES] THEN
      DISCH_THEN(X_CHOOSE_THEN `mm:(K->A)measure_space` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `IMAGE (\x:K->A. RESTRICTION {} (\i:K. (f:K->A->A) i (x i)))
              (cartesian_product {} (\i:K. {}:A->bool)) =
        cartesian_product {} (\i:K. {}:A->bool)`
      ASSUME_TAC THENL
       [REWRITE_TAC[CARTESIAN_PRODUCT_EMPTY; IMAGE_CLAUSES] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM; RESTRICTION; NOT_IN_EMPTY];
        ALL_TAC] THEN
      MATCH_MP_TAC HAAR_MODULUS_UNIQUE THEN MAP_EVERY EXISTS_TAC
       [`mm:(K->A)measure_space`; `cartesian_product {} (\i:K. {}:A->bool)`]
         THEN
      ASM_SIMP_TAC[aut_lemma; hom_lemma; SECOND_COUNTABLE_PRODUCT_TOPOLOGY;
                   NOT_IN_EMPTY; COUNTABLE_EMPTY; REAL_MUL_LID] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:K`; `k:K->bool`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC
     [`G:K->A group`; `top:K->A topology`; `m:K->A measure_space`;
      `f:K->A->A`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`G:K->A group`; `top:K->A topology`; `m:K->A measure_space`;
      `f:K->A->A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[PRODUCT_CLAUSES] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `second_countable (product_topology k (top:K->A topology))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
      ASM_SIMP_TAC[FINITE_IMP_COUNTABLE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K->bool`; `G:K->A group`; `top:K->A topology`;
      `m:K->A measure_space`] HAAR_MEASURE_PRODUCT_GROUP) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `mm:(K->A)measure_space` (ASSUME_TAC o CONJUNCT1))
      THEN
    SUBGOAL_THEN
     `(\x. RESTRICTION ((c:K) INSERT k) (\i. (f:K->A->A) i (x i))) =
      (\p:A#(K->A). RESTRICTION (c INSERT k)
          (\i:K. if i = c then FST p else SND p i)) o
      (\z:A#(K->A). f c (FST z),RESTRICTION k (\i:K. f i (SND z i))) o
      (\x:K->A. (x c,RESTRICTION k x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; RESTRICTION; IN_INSERT; FST; SND] THEN
      REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [insert_prod_tm; insert_product_tm;
      `prod_topology ((top:K->A topology) c) (product_topology k top)`;
      `product_topology ((c:K) INSERT k) (top:K->A topology)`;
      insert_glue_tm; insert_split_tm; at_tm; insert_measure_tm]
        HAAR_MODULUS_TRANSPORT) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`G:K->A group`; `top:K->A topology`; `c:K`; `k:K->bool`]
        product_group_insert_lemma) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SECOND_COUNTABLE_PROD_TOPOLOGY THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC(BETA_RULE(ISPECL [`(G:K->A group) c`;
          `product_group k (G:K->A group)`; `(f:K->A->A) c`; ht_tm]
          paut_lemma)) THEN ASM_SIMP_TAC[aut_lemma];
        MATCH_MP_TAC(BETA_RULE(ISPECL [`(top:K->A topology) c`;
          `product_topology k (top:K->A topology)`; `(f:K->A->A) c`; ht_tm]
          phom_lemma)) THEN ASM_SIMP_TAC[hom_lemma]];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    MP_TAC(BETA_RULE(ISPECL [`(G:K->A group) c`; `product_group k (G:K->A
      group)`;
      `(top:K->A topology) c`; `product_topology k (top:K->A topology)`;
      `(m:K->A measure_space) c`; `mm:(K->A)measure_space`; `(f:K->A->A) c`;
      ht_tm] HAAR_MODULUS_PROD)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[aut_lemma; hom_lemma]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ========================================================================= *)
(* The generic Haar measure of a totally disconnected group. For a second    *)
(* countable Hausdorff topological group G with a decreasing sequence u 0, u *)
(* 1, ... of open compact subgroups forming a neighbourhood base at the      *)
(* identity, the Caratheodory measure of the index content (left_coset G x   *)
(* (u n) gets inv(&(CARD of the cosets of u n in                             *)
(* u 0))) is a Haar measure on which every such coset has that value, and u 0 *)
(* has measure 1. All the lemmas of the proof are local to it.               *)
(* ========================================================================= *)

let HAAR_MEASURE_INDEX_CONTENT =
  let l10b_nest = prove
   (`!G (h:A->bool) k x y.
          h subgroup_of G /\ k SUBSET h /\
          x IN group_carrier G /\ y IN group_carrier G
          ==> left_coset G y k SUBSET left_coset G x h \/
              DISJOINT (left_coset G y k) (left_coset G x h)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `left_coset G (y:A) k SUBSET left_coset G y h` MP_TAC THENL
     [REWRITE_TAC[left_coset; group_setmul] THEN ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `y:A`; `x:A`] LEFT_COSETS_EQ) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]) in
  let l10b_fin = prove
   (`!G (top:A topology) h k.
          topological_group G top /\ compact_in top h /\
          h SUBSET group_carrier G /\ k subgroup_of G /\ open_in top k
          ==> FINITE {left_coset G x k |x| x IN h}`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `{left_coset G x k |x| (x:A) IN h}` o CONJUNCT2 o
      GEN_REWRITE_RULE I [compact_in]) THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`G:A group`; `top:A topology`; `x:A`; `k:A->bool`]
                      OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `x:A` THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM SET_TAC[]; ASM_SIMP_TAC[IN_LEFT_COSET_SELF]]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `v:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `h SUBSET UNIONS (v:(A->bool)->bool)` THEN
    REWRITE_TAC[SUBSET; IN_UNIONS] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?y:A. y IN h /\ c = left_coset G y k`
    (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
     [UNDISCH_TAC
       `(v:(A->bool)->bool) SUBSET {left_coset G x k |x| (x:A) IN h}` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `left_coset G (x:A) k = left_coset G y k`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`G:A group`; `k:A->bool`; `x:A`; `y:A`] LEFT_COSETS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    EXISTS_TAC `x:A` THEN ASM_SIMP_TAC[IN_LEFT_COSET_SELF]) in
  let l10b_cnt = prove
   (`!G (h:A->bool) k x.
          h SUBSET group_carrier G /\ k subgroup_of G /\ x IN group_carrier G
          ==> {left_coset G y k |y| y IN left_coset G x h} =
              IMAGE (left_coset G x) {left_coset G y k |y| y IN h} /\
              (!c d. c SUBSET group_carrier G /\ d SUBSET group_carrier G /\
                     left_coset G x c = left_coset G x d ==> c = d)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `!y:A. y IN h ==> left_coset G x (left_coset G y k) =
                         left_coset G (group_mul G x y) k`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC LEFT_COSET_LEFT_COSET THEN
        ASM SET_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[SIMPLE_IMAGE] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [LEFT_COSET_AS_IMAGE] THEN
      REWRITE_TAC[GSYM IMAGE_o] THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN BETA_TAC THEN
      ASM_MESON_TAC[];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `left_coset G (group_inv G x:A)`) THEN
      ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET; GROUP_INV; GROUP_MUL_LINV;
                   LEFT_COSET_ID]]) in
  let l10b_in = prove
   (`!G (g:A->bool) h k x y.
          g subgroup_of G /\ h subgroup_of G /\ k subgroup_of G /\
          k SUBSET h /\ h SUBSET g /\ x IN g /\ y IN left_coset G x h
          ==> y IN g /\ left_coset G y k SUBSET left_coset G x h /\
              left_coset G y h = left_coset G x h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `?z:A. z IN h /\ y = group_mul G x z`
     (X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
     [UNDISCH_TAC `(y:A) IN left_coset G x h` THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G /\
                  group_mul G x z IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET; GROUP_MUL]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(g:A->bool) subgroup_of G` THEN
      REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `k:A->bool`; `x:A`;
                     `group_mul G x z:A`] l10b_nest) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `k:A->bool`; `group_mul G x z:A`]
                    IN_LEFT_COSET_SELF) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_LID]]) in
  let l10b_part = prove
   (`!G (g:A->bool) h k.
          g subgroup_of G /\ h subgroup_of G /\ k subgroup_of G /\
          k SUBSET h /\ h SUBSET g
          ==> (!d. d IN {left_coset G x h |x| x IN g}
                   ==> UNIONS {left_coset G y k |y| y IN d} = d /\
                       {left_coset G y k |y| y IN d} SUBSET
                       {left_coset G x k |x| x IN g}) /\
              (!d e. d IN {left_coset G x h |x| x IN g} /\
                     e IN {left_coset G x h |x| x IN g} /\ ~(d = e)
                     ==> {left_coset G y k |y| y IN d} INTER
                         {left_coset G y k |y| y IN e} = {}) /\
              {left_coset G x k |x| x IN g} =
              UNIONS {{left_coset G y k |y| y IN d} |d|
                      d IN {left_coset G x h |x| x IN g}}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM] THEN
        X_GEN_TAC `z:A` THEN EQ_TAC THENL
         [DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
          MP_TAC(ISPECL [`G:A group`; `g:A->bool`; `h:A->bool`; `k:A->bool`;
                         `x:A`; `y:A`] l10b_in) THEN
          ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
          DISCH_TAC THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`G:A group`; `g:A->bool`; `h:A->bool`; `k:A->bool`;
                         `x:A`; `z:A`] l10b_in) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM SET_TAC[]];
        REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `y:A` THEN
        DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `y:A` THEN
        REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:A group`; `g:A->bool`; `h:A->bool`; `k:A->bool`;
                       `x:A`; `y:A`] l10b_in) THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN(fun pa -> CONJ_TAC THENL
       [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
        X_GEN_TAC `x1:A` THEN DISCH_TAC THEN X_GEN_TAC `x2:A` THEN
        DISCH_TAC THEN DISCH_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
        REWRITE_TAC[NOT_IN_EMPTY; IN_INTER; IN_ELIM_THM] THEN
        X_GEN_TAC `c:A->bool` THEN
        DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y1:A` STRIP_ASSUME_TAC)
                                   (X_CHOOSE_THEN `y2:A` STRIP_ASSUME_TAC)) THEN
        MP_TAC(ISPECL [`G:A group`; `g:A->bool`; `h:A->bool`; `k:A->bool`;
                       `x1:A`; `y1:A`] l10b_in) THEN
        MP_TAC(ISPECL [`G:A group`; `g:A->bool`; `h:A->bool`; `k:A->bool`;
                       `x2:A`; `y2:A`] l10b_in) THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`G:A group`; `k:A->bool`; `y1:A`]
                      IN_LEFT_COSET_SELF) THEN
        ANTS_TAC THENL [ASM SET_TAC[]; DISCH_TAC] THEN
        UNDISCH_TAC `~(left_coset G (x1:A) h = left_coset G x2 h)` THEN
        MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `x1:A`; `x2:A`]
                      LEFT_COSETS_EQ) THEN
        ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM SET_TAC[];
        GEN_REWRITE_TAC I [EXTENSION] THEN
        REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN
        X_GEN_TAC `c:A->bool` THEN EQ_TAC THENL
         [DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
          EXISTS_TAC `left_coset G (x:A) h` THEN
          CONJ_TAC THENL [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM SET_TAC[];
          REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `d:A->bool` THEN
          REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `x:A` THEN
          DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
          MP_TAC(SPEC `left_coset G (x:A) h` pa) THEN
          ANTS_TAC THENL
           [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:A` THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]])]) in
  let l10b_prod = prove
   (`!G (g:A->bool) h k.
          g subgroup_of G /\ h subgroup_of G /\ k subgroup_of G /\
          k SUBSET h /\ h SUBSET g /\
          FINITE {left_coset G x k |x| x IN g}
          ==> CARD {left_coset G x k |x| x IN g} =
              CARD {left_coset G x h |x| x IN g} *
              CARD {left_coset G x k |x| x IN h}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[SIMPLE_IMAGE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:A->bool) SUBSET group_carrier G /\
                  (h:A->bool) SUBSET group_carrier G /\
                  (k:A->bool) SUBSET group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `!y:A. y IN group_carrier G
                  ==> left_coset G y k SUBSET group_carrier G` ASSUME_TAC THENL
     [REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[GROUP_MUL; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `g:A->bool`; `h:A->bool`; `k:A->bool`]
           l10b_part) THEN
    ASM_REWRITE_TAC[SIMPLE_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "un")
      (CONJUNCTS_THEN2 (LABEL_TAC "dj") SUBST1_TAC)) THEN
    SUBGOAL_THEN `FINITE (IMAGE (\x. left_coset G x h) (g:A->bool))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE UNIONS {f | f SUBSET
                    IMAGE (\x. left_coset G x k) (g:A->bool)}` THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_POWERSET] THEN
      GEN_REWRITE_TAC I [SUBSET] THEN X_GEN_TAC `d:A->bool` THEN
      DISCH_THEN(fun hd -> USE_THEN "un" (MP_TAC o C MATCH_MP hd)) THEN
      STRIP_TAC THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `IMAGE (\y. left_coset G y k) (d:A->bool)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN g
            ==> FINITE (IMAGE (\y. left_coset G y k) (left_coset G x h)) /\
                CARD (IMAGE (\y. left_coset G y k) (left_coset G x h)) =
                CARD (IMAGE (\y. left_coset G y k) h)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `k:A->bool`; `x:A`]
             l10b_cnt) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[SIMPLE_IMAGE]] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
      SUBGOAL_THEN `FINITE (IMAGE (\y. left_coset G y k) (h:A->bool))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `IMAGE (\x. left_coset G x k) (g:A->bool)` THEN
        ASM_SIMP_TAC[IMAGE_SUBSET];
        ALL_TAC] THEN
      ASM_SIMP_TAC[FINITE_IMAGE] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
      ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNIONS o lhand o snd) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[FINITE_IMAGE];
        REWRITE_TAC[FORALL_IN_IMAGE] THEN BETA_TAC THEN ASM_SIMP_TAC[];
        REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
        BETA_TAC THEN X_GEN_TAC `x1:A` THEN DISCH_TAC THEN
        X_GEN_TAC `x2:A` THEN DISCH_TAC THEN DISCH_TAC THEN
        USE_THEN "dj" MATCH_MP_TAC THEN
        REWRITE_TAC[IN_IMAGE] THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
         [EXISTS_TAC `x1:A` THEN ASM_REWRITE_TAC[];
          EXISTS_TAC `x2:A` THEN ASM_REWRITE_TAC[];
          DISCH_TAC THEN UNDISCH_TAC `~(IMAGE (\y. left_coset G y k)
             (left_coset G x1 h) = IMAGE (\y. left_coset G (y:A) k)
             (left_coset G x2 h))` THEN ASM_REWRITE_TAC[]]];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NSUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      X_GEN_TAC `d:A->bool` THEN DISCH_THEN(fun hd ->
        X_GEN_TAC `e:A->bool` THEN DISCH_THEN(fun he ->
          USE_THEN "un" (fun th -> MP_TAC(MATCH_MP th hd) THEN
                                   MP_TAC(MATCH_MP th he)))) THEN
      BETA_TAC THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GSYM NSUM_CONST] THEN MATCH_MP_TAC NSUM_EQ THEN
    REWRITE_TAC[FORALL_IN_IMAGE; o_THM] THEN BETA_TAC THEN ASM_SIMP_TAC[]) in
  let l10b_chain = prove
   (`!u:num->A->bool.
          (!n. u(SUC n) SUBSET u n) ==> !i j. i <= j ==> u j SUBSET u i`,
    GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
    REWRITE_TAC[LE_EXISTS; LEFT_IMP_EXISTS_THM] THEN
    ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN REWRITE_TAC[FORALL_UNWIND_THM2] THEN
    INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; SUBSET_REFL] THEN
    ASM_MESON_TAC[SUBSET_TRANS]) in
  let l10b_idx = prove
   (`!G (top:A topology) (u:num->A->bool) n.
          topological_group G top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
          ==> FINITE {left_coset G y (u n) |y| y IN u 0} /\
              ~(CARD {left_coset G y (u n) |y| y IN u 0} = 0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE {left_coset G y ((u:num->A->bool) n) |y| y IN u 0}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC l10b_fin THEN EXISTS_TAC `top:A topology` THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
      ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[SIMPLE_IMAGE; IMAGE_EQ_EMPTY]
          THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `group_id G:A` THEN
      ASM_MESON_TAC[subgroup_of]]) in
  let l10b_lev = prove
   (`!G (top:A topology) (u:num->A->bool) i j.
          topological_group G top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\ i <= j
          ==> CARD {left_coset G y (u j) |y| y IN u 0} =
              CARD {left_coset G y (u i) |y| y IN u 0} *
              CARD {left_coset G y (u j) |y| y IN u i}`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC l10b_prod THEN
    REPEAT CONJ_TAC THEN ASM_SMT_TAC[l10b_chain; LE_0; l10b_idx]) in
  let l10b_cost = prove
   (`!G (top:A topology) (u:num->A->bool) i j x.
          topological_group G top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\ i <= j /\ x IN group_carrier G
          ==> FINITE {left_coset G y (u j) |y| y IN left_coset G x (u i)} /\
              &(CARD {left_coset G y (u j) |y| y IN left_coset G x (u i)}) *
              inv(&(CARD {left_coset G y (u j) |y| y IN u 0})) =
              inv(&(CARD {left_coset G y (u i) |y| y IN u 0}))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n. (u:num->A->bool) n SUBSET group_carrier G` (LABEL_TAC
        "us")
    THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `j:num`]
      l10b_idx) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `i:num`;
                   `j:num`] l10b_lev) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; MULT_EQ_0;
        DE_MORGAN_THM]) THEN REWRITE_TAC[th])] THEN
    MP_TAC(ISPECL [`G:A group`; `(u:num->A->bool) i`; `(u:num->A->bool) j`;
                   `x:A`] l10b_cnt) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "inj"))] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `(u:num->A->bool) i`;
                   `(u:num->A->bool) j`] l10b_fin) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `!a:A. a IN group_carrier G
            ==> left_coset G a ((u:num->A->bool) j) SUBSET group_carrier G`
    (LABEL_TAC "lc") THENL
     [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `z:A` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "us" (MP_TAC o SPEC `j:num`) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `CARD(IMAGE (left_coset G x) {left_coset G y ((u:num->A->bool) j) |y|
                                   y IN u i}) =
      CARD {left_coset G (y:A) (u j) |y| y IN u i}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CARD_IMAGE_INJ THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `b:A` THEN
      DISCH_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:A) IN group_carrier G /\ (b:A) IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [USE_THEN "us" (MP_TAC o SPEC `i:num`) THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
                    ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    MATCH_MP_TAC(REAL_FIELD `~(m = &0) ==> m * inv(n * m) = inv n`) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_EQ]) in
  let l10b_fcov = prove
   (`!G (top:A topology) (u:num->A->bool) n a (c:num->(A->bool)#real) ks.
          topological_group G top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\ a IN group_carrier G /\ FINITE ks /\
          (!k. k IN ks
               ==> (?b m. b IN group_carrier G /\
                          c k = (left_coset G b (u m),
                                 inv(&(CARD {left_coset G y (u m) |y|
                                             y IN u 0})))) \/
                   c k = ({},&0)) /\
          left_coset G a (u n) SUBSET UNIONS {FST(c k) | k IN ks}
          ==> inv(&(CARD {left_coset G y (u n) |y| y IN u 0})) <=
              sum ks (\k. SND(c k))`,
    SUBGOAL_THEN
     `!s. FINITE s
          ==> !B:num->(A->bool)->bool.
                (!k. k IN s ==> FINITE(B k))
                ==> CARD(UNIONS(IMAGE B s)) <= nsum s (\k. CARD(B k))`
    (LABEL_TAC "cu") THENL
     [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
      REWRITE_TAC[IMAGE_CLAUSES; UNIONS_0; UNIONS_INSERT; CARD_CLAUSES; LE_0]
          THEN
      MAP_EVERY X_GEN_TAC [`x:num`; `s:num->bool`] THEN STRIP_TAC THEN
      X_GEN_TAC `B:num->(A->bool)->bool` THEN
      REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[NSUM_CLAUSES] THEN MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `CARD((B:num->(A->bool)->bool) x) + CARD(UNIONS(IMAGE B s))`
          THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CARD_UNION_LE THEN
        ASM_REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[FINITE_IMAGE];
        ASM_SIMP_TAC[LE_ADD_LCANCEL]];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN INTRO_TAC "tg uh ch a fin cp cov" THEN
    SUBGOAL_THEN
     `?bf mf. !k. k IN ks /\ ~((c:num->(A->bool)#real) k = ({},&0))
                  ==> (bf:num->A) k IN group_carrier G /\
                      c k = (left_coset G (bf k) ((u:num->A->bool)(mf k)),
                             inv(&(CARD {left_coset G y (u(mf k)) |y|
                                         y IN u 0})))`
    (X_CHOOSE_THEN `bf:num->A` (X_CHOOSE_THEN `mf:num->num` (LABEL_TAC "sk")))
    THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `k:num` THEN
      ASM_CASES_TAC `(k:num) IN ks` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(c:num->(A->bool)#real) k = ({},&0)` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "cp" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?N. n <= N /\ !k. k IN ks ==> (mf:num->num) k <= N`
    (X_CHOOSE_THEN `N:num` (CONJUNCTS_THEN2 (LABEL_TAC "nN") (LABEL_TAC "mN")))
    THENL
     [MP_TAC(ISPEC `IMAGE (mf:num->num) ks` num_FINITE) THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_TAC `d:num`) THEN EXISTS_TAC `n + d:num` THEN
      CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN X_GEN_TAC `k:num` THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?B. !k. (B:num->(A->bool)->bool) k =
              {left_coset G y ((u:num->A->bool) N) |y|
               y IN FST((c:num->(A->bool)#real) k)}`
    (X_CHOOSE_THEN `B:num->(A->bool)->bool` (LABEL_TAC "Bdef")) THENL
     [EXISTS_TAC `\k. {left_coset G y ((u:num->A->bool) N) |y|
                       y IN FST((c:num->(A->bool)#real) k)}` THEN
      GEN_TAC THEN BETA_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. k IN ks
          ==> FINITE((B:num->(A->bool)->bool) k) /\
              SND((c:num->(A->bool)#real) k) = &(CARD(B k)) *
                         inv(&(CARD {left_coset G y ((u:num->A->bool) N) |y|
                                     y IN u 0}))`
    (LABEL_TAC "per") THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      USE_THEN "Bdef" (fun th -> REWRITE_TAC[th]) THEN
      ASM_CASES_TAC `(c:num->(A->bool)#real) k = ({},&0)` THENL
       [ASM_REWRITE_TAC[SIMPLE_IMAGE; IMAGE_CLAUSES; FINITE_EMPTY; CARD_CLAUSES;
                        REAL_MUL_LZERO];
        ALL_TAC] THEN
      SUBGOAL_THEN `(k:num) IN ks /\ ~((c:num->(A->bool)#real) k = ({},&0))`
       (fun kk -> USE_THEN "sk" (fun th -> MP_TAC(MATCH_MP th kk))) THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`;
                     `(mf:num->num) k`; `N:num`; `(bf:num->A) k`] l10b_cost)
                         THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `n:num`;
                   `N:num`; `a:A`] l10b_cost) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fA") (SUBST1_TAC o SYM)) THEN
    SUBGOAL_THEN
     `sum ks (\k. SND((c:num->(A->bool)#real) k)) =
      &(nsum ks (\k. CARD((B:num->(A->bool)->bool) k))) *
      inv(&(CARD {left_coset G y ((u:num->A->bool) N) |y| y IN u 0}))`
    SUBST1_TAC THENL
     [USE_THEN "fin" (fun fk -> SIMP_TAC[REAL_OF_NUM_SUM; fk; GSYM SUM_RMUL])
         THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `k:num` THEN BETA_TAC THEN
      DISCH_THEN(fun kk -> USE_THEN "per" (fun th -> REWRITE_TAC[MATCH_MP th
          kk]));
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD(UNIONS(IMAGE (B:num->(A->bool)->bool) ks))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_UNIONS; EXISTS_IN_IMAGE] THEN
        X_GEN_TAC `y:A` THEN DISCH_TAC THEN
        USE_THEN "cov" (MP_TAC o SPEC `y:A` o REWRITE_RULE[SUBSET]) THEN
        ASM_REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC] THEN
        DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_IMAGE THEN USE_THEN "fin" ACCEPT_TAC;
          X_GEN_TAC `k:num` THEN
          DISCH_THEN(fun kk -> USE_THEN "per"
            (fun th -> REWRITE_TAC[MATCH_MP th kk]))]];
      USE_THEN "fin" (fun fk -> USE_THEN "cu"
        (fun th -> MATCH_MP_TAC(MATCH_MP th fk))) THEN
      X_GEN_TAC `k:num` THEN
      DISCH_THEN(fun kk -> USE_THEN "per" (fun th -> REWRITE_TAC[MATCH_MP th
          kk]))]) in
  let l10b_cle = prove
   (`!G (top:A topology) (u:num->A->bool) n a r.
          topological_group G top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\ a IN group_carrier G /\
          r IN covering_sums
            {z | ?b m. b IN group_carrier G /\
                       z = (left_coset G b (u m),
                            inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}
            (left_coset G a (u n))
          ==> inv(&(CARD {left_coset G y (u n) |y| y IN u 0})) <= r`,
    REPEAT GEN_TAC THEN INTRO_TAC "tg u ch a r" THEN
    USE_THEN "r" (MP_TAC o GEN_REWRITE_RULE I [IN_ELIM_THM] o
                  REWRITE_RULE[covering_sums]) THEN
    DISCH_THEN(X_CHOOSE_THEN `cv:num->(A->bool)#real`
     (CONJUNCTS_THEN2 (LABEL_TAC "cp")
       (CONJUNCTS_THEN2 (LABEL_TAC "cc") (LABEL_TAC "cs")))) THEN
    SUBGOAL_THEN
     `!i. (?b m. b IN group_carrier G /\
                 (cv:num->(A->bool)#real) i =
                 (left_coset G b ((u:num->A->bool) m),
                  inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))) \/
          cv i = ({},&0)`
    (LABEL_TAC "cp2") THENL
     [GEN_TAC THEN USE_THEN "cp" (MP_TAC o SPEC `i:num`) THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. &0 <= SND((cv:num->(A->bool)#real) i) /\
          open_in (top:A topology) (FST(cv i))`
    (LABEL_TAC "po") THENL
     [GEN_TAC THEN USE_THEN "cp2" (DISJ_CASES_TAC o SPEC `i:num`) THENL
       [FIRST_X_ASSUM(CHOOSE_THEN (CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
        ASM_REWRITE_TAC[FST; SND] THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[REAL_POS];
          MP_TAC(ISPECL [`G:A group`; `top:A topology`; `b:A`;
                         `(u:num->A->bool) m`]
                        OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
        ASM_REWRITE_TAC[FST; SND; OPEN_IN_EMPTY; REAL_LE_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `compact_in (top:A topology) (left_coset G (a:A) ((u:num->A->bool) n))`
    MP_TAC THENL
     [REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HOMEOMORPHIC_IMP_CONTINUOUS_MAP THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `a:A`]
                    TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[compact_in] THEN
    DISCH_THEN(MP_TAC o
      SPEC `IMAGE (\i. FST((cv:num->(A->bool)#real) i)) (:num)` o CONJUNCT2)
          THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIV] THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "cc" MP_TAC THEN REWRITE_TAC[SIMPLE_IMAGE];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`\i. FST((cv:num->(A->bool)#real) i)`; `(:num)`;
                   `V:(A->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `I0:num->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `I0:num->bool` num_FINITE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum I0 (\k. SND((cv:num->(A->bool)#real) k))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC l10b_fcov THEN
      MAP_EVERY EXISTS_TAC [`top:A topology`; `a:A`] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SIMPLE_IMAGE] THEN
      UNDISCH_TAC `left_coset G (a:A) ((u:num->A->bool) n) SUBSET UNIONS V` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum (0..N) (\k. SND((cv:num->(A->bool)#real) k))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; LE_0; BETA_THM; IN_DIFF];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\k. SND((cv:num->(A->bool)#real) k)`; `from 0`; `N:num`]
      REAL_PARTIAL_SUMS_LE_INFSUM) THEN
    REWRITE_TAC[FROM_0; INTER_UNIV; BETA_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[real_summable; IN_UNIV] THEN EXISTS_TAC `r:real` THEN
      USE_THEN "cs" MP_TAC THEN REWRITE_TAC[FROM_0];
      MATCH_MP_TAC(REAL_ARITH `(y:real) = r ==> x <= y ==> x <= r`) THEN
      MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
      USE_THEN "cs" MP_TAC THEN REWRITE_TAC[FROM_0]]) in
  let l10b_val = prove
   (`!G (top:A topology) (u:num->A->bool) n a.
          topological_group G top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\ a IN group_carrier G
          ==> ~(covering_sums
                 {z | ?b m. b IN group_carrier G /\
                            z = (left_coset G b (u m),
                                 inv(&(CARD {left_coset G y (u m) |y|
                                             y IN u 0})))}
                 (left_coset G a (u n)) = {}) /\
              inf(covering_sums
                 {z | ?b m. b IN group_carrier G /\
                            z = (left_coset G b (u m),
                                 inv(&(CARD {left_coset G y (u m) |y|
                                             y IN u 0})))}
                 (left_coset G a (u n))) =
              inv(&(CARD {left_coset G y (u n) |y| y IN u 0}))`,
    REPEAT GEN_TAC THEN INTRO_TAC "tg u ch a" THEN
    SUBGOAL_THEN
     `inv(&(CARD {left_coset G y ((u:num->A->bool) n) |y| y IN u 0})) IN
      covering_sums
        {z | ?b m. b IN group_carrier G /\
                   z = (left_coset G b (u m),
                        inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}
        (left_coset G (a:A) (u n))`
    (LABEL_TAC "cs") THENL
     [MP_TAC(ISPECL
       [`{z | ?b m. b IN group_carrier G /\
                    z = (left_coset G b ((u:num->A->bool) m),
                         inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}`;
        `(left_coset G (a:A) ((u:num->A->bool) n),
          inv(&(CARD {left_coset G y (u n) |y| y IN u 0})))`]
       COVERING_SUMS_COST) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`a:A`; `n:num`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC
       `inv(&(CARD {left_coset G y ((u:num->A->bool) n) |y| y IN u 0}))` THEN
      USE_THEN "cs" ACCEPT_TAC;
      MATCH_MP_TAC REAL_INF_UNIQUE THEN CONJ_TAC THENL
       [X_GEN_TAC `r:real` THEN DISCH_TAC THEN MATCH_MP_TAC l10b_cle THEN
        MAP_EVERY EXISTS_TAC [`top:A topology`; `a:A`] THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `e:real` THEN DISCH_TAC THEN
        EXISTS_TAC
         `inv(&(CARD {left_coset G y ((u:num->A->bool) n) |y| y IN u 0}))` THEN
        ASM_REWRITE_TAC[]]]) in
  let l10b_pos = prove
   (`!G (u:num->A->bool) z.
          z IN {z | ?b m. b IN group_carrier G /\
                          z = (left_coset G b (u m),
                               inv(&(CARD {left_coset G y (u m) |y| y IN u
                                   0})))}
          ==> &0 <= SND z`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SND; REAL_LE_INV_EQ; REAL_POS]) in
  let l10b_cdiff = prove
   (`!G (top:A topology) (u:num->A->bool) i j a x.
          topological_group G top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\ i <= j /\
          a IN group_carrier G /\ x IN group_carrier G /\ left_coset G (x:A)
              ((u:num->A->bool) j) SUBSET left_coset G (a:A) ((u:num->A->bool)
                  i)
          ==> inf(covering_sums {z | ?b m. b IN group_carrier G /\ z =
              (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G y
                  (u m) |y| y IN u 0})))} (left_coset G (a:A) ((u:num->A->bool)
                      i) DIFF left_coset G (x:A) ((u:num->A->bool) j))) +
                          inv(&(CARD {left_coset G y ((u:num->A->bool) j) |y| y
                              IN u 0})) <= inv(&(CARD {left_coset G y
                                  ((u:num->A->bool) i) |y| y IN u 0}))`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg u ch ij a x sub") THEN
    (SUBGOAL_THEN `!z. z IN {z | ?b m. b IN group_carrier G /\ z = (left_coset G
        b ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y IN u
            0})))} ==> &0 <= SND z` (LABEL_TAC "pos") THENL
    [GEN_TAC THEN MATCH_ACCEPT_TAC l10b_pos; ALL_TAC]) THEN
    (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `i:num`;
                        `j:num`; `a:A`] l10b_cost) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (SUBGOAL_THEN `(u:num->A->bool) j SUBSET u i` ASSUME_TAC THENL
    [MP_TAC(ISPEC `u:num->A->bool` l10b_chain) THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!y. y IN left_coset G (a:A) ((u:num->A->bool) i) ==> y IN
        group_carrier G /\ left_coset G y (u j) SUBSET left_coset G (a:A)
            ((u:num->A->bool) i)`
    (LABEL_TAC "in") THENL
    [GEN_TAC THEN DISCH_TAC THEN
     MP_TAC(ISPECL [`G:A group`; `group_carrier G:A->bool`; `(u:num->A->bool)
         i`;
                    `(u:num->A->bool) j`; `a:A`; `y:A`] l10b_in) THEN
     ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC]) THEN
    (SUBGOAL_THEN `left_coset G (x:A) ((u:num->A->bool) j) IN {left_coset G y
        ((u:num->A->bool) j) |y| y IN left_coset G (a:A) (u i)}` ASSUME_TAC
            THENL
    [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:A` THEN REWRITE_TAC[] THEN
     USE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
     MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!d. d IN {left_coset G y ((u:num->A->bool) j) |y| y IN
        left_coset G (a:A) (u i)} ==> ~(covering_sums {z | ?b m. b IN
            group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
                inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))} d = {}) /\
                    inf(covering_sums {z | ?b m. b IN group_carrier G /\ z =
                        (left_coset G b ((u:num->A->bool) m), inv(&(CARD
                            {left_coset G y (u m) |y| y IN u 0})))} d) =
                                inv(&(CARD {left_coset G y ((u:num->A->bool) j)
                                    |y| y IN u 0}))`
    (LABEL_TAC "dv") THENL
    [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
     MATCH_MP_TAC l10b_val THEN EXISTS_TAC `top:A topology` THEN ASM_SIMP_TAC[];
         ALL_TAC]) THEN
    (SUBGOAL_THEN `left_coset G (a:A) ((u:num->A->bool) i) DIFF left_coset G
        (x:A) ((u:num->A->bool) j) SUBSET UNIONS(IMAGE (\d:A->bool. d)
            ({left_coset G y ((u:num->A->bool) j) |y| y IN left_coset G (a:A) (u
                i)} DELETE left_coset G (x:A) ((u:num->A->bool) j)))`
    (LABEL_TAC "dd") THENL
    [REWRITE_TAC[IMAGE_ID; SUBSET; IN_DIFF; IN_UNIONS; IN_DELETE] THEN
     X_GEN_TAC `z:A` THEN STRIP_TAC THEN
     USE_THEN "in" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(z:A) IN left_coset G
         (a:A) ((u:num->A->bool) i)`))) THEN
     STRIP_TAC THEN
     SUBGOAL_THEN `(z:A) IN left_coset G z ((u:num->A->bool) j)` ASSUME_TAC
         THENL
     [MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     EXISTS_TAC `left_coset G (z:A) ((u:num->A->bool) j)` THEN ASM_REWRITE_TAC[]
         THEN
     CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> UNDISCH_TAC `(z:A) IN left_coset G z
          ((u:num->A->bool) j)` THEN
                           REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]]; ALL_TAC])
                               THEN
    (USE_THEN "pos" (MP_TAC o MATCH_MP
       (ISPECL [`{z | ?b m. b IN group_carrier G /\ z = (left_coset G b
           ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y IN u
               0})))}`; `\d:A->bool. d`] COVERING_INF_FINITE_UNIONS)) THEN
    DISCH_THEN(MP_TAC o SPEC `{left_coset G y ((u:num->A->bool) j) |y| y IN
        left_coset G (a:A) (u i)} DELETE left_coset G (x:A) ((u:num->A->bool)
            j)`) THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; BETA_THM] THEN STRIP_TAC) THEN
    (SUBGOAL_THEN `1 <= CARD({left_coset G y ((u:num->A->bool) j) |y| y IN
        left_coset G (a:A) (u i)})` ASSUME_TAC THENL
    [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN ASM_SIMP_TAC[CARD_EQ_0]
        THEN
     REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `left_coset G (x:A)
         ((u:num->A->bool) j)` THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `sum ({left_coset G y ((u:num->A->bool) j) |y| y IN left_coset
        G (a:A) (u i)} DELETE left_coset G (x:A) ((u:num->A->bool) j)) (\i.
            inf(covering_sums {z | ?b m. b IN group_carrier G /\ z = (left_coset
                G b ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y
                    IN u 0})))} i)) =
                       (&(CARD({left_coset G y ((u:num->A->bool) j) |y| y IN
                           left_coset G (a:A) (u i)})) - &1) * inv(&(CARD
                               {left_coset G y ((u:num->A->bool) j) |y| y IN u
                                   0}))` ASSUME_TAC THENL
    [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `sum ({left_coset G y
        ((u:num->A->bool) j) |y| y IN left_coset G (a:A) (u i)} DELETE
            left_coset G (x:A) ((u:num->A->bool) j)) (\d:A->bool. inv(&(CARD
                {left_coset G y ((u:num->A->bool) j) |y| y IN u 0})))` THEN
     CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[IN_DELETE; BETA_THM];
      ASM_SIMP_TAC[SUM_CONST; FINITE_DELETE; CARD_DELETE; REAL_OF_NUM_SUB]];
          ALL_TAC]) THEN
    (MP_TAC(ISPECL [`{z | ?b m. b IN group_carrier G /\ z = (left_coset G b
        ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y IN u
            0})))}`; `left_coset G (a:A) ((u:num->A->bool) i) DIFF left_coset G
                (x:A) ((u:num->A->bool) j)`;
                   `UNIONS(IMAGE (\d:A->bool. d) ({left_coset G y
                       ((u:num->A->bool) j) |y| y IN left_coset G (a:A) (u i)}
                           DELETE left_coset G (x:A) ((u:num->A->bool) j)))`]
                               COVERING_INF_MONO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&(CARD({left_coset G y ((u:num->A->bool) j) |y| y IN left_coset
        G (a:A) (u i)})) - &1) * inv(&(CARD {left_coset G y ((u:num->A->bool) j)
            |y| y IN u 0})) + inv(&(CARD {left_coset G y ((u:num->A->bool) j)
                |y| y IN u 0}))` THEN CONJ_TAC THENL
    [MATCH_MP_TAC(REAL_ARITH `x <= y ==> x + c <= y + c:real`) THEN
     MATCH_MP_TAC REAL_LE_TRANS THEN
     EXISTS_TAC `inf(covering_sums {z | ?b m. b IN group_carrier G /\ z =
         (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m)
             |y| y IN u 0})))} (UNIONS(IMAGE (\d:A->bool. d) ({left_coset G y
                 ((u:num->A->bool) j) |y| y IN left_coset G (a:A) (u i)} DELETE
                     left_coset G (x:A) ((u:num->A->bool) j)))))` THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
     EXISTS_TAC `sum ({left_coset G y ((u:num->A->bool) j) |y| y IN left_coset G
         (a:A) (u i)} DELETE left_coset G (x:A) ((u:num->A->bool) j)) (\i.
             inf(covering_sums {z | ?b m. b IN group_carrier G /\ z =
                 (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G
                     y (u m) |y| y IN u 0})))} i))` THEN
     ASM_REWRITE_TAC[REAL_LE_REFL];
     REWRITE_TAC[REAL_ARITH `!n c:real. (n - &1) * c + c = n * c`] THEN
     ASM_REWRITE_TAC[REAL_LE_REFL]])) in
  let l10b_split = prove
   (`!G (top:A topology) (u:num->A->bool) k (x:A) w.
          topological_group G top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\
          x IN group_carrier G /\ w IN {z | ?b m. b IN group_carrier G /\ z =
              (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G y
                  (u m) |y| y IN u 0})))}
          ==> inf(covering_sums {z | ?b m. b IN group_carrier G /\ z =
              (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G y
                  (u m) |y| y IN u 0})))} (FST w INTER left_coset G (x:A)
                      ((u:num->A->bool) k))) +
              inf(covering_sums {z | ?b m. b IN group_carrier G /\ z =
                  (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G
                      y (u m) |y| y IN u 0})))} (FST w DIFF left_coset G (x:A)
                          ((u:num->A->bool) k))) <= SND w`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg u ch x w") THEN
    (SUBGOAL_THEN `inf(covering_sums {z | ?b m. b IN group_carrier G /\ z =
        (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m)
            |y| y IN u 0})))} {}) = &0` (LABEL_TAC "e0") THENL
     [MATCH_MP_TAC COVERING_INF_EMPTY THEN GEN_TAC THEN MATCH_ACCEPT_TAC
         l10b_pos; ALL_TAC]) THEN
    (REMOVE_THEN "w" (STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
        ASM_REWRITE_TAC[FST; SND]) THEN
    (DISJ_CASES_TAC(SPECL [`k:num`; `m:num`] LE_CASES)) THENL
    [(SUBGOAL_THEN `(u:num->A->bool) m SUBSET u k` ASSUME_TAC THENL
     [USE_THEN "ch" (fun th -> MATCH_MP_TAC(MATCH_MP l10b_chain th)) THEN
      ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      (MP_TAC(ISPECL [`G:A group`; `(u:num->A->bool) k`; `(u:num->A->bool) m`;
                   `x:A`; `b:A`] l10b_nest) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "nd"))) THENL
      [(SUBGOAL_THEN `left_coset G (b:A) ((u:num->A->bool) m) INTER left_coset G
          (x:A) ((u:num->A->bool) k) = left_coset G (b:A) ((u:num->A->bool) m)
              /\ left_coset G (b:A) ((u:num->A->bool) m) DIFF left_coset G (x:A)
                  ((u:num->A->bool) k) = {}` (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THENL
       [USE_THEN "nd" (fun th ->
           REWRITE_TAC[REWRITE_RULE[SUBSET_INTER_ABSORPTION] th]);
        REMOVE_THEN "nd" MP_TAC THEN REWRITE_TAC[SUBSET; EXTENSION; IN_DIFF;
            NOT_IN_EMPTY] THEN
        DISCH_TAC THEN X_GEN_TAC `y:A` THEN FIRST_X_ASSUM(MP_TAC o SPEC `y:A`)
            THEN CONV_TAC TAUT];
      ALL_TAC]) THEN
        (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`;
            `m:num`; `b:A`]
      l10b_val) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[REAL_ADD_RID] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        REFL_TAC);
       (SUBGOAL_THEN `left_coset G (b:A) ((u:num->A->bool) m) INTER left_coset G
           (x:A) ((u:num->A->bool) k) = {} /\ left_coset G (b:A)
               ((u:num->A->bool) m) DIFF left_coset G (x:A) ((u:num->A->bool) k)
                   = left_coset G (b:A) ((u:num->A->bool) m)` (fun th ->
                       REWRITE_TAC[th]) THENL
     [CONJ_TAC THENL
       [USE_THEN "nd" (fun th -> REWRITE_TAC[REWRITE_RULE[DISJOINT] th]);
        REMOVE_THEN "nd" MP_TAC THEN REWRITE_TAC[IN_DISJOINT; NOT_EXISTS_THM;
            EXTENSION; IN_DIFF] THEN
        DISCH_TAC THEN X_GEN_TAC `y:A` THEN FIRST_X_ASSUM(MP_TAC o SPEC `y:A`)
            THEN CONV_TAC TAUT];
      ALL_TAC]) THEN
        (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`;
            `m:num`; `b:A`]
      l10b_val) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[REAL_ADD_LID] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        REFL_TAC)];
     (SUBGOAL_THEN `(u:num->A->bool) k SUBSET u m` ASSUME_TAC THENL
     [USE_THEN "ch" (fun th -> MATCH_MP_TAC(MATCH_MP l10b_chain th)) THEN
      ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      (MP_TAC(ISPECL [`G:A group`; `(u:num->A->bool) m`; `(u:num->A->bool) k`;
                   `b:A`; `x:A`] l10b_nest) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "nd"))) THENL
      [(SUBGOAL_THEN `left_coset G (b:A) ((u:num->A->bool) m) INTER left_coset G
          (x:A) ((u:num->A->bool) k) = left_coset G (x:A) ((u:num->A->bool) k)`
              (fun th -> REWRITE_TAC[th]) THENL
     [ONCE_REWRITE_TAC[INTER_COMM] THEN
      USE_THEN "nd" (fun th -> REWRITE_TAC[REWRITE_RULE[SUBSET_INTER_ABSORPTION]
          th]); ALL_TAC]) THEN
        (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`;
            `k:num`; `x:A`]
      l10b_val) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `m:num`;
        `k:num`;
                   `b:A`; `x:A`] l10b_cdiff) THEN ASM_REWRITE_TAC[] THEN
                       DISCH_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_ADD_SYM] THEN ASM_REWRITE_TAC[]);
       (SUBGOAL_THEN `left_coset G (b:A) ((u:num->A->bool) m) INTER left_coset G
           (x:A) ((u:num->A->bool) k) = {} /\ left_coset G (b:A)
               ((u:num->A->bool) m) DIFF left_coset G (x:A) ((u:num->A->bool) k)
                   = left_coset G (b:A) ((u:num->A->bool) m)` (fun th ->
                       REWRITE_TAC[th]) THENL
     [CONJ_TAC THENL
       [ONCE_REWRITE_TAC[INTER_COMM] THEN USE_THEN "nd" (fun th ->
           REWRITE_TAC[REWRITE_RULE[DISJOINT] th]);
        REMOVE_THEN "nd" MP_TAC THEN REWRITE_TAC[IN_DISJOINT; NOT_EXISTS_THM;
            EXTENSION; IN_DIFF] THEN
        DISCH_TAC THEN X_GEN_TAC `y:A` THEN FIRST_X_ASSUM(MP_TAC o SPEC `y:A`)
            THEN CONV_TAC TAUT];
      ALL_TAC]) THEN
        (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`;
            `m:num`; `b:A`]
      l10b_val) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[REAL_ADD_LID] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        REFL_TAC)]]) in
  let l10b_cmeas = prove
   (`!G (top:A topology) (u:num->A->bool) k (x:A).
          topological_group G top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\ x IN group_carrier G
          ==> left_coset G x (u k) IN
              measure_sets(caratheodory_measure (group_carrier G) {z | ?b m. b
                  IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool)
                      m), inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})`,
    REPEAT GEN_TAC THEN INTRO_TAC "tg u ch x" THEN
    MATCH_MP_TAC CARA_FROM_COSTS THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN MATCH_ACCEPT_TAC l10b_pos;
      REWRITE_TAC[left_coset] THEN MATCH_MP_TAC GROUP_SETMUL THEN
      ASM_REWRITE_TAC[SING_SUBSET] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
      ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC l10b_split THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[]]) in
  let l10b_ccnt = prove
   (`!G (top:A topology) h.
          topological_group G top /\ second_countable top /\
          h subgroup_of G /\ open_in top h
          ==> COUNTABLE {left_coset G x h |x| x IN group_carrier G}`,
    (REPEAT STRIP_TAC) THEN
    (FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [topological_group])) THEN
    (FIRST_X_ASSUM(MP_TAC o MATCH_MP SECOND_COUNTABLE_IMP_SEPARABLE_SPACE) THEN
    REWRITE_TAC[separable_space; DENSE_INTERSECTS_OPEN] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dn"))))) THEN
    (MATCH_MP_TAC COUNTABLE_SUBSET THEN EXISTS_TAC `IMAGE (\y:A. left_coset G y
        h) c` THEN
    ASM_SIMP_TAC[COUNTABLE_IMAGE] THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC;
        IN_IMAGE] THEN BETA_TAC) THEN
    (X_GEN_TAC `x:A` THEN DISCH_TAC THEN REMOVE_THEN "dn" (MP_TAC o SPEC
        `left_coset G (x:A) h`)) THEN
    (ANTS_TAC) THENL
    [(CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `x:A`; `h:A->bool`]
                    OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN ASM_SIMP_TAC[];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `x:A` THEN
      MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[]]);
     (REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN EXISTS_TAC `y:A` THEN
        ASM_REWRITE_TAC[]) THEN
      (SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(c:A->bool) SUBSET topspace top` THEN ASM_REWRITE_TAC[SUBSET]
         THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      (MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `x:A`; `y:A`] LEFT_COSETS_EQ)
          THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    EXISTS_TAC `y:A` THEN ASM_SIMP_TAC[IN_LEFT_COSET_SELF])]) in
  let l10b_obase = prove
   (`!G (top:A topology) (u:num->A->bool) s.
          topological_group G top /\ second_countable top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v) /\
          open_in top s
          ==> ?bs. COUNTABLE bs /\ UNIONS bs = s /\
                   !w. w IN bs ==> ?b n. b IN group_carrier G /\ w = left_coset
                       G b (u n)`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg sc u nb s") THEN
    (FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [topological_group])) THEN
    (SUBGOAL_THEN `(s:A->bool) SUBSET group_carrier G` (LABEL_TAC "ss") THENL
     [USE_THEN "s" (MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN ASM_REWRITE_TAC[];
         ALL_TAC]) THEN
    (EXISTS_TAC `{w | (?n x. x IN group_carrier G /\ w = left_coset G x
        ((u:num->A->bool) n)) /\
                    w SUBSET (s:A->bool)}`) THEN
    (REPEAT CONJ_TAC) THENL
    [(MATCH_MP_TAC COUNTABLE_SUBSET THEN
    EXISTS_TAC `UNIONS (IMAGE (\n. {left_coset G x ((u:num->A->bool) n) |x| x IN
        group_carrier G}) (:num))`) THEN
      (CONJ_TAC) THENL
      [(MATCH_MP_TAC COUNTABLE_UNIONS THEN
    SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE; FORALL_IN_IMAGE; IN_UNIV] THEN
    X_GEN_TAC `n:num` THEN MATCH_MP_TAC l10b_ccnt THEN EXISTS_TAC `top:A
        topology` THEN ASM_REWRITE_TAC[]);
       (REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_UNIV] THEN BETA_TAC
           THEN
    REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN DISCH_THEN(ACCEPT_TAC o
        CONJUNCT1))];
     (MATCH_MP_TAC SUBSET_ANTISYM) THEN
      (CONJ_TAC) THENL
      [(REWRITE_TAC[UNIONS_SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]);
       (GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
           X_GEN_TAC `z:A` THEN DISCH_TAC) THEN
        (SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "ss" (MP_TAC o REWRITE_RULE[SUBSET]) THEN DISCH_THEN MATCH_MP_TAC
         THEN
      ASM_REWRITE_TAC[]; ALL_TAC]) THEN
        (SUBGOAL_THEN `group_id G IN left_coset G (group_inv G (z:A)) s`
            ASSUME_TAC THENL
     [REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
      MAP_EVERY EXISTS_TAC [`group_inv G (z:A)`; `z:A`] THEN
          ASM_SIMP_TAC[GROUP_MUL_LINV]; ALL_TAC]) THEN
        (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `group_inv G (z:A)`;
            `s:A->bool`]
      OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1)) THEN
        (USE_THEN "nb" (MP_TAC o SPEC `left_coset G (group_inv G (z:A)) s`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `n:num`)]) THEN
        (EXISTS_TAC `left_coset G (z:A) ((u:num->A->bool) n)`) THEN
        (REPEAT CONJ_TAC) THENL
        [(MAP_EVERY EXISTS_TAC [`n:num`; `z:A`] THEN ASM_REWRITE_TAC[]);
         (MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `left_coset G (z:A) (left_coset G (group_inv G z) s)`) THEN
          (CONJ_TAC) THENL
          [(MP_TAC(ISPECL [`G:A group`; `{z:A}`; `(u:num->A->bool) n`; `{z:A}`;
                   `left_coset G (group_inv G (z:A)) s`] GROUP_SETMUL_MONO) THEN
    ASM_REWRITE_TAC[SUBSET_REFL; GSYM left_coset]);
           (MP_TAC(ISPECL [`z:A`; `group_inv G (z:A)`; `s:A->bool`]
               LEFT_COSET_LEFT_COSET) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV; LEFT_COSET_ID; SUBSET_REFL])];
         (MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[])]];
     (REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `w:A->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) o
        CONJUNCT1) THEN
    MAP_EVERY EXISTS_TAC [`b:A`; `n:num`] THEN ASM_REWRITE_TAC[])]) in
  let l10b_omeas = prove
   (`!G (top:A topology) (u:num->A->bool) s.
          topological_group G top /\ second_countable top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\
          (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v) /\
          open_in top s
          ==> s IN measure_sets(caratheodory_measure (group_carrier G) {z | ?b
              m. b IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool)
                  m), inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg sc u ch nb s") THEN
    (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`;
        `s:A->bool`] l10b_obase) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `bs:(A->bool)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC)))) THEN
    (MATCH_MP_TAC MEASURE_SETS_UNIONS THEN ASM_REWRITE_TAC[SUBSET] THEN
        X_GEN_TAC `w:A->bool` THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
        ASSUME_TAC SUBST1_TAC)))) THEN
    (MATCH_MP_TAC l10b_cmeas THEN EXISTS_TAC `top:A topology` THEN
        ASM_REWRITE_TAC[])) in
  let l10b_cval = prove
   (`!G (top:A topology) (u:num->A->bool) n (x:A).
          topological_group G top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\ x IN group_carrier G
          ==> left_coset G x (u n) IN measure_finite(caratheodory_measure
              (group_carrier G) {z | ?b m. b IN group_carrier G /\ z =
                  (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G
                      y (u m) |y| y IN u 0})))}) /\
              measure_value(caratheodory_measure (group_carrier G) {z | ?b m. b
                  IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool)
                      m), inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})
                          (left_coset G x (u n)) =
              inv(&(CARD {left_coset G y (u n) |y| y IN u 0}))`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg u ch x") THEN
    (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `n:num`;
        `x:A`] l10b_val) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (SUBGOAL_THEN `left_coset G (x:A) ((u:num->A->bool) n) IN
        measure_finite(caratheodory_measure (group_carrier G) {z | ?b m. b IN
            group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
                inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})` ASSUME_TAC
                    THENL
     [MP_TAC(ISPECL [`group_carrier G:A->bool`; `{z | ?b m. b IN group_carrier G
         /\ z = (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G y
             (u m) |y| y IN u 0})))}`] CARATHEODORY_MEASURE) THEN
      ANTS_TAC THENL [GEN_TAC THEN MATCH_ACCEPT_TAC l10b_pos; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
          l10b_cmeas THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (CONJ_TAC) THENL
    [(FIRST_ASSUM ACCEPT_TAC);
     (MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `inf(covering_sums {z | ?b m. b IN group_carrier G /\ z =
        (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m)
            |y| y IN u 0})))} (left_coset G (x:A) ((u:num->A->bool) n)))`) THEN
      (CONJ_TAC) THENL
      [(MP_TAC(ISPECL [`group_carrier G:A->bool`; `{z | ?b m. b IN group_carrier
          G /\ z = (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset
              G y (u m) |y| y IN u 0})))}`] CARATHEODORY_MEASURE) THEN
      ANTS_TAC THENL [GEN_TAC THEN MATCH_ACCEPT_TAC l10b_pos; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN FIRST_ASSUM
          ACCEPT_TAC);
       (FIRST_ASSUM ACCEPT_TAC)]]) in
  let l10b_one = prove
   (`!G (top:A topology) (u:num->A->bool).
          topological_group G top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n)
          ==> measure_value(caratheodory_measure (group_carrier G) {z | ?b m. b
              IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
                  inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}) (u 0) =
                      &1`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg u ch") THEN
    (SUBGOAL_THEN `group_id G IN (u:num->A->bool) 0` ASSUME_TAC THENL
     [USE_THEN "u" (MP_TAC o CONJUNCT1 o SPEC `0`) THEN REWRITE_TAC[subgroup_of]
         THEN
      STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `0`;
        `group_id G:A`] l10b_cval) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN DISCH_THEN(MP_TAC o CONJUNCT2)) THEN
    (SUBGOAL_THEN `left_coset G (group_id G) ((u:num->A->bool) 0) = u 0`
        SUBST1_TAC THENL
     [MATCH_MP_TAC LEFT_COSET_ID THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
         ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `{left_coset G y ((u:num->A->bool) 0) |y| y IN u 0} = {u 0}`
        SUBST1_TAC) THENL
    [(GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `s:A->bool` THEN
        REWRITE_TAC[IN_ELIM_THM; IN_SING]) THEN
      (EQ_TAC) THENL
      [(DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))
          THEN
        (MP_TAC(ISPECL [`G:A group`; `(u:num->A->bool) 0`]
            SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `y:A`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
        (MP_TAC(ISPECL [`G:A group`; `(u:num->A->bool) 0`; `y:A`]
            LEFT_COSET_EQ_SUBGROUP) THEN
    ASM_REWRITE_TAC[]);
       (DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `group_id G:A` THEN
           ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LEFT_COSET_ID THEN MATCH_MP_TAC
        SUBGROUP_OF_IMP_SUBSET THEN
    ASM_REWRITE_TAC[])];
     (DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CARD_SING; REAL_INV_1])]) in
  let l10b_linv = prove
   (`!G (top:A topology) (u:num->A->bool).
          topological_group G top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n)
          ==> left_invariant_measure G (caratheodory_measure (group_carrier G)
              {z | ?b m. b IN group_carrier G /\ z = (left_coset G b
                  ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y
                      IN u 0})))})`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg u ch") THEN
    (SUBGOAL_THEN `!b k. b IN group_carrier G ==> left_coset G b
        ((u:num->A->bool) k) SUBSET group_carrier G`
    (LABEL_TAC "cs") THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET;
         FORALL_IN_IMAGE] THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
          ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `(u:num->A->bool) k`] SUBGROUP_OF_IMP_SUBSET)
          THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM
          ACCEPT_TAC; ALL_TAC]) THEN
    (SUBGOAL_THEN `!c s. c IN group_carrier G /\ s SUBSET group_carrier G ==>
      {x | x IN group_carrier G /\ group_mul G c x IN s} = left_coset G
          (group_inv G c) (s:A->bool)`
    (LABEL_TAC "pre")) THENL
    [(REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE; EXTENSION;
        IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:A`) THEN
      (EQ_TAC) THENL
      [(STRIP_TAC THEN EXISTS_TAC `group_mul G c x:A` THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]);
       (DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))
           THEN
        (SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN DISCH_THEN
         MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
        (ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
            GROUP_MUL_LID])];
     (REWRITE_TAC[left_invariant_measure])] THEN
    (CONJ_TAC) THENL
    [(MP_TAC(ISPECL [`group_carrier G:A->bool`; `{z | ?b m. b IN group_carrier G
        /\ z = (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G y
            (u m) |y| y IN u 0})))}`] CARA_MEASURE_CARRIER) THEN
    ANTS_TAC THENL [GEN_TAC THEN MATCH_ACCEPT_TAC l10b_pos; DISCH_THEN
        ACCEPT_TAC]);
     (X_GEN_TAC `a:A` THEN DISCH_TAC THEN MATCH_MP_TAC
         CARA_PUSHFORWARD_INVARIANT THEN
    EXISTS_TAC `group_mul G (group_inv G a):A->A`) THEN
      (REPEAT CONJ_TAC) THENL
      [(GEN_TAC THEN MATCH_ACCEPT_TAC l10b_pos);
       (REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:(A->bool)#real` THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2
        ASSUME_TAC SUBST1_TAC))) THEN
    REWRITE_TAC[FST; SND]) THEN
        (MAP_EVERY EXISTS_TAC [`group_mul G (group_inv G a) b:A`; `k:num`] THEN
            REWRITE_TAC[PAIR_EQ]) THEN
        (CONJ_TAC) THENL
        [(MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[GROUP_INV]);
         (MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `left_coset G (group_inv G a) (left_coset G b ((u:num->A->bool)
        k))`) THEN
          (CONJ_TAC) THENL
          [(USE_THEN "pre" MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; USE_THEN "cs" MATCH_MP_TAC THEN FIRST_ASSUM
         ACCEPT_TAC]);
           (MATCH_MP_TAC LEFT_COSET_LEFT_COSET THEN ASM_SIMP_TAC[GROUP_INV;
               SUBGROUP_OF_IMP_SUBSET])]];
       (REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:(A->bool)#real` THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2
        ASSUME_TAC SUBST1_TAC))) THEN
    REWRITE_TAC[FST; SND]) THEN
        (MAP_EVERY EXISTS_TAC [`group_mul G a b:A`; `k:num`] THEN
            REWRITE_TAC[PAIR_EQ]) THEN
        (CONJ_TAC) THENL
        [(MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]);
         (MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
    `left_coset G (group_inv G (group_inv G a)) (left_coset G b
        ((u:num->A->bool) k))`) THEN
          (CONJ_TAC) THENL
          [(USE_THEN "pre" MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; USE_THEN "cs" MATCH_MP_TAC THEN FIRST_ASSUM
         ACCEPT_TAC]);
           (ASM_SIMP_TAC[GROUP_INV_INV] THEN MATCH_MP_TAC LEFT_COSET_LEFT_COSET
               THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET])]];
       (REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV;
           GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID]);
       (REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV;
           GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID])]]) in
  let l10b_bor = prove
   (`!G (top:A topology) (u:num->A->bool).
          topological_group G top /\ second_countable top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\
          (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v)
          ==> !s. borel_in top s ==> s IN measure_sets(caratheodory_measure
              (group_carrier G) {z | ?b m. b IN group_carrier G /\ z =
                  (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G
                      y (u m) |y| y IN u 0})))})`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg sc u ch nb") THEN
    (SUBGOAL_THEN `topspace top = measure_carrier(caratheodory_measure
        (group_carrier G) {z | ?b m. b IN group_carrier G /\ z = (left_coset G b
            ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y IN u
                0})))})` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`group_carrier G:A->bool`; `{z | ?b m. b IN group_carrier G
         /\ z = (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G y
             (u m) |y| y IN u 0})))}`] CARA_MEASURE_CARRIER) THEN
      ANTS_TAC THENL [GEN_TAC THEN MATCH_ACCEPT_TAC l10b_pos; DISCH_THEN
          SUBST1_TAC] THEN
      USE_THEN "tg" (MP_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (MATCH_MP_TAC borel_in_INDUCT THEN REPEAT CONJ_TAC) THENL
    [(X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `s:A->bool`]
        l10b_omeas) THEN
    ASM_REWRITE_TAC[]);
     (ASM_REWRITE_TAC[MEASURE_SETS_COMPL]);
     (REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
         ASM_REWRITE_TAC[SUBSET])]) in
  let l10b_cfin = prove
   (`!G (top:A topology) (u:num->A->bool).
          topological_group G top /\ hausdorff_space top /\ second_countable top
              /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\
          (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v)
          ==> !s. compact_in top s ==> s IN measure_finite(caratheodory_measure
              (group_carrier G) {z | ?b m. b IN group_carrier G /\ z =
                  (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G
                      y (u m) |y| y IN u 0})))})`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg hd sc u ch nb" THEN X_GEN_TAC `s:A->bool`
        THEN DISCH_TAC) THEN
    (SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [USE_THEN "tg" (MP_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `(s:A->bool) IN measure_sets(caratheodory_measure
        (group_carrier G) {z | ?b m. b IN group_carrier G /\ z = (left_coset G b
            ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y IN u
                0})))})` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`] l10b_bor)
         THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC
          CLOSED_IMP_BOREL_IN THEN
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[]; ALL_TAC])
          THEN
    (UNDISCH_TAC `compact_in top (s:A->bool)` THEN REWRITE_TAC[compact_in] THEN
        ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `IMAGE (\x:A.
        left_coset G x ((u:num->A->bool) 0)) s`))) THEN
    (ANTS_TAC) THENL
    [(REWRITE_TAC[FORALL_IN_IMAGE]) THEN
      (CONJ_TAC) THENL
      [(X_GEN_TAC `x:A` THEN DISCH_TAC) THEN
        (SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(s:A->bool) SUBSET group_carrier G` THEN REWRITE_TAC[SUBSET]
         THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
        (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `x:A`; `(u:num->A->bool)
            0`]
      OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1));
       (REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN X_GEN_TAC `x:A`
           THEN DISCH_TAC THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]) THEN
        (SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(s:A->bool) SUBSET group_carrier G` THEN REWRITE_TAC[SUBSET]
         THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
        (MATCH_MP_TAC IN_LEFT_COSET_SELF THEN
            ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET])];
     (DISCH_THEN(X_CHOOSE_THEN `v:(A->bool)->bool` STRIP_ASSUME_TAC)) THEN
      (MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `UNIONS v:A->bool`
          THEN ASM_REWRITE_TAC[]) THEN
      (MATCH_MP_TAC MEASURE_FINITE_UNIONS_FINITE THEN ASM_REWRITE_TAC[]) THEN
      (MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `IMAGE (\x:A. left_coset G x
          ((u:num->A->bool) 0)) s` THEN ASM_REWRITE_TAC[]) THEN
      (REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN DISCH_TAC)
          THEN
      (SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(s:A->bool) SUBSET group_carrier G` THEN REWRITE_TAC[SUBSET]
         THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `0`;
          `x:A`] l10b_cval) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1))]) in
  let l10b_nnull = prove
   (`!G (top:A topology) (u:num->A->bool).
          topological_group G top /\ second_countable top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\
          (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v)
          ==> ~measure_null (caratheodory_measure (group_carrier G) {z | ?b m. b
              IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
                  inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})
                      (group_carrier G)`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg sc u ch nb") THEN
    (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`;
        `(u:num->A->bool) 0`] l10b_omeas) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
    (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`] l10b_one)
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
    (REWRITE_TAC[measure_null] THEN STRIP_TAC) THEN
    (MP_TAC(ISPECL [`caratheodory_measure (group_carrier G) {z | ?b m. b IN
        group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m), inv(&(CARD
            {left_coset G y (u m) |y| y IN u 0})))}`; `(u:num->A->bool) 0`;
                `group_carrier G:A->bool`] MEASURE_VALUE_MONO) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN REAL_ARITH_TAC)) in
  let l10b_oreg = prove
   (`!G (top:A topology) (u:num->A->bool).
          topological_group G top /\ second_countable top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\
          (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v)
          ==> !s e. s IN measure_finite(caratheodory_measure (group_carrier G)
              {z | ?b m. b IN group_carrier G /\ z = (left_coset G b
                  ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y
                      IN u 0})))}) /\ &0 < e
                    ==> ?w. open_in top w /\ s SUBSET w /\ w IN
                        measure_finite(caratheodory_measure (group_carrier G) {z
                            | ?b m. b IN group_carrier G /\ z = (left_coset G b
                                ((u:num->A->bool) m), inv(&(CARD {left_coset G y
                                    (u m) |y| y IN u 0})))}) /\
                            measure_value(caratheodory_measure (group_carrier G)
                                {z | ?b m. b IN group_carrier G /\ z =
                                    (left_coset G b ((u:num->A->bool) m),
                                        inv(&(CARD {left_coset G y (u m) |y| y
                                        IN u 0})))}) w <
                                        measure_value(caratheodory_measure
                                        (group_carrier G) {z | ?b m. b IN
                                        group_carrier G /\ z = (left_coset G b
                                        ((u:num->A->bool) m), inv(&(CARD
                                        {left_coset G y (u m) |y| y IN u 0})))})
                                        s + e`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg sc u ch nb" THEN REPEAT GEN_TAC THEN
        INTRO_TAC "s e") THEN
    (SUBGOAL_THEN `!z. z IN {z | ?b m. b IN group_carrier G /\ z = (left_coset G
        b ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y IN u
            0})))} ==> &0 <= SND z` (LABEL_TAC "pos") THENL
     [GEN_TAC THEN MATCH_ACCEPT_TAC l10b_pos; ALL_TAC]) THEN
    (USE_THEN "pos" (MP_TAC o MATCH_MP (ISPECL [`group_carrier G:A->bool`; `{z |
        ?b m. b IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
            inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}`]
                CARATHEODORY_MEASURE)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "fin")
        (LABEL_TAC "val")))) THEN
    (SUBGOAL_THEN `~(covering_sums {z | ?b m. b IN group_carrier G /\ z =
        (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m)
            |y| y IN u 0})))} (s:A->bool) = {})` ASSUME_TAC THENL
     [USE_THEN "s" MP_TAC THEN USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
          ALL_TAC]) THEN
    (MP_TAC(ISPECL [`{z | ?b m. b IN group_carrier G /\ z = (left_coset G b
        ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y IN u
            0})))}`; `s:A->bool`; `e:real`] COVERING_INF_APPROX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "r"))))
        THEN
    (REWRITE_TAC[covering_sums; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `cv:num->(A->bool)#real`
      (CONJUNCTS_THEN2 (LABEL_TAC "cv") (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
          "sum"))))) THEN
    (SUBGOAL_THEN `open_in top (UNIONS {FST((cv:num->(A->bool)#real) n) | n IN
        (:num)})` ASSUME_TAC) THENL
    [(MATCH_MP_TAC OPEN_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV]
        THEN X_GEN_TAC `n:num`) THEN
      (USE_THEN "cv" (DISJ_CASES_TAC o SPEC `n:num`)) THENL
      [(FIRST_X_ASSUM(X_CHOOSE_THEN `b0:A` (X_CHOOSE_THEN `m0:num`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN REWRITE_TAC[FST]) THEN
        (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `b0:A`; `(u:num->A->bool)
            m0`]
      OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN ASM_SIMP_TAC[]);
       (FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[FST; OPEN_IN_EMPTY])];
     (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `UNIONS
         {FST((cv:num->(A->bool)#real) n) | n IN (:num)}`] l10b_omeas) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
      (SUBGOAL_THEN `(r:real) IN covering_sums {z | ?b m. b IN group_carrier G
          /\ z = (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G
              y (u m) |y| y IN u 0})))} (UNIONS {FST((cv:num->(A->bool)#real) n)
                  | n IN (:num)})` ASSUME_TAC THENL
     [REWRITE_TAC[covering_sums; IN_ELIM_THM] THEN EXISTS_TAC
         `cv:num->(A->bool)#real` THEN
      ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC]) THEN
      (SUBGOAL_THEN `UNIONS {FST((cv:num->(A->bool)#real) n) | n IN (:num)} IN
          measure_finite(caratheodory_measure (group_carrier G) {z | ?b m. b IN
              group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
                  inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})`
                      ASSUME_TAC THENL
     [USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[IN_ELIM_THM]
         THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `r:real` THEN
          FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      (REMOVE_THEN "fin" (K ALL_TAC) THEN EXISTS_TAC `UNIONS
          {FST((cv:num->(A->bool)#real) n) | n IN (:num)}` THEN
              ASM_REWRITE_TAC[]) THEN
      (REMOVE_THEN "val" (fun th -> MP_TAC(SPEC `s:A->bool` th) THEN MP_TAC(SPEC
          `UNIONS {FST((cv:num->(A->bool)#real) n) | n IN (:num)}` th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC)
        THEN
      (MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `r:real` THEN CONJ_TAC) THENL
      [(MATCH_MP_TAC COVERING_INF_LE THEN ASM_REWRITE_TAC[]);
       (USE_THEN "r" ACCEPT_TAC)]]) in
  let l10b_fapx = prove
   (`!G (top:A topology) (u:num->A->bool).
          topological_group G top /\ second_countable top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\
          (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v)
          ==> !s. s IN measure_finite(caratheodory_measure (group_carrier G) {z
              | ?b m. b IN group_carrier G /\ z = (left_coset G b
                  ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y
                      IN u 0})))})
                  ==> ?t. borel_in top t /\ s SUBSET t /\ measure_null
                      (caratheodory_measure (group_carrier G) {z | ?b m. b IN
                          group_carrier G /\ z = (left_coset G b
                              ((u:num->A->bool) m), inv(&(CARD {left_coset G y
                                  (u m) |y| y IN u 0})))}) (t DIFF s)`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg sc u ch nb" THEN X_GEN_TAC `s:A->bool`
        THEN DISCH_TAC) THEN
    (SUBGOAL_THEN `!j. ?w. open_in top w /\ (s:A->bool) SUBSET w /\ w IN
        measure_finite(caratheodory_measure (group_carrier G) {z | ?b m. b IN
            group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
                inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}) /\
      measure_value(caratheodory_measure (group_carrier G) {z | ?b m. b IN
          group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
              inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}) w <
                  measure_value(caratheodory_measure (group_carrier G) {z | ?b
                      m. b IN group_carrier G /\ z = (left_coset G b
                          ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m)
                              |y| y IN u 0})))}) s + inv(&(SUC j))` MP_TAC THENL
     [GEN_TAC THEN MP_TAC(ISPECL [`G:A group`; `top:A topology`;
         `u:num->A->bool`] l10b_oreg) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_THEN MATCH_MP_TAC
          THEN
      ASM_REWRITE_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_LT; LT_0]; ALL_TAC]) THEN
    (REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_THEN `uu:num->A->bool`
        (LABEL_TAC "uu"))) THEN
    (SUBGOAL_THEN `(s:A->bool) IN measure_sets(caratheodory_measure
        (group_carrier G) {z | ?b m. b IN group_carrier G /\ z = (left_coset G b
            ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y IN u
                0})))})` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC]) THEN
    (SUBGOAL_THEN `borel_in top (INTERS (IMAGE (uu:num->A->bool) (:num)))`
        ASSUME_TAC THENL
     [MATCH_MP_TAC BOREL_IN_INTERS THEN REWRITE_TAC[IMAGE_EQ_EMPTY;
         UNIV_NOT_EMPTY; FORALL_IN_IMAGE; IN_UNIV] THEN
      SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE] THEN
      GEN_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN USE_THEN "uu" (fun th ->
          REWRITE_TAC[th]); ALL_TAC]) THEN
    (SUBGOAL_THEN `(s:A->bool) SUBSET INTERS (IMAGE (uu:num->A->bool) (:num))`
        ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET_INTERS; FORALL_IN_IMAGE; IN_UNIV] THEN USE_THEN "uu"
         (fun th -> REWRITE_TAC[th]); ALL_TAC]) THEN
    (SUBGOAL_THEN `INTERS (IMAGE (uu:num->A->bool) (:num)) IN
        measure_sets(caratheodory_measure (group_carrier G) {z | ?b m. b IN
            group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
                inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})` ASSUME_TAC
                    THENL
     [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`] l10b_bor)
         THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_THEN MATCH_MP_TAC
          THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    (SUBGOAL_THEN `!j. INTERS (IMAGE (uu:num->A->bool) (:num)) DIFF s SUBSET uu
        j DIFF s` ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[SUBSET; IN_DIFF; IN_INTERS; FORALL_IN_IMAGE;
         IN_UNIV] THEN
      X_GEN_TAC `x:A` THEN DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `j:num`)
          ASSUME_TAC) THEN
      ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!j. (uu:num->A->bool) j DIFF s IN
        measure_finite(caratheodory_measure (group_carrier G) {z | ?b m. b IN
            group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
                inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}) /\
      measure_value(caratheodory_measure (group_carrier G) {z | ?b m. b IN
          group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
              inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}) (uu j DIFF s)
                  < inv(&(SUC j))` ASSUME_TAC) THENL
    [(GEN_TAC THEN USE_THEN "uu" (STRIP_ASSUME_TAC o SPEC `j:num`)) THEN
      (SUBGOAL_THEN `(uu:num->A->bool) j DIFF s IN
          measure_finite(caratheodory_measure (group_carrier G) {z | ?b m. b IN
              group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
                  inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})`
                      ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `(uu:num->A->bool) j`
         THEN
      ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_FINITE_IMP_SETS; SUBSET_DIFF];
          ALL_TAC]) THEN
      (ASM_SIMP_TAC[MEASURE_VALUE_DIFF_SUBSET]) THEN
      (UNDISCH_TAC `measure_value(caratheodory_measure (group_carrier G) {z | ?b
          m. b IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
              inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})
                  ((uu:num->A->bool) j) < measure_value(caratheodory_measure
                      (group_carrier G) {z | ?b m. b IN group_carrier G /\ z =
                          (left_coset G b ((u:num->A->bool) m), inv(&(CARD
                              {left_coset G y (u m) |y| y IN u 0})))}) s +
                                  inv(&(SUC j))` THEN
    MATCH_ACCEPT_TAC(REAL_ARITH `!a b e:real. a < b + e ==> a - b < e`));
     (EXISTS_TAC `INTERS (IMAGE (uu:num->A->bool) (:num))` THEN
         ASM_REWRITE_TAC[measure_null]) THEN
      (SUBGOAL_THEN `INTERS (IMAGE (uu:num->A->bool) (:num)) DIFF s IN
          measure_sets(caratheodory_measure (group_carrier G) {z | ?b m. b IN
              group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
                  inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})`
                      ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_SETS_DIFF]; ALL_TAC]) THEN
      (CONJ_TAC) THENL
      [(MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `(uu:num->A->bool) 0
          DIFF s` THEN ASM_REWRITE_TAC[]);
       (MATCH_MP_TAC REAL_INV_SUC_ZERO THEN REWRITE_TAC[MEASURE_VALUE_POS] THEN
    X_GEN_TAC `j:num` THEN MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `measure_value(caratheodory_measure (group_carrier G) {z | ?b m.
        b IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
            inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})
                ((uu:num->A->bool) j DIFF s)` THEN
                    ASM_SIMP_TAC[MEASURE_VALUE_MONO])]]) in
  let l10b_bapx = prove
   (`!G (top:A topology) (u:num->A->bool).
          topological_group G top /\ second_countable top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\
          (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v)
          ==> !s. s IN measure_sets(caratheodory_measure (group_carrier G) {z |
              ?b m. b IN group_carrier G /\ z = (left_coset G b
                  ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y
                      IN u 0})))})
                  ==> ?t. borel_in top t /\ measure_null (caratheodory_measure
                      (group_carrier G) {z | ?b m. b IN group_carrier G /\ z =
                          (left_coset G b ((u:num->A->bool) m), inv(&(CARD
                              {left_coset G y (u m) |y| y IN u 0})))}) ((s DIFF
                                  t) UNION (t DIFF s))`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg sc u ch nb" THEN X_GEN_TAC `s:A->bool`
        THEN DISCH_TAC) THEN
    (SUBGOAL_THEN `!z. z IN {z | ?b m. b IN group_carrier G /\ z = (left_coset G
        b ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y IN u
            0})))} ==> &0 <= SND z` (LABEL_TAC "pos") THENL
     [GEN_TAC THEN MATCH_ACCEPT_TAC l10b_pos; ALL_TAC]) THEN
    (SUBGOAL_THEN `(s:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
      USE_THEN "pos" (fun th -> REWRITE_TAC[MATCH_MP CARA_MEASURE_CARRIER th]);
          ALL_TAC]) THEN
    (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `(u:num->A->bool) 0`]
        l10b_ccnt) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
    (MP_TAC(ISPEC `{left_coset G x ((u:num->A->bool) 0) |x| x IN group_carrier
        G}` COUNTABLE_AS_IMAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `left_coset G (group_id G) ((u:num->A->bool) 0)` THEN
          EXISTS_TAC `group_id G:A` THEN
      REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ff:num->A->bool` (LABEL_TAC "ff"))) THEN
    (SUBGOAL_THEN `!j. ?x. x IN group_carrier G /\ (ff:num->A->bool) j =
        left_coset G x ((u:num->A->bool) 0)`
    (LABEL_TAC "fx") THENL
     [GEN_TAC THEN MP_TAC(ISPECL [`ff:num->A->bool`; `(:num)`; `j:num`]
         FUN_IN_IMAGE) THEN
      REWRITE_TAC[IN_UNIV] THEN USE_THEN "ff" (fun th -> REWRITE_TAC[GSYM th])
          THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!j. ?t. borel_in top t /\ (s:A->bool) INTER (ff:num->A->bool)
        j SUBSET t /\
      measure_null(caratheodory_measure (group_carrier G) {z | ?b m. b IN
          group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
              inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}) (t DIFF (s
                  INTER ff j))` MP_TAC THENL
     [GEN_TAC THEN MP_TAC(ISPECL [`G:A group`; `top:A topology`;
         `u:num->A->bool`] l10b_fapx) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_THEN MATCH_MP_TAC
          THEN
      MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `(ff:num->A->bool) j`
          THEN
      USE_THEN "fx" (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC o SPEC `j:num`) THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `0`;
          `x:A`] l10b_cval) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[MEASURE_SETS_INTER; INTER_SUBSET; MEASURE_FINITE_IMP_SETS];
          ALL_TAC]) THEN
    (REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_THEN `tt:num->A->bool`
        (LABEL_TAC "tt"))) THEN
    (EXISTS_TAC `UNIONS (IMAGE (tt:num->A->bool) (:num))` THEN CONJ_TAC) THENL
    [(MATCH_MP_TAC BOREL_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIV]
        THEN
    SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE] THEN USE_THEN "tt" (fun th ->
        REWRITE_TAC[th]));
     (SUBGOAL_THEN `(s:A->bool) SUBSET UNIONS (IMAGE (tt:num->A->bool) (:num))`
         ASSUME_TAC) THENL
      [(REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_UNIV] THEN X_GEN_TAC
          `x:A` THEN DISCH_TAC) THEN
        (SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(s:A->bool) SUBSET group_carrier G` THEN REWRITE_TAC[SUBSET]
         THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
        (SUBGOAL_THEN `left_coset G (x:A) ((u:num->A->bool) 0) IN IMAGE
            (ff:num->A->bool) (:num)` MP_TAC THENL
     [USE_THEN "ff" (fun th -> REWRITE_TAC[GSYM th]) THEN
         REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
        (REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN DISCH_THEN(X_CHOOSE_TAC `j:num`)
            THEN EXISTS_TAC `j:num`) THEN
        (USE_THEN "tt" (MP_TAC o CONJUNCT1 o CONJUNCT2 o SPEC `j:num`) THEN
    REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC) THEN
        (FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[IN_LEFT_COSET_SELF;
            SUBGROUP_OF_IMP_SUBSET]);
       (MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC `UNIONS {(tt:num->A->bool) n DIFF (s INTER (ff:num->A->bool) n) |
        n IN (:num)}`) THEN
        (CONJ_TAC) THENL
        [(MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN USE_THEN "tt" (fun th
            -> REWRITE_TAC[th]));
         (UNDISCH_TAC `(s:A->bool) SUBSET UNIONS (IMAGE (tt:num->A->bool)
             (:num))` THEN
    REWRITE_TAC[UNIONS_GSPEC; UNIONS_IMAGE; SUBSET; IN_UNION; IN_DIFF;
        IN_ELIM_THM; IN_UNIV; IN_INTER]) THEN
          (DISCH_TAC THEN X_GEN_TAC `x:A` THEN DISCH_THEN DISJ_CASES_TAC) THENL
          [(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
              FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));
           (FIRST_X_ASSUM(CONJUNCTS_THEN2 (X_CHOOSE_TAC `n:num`) ASSUME_TAC)
               THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[])]]]]) in
  let l10b_kexh = prove
   (`!G (top:A topology) (u:num->A->bool).
          topological_group G top /\ second_countable top /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\
          (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v)
          ==> !w. open_in top w
                  ==> ?kk:num->A->bool.
                        (!n. compact_in top (kk n) /\ kk n SUBSET w /\ kk n
                            SUBSET kk(SUC n)) /\
                        UNIONS {kk n | n IN (:num)} = w`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg sc u ch nb" THEN X_GEN_TAC `w:A->bool`
        THEN DISCH_TAC) THEN
    (SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [USE_THEN "tg" (fun th ->
         REWRITE_TAC[CONJUNCT1(REWRITE_RULE[topological_group] th)]); ALL_TAC])
             THEN
    (SUBGOAL_THEN `!b n. b IN group_carrier G ==> compact_in top (left_coset G b
        ((u:num->A->bool) n))`
    (LABEL_TAC "cc") THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN MATCH_MP_TAC
         IMAGE_COMPACT_IN THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `top:A topology`; `\x:A.
          (b:A)`; `\x:A. x`]
        CONTINUOUS_MAP_GROUP_MUL) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID; ETA_AX];
          ALL_TAC]) THEN
    (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`;
        `w:A->bool`] l10b_obase) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `bs:(A->bool)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ub") (LABEL_TAC
          "bs"))))) THEN
    (MP_TAC(ISPEC `({}:A->bool) INSERT bs` COUNTABLE_AS_IMAGE) THEN
    ASM_REWRITE_TAC[COUNTABLE_INSERT; NOT_INSERT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_THEN `ff:num->A->bool` (LABEL_TAC "ff"))) THEN
    (SUBGOAL_THEN `!j. compact_in top ((ff:num->A->bool) j) /\ ff j SUBSET w`
        (LABEL_TAC "fj") THENL
     [GEN_TAC THEN MP_TAC(ISPECL [`ff:num->A->bool`; `(:num)`; `j:num`]
         FUN_IN_IMAGE) THEN
      REWRITE_TAC[IN_UNIV] THEN USE_THEN "ff" (fun th -> REWRITE_TAC[GSYM th])
          THEN
      REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[COMPACT_IN_EMPTY; EMPTY_SUBSET]; ALL_TAC] THEN
      CONJ_TAC THENL
       [USE_THEN "bs" (MP_TAC o SPEC `(ff:num->A->bool) j`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
            ASM_REWRITE_TAC[] THEN USE_THEN "cc" MATCH_MP_TAC THEN FIRST_ASSUM
                ACCEPT_TAC;
        USE_THEN "ub" (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
        REWRITE_TAC[SUBSET; IN_UNIONS] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
        EXISTS_TAC `(ff:num->A->bool) j` THEN ASM_REWRITE_TAC[]]; ALL_TAC]) THEN
    (EXISTS_TAC `\n. UNIONS {(ff:num->A->bool) i | i <= n}` THEN REWRITE_TAC[]
        THEN CONJ_TAC) THENL
    [(X_GEN_TAC `n:num` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_UNIONS THEN CONJ_TAC THENL
         [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LE]; REWRITE_TAC[FORALL_IN_GSPEC]
          THEN USE_THEN "fj" (fun th -> REWRITE_TAC[th])];
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN USE_THEN "fj" (fun th ->
          REWRITE_TAC[th]);
      MATCH_MP_TAC SUBSET_UNIONS THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC;
          IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXISTS_TAC `i:num` THEN
          REWRITE_TAC[] THEN UNDISCH_TAC `(i:num) <= n` THEN ARITH_TAC]);
     (USE_THEN "ub" (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th])) THEN
      (SUBGOAL_THEN `UNIONS bs = UNIONS (IMAGE (ff:num->A->bool) (:num))`
          SUBST1_TAC THENL
     [USE_THEN "ff" (fun th -> REWRITE_TAC[GSYM th]) THEN
         REWRITE_TAC[UNIONS_INSERT; UNION_EMPTY]; ALL_TAC]) THEN
      (REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_GSPEC; EXISTS_IN_IMAGE;
          IN_UNIV] THEN X_GEN_TAC `x:A`) THEN
      (EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC))
         THEN
      EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN MAP_EVERY EXISTS_TAC [`i:num`;
          `i:num`] THEN
      ASM_REWRITE_TAC[LE_REFL]])]) in
  let l10b_ireg = prove
   (`!G (top:A topology) (u:num->A->bool).
          topological_group G top /\ hausdorff_space top /\ second_countable top
              /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\
          (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v)
          ==> !w b. open_in top w /\
                    (w IN measure_finite(caratheodory_measure (group_carrier G)
                        {z | ?b m. b IN group_carrier G /\ z = (left_coset G b
                            ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u
                                m) |y| y IN u 0})))}) ==> b <
                                    measure_value(caratheodory_measure
                                        (group_carrier G) {z | ?b m. b IN
                                        group_carrier G /\ z = (left_coset G b
                                        ((u:num->A->bool) m), inv(&(CARD
                                        {left_coset G y (u m) |y| y IN u 0})))})
                                        w)
                    ==> ?k. compact_in top k /\ k SUBSET w /\ b <
                        measure_value(caratheodory_measure (group_carrier G) {z
                            | ?b m. b IN group_carrier G /\ z = (left_coset G b
                                ((u:num->A->bool) m), inv(&(CARD {left_coset G y
                                    (u m) |y| y IN u 0})))}) k`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg hd sc u ch nb" THEN MAP_EVERY X_GEN_TAC
        [`w:A->bool`; `b:real`] THEN
    INTRO_TAC "ow wb") THEN
    (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`] l10b_kexh)
        THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_THEN(MP_TAC o SPEC
        `w:A->bool`) THEN
    USE_THEN "ow" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `kk:num->A->bool` (CONJUNCTS_THEN2 (LABEL_TAC "kk")
        (LABEL_TAC "kw")))) THEN
    (SUBGOAL_THEN `!n. (kk:num->A->bool) n IN
        measure_finite(caratheodory_measure (group_carrier G) {z | ?b m. b IN
            group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
                inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})` (LABEL_TAC
                    "kf") THENL
     [GEN_TAC THEN MP_TAC(ISPECL [`G:A group`; `top:A topology`;
         `u:num->A->bool`] l10b_cfin) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_THEN MATCH_MP_TAC
          THEN
      USE_THEN "kk" (fun th -> REWRITE_TAC[th]); ALL_TAC]) THEN
    (MP_TAC(ISPECL [`caratheodory_measure (group_carrier G) {z | ?b m. b IN
        group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m), inv(&(CARD
            {left_coset G y (u m) |y| y IN u 0})))}`; `kk:num->A->bool`]
                MEASURE_INCREASING_UNIONS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
    USE_THEN "kw" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fe") (LABEL_TAC "lim"))) THEN
    (ASM_CASES_TAC `(w:A->bool) IN measure_finite(caratheodory_measure
        (group_carrier G) {z | ?b m. b IN group_carrier G /\ z = (left_coset G b
            ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y IN u
                0})))})`) THENL
    [(USE_THEN "wb" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th))) THEN
      (REMOVE_THEN "lim" (MP_TAC o REWRITE_RULE[REALLIM_SEQUENTIALLY]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `measure_value(caratheodory_measure (group_carrier
        G) {z | ?b m. b IN group_carrier G /\ z = (left_coset G b
            ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y IN u
                0})))}) w - b`) THEN ASM_REWRITE_TAC[REAL_SUB_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
        REWRITE_TAC[LE_REFL] THEN DISCH_TAC) THEN
      (EXISTS_TAC `(kk:num->A->bool) N` THEN USE_THEN "kk" (fun th ->
          REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(REAL_ARITH `!x y b:real. b < y /\ abs(x - y) < y - b ==> b <
        x`) THEN
    EXISTS_TAC `measure_value(caratheodory_measure (group_carrier G) {z | ?b m.
        b IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
            inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}) w` THEN
                ASM_REWRITE_TAC[]);
     (REMOVE_THEN "fe" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[NOT_EXISTS_THM; NOT_FORALL_THM; REAL_NOT_LE] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num` o SPEC `b:real`)) THEN
      (EXISTS_TAC `(kk:num->A->bool) n` THEN ASM_REWRITE_TAC[])]) in
  let l10b_radon = prove
   (`!G (top:A topology) (u:num->A->bool).
          topological_group G top /\ hausdorff_space top /\ second_countable top
              /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\
          (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v)
          ==> radon_measure top (caratheodory_measure (group_carrier G) {z | ?b
              m. b IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool)
                  m), inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg hd sc u ch nb" THEN
        REWRITE_TAC[radon_measure]) THEN
    (REPEAT CONJ_TAC) THENL
    [(MP_TAC(ISPECL [`group_carrier G:A->bool`; `{z | ?b m. b IN group_carrier G
        /\ z = (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G y
            (u m) |y| y IN u 0})))}`] CARA_MEASURE_CARRIER) THEN
    ANTS_TAC THENL [GEN_TAC THEN MATCH_ACCEPT_TAC l10b_pos; DISCH_THEN
        SUBST1_TAC] THEN
    USE_THEN "tg" (MP_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]);
     (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`] l10b_bor)
         THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);
     (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`] l10b_bapx)
         THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);
     (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`] l10b_cfin)
         THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);
     (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`] l10b_oreg)
         THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);
     (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`] l10b_ireg)
         THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC])]) in
  let l10b_lcs = prove
   (`!G (top:A topology) (u:num->A->bool).
          topological_group G top /\ hausdorff_space top /\ second_countable top
              /\
          (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
              /\
          (!n. u(SUC n) SUBSET u n) /\
          (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v)
          ==> locally_compact_space top`,
    (REPEAT GEN_TAC THEN INTRO_TAC "tg hd sc u ch nb" THEN
        REWRITE_TAC[locally_compact_space] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC) THEN
    (SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [USE_THEN "tg" (fun th ->
         REWRITE_TAC[CONJUNCT1(REWRITE_RULE[topological_group] th)]); ALL_TAC])
             THEN
    (SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:A) IN topspace top` THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (EXISTS_TAC `left_coset G (x:A) ((u:num->A->bool) 0)` THEN
    EXISTS_TAC `left_coset G (x:A) ((u:num->A->bool) 0)` THEN
        REWRITE_TAC[SUBSET_REFL]) THEN
    (REPEAT CONJ_TAC) THENL
    [(MP_TAC(ISPECL [`G:A group`; `top:A topology`; `x:A`; `(u:num->A->bool) 0`]
      OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);
     (REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `top:A topology`; `\y:A.
        (x:A)`; `\y:A. y`]
      CONTINUOUS_MAP_GROUP_MUL) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID; ETA_AX]);
     (MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[])]) in
  prove
 (`
  !(G:A group) (top:A topology) (u:num->A->bool).
        topological_group G top /\ hausdorff_space top /\
        second_countable top /\
        (!n. u n subgroup_of G /\ open_in top (u n) /\
             compact_in top (u n)) /\
        (!n. u(SUC n) SUBSET u n) /\
        (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v)
        ==> ?m. haar_measure G top m /\
                measure_value m (u 0) = &1 /\
                !n x. x IN group_carrier G
                      ==> measure_value m (left_coset G x (u n)) =
                          inv(&(CARD {left_coset G y (u n) |y| y IN u 0}))`,
  REPEAT GEN_TAC THEN INTRO_TAC "tg hd sc u ch nb" THEN
  EXISTS_TAC `caratheodory_measure (group_carrier G) {z | ?b m. b IN
      group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m), inv(&(CARD
          {left_coset G y (u m) |y| y IN u 0})))}` THEN
  REWRITE_TAC[haar_measure] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`] l10b_lcs)
        THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`] l10b_radon)
        THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`] l10b_linv)
        THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`] l10b_nnull)
        THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`] l10b_one)
        THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`n:num`; `x:A`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `n:num`;
        `x:A`] l10b_cval) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]]);;
