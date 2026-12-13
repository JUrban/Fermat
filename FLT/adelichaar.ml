(* ========================================================================= *)
(* Haar measures on the adele ring of a number field and the distributive    *)
(* Haar character of an adele whose finite part is 1.                        *)
(* Additive group of a product ring; Haar measures on R, C, the mixed space,  *)
(* the infinite adeles, the finite adeles (O-hat of measure 1), the adeles;   *)
(* the moduli of multiplication (|c|^2 on C, the place products on the mixed  *)
(* space and the infinite adeles, the infinite idele norm on the adeles for   *)
(* finite part 1); the place-product forms of the infinite idele norm and of *)
(* the idele norm of an idele with finite part 1.                            *)
(*                                                                           *)
(* All lemmas of the proofs are local (ADH_* lets inside each theorem).       *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 33 theorems of this file are kept.  *)
needs "FLT/haarconstruct.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/ideles.ml";;
needs "Multivariate/realanalysis_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* RING_ADDITIVE_GROUP_PROD_RING                                             *)
(* ------------------------------------------------------------------------- *)

let RING_ADDITIVE_GROUP_PROD_RING =
  prove(`!(r:A ring) (s:B ring).
          ring_additive_group(prod_ring r s) =
          prod_group (ring_additive_group r) (ring_additive_group s)`,
    REWRITE_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP; PROD_GROUP; PROD_RING]);;

(* ------------------------------------------------------------------------- *)
(* HAAR_MEASURE_REAL_EXISTS                                                  *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_REAL_EXISTS =
  prove(`?m:real measure_space.
          haar_measure (ring_additive_group real_ring) euclideanreal m`,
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
    EXISTS_TAC `pushforward_measure drop
      (group_carrier(ring_additive_group real_ring))
      (lebesgue_measure:(real^1)measure_space)` THEN
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`G:(real^1)group`; `euclidean:(real^1)topology`] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[LEBESGUE_MEASURE_HAAR];
      REWRITE_TAC[group_isomorphism] THEN EXISTS_TAC `lift` THEN
      ASM_REWRITE_TAC[group_isomorphisms; group_homomorphism;
                      RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; SUBSET_UNIV;
                      IN_UNIV; LIFT_DROP; DROP_VEC; DROP_NEG; DROP_ADD;
                      LIFT_NUM; LIFT_NEG; LIFT_ADD];
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
      REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                  CONTINUOUS_MAP_DROP; LIFT_DROP]]);;

(* ------------------------------------------------------------------------- *)
(* HAAR_MEASURE_COMPLEX_EXISTS                                               *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_COMPLEX_EXISTS =
  let ADH_CX_GROUP = prove
   (`ring_additive_group complex_ring =
     group((:real^2),vec 0,(\x:real^2. --x),(\x y:real^2. x + y))`,
    MP_TAC(fst(EQ_IMP_RULE(ISPEC
       `((:real^2),(vec 0:real^2),(\x:real^2. --x),(\x y:real^2. x + y))`
       (CONJUNCT2 group_tybij)))) THEN
    REWRITE_TAC[IN_UNIV] THEN
    ANTS_TAC THENL [VECTOR_ARITH_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
                    group_carrier; group_id; group_inv; group_mul] THEN
    REWRITE_TAC[FUN_EQ_THM; COMPLEX_VEC_0]) in
  prove(`?m:complex measure_space.
          haar_measure (ring_additive_group complex_ring)
                       (euclidean:complex topology) m`,
    EXISTS_TAC `lebesgue_measure:(real^2)measure_space` THEN
    REWRITE_TAC[ADH_CX_GROUP; LEBESGUE_MEASURE_HAAR]);;

(* ------------------------------------------------------------------------- *)
(* HAAR_MODULUS_COMPLEX_RING_MUL                                             *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_COMPLEX_RING_MUL =
  let ADH_CX_GROUP = prove
   (`ring_additive_group complex_ring =
     group((:real^2),vec 0,(\x:real^2. --x),(\x y:real^2. x + y))`,
    MP_TAC(fst(EQ_IMP_RULE(ISPEC
       `((:real^2),(vec 0:real^2),(\x:real^2. --x),(\x y:real^2. x + y))`
       (CONJUNCT2 group_tybij)))) THEN
    REWRITE_TAC[IN_UNIV] THEN
    ANTS_TAC THENL [VECTOR_ARITH_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
                    group_carrier; group_id; group_inv; group_mul] THEN
    REWRITE_TAC[FUN_EQ_THM; COMPLEX_VEC_0]) in
  prove(`!c:complex.
          ~(c = Cx(&0))
          ==> haar_modulus (ring_additive_group complex_ring)
                           (euclidean:complex topology) (\z. c * z) =
              norm c pow 2`,
    SIMP_TAC[ADH_CX_GROUP; HAAR_MODULUS_COMPLEX_MUL]);;

(* ------------------------------------------------------------------------- *)
(* MIXED_SPACE_RING_HAAR                                                     *)
(* ------------------------------------------------------------------------- *)

let MIXED_SPACE_RING_HAAR =
  let ADH_SC_REAL = prove
   (`second_countable euclideanreal`,
    MATCH_MP_TAC(ISPEC `drop` SECOND_COUNTABLE_OPEN_MAP_IMAGE) THEN
    EXISTS_TAC `euclidean:(real^1)topology` THEN
    REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN; CONTINUOUS_MAP_DROP;
                TOPSPACE_EUCLIDEAN; TOPSPACE_EUCLIDEANREAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOMEOMORPHIC_IMP_OPEN_MAP THEN
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
      REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                  CONTINUOUS_MAP_DROP; LIFT_DROP];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[LIFT_DROP]]) in
  prove(`!k:A ring.
          number_field k
          ==> ?m. haar_measure (ring_additive_group(mixed_space_ring k))
                               (mixed_space_topology k) m`,
    X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                  FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[mixed_space_ring; mixed_space_topology;
                RING_ADDITIVE_GROUP_PROD_RING; RING_ADDITIVE_GROUP_PRODUCT_RING]
                    THEN
    X_CHOOSE_TAC `mr:real measure_space` HAAR_MEASURE_REAL_EXISTS THEN
    X_CHOOSE_TAC `mc:complex measure_space` HAAR_MEASURE_COMPLEX_EXISTS THEN
    MP_TAC(ISPECL [`real_infinite_places(k:A ring)`;
                   `\v:A->real. ring_additive_group real_ring`;
                   `\v:A->real. euclideanreal`; `\v:A->real. mr:real
                       measure_space`]
                  HAAR_MEASURE_PRODUCT_GROUP) THEN
    ASM_REWRITE_TAC[ADH_SC_REAL] THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:((A->real)->real)measure_space`
      (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL [`complex_infinite_places(k:A ring)`;
                   `\v:A->real. ring_additive_group complex_ring`;
                   `\v:A->real. (euclidean:complex topology)`;
                   `\v:A->real. mc:complex measure_space`]
                  HAAR_MEASURE_PRODUCT_GROUP) THEN
    ASM_REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN] THEN
    DISCH_THEN(X_CHOOSE_THEN `m2:((A->real)->complex)measure_space`
      (ASSUME_TAC o CONJUNCT1)) THEN
    EXISTS_TAC `prod_measure (m1:((A->real)->real)measure_space)
                             (m2:((A->real)->complex)measure_space)` THEN
    MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; ADH_SC_REAL;
        SECOND_COUNTABLE_EUCLIDEAN]);;

(* ------------------------------------------------------------------------- *)
(* HAAR_MODULUS_MIXED_SPACE_MUL                                              *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_MIXED_SHAPE_MUL =
  let ADH_SC_REAL = prove
   (`second_countable euclideanreal`,
    MATCH_MP_TAC(ISPEC `drop` SECOND_COUNTABLE_OPEN_MAP_IMAGE) THEN
    EXISTS_TAC `euclidean:(real^1)topology` THEN
    REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN; CONTINUOUS_MAP_DROP;
                TOPSPACE_EUCLIDEAN; TOPSPACE_EUCLIDEANREAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOMEOMORPHIC_IMP_OPEN_MAP THEN
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
      REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                  CONTINUOUS_MAP_DROP; LIFT_DROP];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[LIFT_DROP]]) in
  let ADH_RMUL_AUT = prove
   (`!r:A ring a. ring_unit r a
       ==> group_automorphism (ring_additive_group r) (ring_mul r a)`,
    (* Library/ring_groups.ml *)
    ACCEPT_TAC RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM) in
  let ADH_PRODUCT_HOMEO = prove
   (`!k (tops:K->A topology) f g.
       (!i. i IN k ==> homeomorphic_maps (tops i,tops i) (f i,g i))
       ==> homeomorphic_maps (product_topology k tops,product_topology k tops)
            ((\x. RESTRICTION k (\i. f i (x i))),
             (\x. RESTRICTION k (\i. g i (x i))))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[homeomorphic_maps] THEN DISCH_TAC THEN
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; TOPSPACE_PRODUCT_TOPOLOGY;
                IN_CARTESIAN_PRODUCT; o_THM; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL; IN_EXTENSIONAL; FUN_EQ_THM] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
    TRY COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY(MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
        ASM_SMT_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION]) THEN
    ASM_SMT_TAC[IN_EXTENSIONAL; IN]) in
  let ADH_REAL_MUL_FACTS = prove
   (`!c. ~(c = &0)
         ==> ring_unit real_ring c /\
             homeomorphic_map (euclideanreal,euclideanreal) (ring_mul real_ring
                 c) /\
             haar_modulus (ring_additive_group real_ring) euclideanreal
                          (ring_mul real_ring c) = abs c`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul real_ring c = (\x. c * x)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_RING_CLAUSES; FUN_EQ_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[HAAR_MODULUS_REAL_MUL; FIELD_UNIT; FIELD_REAL_RING;
                 REAL_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `\x:real. inv c * x` THEN
    ASM_SIMP_TAC[homeomorphic_maps; CONTINUOUS_MAP_REAL_LMUL; CONTINUOUS_MAP_ID;
                 TOPSPACE_EUCLIDEANREAL; IN_UNIV; REAL_MUL_ASSOC;
                 REAL_MUL_LINV; REAL_MUL_RINV; REAL_MUL_LID]) in
  let ADH_COMPLEX_MUL_FACTS = prove
   (`!c. ~(c = Cx(&0))
         ==> ring_unit complex_ring c /\
             homeomorphic_map (euclidean,euclidean) (ring_mul complex_ring c) /\
             haar_modulus (ring_additive_group complex_ring) euclidean
                          (ring_mul complex_ring c) = norm c pow 2`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul complex_ring c = (\z. c * z)` SUBST1_TAC THENL
     [REWRITE_TAC[COMPLEX_RING_CLAUSES; FUN_EQ_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[HAAR_MODULUS_COMPLEX_RING_MUL; FIELD_UNIT; FIELD_COMPLEX_RING;
                 COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    SUBGOAL_THEN `!d:complex. continuous_map (euclidean,euclidean) (\z. d * z)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`\z:complex. d * z`; `(:complex)`]
        CONTINUOUS_MAP_EUCLIDEAN) THEN
      REWRITE_TAC[SUBTOPOLOGY_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_COMPLEX_MUL];
      ALL_TAC] THEN
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
    EXISTS_TAC `\z:complex. inv c * z` THEN
    ASM_SIMP_TAC[homeomorphic_maps; TOPSPACE_EUCLIDEAN; IN_UNIV;
                 COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_RINV;
                 COMPLEX_MUL_LID]) in
  let ADH_PROD_RMUL = prove
   (`!r1 r2 (x:A) (y:B). ring_mul (prod_ring r1 r2) (x,y) =
       (\z. ring_mul r1 x (FST z), ring_mul r2 y (SND z))`,
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; PROD_RING]) in
  let ADH_PRODUCT_RMUL_HOMEO = prove
   (`!k (r:A ring) top (c:K->A).
       (!i. i IN k ==> homeomorphic_map (top,top) (ring_mul r (c i)))
       ==> homeomorphic_map (product_topology k (\i. top),
                             product_topology k (\i. top))
                            (ring_mul (product_ring k (\i. r)) c)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; PRODUCT_RING] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `g:K->A->A` THEN DISCH_TAC THEN
    EXISTS_TAC `\x. RESTRICTION k (\i. (g:K->A->A) i (x i))` THEN
    MP_TAC(ISPECL [`k:K->bool`; `\i:K. top:A topology`;
                   `\i:K. ring_mul r ((c:K->A) i)`; `g:K->A->A`]
                  ADH_PRODUCT_HOMEO) THEN
    ASM_REWRITE_TAC[]) in
  let ADH_PRODUCT_RMUL_MODULUS = prove
   (`!k (r:A ring) top m (c:K->A).
       FINITE k /\ haar_measure (ring_additive_group r) top m /\
       second_countable top /\
       (!i. i IN k ==> ring_unit r (c i) /\
                       homeomorphic_map (top,top) (ring_mul r (c i)))
       ==> haar_modulus (ring_additive_group(product_ring k (\i. r)))
                        (product_topology k (\i. top))
                        (ring_mul (product_ring k (\i. r)) c) =
           product k (\i. haar_modulus (ring_additive_group r) top
                                       (ring_mul r (c i)))`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP_PRODUCT_RING; PRODUCT_RING] THEN
    MP_TAC(ISPECL [`k:K->bool`; `\i:K. ring_additive_group(r:A ring)`;
                   `\i:K. top:A topology`; `\i:K. m:A measure_space`;
                   `\i:K. ring_mul r ((c:K->A) i)`] HAAR_MODULUS_PRODUCT) THEN
    ASM_SIMP_TAC[ADH_RMUL_AUT]) in
  prove
   (`!(rpl:I->bool) (cpl:I->bool) (w:(I->real)#(I->complex)).
          mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ ring_unit
              (mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) w
          ==> haar_modulus (ring_additive_group(mixed_shape_ring (rpl:I->bool)
              (cpl:I->bool)))
                           (mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
                           (ring_mul (mixed_shape_ring (rpl:I->bool)
                               (cpl:I->bool)) w) =
              product ((rpl:I->bool)) (\v. abs(FST w v)) *
              product ((cpl:I->bool)) (\v. norm(SND w v) pow 2)`,
    REWRITE_TAC[FORALL_PAIR_THM; mixed_shape_ring; mixed_shape_topology;
                RING_UNIT_PROD_RING; ADH_PROD_RMUL; FST; SND;
                RING_ADDITIVE_GROUP_PROD_RING] THEN
    MAP_EVERY X_GEN_TAC
     [`rpl:I->bool`; `cpl:I->bool`; `w1:I->real`; `w2:I->complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                  FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; mixed_shape_admissible;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!v. v IN (rpl:I->bool) ==> ~(w1 v = (&0:real))) /\
      (!v. v IN (cpl:I->bool) ==> ~(w2 v = Cx(&0)))`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(SIMP_RULE[RING_UNIT_PRODUCT_RING; IN_CARTESIAN_PRODUCT;
        IN_ELIM_THM; FIELD_UNIT; FIELD_REAL_RING; FIELD_COMPLEX_RING;
        REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_UNIV]) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    X_CHOOSE_TAC `mr:real measure_space` HAAR_MEASURE_REAL_EXISTS THEN
    X_CHOOSE_TAC `mc:complex measure_space` HAAR_MEASURE_COMPLEX_EXISTS THEN
    SUBGOAL_THEN
     `?m1. haar_measure (ring_additive_group(product_ring
             ((rpl:I->bool)) (\v. real_ring)))
             (product_topology ((rpl:I->bool)) (\v. euclideanreal)) m1`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RING_ADDITIVE_GROUP_PRODUCT_RING] THEN
      MP_TAC(ISPECL [`(rpl:I->bool)`;
                     `\v:I. ring_additive_group real_ring`;
                     `\v:I. euclideanreal`;
                     `\v:I. mr:real measure_space`]
                    HAAR_MEASURE_PRODUCT_GROUP) THEN
      ASM_REWRITE_TAC[ADH_SC_REAL] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?m2. haar_measure (ring_additive_group(product_ring
             ((cpl:I->bool)) (\v. complex_ring)))
             (product_topology ((cpl:I->bool)) (\v. euclidean)) m2`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RING_ADDITIVE_GROUP_PRODUCT_RING] THEN
      MP_TAC(ISPECL [`(cpl:I->bool)`;
                     `\v:I. ring_additive_group complex_ring`;
                     `\v:I. (euclidean:complex topology)`;
                     `\v:I. mc:complex measure_space`]
                    HAAR_MEASURE_PRODUCT_GROUP) THEN
      ASM_REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_additive_group(product_ring ((rpl:I->bool))
                                        (\v. real_ring))`;
      `ring_additive_group(product_ring ((cpl:I->bool))
                                        (\v. complex_ring))`;
      `product_topology ((rpl:I->bool)) (\v. euclideanreal)`;
      `product_topology ((cpl:I->bool))
                        (\v. (euclidean:complex topology))`;
      `m1:(I->real)measure_space`;
      `m2:(I->complex)measure_space`;
      `ring_mul (product_ring ((rpl:I->bool)) (\v. real_ring))
                w1`;
      `ring_mul (product_ring ((cpl:I->bool))
                              (\v. complex_ring)) w2`]
     HAAR_MODULUS_PROD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ADH_RMUL_AUT] THEN REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
          ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; ADH_SC_REAL;
                       SECOND_COUNTABLE_EUCLIDEAN] THEN NO_TAC) THEN
      MATCH_MP_TAC ADH_PRODUCT_RMUL_HOMEO THEN
      ASM_SIMP_TAC[ADH_REAL_MUL_FACTS; ADH_COMPLEX_MUL_FACTS];
      DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THENL
     [MP_TAC(ISPECL [`(rpl:I->bool)`; `real_ring`;
                     `euclideanreal`; `mr:real measure_space`;
                     `w1:I->real`] ADH_PRODUCT_RMUL_MODULUS);
      MP_TAC(ISPECL [`(cpl:I->bool)`; `complex_ring`;
                     `(euclidean:complex topology)`; `mc:complex measure_space`;
                     `w2:I->complex`] ADH_PRODUCT_RMUL_MODULUS)] THEN
    (ANTS_TAC THENL
      [ASM_SIMP_TAC[ADH_SC_REAL; SECOND_COUNTABLE_EUCLIDEAN;
                    ADH_REAL_MUL_FACTS; ADH_COMPLEX_MUL_FACTS];
       DISCH_THEN SUBST1_TAC]) THEN
    MATCH_MP_TAC PRODUCT_EQ THEN
    ASM_SIMP_TAC[ADH_REAL_MUL_FACTS; ADH_COMPLEX_MUL_FACTS]);;

(* The number-field case, as an instance of the shape theorem.               *)
let HAAR_MODULUS_MIXED_SPACE_MUL = prove
 (`!(k:A ring) (w:((A->real)->real)#((A->real)->complex)).
          number_field k /\ ring_unit (mixed_space_ring k) w
          ==> haar_modulus (ring_additive_group(mixed_space_ring k))
                           (mixed_space_topology k)
                           (ring_mul (mixed_space_ring k) w) =
              product (real_infinite_places k) (\v. abs(FST w v)) *
              product (complex_infinite_places k) (\v. norm(SND w v) pow 2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MIXED_SPACE_RING_SHAPE; MIXED_SPACE_TOPOLOGY_SHAPE] THEN
  STRIP_TAC THEN MATCH_MP_TAC HAAR_MODULUS_MIXED_SHAPE_MUL THEN
  ASM_SIMP_TAC[NUMBER_FIELD_MIXED_SHAPE]);;

(* ------------------------------------------------------------------------- *)
(* INFINITE_ADELE_RING_HAAR                                                  *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_RING_HAAR =
  let ADH_RING_HOMEO_INV = prove
   (`!r r' tr tr' (f:A->B) h.
       ring_isomorphism (r,r') f /\ homeomorphic_maps (tr,tr') (f,h) /\
       topspace tr = ring_carrier r /\ topspace tr' = ring_carrier r'
       ==> group_isomorphism (ring_additive_group r',ring_additive_group r) h /\
           homeomorphic_map (tr',tr) h`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[RING_ISOMORPHISM; HOMEOMORPHIC_MAPS_MAP] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
      ASSUME `topspace (tr:A topology) = ring_carrier r`;
      ASSUME `topspace (tr':B topology) = ring_carrier r'`]) THEN
    SUBGOAL_THEN `!y. y IN ring_carrier r' ==> (h:B->A) y IN ring_carrier r`
    ASSUME_TAC THENL [ASM_SMT_TAC[EXTENSION; IN_IMAGE]; ALL_TAC] THEN
    REWRITE_TAC[group_isomorphism] THEN EXISTS_TAC `f:A->B` THEN
    REWRITE_TAC[group_isomorphisms; group_homomorphism; RING_ADDITIVE_GROUP]
        THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (MESON[]
      `(!x y. x IN s /\ y IN s /\ (f:A->B) x = f y ==> x = y)
       ==> (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)`)) THEN
    ASM_SIMP_TAC[RING_ADD; RING_NEG; RING_0]) in
  prove
   (`!k:A ring.
          number_field k
          ==> ?m. haar_measure (ring_additive_group(infinite_adele_ring k))
                               (infinite_adele_topology k) m`,
    X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
    FIRST_ASSUM(X_CHOOSE_TAC
      `m:(((A->real)->real)#((A->real)->complex))measure_space` o
      MATCH_MP MIXED_SPACE_RING_HAAR) THEN
    MP_TAC(ISPEC `k:A ring` INFINITE_ADELE_MIXED_SPACE_HOMEOMORPHISM) THEN
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC
     `h:(((A->real)->real)#((A->real)->complex))->((A->complex)->complex)`))
         THEN
    MP_TAC(ISPECL [`infinite_adele_ring(k:A ring)`; `mixed_space_ring(k:A
        ring)`;
                   `infinite_adele_topology(k:A ring)`;
                   `mixed_space_topology(k:A ring)`;
                   `mixed_space_map(k:A ring)`;
     `h:(((A->real)->real)#((A->real)->complex))->((A->complex)->complex)`]
                  ADH_RING_HOMEO_INV) THEN
    ASM_REWRITE_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN STRIP_TAC THEN
    EXISTS_TAC `pushforward_measure
     (h:(((A->real)->real)#((A->real)->complex))->((A->complex)->complex))
     (group_carrier(ring_additive_group(infinite_adele_ring k))) m` THEN
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`ring_additive_group(mixed_space_ring(k:A ring))`;
                          `mixed_space_topology(k:A ring)`] THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* INFINITE_IDELE_NORM_PLACES                                                *)
(* ------------------------------------------------------------------------- *)

let INFINITE_IDELE_NORM_PLACES =
  prove
   (`!(k:A ring) (z:(A->complex)->complex).
          number_field k /\ z IN ring_carrier(infinite_adele_ring k)
          ==> infinite_idele_norm k z =
              product (infinite_places k)
               (\v. norm(z(infinite_place_embedding k v)) pow
                    (if v IN real_infinite_places k then 1 else 2))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[infinite_idele_norm] THEN
    SUBGOAL_THEN `FINITE(complex_embeddings(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!h. h IN complex_embeddings k
          ==> norm((z:(A->complex)->complex)
                   (RESTRICTION (ring_carrier k) (cnj o h))) = norm(z h)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring(k:A
           ring))` THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[COMPLEX_NORM_CNJ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\g:A->complex x:A. norm(g x)`;
                   `\g:A->complex. norm((z:(A->complex)->complex) g)`;
                   `complex_embeddings(k:A ring)`]
      (MATCH_MP ITERATE_IMAGE_GEN MONOIDAL_REAL_MUL)) THEN
    ASM_REWRITE_TAC[GSYM product] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[infinite_places] THEN MATCH_MP_TAC PRODUCT_EQ THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `g:A->complex` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!h. h IN complex_embeddings k /\
          (\x. norm(h x)) = (\x. norm((g:A->complex) x))
          ==> norm((z:(A->complex)->complex) h) = norm(z g)`
    ASSUME_TAC THENL
     [X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `h IN {g, RESTRICTION (ring_carrier k) (cnj o (g:A->complex))}`
      MP_TAC THENL
       [ASM_SIMP_TAC[GSYM INFINITE_PLACE_EMBEDDINGS; IN_ELIM_THM]; ALL_TAC] THEN
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\x. norm((g:A->complex) x)) IN real_infinite_places k <=>
      g IN real_embeddings k`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[real_infinite_places; IN_IMAGE] THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `g':A->complex` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `(g':A->complex) IN complex_embeddings k` ASSUME_TAC THENL
         [UNDISCH_TAC `(g':A->complex) IN real_embeddings k` THEN
          SIMP_TAC[real_embeddings; IN_ELIM_THM];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `g':A->complex`]
          CARD_INFINITE_PLACE_EMBEDDINGS) THEN
        MP_TAC(ISPECL [`k:A ring`; `g:A->complex`]
          CARD_INFINITE_PLACE_EMBEDDINGS) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ];
        DISCH_TAC THEN EXISTS_TAC `g:A->complex` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm((z:(A->complex)->complex)
           (infinite_place_embedding k (\x. norm((g:A->complex) x)))) =
      norm(z g)`
    (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[infinite_place_embedding] THEN
      CONV_TAC SELECT_CONV THEN EXISTS_TAC `g:A->complex` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `product {h | h IN complex_embeddings k /\
                   (\x. norm(h x)) = (\x. norm((g:A->complex) x))}
              (\h. norm((z:(A->complex)->complex) g))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      FIRST_ASSUM MATCH_ACCEPT_TAC;
      SIMP_TAC[PRODUCT_CONST; FINITE_RESTRICT;
               ASSUME `FINITE(complex_embeddings(k:A ring))`] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC CARD_INFINITE_PLACE_EMBEDDINGS THEN
      ASM_REWRITE_TAC[]]);;

(* For an idele a of a number field k whose finite part SND a is 1, the      *)
(* idele norm of a is the product over the infinite places v of norm(a_v)    *)
(* pow (1 if v is real, else 2), by INFINITE_IDELE_NORM_PLACES (the finite   *)
(* idele norm of 1 being 1).                                                 *)
let IDELE_NORM_FINITE_ONE_PLACES = prove
 (`!(k:A ring) a.
        number_field k /\ ring_unit (adele_ring k) a /\
        SND a = ring_1(finite_adele_ring(ring_of_integers k))
        ==> idele_norm k a =
            product (infinite_places k)
             (\v. norm(FST a (infinite_place_embedding k v)) pow
                  (if v IN real_infinite_places k then 1 else 2))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[idele_norm; finite_idele_norm] THEN
  SUBGOAL_THEN
   `{P | prime_ideal (ring_of_integers k) P /\
         ~(P = {ring_0(ring_of_integers(k:A ring))}) /\
         ~(finite_adele_valuation (ring_of_integers k) P
            (ring_1(finite_adele_ring(ring_of_integers k))) = &0)} = {}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[FINITE_ADELE_VALUATION_1; DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  REWRITE_TAC[PRODUCT_CLAUSES; REAL_MUL_RID] THEN
  MATCH_MP_TAC INFINITE_IDELE_NORM_PLACES THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  REWRITE_TAC[adele_ring; PROD_RING; CROSS; IN_ELIM_THM] THEN MESON_TAC[FST]);;

(* ------------------------------------------------------------------------- *)
(* HAAR_MODULUS_INFINITE_ADELE_MUL                                           *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_INFINITE_ADELE_MUL =
  let ADH_RMUL_AUT = prove
   (`!r:A ring a. ring_unit r a
       ==> group_automorphism (ring_additive_group r) (ring_mul r a)`,
    (* Library/ring_groups.ml *)
    ACCEPT_TAC RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM) in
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
  let ADH_RING_HOMEO_ISOS = prove
   (`!(r:A ring) (r':B ring) tr tr' f g.
          ring_homomorphism (r,r') f /\ homeomorphic_maps (tr,tr') (f,g) /\
          topspace tr = ring_carrier r /\ topspace tr' = ring_carrier r'
          ==> group_isomorphisms (ring_additive_group r,ring_additive_group r')
                                 (f,g)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[homeomorphic_maps] THEN STRIP_TAC THEN
    REWRITE_TAC[GROUP_ISOMORPHISMS; RING_ADDITIVE_GROUP] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ring_homomorphism (r,r') (f:A->B)` THEN
      SIMP_TAC[ring_homomorphism; group_homomorphism; RING_ADDITIVE_GROUP];
      REPEAT(FIRST_X_ASSUM(MP_TAC o
        MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE)) THEN
      ASM SET_TAC[]]) in
  let ADH_IPE = prove
   (`!(k:A ring) v.
          v IN infinite_places k
          ==> infinite_place_embedding k v IN complex_embeddings k /\
              (\x. norm(infinite_place_embedding k v x)) = v`,
    (* FLT/infinite_adele_mixed.ml *)
    ACCEPT_TAC INFINITE_PLACE_EMBEDDING) in
  let ADH_RIP_EMB = prove
   (`!(k:A ring) g.
          g IN complex_embeddings k
          ==> ((\x. norm(g x)) IN real_infinite_places k <=>
               g IN real_embeddings k)`,
    (* FLT/infinite_adele_mixed.ml *)
    ACCEPT_TAC IN_REAL_INFINITE_PLACES_NORM) in
  let ADH_HAAR_MODULUS_EQ = prove
   (`!(G:A group) (top:A topology) (f:A->A) g.
          (!x. x IN group_carrier G ==> f x = g x)
          ==> haar_modulus G top f = haar_modulus G top g`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[haar_modulus] THEN
    AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    REPEAT(AP_TERM_TAC THEN ABS_TAC) THEN
    MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p ==> q <=> p ==> r)`) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE (f:A->A) s = IMAGE g s` (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->A) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `(s:A->bool) SUBSET group_carrier G` MP_TAC THENL
     [ALL_TAC; ASM SET_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP MEASURE_FINITE_SUBSET_CARRIER) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SIMP_TAC[radon_measure; topological_group]) in
  let ADH_IDELE_NORM_MIXED = prove
   (`!(k:A ring) (z:(A->complex)->complex).
          number_field k /\ z IN ring_carrier(infinite_adele_ring k)
          ==> infinite_idele_norm k z =
              product (real_infinite_places k)
                      (\v. abs(FST(mixed_space_map k z) v)) *
              product (complex_infinite_places k)
                      (\v. norm(SND(mixed_space_map k z) v) pow 2)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INFINITE_IDELE_NORM_PLACES] THEN
    REWRITE_TAC[mixed_space_map; complex_infinite_places] THEN
    SUBGOAL_THEN `FINITE(infinite_places(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[infinite_places; FINITE_IMAGE; FINITE_COMPLEX_EMBEDDINGS];
      ALL_TAC] THEN
    SUBGOAL_THEN `real_infinite_places(k:A ring) SUBSET infinite_places k`
    ASSUME_TAC THENL
     [REWRITE_TAC[real_infinite_places; infinite_places] THEN
      MATCH_MP_TAC IMAGE_SUBSET THEN REWRITE_TAC[real_embeddings] THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
     [MATCH_MP (SET_RULE `(s:(A->real)->bool) SUBSET t ==> t = s UNION (t DIFF
         s)`) th]) THEN
    ASM_SIMP_TAC[PRODUCT_UNION; FINITE_DIFF;
                 SET_RULE `DISJOINT (s:(A->real)->bool) (t DIFF s)`] THEN
    BINOP_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN
    SIMP_TAC[RESTRICTION; IN_DIFF; REAL_POW_1] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(v:A->real) IN infinite_places k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`] ADH_IPE) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `e = infinite_place_embedding k (v:A->real)` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(e:A->complex) IN real_embeddings k` MP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `e:A->complex`] ADH_RIP_EMB) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_NORM THEN REWRITE_TAC[REAL_CNJ] THEN
    UNDISCH_TAC
     `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring(k:A ring))`
         THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `e:A->complex` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)) in
  prove
   (`!(k:A ring) (z:(A->complex)->complex).
          number_field k /\ ring_unit (infinite_adele_ring k) z
          ==> haar_modulus (ring_additive_group(infinite_adele_ring k))
                           (infinite_adele_topology k)
                           (ring_mul (infinite_adele_ring k) z) =
              infinite_idele_norm k z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)`
    ASSUME_TAC THENL [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    MP_TAC(SPEC `k:A ring` INFINITE_ADELE_MIXED_SPACE_HOMEOMORPHISM) THEN
    ASM_REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC
     `h:((A->real)->real)#((A->real)->complex)->(A->complex)->complex`)) THEN
    MP_TAC(SPEC `k:A ring` INFINITE_ADELE_RING_HAAR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:((A->complex)->complex) measure_space`) THEN
    SUBGOAL_THEN
     `group_isomorphisms (ring_additive_group(infinite_adele_ring(k:A ring)),
                          ring_additive_group(mixed_space_ring k))
                         (mixed_space_map k,h)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ADH_RING_HOMEO_ISOS THEN
      MAP_EVERY EXISTS_TAC
       [`infinite_adele_topology(k:A ring)`; `mixed_space_topology(k:A ring)`]
           THEN
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                   TOPSPACE_INFINITE_ADELE_MIXED_SPACE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (mixed_space_ring k)
                (mixed_space_map k (z:(A->complex)->complex))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_additive_group(infinite_adele_ring(k:A ring))`;
      `ring_additive_group(mixed_space_ring(k:A ring))`;
      `infinite_adele_topology(k:A ring)`; `mixed_space_topology(k:A ring)`;
      `mixed_space_map(k:A ring)`;
      `h:((A->real)->real)#((A->real)->complex)->(A->complex)->complex`;
      `ring_mul (infinite_adele_ring k) (z:(A->complex)->complex)`;
      `m:((A->complex)->complex) measure_space`] HAAR_MODULUS_TRANSPORT) THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY; ADH_RMUL_AUT;
                 ADH_TOPRING_MUL_HOMEO; TOPOLOGICAL_RING_INFINITE_ADELE_RING]
                     THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `haar_modulus (ring_additive_group(mixed_space_ring k))
                   (mixed_space_topology k)
                   (ring_mul (mixed_space_ring k)
                             (mixed_space_map k (z:(A->complex)->complex)))`
                                 THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ADH_HAAR_MODULUS_EQ THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP; o_THM] THEN
      X_GEN_TAC `p:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISMS]) THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
      DISCH_THEN(MP_TAC o SPEC `p:((A->real)->real)#((A->real)->complex)` o
        last o CONJUNCTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
        MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
      DISCH_THEN(MP_TAC o SPECL
       [`z:(A->complex)->complex`;
        `(h:((A->real)->real)#((A->real)->complex)->(A->complex)->complex) p`] o
        last o CONJUNCTS) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[HAAR_MODULUS_MIXED_SPACE_MUL; ADH_IDELE_NORM_MIXED]]);;

(* ------------------------------------------------------------------------- *)
(* FINITE_ADELE_RING_HAAR                                                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_RING_HAAR =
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
  let ADH_H9_FROM_NBHD = prove
   (mk_imp(`!k:A ring. number_field k
     ==> !v. open_in (finite_adele_topology (ring_of_integers k)) v /\
             ring_0 (finite_adele_ring (ring_of_integers k)) IN v
             ==> ?n. IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                      (ring_of_num (finite_adele_ring (ring_of_integers k))
                                   (FACT n)))
                     (integral_finite_adeles (ring_of_integers k)) SUBSET v`,
                         `!k:A ring.
          number_field k
          ==> ?m. haar_measure
                   (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                   (finite_adele_topology(ring_of_integers k)) m /\
                  measure_value m (integral_finite_adeles(ring_of_integers k)) =
                  &1`),
    DISCH_TAC THEN X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:A ring`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `integral_finite_adeles (ring_of_integers (k:A ring)) SUBSET
                  ring_carrier (finite_adele_ring (ring_of_integers k))`
    ASSUME_TAC THENL
     [SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_additive_group(finite_adele_ring(ring_of_integers(k:A ring)))`;
      `finite_adele_topology(ring_of_integers(k:A ring))`;
      `\n. IMAGE (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
             (ring_of_num (finite_adele_ring (ring_of_integers k)) (FACT n)))
            (integral_finite_adeles (ring_of_integers k))`]
      HAAR_MEASURE_INDEX_CONTENT) THEN
    BETA_TAC THEN
    ASM_SIMP_TAC[CONJUNCT1 FACT; RING_OF_NUM_1; RING_ADDITIVE_GROUP;
                 ADH_IMAGE_MUL_1] THEN
    ANTS_TAC THENL [ALL_TAC; MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC `ring_of_integers (k:A ring)`
        TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
      ASM_SIMP_TAC[TOPOLOGICAL_RING_ADDITIVE_GROUP];
      ASM_SIMP_TAC[HAUSDORFF_SPACE_FINITE_ADELE_TOPOLOGY];
      ASM_SIMP_TAC[SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY;
                   COUNTABLE_RING_OF_INTEGERS];
      GEN_TAC THEN MATCH_MP_TAC ADH_MUL_IMAGE_OCS THEN
      ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING; ADH_FA_NUM_UNIT;
        FACT_NZ; INTEGRAL_FINITE_ADELES_SUBRING; OPEN_IN_INTEGRAL_FINITE_ADELES;
        COMPACT_IN_INTEGRAL_FINITE_ADELES;
            RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
      GEN_TAC THEN MATCH_MP_TAC ADH_FACT_SUC_IMAGE THEN
      REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING]]) in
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
  prove
   (`!k:A ring.
          number_field k
          ==> ?m. haar_measure
                   (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                   (finite_adele_topology(ring_of_integers k)) m /\
                  measure_value m (integral_finite_adeles(ring_of_integers k)) =
                  &1`,
    ACCEPT_TAC(MP ADH_H9_FROM_NBHD ADH_NBHD));;

(* ------------------------------------------------------------------------- *)
(* HAAR_MODULUS_FINITE_ADELE_MUL                                             *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_FINITE_ADELE_MUL =
  let FAHM_RMUL_AUT = prove
   (`!r:A ring a. ring_unit r a
       ==> group_automorphism (ring_additive_group r) (ring_mul r a)`,
    (* Library/ring_groups.ml *)
    ACCEPT_TAC RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM) in
  let FAHM_TOPRING_MUL_HOMEO = prove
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
  let FAHM_FA_MODULUS_OHAT =
    let HCF = prove
     (`!G (top:A topology) m. haar_measure G top m
         ==> !c. compact_in top c ==> c IN measure_finite m`,
      SIMP_TAC[haar_measure; radon_measure]) in
    prove
     (`!(k:A ring) b r.
          number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) b
              /\
          (!m. haar_measure
                (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                (finite_adele_topology(ring_of_integers k)) m
               ==> measure_value m
                    (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) b)
                      (integral_finite_adeles(ring_of_integers k))) =
                   r * measure_value m (integral_finite_adeles(ring_of_integers
                       k)))
          ==> haar_modulus
               (ring_additive_group(finite_adele_ring(ring_of_integers k)))
               (finite_adele_topology(ring_of_integers k))
               (ring_mul (finite_adele_ring(ring_of_integers k)) b) = r`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `compact_in (finite_adele_topology(ring_of_integers(k:A
          ring)))
                      (integral_finite_adeles(ring_of_integers k))` ASSUME_TAC
      THENL
       [MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
        ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS]; ALL_TAC] THEN
      MP_TAC(ISPEC `k:A ring` FINITE_ADELE_RING_HAAR) THEN ASM_REWRITE_TAC[]
          THEN
      DISCH_THEN(fun th ->
        let m = fst(dest_exists(concl th)) in
        CHOOSE_THEN STRIP_ASSUME_TAC th THEN
        MATCH_MP_TAC HAAR_MODULUS_UNIQUE THEN
        MAP_EVERY EXISTS_TAC
         [m; `integral_finite_adeles(ring_of_integers(k:A ring))`]) THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP HCF) THEN
      DISCH_THEN(MP_TAC o SPEC
        `integral_finite_adeles(ring_of_integers(k:A ring))`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[FAHM_RMUL_AUT; FAHM_TOPRING_MUL_HOMEO;
                   TOPOLOGICAL_RING_FINITE_ADELE_RING;
                   SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY;
                   COUNTABLE_RING_OF_INTEGERS; REAL_OF_NUM_EQ; ARITH_EQ]) in
  let FAHM_SUBRING_UNIT_IMAGE = prove
   (`!(R:B ring) s u.
          s subring_of R /\ ring_unit (subring_generated R s) u
          ==> ring_unit R u /\ IMAGE (ring_mul R u) s = s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(u:B) IN ring_carrier R /\ (v:B) IN ring_carrier R`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ring_unit] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN EXISTS_TAC `ring_mul R (v:B) x` THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier R` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]]) in
  let FAHM_FA_MOD_INTEGRAL_UNIT = prove
   (`!(k:A ring) u.
       number_field k /\
       ring_unit (subring_generated (finite_adele_ring(ring_of_integers k))
                   (integral_finite_adeles(ring_of_integers k))) u
       ==> ring_unit (finite_adele_ring(ring_of_integers k)) u /\
           haar_modulus
            (ring_additive_group(finite_adele_ring(ring_of_integers k)))
            (finite_adele_topology(ring_of_integers k))
            (ring_mul (finite_adele_ring(ring_of_integers k)) u) = &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers(k:A ring))`;
      `integral_finite_adeles(ring_of_integers(k:A ring))`;
      `u:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
     FAHM_SUBRING_UNIT_IMAGE) THEN
    ASM_REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FAHM_FA_MODULUS_OHAT THEN
    ASM_REWRITE_TAC[REAL_MUL_LID]) in
  let FAHM_GOOD_BASE = prove
   (`!(k:A ring) b.
       number_field k /\
       ring_unit (finite_adele_ring(ring_of_integers k)) b /\
       (!P. prime_ideal (ring_of_integers k) P /\
            ~(P = {ring_0(ring_of_integers k)})
            ==> finite_adele_valuation (ring_of_integers k) P b = &0)
       ==> haar_modulus
            (ring_additive_group(finite_adele_ring(ring_of_integers k)))
            (finite_adele_topology(ring_of_integers k))
            (ring_mul (finite_adele_ring(ring_of_integers k)) b) =
           finite_idele_norm (ring_of_integers k) b`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_unit (subring_generated (finite_adele_ring(ring_of_integers(k:A
         ring)))
                   (integral_finite_adeles(ring_of_integers k)))
                (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`;
                     `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
        FINITE_ADELE_VALUATION_EQ_0) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      FAHM_FA_MOD_INTEGRAL_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FINITE_IDELE_NORM_INTEGRAL_UNITS THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]) in
  let FAHM_GOOD_INV =
    let HMC = prove
     (`!(G:B group) (top:B topology) (f:B->B) (g:B->B).
         (!x. x IN group_carrier G ==> f x = g x)
         ==> haar_modulus G top f = haar_modulus G top g`,
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `!s. s SUBSET group_carrier (G:B group)
                        ==> IMAGE (f:B->B) s = IMAGE (g:B->B) s` ASSUME_TAC
                            THENL
       [POP_ASSUM MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[haar_modulus] THEN AP_TERM_TAC THEN ABS_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
      ABS_TAC THEN
      MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))`) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `IMAGE (f:B->B) s = IMAGE (g:B->B) s`
        (fun th -> REWRITE_TAC[th]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP MEASURE_FINITE_SUBSET_CARRIER) THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group])
          THEN
      ASM_REWRITE_TAC[]) in
    prove
     (`!(k:A ring) x.
         number_field k /\
         ring_unit (finite_adele_ring(ring_of_integers k)) x /\
         haar_modulus (ring_additive_group(finite_adele_ring(ring_of_integers
             k)))
           (finite_adele_topology(ring_of_integers k))
           (ring_mul (finite_adele_ring(ring_of_integers k)) x) =
         finite_idele_norm (ring_of_integers k) x
         ==> haar_modulus
              (ring_additive_group(finite_adele_ring(ring_of_integers k)))
              (finite_adele_topology(ring_of_integers k))
              (ring_mul (finite_adele_ring(ring_of_integers k))
                (ring_inv (finite_adele_ring(ring_of_integers k)) x)) =
             finite_idele_norm (ring_of_integers k)
               (ring_inv (finite_adele_ring(ring_of_integers k)) x)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPEC `k:A ring` FINITE_ADELE_RING_HAAR) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN
       `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`
       STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `topological_ring (finite_adele_ring(ring_of_integers(k:A
          ring)))
                      (finite_adele_topology(ring_of_integers k))` ASSUME_TAC
                          THENL
       [MATCH_MP_TAC TOPOLOGICAL_RING_FINITE_ADELE_RING THEN
        ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
      SUBGOAL_THEN `second_countable (finite_adele_topology(ring_of_integers(k:A
          ring)))`
        ASSUME_TAC THENL
       [MATCH_MP_TAC SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY THEN
        ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS];
            ALL_TAC] THEN
      MATCH_MP_TAC(GEN_ALL(REAL_RING `a * c = &1 /\ b * c = &1 ==> a:real = b`))
          THEN
      EXISTS_TAC
       `haar_modulus (ring_additive_group(finite_adele_ring(ring_of_integers(k:A
           ring))))
          (finite_adele_topology(ring_of_integers k))
          (ring_mul (finite_adele_ring(ring_of_integers k))
                    (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`ring_additive_group(finite_adele_ring(ring_of_integers(k:A ring)))`;
          `finite_adele_topology(ring_of_integers(k:A ring))`;
          `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
          `ring_mul (finite_adele_ring(ring_of_integers(k:A ring)))
            (ring_inv (finite_adele_ring(ring_of_integers(k:A ring)))
                  (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
          `ring_mul (finite_adele_ring(ring_of_integers(k:A ring)))
                  (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
         HAAR_MODULUS_COMPOSE) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FAHM_RMUL_AUT; FAHM_TOPRING_MUL_HOMEO; RING_UNIT_INV];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        TRANS_TAC EQ_TRANS
         `haar_modulus
             (ring_additive_group(finite_adele_ring(ring_of_integers(k:A
                 ring))))
            (finite_adele_topology(ring_of_integers k))
            (I:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC HMC THEN REWRITE_TAC[RING_ADDITIVE_GROUP; o_THM; I_THM]
             THEN
          X_GEN_TAC `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
          DISCH_TAC THEN
          ASM_SIMP_TAC[RING_MUL_ASSOC; RING_UNIT_IN_CARRIER; RING_UNIT_INV;
                       RING_MUL_LINV; RING_MUL_LID];
          MATCH_MP_TAC HAAR_MODULUS_ID THEN
          EXISTS_TAC
              `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`
                  THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`ring_of_integers(k:A ring)`;
        `ring_inv (finite_adele_ring(ring_of_integers(k:A ring)))
           (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
       FINITE_IDELE_NORM_MUL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
           RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS;
                     RING_UNIT_INV];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_SIMP_TAC[RING_MUL_LINV] THEN
      MATCH_MP_TAC FINITE_IDELE_NORM_INTEGRAL_UNITS THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
      MP_TAC(ISPEC
       `subring_generated (finite_adele_ring(ring_of_integers(k:A ring)))
          (integral_finite_adeles(ring_of_integers k))` RING_UNIT_1) THEN
      REWRITE_TAC[SUBRING_GENERATED]) in
  let FAHM_GOOD_MUL =
    let HMC = prove
     (`!(G:B group) (top:B topology) (f:B->B) (g:B->B).
         (!x. x IN group_carrier G ==> f x = g x)
         ==> haar_modulus G top f = haar_modulus G top g`,
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `!s. s SUBSET group_carrier (G:B group)
                        ==> IMAGE (f:B->B) s = IMAGE (g:B->B) s` ASSUME_TAC
                            THENL
       [POP_ASSUM MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[haar_modulus] THEN AP_TERM_TAC THEN ABS_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
      ABS_TAC THEN
      MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))`) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `IMAGE (f:B->B) s = IMAGE (g:B->B) s`
        (fun th -> REWRITE_TAC[th]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP MEASURE_FINITE_SUBSET_CARRIER) THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group])
          THEN
      ASM_REWRITE_TAC[]) in
    prove
     (`!(k:A ring) x y.
         number_field k /\
         ring_unit (finite_adele_ring(ring_of_integers k)) x /\
         ring_unit (finite_adele_ring(ring_of_integers k)) y /\
         haar_modulus (ring_additive_group(finite_adele_ring(ring_of_integers
             k)))
           (finite_adele_topology(ring_of_integers k))
           (ring_mul (finite_adele_ring(ring_of_integers k)) x) =
         finite_idele_norm (ring_of_integers k) x /\
         haar_modulus (ring_additive_group(finite_adele_ring(ring_of_integers
             k)))
           (finite_adele_topology(ring_of_integers k))
           (ring_mul (finite_adele_ring(ring_of_integers k)) y) =
         finite_idele_norm (ring_of_integers k) y
         ==> haar_modulus
              (ring_additive_group(finite_adele_ring(ring_of_integers k)))
              (finite_adele_topology(ring_of_integers k))
              (ring_mul (finite_adele_ring(ring_of_integers k))
                (ring_mul (finite_adele_ring(ring_of_integers k)) x y)) =
             finite_idele_norm (ring_of_integers k)
               (ring_mul (finite_adele_ring(ring_of_integers k)) x y)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPEC `k:A ring` FINITE_ADELE_RING_HAAR) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN
       `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`
       STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `topological_ring (finite_adele_ring(ring_of_integers(k:A
          ring)))
                      (finite_adele_topology(ring_of_integers k))` ASSUME_TAC
                          THENL
       [MATCH_MP_TAC TOPOLOGICAL_RING_FINITE_ADELE_RING THEN
        ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
      SUBGOAL_THEN `second_countable (finite_adele_topology(ring_of_integers(k:A
          ring)))`
        ASSUME_TAC THENL
       [MATCH_MP_TAC SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY THEN
        ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS];
            ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `haar_modulus (ring_additive_group(finite_adele_ring(ring_of_integers(k:A
           ring))))
          (finite_adele_topology(ring_of_integers k))
          (ring_mul (finite_adele_ring(ring_of_integers k))
                    (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) o
           ring_mul (finite_adele_ring(ring_of_integers k))
                    (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HMC THEN REWRITE_TAC[RING_ADDITIVE_GROUP; o_THM] THEN
        X_GEN_TAC `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_UNIT_IN_CARRIER];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`ring_additive_group(finite_adele_ring(ring_of_integers(k:A ring)))`;
        `finite_adele_topology(ring_of_integers(k:A ring))`;
        `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
        `ring_mul (finite_adele_ring(ring_of_integers(k:A ring)))
                  (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `ring_mul (finite_adele_ring(ring_of_integers(k:A ring)))
                  (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
       HAAR_MODULUS_COMPOSE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FAHM_RMUL_AUT; FAHM_TOPRING_MUL_HOMEO]; DISCH_THEN
           SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC FINITE_IDELE_NORM_MUL THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
          RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS]) in
  let FAHM_GOOD_STEP = prove
   (`!(k:A ring) b f.
       number_field k /\
       ring_unit (finite_adele_ring(ring_of_integers k)) b /\
       ring_unit (finite_adele_ring(ring_of_integers k)) f /\
       haar_modulus (ring_additive_group(finite_adele_ring(ring_of_integers k)))
         (finite_adele_topology(ring_of_integers k))
         (ring_mul (finite_adele_ring(ring_of_integers k))
           (ring_inv (finite_adele_ring(ring_of_integers k)) f)) =
       finite_idele_norm (ring_of_integers k)
         (ring_inv (finite_adele_ring(ring_of_integers k)) f) /\
       haar_modulus (ring_additive_group(finite_adele_ring(ring_of_integers k)))
         (finite_adele_topology(ring_of_integers k))
         (ring_mul (finite_adele_ring(ring_of_integers k))
           (ring_mul (finite_adele_ring(ring_of_integers k)) b f)) =
       finite_idele_norm (ring_of_integers k)
         (ring_mul (finite_adele_ring(ring_of_integers k)) b f)
       ==> haar_modulus
            (ring_additive_group(finite_adele_ring(ring_of_integers k)))
            (finite_adele_topology(ring_of_integers k))
            (ring_mul (finite_adele_ring(ring_of_integers k)) b) =
           finite_idele_norm (ring_of_integers k) b`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `b = ring_mul (finite_adele_ring(ring_of_integers(k:A ring)))
           (ring_mul (finite_adele_ring(ring_of_integers k))
             (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
             (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
           (ring_inv (finite_adele_ring(ring_of_integers k)) f)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_UNIT_IN_CARRIER; RING_INV;
                   RING_MUL_RINV; RING_MUL_RID];
      MATCH_MP_TAC FAHM_GOOD_MUL THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV]]) in
  let FAHM_FA_INTEGRAL_VAL = prove
   (`!(k:A ring) (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
       number_field k /\
       a IN ring_carrier(finite_adele_ring(ring_of_integers k))
       ==> (a IN integral_finite_adeles(ring_of_integers k) <=>
            !Q. prime_ideal (ring_of_integers k) Q /\
                ~(Q = {ring_0(ring_of_integers k)})
                ==> a Q = ring_0(fraction_ring
                           (adic_completion_ring (ring_of_integers k) Q)) \/
                    &0 <= finite_adele_valuation (ring_of_integers k) Q a)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT1 o
      REWRITE_RULE[CONJUNCT1 FINITE_ADELE_RING; IN_ELIM_THM;
                   IN_CARTESIAN_PRODUCT]) THEN
    DISCH_TAC THEN
    ASM_REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM]
        THEN
    EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:A->bool`) THEN
    ASM_SIMP_TAC[FINITE_ADELE_VALUATION_INTEGRAL]) in
  let FAHM_FA_UNIT_COMP = prove
   (`!(k:A ring) Q (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
       number_field k /\ prime_ideal (ring_of_integers k) Q /\
       ~(Q = {ring_0(ring_of_integers k)}) /\
       ring_unit (finite_adele_ring(ring_of_integers k)) e
       ==> field(fraction_ring(adic_completion_ring (ring_of_integers k) Q)) /\
           e Q IN ring_carrier(fraction_ring
                    (adic_completion_ring (ring_of_integers k) Q)) /\
           ~(e Q = ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) Q)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `Q:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; field_of_fractions] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GSYM FIELD_UNIT] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_UNIT_FINITE_ADELE_RING])
        THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:A->bool` o CONJUNCT2 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[]) in
  let FAHM_FA_EP_KERNEL = prove
   (`!(k:A ring) P (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (z:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
       number_field k /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0(ring_of_integers k)}) /\
       ring_unit (finite_adele_ring(ring_of_integers k)) e /\
       finite_adele_valuation (ring_of_integers k) P e = &1 /\
       (!Q. prime_ideal (ring_of_integers k) Q /\
            ~(Q = {ring_0(ring_of_integers k)}) /\ ~(Q = P)
            ==> finite_adele_valuation (ring_of_integers k) Q e = &0) /\
       z IN integral_finite_adeles(ring_of_integers k)
       ==> (z IN IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) e)
                       (integral_finite_adeles(ring_of_integers k)) <=>
            z P = ring_0(fraction_ring
                     (adic_completion_ring (ring_of_integers k) P)) \/
            &1 <= finite_adele_valuation (ring_of_integers k) P z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
        x IN integral_finite_adeles(ring_of_integers k)
        ==> x IN ring_carrier(finite_adele_ring(ring_of_integers k))`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `ring_of_integers(k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
         THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[subring_of]) THEN
      REWRITE_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!Q (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) y.
        prime_ideal (ring_of_integers k) Q /\
        ~(Q = {ring_0(ring_of_integers k)})
        ==> ring_mul (finite_adele_ring(ring_of_integers k)) x y Q =
            ring_mul (fraction_ring(adic_completion_ring (ring_of_integers k)
                Q))
                     (x Q) (y Q)`
    ASSUME_TAC THENL
     [SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM]; ALL_TAC] THEN
    EQ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN DISCH_THEN(X_CHOOSE_THEN
       `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[] THEN
      ASM_CASES_TAC `(y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P =
        ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P))`
            THENL
       [DISJ1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO; FAHM_FA_UNIT_COMP];
        DISJ2_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) FINITE_ADELE_VALUATION_MUL o
        rand o snd) THEN
      ASM_SIMP_TAC[FAHM_FA_UNIT_COMP; RING_UNIT_IN_CARRIER] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL [`k:A ring`;
        `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
        FAHM_FA_INTEGRAL_VAL) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `P:A->bool`) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    SUBGOAL_THEN
     `ring_unit (finite_adele_ring(ring_of_integers k))
        (ring_inv (finite_adele_ring(ring_of_integers k))
          (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_INV]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul (finite_adele_ring(ring_of_integers k))
      (ring_inv (finite_adele_ring(ring_of_integers k))
        (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
      (z:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_UNIT_IN_CARRIER; RING_MUL_RINV;
                   RING_MUL_LID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `ring_mul (finite_adele_ring(ring_of_integers k))
        (ring_inv (finite_adele_ring(ring_of_integers k))
          (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
        (z:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
      FAHM_FA_INTEGRAL_VAL) THEN
    ASM_SIMP_TAC[RING_MUL; RING_UNIT_IN_CARRIER] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`;
      `ring_inv (finite_adele_ring(ring_of_integers k))
        (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
      FAHM_FA_UNIT_COMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) Q =
      ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) Q))` THENL
     [DISJ1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]; DISJ2_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FINITE_ADELE_VALUATION_MUL o
      rand o snd) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; FINITE_ADELE_VALUATION_INV] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`k:A ring`;
      `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      FAHM_FA_INTEGRAL_VAL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Q:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `Q:A->bool = P` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC]) in
  let FAHM_MUL_IMAGE_OCS = prove
   (`!(r:A ring) top s c. topological_ring r top /\ ring_unit r c /\
       s subring_of r /\ open_in top s /\ compact_in top s
       ==> IMAGE (ring_mul r c) s subgroup_of ring_additive_group r /\
           open_in top (IMAGE (ring_mul r c) s) /\
           compact_in top (IMAGE (ring_mul r c) s)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `homeomorphic_map (top,top) (ring_mul (r:A ring) c)`
    ASSUME_TAC THENL [ASM_MESON_TAC[FAHM_TOPRING_MUL_HOMEO]; ALL_TAC] THEN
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
  let FAHM_RESIDUE_CARD = prove
   (`!(k:A ring) P.
       number_field k /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0(ring_of_integers k)})
       ==> FINITE(ring_carrier(quotient_ring
                   (adic_completion_ring (ring_of_integers k) P)
                   (ideal_generated (adic_completion_ring (ring_of_integers k)
                       P)
                     (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
                            P)))) /\
           CARD(ring_carrier(quotient_ring
                   (adic_completion_ring (ring_of_integers k) P)
                   (ideal_generated (adic_completion_ring (ring_of_integers k)
                       P)
                     (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
                            P)))) =
           ideal_norm (ring_of_integers k) P`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P = {ring_0(k:A ring)})` ASSUME_TAC THENL
     [UNDISCH_TAC `~(P = {ring_0(ring_of_integers(k:A ring))})` THEN
      REWRITE_TAC[ring_of_integers; SUBRING_GENERATED]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
      NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_CARD_EQ) THEN
    REWRITE_TAC[ideal_norm] THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_MESON_TAC[CARD_FINITE_CONG];
      DISCH_TAC THEN MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_REWRITE_TAC[]]) in
  let FAHM_FA_RESIDUE_VAL = prove
   (`!(k:A ring) P (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (u:num->A->bool).
       number_field k /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0(ring_of_integers k)}) /\
       u IN ring_carrier(adic_completion_ring (ring_of_integers k) P) /\
       x P = ring_fractionate (adic_completion_ring (ring_of_integers k) P)
              {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
              u
       ==> (x P = ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) P)) \/
            &1 <= finite_adele_valuation (ring_of_integers k) P x <=>
            u IN ideal_generated (adic_completion_ring (ring_of_integers k) P)
                  (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers k) (P:A->bool)`;
      `fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
      `ring_fractionate (adic_completion_ring (ring_of_integers k) P)
        {a | ring_regular (adic_completion_ring (ring_of_integers k)
                            (P:A->bool)) a}`;
      `ideal_generated (adic_completion_ring (ring_of_integers k) P)
        (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
               (P:A->bool))`;
      `1`] DVR_DEDEKIND_VALUATION_IDEAL_POW) THEN
    ASM_SIMP_TAC[IDEAL_POW_1; MAXIMAL_IMP_RING_IDEAL] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
      `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`) THEN
    REWRITE_TAC[finite_adele_valuation] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    SUBGOAL_THEN
     `ring_fractionate (adic_completion_ring (ring_of_integers k) P)
        {a | ring_regular (adic_completion_ring (ring_of_integers k)
                            (P:A->bool)) a} u
      IN ring_carrier(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) P))`
    (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `adic_completion_ring (ring_of_integers k) (P:A->bool)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `v:num->A->bool` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `u:num->A->bool = v` (fun th -> ASM_REWRITE_TAC[th]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`adic_completion_ring (ring_of_integers k) (P:A->bool)`;
        `ideal_generated (adic_completion_ring (ring_of_integers k) P)
          (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
                 (P:A->bool))`] RING_IDEAL_IMP_SUBSET) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; SUBSET];
      DISCH_TAC THEN EXISTS_TAC `u:num->A->bool` THEN ASM_REWRITE_TAC[]]) in
  let FAHM_SECTION_COSET_EQ = prove
   (`!(k:A ring) P (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (s:(num->A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (u:num->A->bool) v.
       number_field k /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0(ring_of_integers k)}) /\
       ring_unit (finite_adele_ring(ring_of_integers k)) e /\
       finite_adele_valuation (ring_of_integers k) P e = &1 /\
       (!Q. prime_ideal (ring_of_integers k) Q /\
            ~(Q = {ring_0(ring_of_integers k)}) /\ ~(Q = P)
            ==> finite_adele_valuation (ring_of_integers k) Q e = &0) /\
       (!w. w IN ring_carrier(adic_completion_ring (ring_of_integers k) P)
            ==> s w IN integral_finite_adeles(ring_of_integers k) /\
                s w P =
                ring_fractionate (adic_completion_ring (ring_of_integers k) P)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) P) a} w) /\
       u IN ring_carrier(adic_completion_ring (ring_of_integers k) P) /\
       v IN ring_carrier(adic_completion_ring (ring_of_integers k) P)
       ==> (left_coset (ring_additive_group(finite_adele_ring(ring_of_integers
           k)))
             (s u) (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) e)
                          (integral_finite_adeles(ring_of_integers k))) =
            left_coset (ring_additive_group(finite_adele_ring(ring_of_integers
                k)))
             (s v) (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) e)
                          (integral_finite_adeles(ring_of_integers k))) <=>
            ring_coset (adic_completion_ring (ring_of_integers k) P)
             (ideal_generated (adic_completion_ring (ring_of_integers k) P)
               (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)) u =
            ring_coset (adic_completion_ring (ring_of_integers k) P)
             (ideal_generated (adic_completion_ring (ring_of_integers k) P)
               (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)) v)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
        THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
              (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
            (integral_finite_adeles(ring_of_integers k)) subgroup_of
      ring_additive_group(finite_adele_ring(ring_of_integers(k:A ring)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`finite_adele_ring(ring_of_integers(k:A ring))`;
                     `finite_adele_topology(ring_of_integers(k:A ring))`;
                     `integral_finite_adeles(ring_of_integers(k:A ring))`;
                     `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
         FAHM_MUL_IMAGE_OCS) THEN
      ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
                   INTEGRAL_FINITE_ADELES_SUBRING;
                   OPEN_IN_INTEGRAL_FINITE_ADELES] THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
        ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
        SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
        x IN integral_finite_adeles(ring_of_integers k)
        ==> x IN ring_carrier(finite_adele_ring(ring_of_integers(k:A ring)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `ring_of_integers(k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
         THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[subring_of]) THEN
      REWRITE_TAC[SUBSET]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LEFT_COSET_EQ o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_ADDITIVE_GROUP]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `P:A->bool`;
      `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `ring_add (finite_adele_ring(ring_of_integers(k:A ring)))
        (ring_neg (finite_adele_ring(ring_of_integers k))
          ((s:(num->A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool)
           u))
        (s (v:num->A->bool))`] FAHM_FA_EP_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MP_TAC(ISPEC `ring_of_integers(k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
         THEN
      REWRITE_TAC[subring_of] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `P:A->bool`;
      `ring_add (finite_adele_ring(ring_of_integers(k:A ring)))
        (ring_neg (finite_adele_ring(ring_of_integers k))
          ((s:(num->A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool)
           u))
        (s (v:num->A->bool))`;
      `ring_sub (adic_completion_ring (ring_of_integers(k:A ring)) P)
        (v:num->A->bool) u`] FAHM_FA_RESIDUE_VAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB] THEN MP_TAC(ISPECL
       [`adic_completion_ring (ring_of_integers(k:A ring)) (P:A->bool)`;
        `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring))
                        (P:A->bool))`;
        `ring_fractionate (adic_completion_ring (ring_of_integers(k:A ring))
                            (P:A->bool))
          {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`]
       RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        ASM_SIMP_TAC[th; FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM]) THEN
      REWRITE_TAC[ring_sub] THEN MATCH_MP_TAC RING_ADD_SYM THEN
      ASM_SIMP_TAC[RING_NEG];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers(k:A ring)) (P:A->bool)`;
      `ideal_generated (adic_completion_ring (ring_of_integers(k:A ring)) P)
        (IMAGE (adic_completion_ring_map (ring_of_integers k) P) (P:A->bool))`;
      `v:num->A->bool`; `u:num->A->bool`] RING_COSET_EQ) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN MESON_TAC[]) in
  let FAHM_COSET_COUNT = prove
   (`!(k:A ring) P (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (s:(num->A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool).
       number_field k /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0(ring_of_integers k)}) /\
       ring_unit (finite_adele_ring(ring_of_integers k)) e /\
       finite_adele_valuation (ring_of_integers k) P e = &1 /\
       (!Q. prime_ideal (ring_of_integers k) Q /\
            ~(Q = {ring_0(ring_of_integers k)}) /\ ~(Q = P)
            ==> finite_adele_valuation (ring_of_integers k) Q e = &0) /\
       (!w. w IN ring_carrier(adic_completion_ring (ring_of_integers k) P)
            ==> s w IN integral_finite_adeles(ring_of_integers k) /\
                s w P =
                ring_fractionate (adic_completion_ring (ring_of_integers k) P)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) P) a} w)
       ==> FINITE {left_coset
           (ring_additive_group(finite_adele_ring(ring_of_integers k))) x
            (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) e)
                    (integral_finite_adeles(ring_of_integers k))) | x |
            x IN integral_finite_adeles(ring_of_integers k)} /\
           CARD {left_coset
               (ring_additive_group(finite_adele_ring(ring_of_integers k))) x
            (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) e)
                    (integral_finite_adeles(ring_of_integers k))) | x |
            x IN integral_finite_adeles(ring_of_integers k)} =
           ideal_norm (ring_of_integers k) P`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
        THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
              (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
            (integral_finite_adeles(ring_of_integers k)) subgroup_of
      ring_additive_group(finite_adele_ring(ring_of_integers(k:A ring)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`finite_adele_ring(ring_of_integers(k:A ring))`;
                     `finite_adele_topology(ring_of_integers(k:A ring))`;
                     `integral_finite_adeles(ring_of_integers(k:A ring))`;
                     `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
         FAHM_MUL_IMAGE_OCS) THEN
      ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
                   INTEGRAL_FINITE_ADELES_SUBRING;
                   OPEN_IN_INTEGRAL_FINITE_ADELES] THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
        ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
        SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
        x IN integral_finite_adeles(ring_of_integers k)
        ==> x IN ring_carrier(finite_adele_ring(ring_of_integers(k:A ring)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `ring_of_integers(k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
         THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[subring_of]) THEN
      REWRITE_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{left_coset (ring_additive_group(finite_adele_ring(ring_of_integers k))) x
            (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) e)
                    (integral_finite_adeles(ring_of_integers k))) | x |
            x IN integral_finite_adeles(ring_of_integers k)} =
      IMAGE (\u. left_coset
          (ring_additive_group(finite_adele_ring(ring_of_integers k)))
          ((s:(num->A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool) u)
                 (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) e)
                    (integral_finite_adeles(ring_of_integers k))))
            (ring_carrier(adic_completion_ring (ring_of_integers(k:A ring))
                (P:A->bool)))`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `c:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
      EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN
           `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
               STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN
         `?w. w IN ring_carrier(adic_completion_ring (ring_of_integers(k:A
             ring)) (P:A->bool)) /\
              (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P =
              ring_fractionate (adic_completion_ring (ring_of_integers(k:A
                  ring)) (P:A->bool))
               {a | ring_regular (adic_completion_ring (ring_of_integers k) P)
                   a}
               w`
        STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
             integral_finite_adeles(ring_of_integers k)` THEN
          REWRITE_TAC[integral_finite_adeles; cartesian_product; IN_ELIM_THM]
              THEN
          DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
          ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
          ALL_TAC] THEN
        EXISTS_TAC `w:num->A->bool` THEN ASM_REWRITE_TAC[] THEN
        W(MP_TAC o PART_MATCH (lhand o rand) LEFT_COSET_EQ o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[RING_ADDITIVE_GROUP]; DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
        MP_TAC(ISPECL
         [`k:A ring`; `P:A->bool`;
             `(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
          `ring_add (finite_adele_ring(ring_of_integers(k:A ring)))
            (ring_neg (finite_adele_ring(ring_of_integers k))
                (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
            ((s:(num->A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                (w:num->A->bool))`] FAHM_FA_EP_KERNEL) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPEC `ring_of_integers(k:A ring)`
            INTEGRAL_FINITE_ADELES_SUBRING) THEN
          REWRITE_TAC[subring_of] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        DISJ1_TAC THEN
        ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
        MATCH_MP_TAC RING_ADD_LNEG THEN ASM_SIMP_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `w:num->A->bool` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC
            `(s:(num->A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                (w:num->A->bool)` THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] FAHM_RESIDUE_CARD) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers(k:A ring)) (P:A->bool)`;
      `ideal_generated (adic_completion_ring (ring_of_integers(k:A ring)) P)
        (IMAGE (adic_completion_ring_map (ring_of_integers k) P) (P:A->bool))`]
            QUOTIENT_RING_CARRIER) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[SIMPLE_IMAGE; ETA_AX] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\u. left_coset (ring_additive_group(finite_adele_ring(ring_of_integers
         k)))
             ((s:(num->A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                 u)
                 (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) e)
                    (integral_finite_adeles(ring_of_integers k)))`;
      `ring_coset (adic_completion_ring (ring_of_integers(k:A ring))
          (P:A->bool))
        (ideal_generated (adic_completion_ring (ring_of_integers(k:A ring)) P)
        (IMAGE (adic_completion_ring_map (ring_of_integers k) P) (P:A->bool)))`;
      `ring_carrier(adic_completion_ring (ring_of_integers(k:A ring))
          (P:A->bool))`] CARD_EQ_IMAGES) THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`u:num->A->bool`; `v:num->A->bool`] THEN
      STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC FAHM_SECTION_COSET_EQ THEN ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> MP_TAC(MATCH_MP CARD_FINITE_CONG th) THEN
                           ASSUME_TAC th)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `CARD(IMAGE (ring_coset (adic_completion_ring (ring_of_integers k) P)
                   (ideal_generated (adic_completion_ring (ring_of_integers k)
                       P)
                     (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
                            P)))
                 (ring_carrier(adic_completion_ring
                   (ring_of_integers(k:A ring)) (P:A->bool))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]])
         in
  let FAHM_HAAR_INDEX = prove
   (`!G (top:B topology) m h c.
          haar_measure G top m /\ h subgroup_of G /\ open_in top h /\
          c subgroup_of G /\ h SUBSET c /\
          FINITE {left_coset G x h |x| x IN c} /\ c IN measure_finite m
          ==> measure_value m c =
              &(CARD {left_coset G x h |x| x IN c}) * measure_value m h`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(c:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:B. x IN c ==> left_coset G x h SUBSET c` ASSUME_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      REWRITE_TAC[left_coset; group_setmul; SUBSET; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `z:B` THEN
      DISCH_THEN(X_CHOOSE_THEN `x':B` (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC))
          THEN
      ASM_SMT_TAC[subgroup_of; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `UNIONS {left_coset G x h |x| (x:B) IN c} = c` ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN EXISTS_TAC `x:B` THEN
      ASM_SMT_TAC[IN_LEFT_COSET_SELF; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:B measure_space`; `\s:B->bool. s`;
                   `{left_coset G x h |x| (x:B) IN c}`]
           MEASURE_VALUE_FINITE_DISJOINT_UNIONS) THEN
    REWRITE_TAC[IMAGE_ID] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `c:B->bool` THEN
        ASM_SIMP_TAC[] THEN ASM_MESON_TAC[HAAR_MEASURE_LEFT_COSET; SUBSET];
        REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        ASM_SMT_TAC[LEFT_COSETS_EQ; SUBSET]];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GSYM SUM_CONST] THEN MATCH_MP_TAC SUM_EQ THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN BETA_TAC THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_SMT_TAC[HAAR_MEASURE_LEFT_COSET; SUBSET]) in
  let FAHM_IMAGE_MUL_1 = prove
   (`!(r:A ring) s. s SUBSET ring_carrier r ==> IMAGE (ring_mul r (ring_1 r)) s
       = s`,
    REWRITE_TAC[SUBSET; EXTENSION; IN_IMAGE] THEN MESON_TAC[RING_MUL_LID]) in
  let FAHM_FA_MOD_INDEX = prove
   (`!(k:A ring) b.
       number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) b /\
       IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) b)
             (integral_finite_adeles(ring_of_integers k)) SUBSET
       integral_finite_adeles(ring_of_integers k) /\
       FINITE {left_coset
                (ring_additive_group(finite_adele_ring(ring_of_integers k))) x
                (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) b)
                       (integral_finite_adeles(ring_of_integers k))) |x|
               x IN integral_finite_adeles(ring_of_integers k)}
       ==> haar_modulus
            (ring_additive_group(finite_adele_ring(ring_of_integers k)))
            (finite_adele_topology(ring_of_integers k))
            (ring_mul (finite_adele_ring(ring_of_integers k)) b) =
           inv(&(CARD
             {left_coset
                (ring_additive_group(finite_adele_ring(ring_of_integers k))) x
                (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) b)
                       (integral_finite_adeles(ring_of_integers k))) |x|
              x IN integral_finite_adeles(ring_of_integers k)}))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FAHM_FA_MODULUS_OHAT THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`
    THEN DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `topological_ring (finite_adele_ring(ring_of_integers(k:A
        ring)))
                    (finite_adele_topology(ring_of_integers k)) /\
                  compact_in (finite_adele_topology(ring_of_integers(k:A ring)))
                    (integral_finite_adeles(ring_of_integers k)) /\
                  integral_finite_adeles(ring_of_integers(k:A ring)) SUBSET
                    ring_carrier(finite_adele_ring(ring_of_integers k)) /\
                  ring_0(finite_adele_ring(ring_of_integers(k:A ring))) IN
                    integral_finite_adeles(ring_of_integers k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
        ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
        SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral_finite_adeles(ring_of_integers(k:A ring)) IN measure_finite
       (m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers
           k)))
         (finite_adele_topology(ring_of_integers(k:A ring)))
         (m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space)` THEN
      ASM_SIMP_TAC[haar_measure; radon_measure];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`finite_adele_ring(ring_of_integers(k:A ring))`;
                   `finite_adele_topology(ring_of_integers(k:A ring))`;
                   `integral_finite_adeles(ring_of_integers(k:A ring))`;
                   `ring_1(finite_adele_ring(ring_of_integers(k:A ring)))`]
                  FAHM_MUL_IMAGE_OCS) THEN
    MP_TAC(ISPECL [`finite_adele_ring(ring_of_integers(k:A ring))`;
                   `finite_adele_topology(ring_of_integers(k:A ring))`;
                   `integral_finite_adeles(ring_of_integers(k:A ring))`;
                   `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
                  FAHM_MUL_IMAGE_OCS) THEN
    ASM_SIMP_TAC[RING_UNIT_1; INTEGRAL_FINITE_ADELES_SUBRING; FAHM_IMAGE_MUL_1;
                 OPEN_IN_INTEGRAL_FINITE_ADELES] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ring_additive_group(finite_adele_ring(ring_of_integers(k:A ring)))`;
      `finite_adele_topology(ring_of_integers(k:A ring))`;
      `m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
      `IMAGE (ring_mul (finite_adele_ring(ring_of_integers(k:A ring)))
               (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
             (integral_finite_adeles(ring_of_integers k))`;
      `integral_finite_adeles(ring_of_integers(k:A ring))`] FAHM_HAAR_INDEX)
          THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(REAL_FIELD `~((n:real) = &0) ==> (x:real) = inv n * (n * x)`)
        THEN
    ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0; SIMPLE_IMAGE; IMAGE_EQ_EMPTY] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN ASM_MESON_TAC[]) in
  let FAHM_SECTION_INTEGRAL = prove
   (`!(k:A ring) P (u:num->A->bool).
       prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0(ring_of_integers k)}) /\
       u IN ring_carrier(adic_completion_ring (ring_of_integers k) P)
       ==> RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                            ~(Q = {ring_0(ring_of_integers k)})}
            (\Q. if Q = P
                 then ring_fractionate (adic_completion_ring (ring_of_integers
                     k) P)
                       {a | ring_regular
                             (adic_completion_ring (ring_of_integers k) P) a} u
                 else ring_0(fraction_ring
                              (adic_completion_ring (ring_of_integers k) Q)))
           IN integral_finite_adeles(ring_of_integers k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[integral_finite_adeles; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `Q:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `ring_0(adic_completion_ring (ring_of_integers (k:A ring)) (Q:A->bool))`
           THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN SIMP_TAC[RING_FRACTIONATE_EQ_0; RING_0];
        REWRITE_TAC[RING_0]]]) in
  let FAHM_UNIFORMIZER_MODULUS = prove
   (`!(k:A ring) P (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
       number_field k /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0(ring_of_integers k)}) /\
       ring_unit (finite_adele_ring(ring_of_integers k)) e /\
       finite_adele_valuation (ring_of_integers k) P e = &1 /\
       (!Q. prime_ideal (ring_of_integers k) Q /\
            ~(Q = {ring_0(ring_of_integers k)}) /\ ~(Q = P)
            ==> finite_adele_valuation (ring_of_integers k) Q e = &0) /\
       finite_idele_norm (ring_of_integers k) e =
       inv(&(ideal_norm (ring_of_integers k) P))
       ==> haar_modulus
            (ring_additive_group(finite_adele_ring(ring_of_integers k)))
            (finite_adele_topology(ring_of_integers k))
            (ring_mul (finite_adele_ring(ring_of_integers k)) e) =
           finite_idele_norm (ring_of_integers k) e`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `P:A->bool`;
      `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `\u:num->A->bool.
        RESTRICTION {Q | prime_ideal (ring_of_integers(k:A ring)) Q /\
                         ~(Q = {ring_0(ring_of_integers k)})}
         (\Q. if Q = (P:A->bool)
              then ring_fractionate (adic_completion_ring (ring_of_integers k)
                  P)
                    {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) P) a} u
              else ring_0(fraction_ring
                           (adic_completion_ring (ring_of_integers k) Q)))`]
      FAHM_COSET_COUNT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:num->A->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[FAHM_SECTION_INTEGRAL] THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
      STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
     FAHM_FA_MOD_INDEX) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [SUBGOAL_THEN
       `(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        ring_carrier(finite_adele_ring(ring_of_integers(k:A ring)))`
      ASSUME_TAC THENL [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        integral_finite_adeles(ring_of_integers(k:A ring))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`k:A ring`; `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
         FAHM_FA_INTEGRAL_VAL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN DISJ2_TAC THEN
        ASM_CASES_TAC `Q:A->bool = P` THEN ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPEC `ring_of_integers(k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
          THEN
      REWRITE_TAC[subring_of; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]) in
  prove
   (`!(k:A ring) b.
          number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) b
          ==> haar_modulus
               (ring_additive_group(finite_adele_ring(ring_of_integers k)))
               (finite_adele_topology(ring_of_integers k))
               (ring_mul (finite_adele_ring(ring_of_integers k)) b) =
              finite_idele_norm (ring_of_integers k) b`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!Q x y. prime_ideal (ring_of_integers(k:A ring)) Q /\
              ~(Q = {ring_0(ring_of_integers k)}) /\
              ring_unit (finite_adele_ring(ring_of_integers k)) x /\
              ring_unit (finite_adele_ring(ring_of_integers k)) y
              ==> finite_adele_valuation (ring_of_integers k) Q
                    (ring_mul (finite_adele_ring(ring_of_integers k)) x y) =
                  finite_adele_valuation (ring_of_integers k) Q x +
                  finite_adele_valuation (ring_of_integers k) Q y`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_ADELE_VALUATION_MUL THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; FINITE_IDELE_COMPONENT_NONZERO;
                   DEDEKIND_RING_OF_INTEGERS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!Q x. prime_ideal (ring_of_integers(k:A ring)) Q /\
            ~(Q = {ring_0(ring_of_integers k)}) /\
            ring_unit (finite_adele_ring(ring_of_integers k)) x
            ==> finite_adele_valuation (ring_of_integers k) Q
                  (ring_inv (finite_adele_ring(ring_of_integers k)) x) =
                --(finite_adele_valuation (ring_of_integers k) Q x)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_ADELE_VALUATION_INV THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!S. FINITE S
          ==> S SUBSET {Q | prime_ideal (ring_of_integers(k:A ring)) Q /\
                            ~(Q = {ring_0(ring_of_integers k)})}
              ==> !c. ring_unit (finite_adele_ring(ring_of_integers k)) c /\
                      {Q | prime_ideal (ring_of_integers k) Q /\
                         ~(Q = {ring_0(ring_of_integers k)}) /\
                         ~(finite_adele_valuation (ring_of_integers k) Q c =
                             &0)} SUBSET S
                      ==> haar_modulus
                    (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                     (finite_adele_topology(ring_of_integers k))
                     (ring_mul (finite_adele_ring(ring_of_integers k)) c) =
                    finite_idele_norm (ring_of_integers k) c`
    (MP_TAC o SPEC
      `{Q | prime_ideal (ring_of_integers(k:A ring)) Q /\
            ~(Q = {ring_0(ring_of_integers k)}) /\
            ~(finite_adele_valuation (ring_of_integers k) Q
                (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) = &0)}`)
                    THENL
     [ALL_TAC;
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_ADELE_VALUATION_FINITE; DEDEKIND_RING_OF_INTEGERS];
        ALL_TAC] THEN
      ANTS_TAC THENL [SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC
          `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`) THEN
              ASM_REWRITE_TAC[SUBSET_REFL]] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN BETA_TAC THEN CONJ_TAC THENL
     [DISCH_TAC THEN X_GEN_TAC
         `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC FAHM_GOOD_BASE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `Q:A->bool` o GEN_REWRITE_RULE I [SUBSET])
          THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`P:A->bool`; `S:(A->bool)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "outer0") STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[INSERT_SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN
    REMOVE_THEN "outer0" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "outer") THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      FINITE_IDELE_UNIFORMIZER) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
        STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `haar_modulus
        (ring_additive_group(finite_adele_ring(ring_of_integers(k:A ring))))
                     (finite_adele_topology(ring_of_integers k))
                     (ring_mul (finite_adele_ring(ring_of_integers k))
                         (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
                    finite_idele_norm (ring_of_integers k)
                        (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
                            ASSUME_TAC THENL
     [MATCH_MP_TAC FAHM_UNIFORMIZER_MODULUS THEN EXISTS_TAC `P:A->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `haar_modulus
        (ring_additive_group(finite_adele_ring(ring_of_integers(k:A ring))))
                     (finite_adele_topology(ring_of_integers k))
                     (ring_mul (finite_adele_ring(ring_of_integers k)) (ring_inv
                         (finite_adele_ring(ring_of_integers(k:A ring)))
                          (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))) =
                    finite_idele_norm (ring_of_integers k) (ring_inv
                        (finite_adele_ring(ring_of_integers(k:A ring)))
                            (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FAHM_GOOD_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!c f. ring_unit (finite_adele_ring(ring_of_integers(k:A ring))) c /\
            ring_unit (finite_adele_ring(ring_of_integers k)) f /\
            (!Q. prime_ideal (ring_of_integers k) Q /\
                 ~(Q = {ring_0(ring_of_integers k)}) /\ ~(Q = P)
                 ==> finite_adele_valuation (ring_of_integers k) Q f = &0) /\
            {Q | prime_ideal (ring_of_integers k) Q /\
                         ~(Q = {ring_0(ring_of_integers k)}) /\
                         ~(finite_adele_valuation (ring_of_integers k) Q c =
                             &0)} SUBSET (P:A->bool) INSERT S
            ==> {Q | prime_ideal (ring_of_integers k) Q /\
                         ~(Q = {ring_0(ring_of_integers k)}) /\
                         ~(finite_adele_valuation (ring_of_integers k) Q
                             (ring_mul (finite_adele_ring(ring_of_integers k)) c
                                 f) = &0)} SUBSET
                P INSERT S`
    (LABEL_TAC "supp") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT] THEN X_GEN_TAC `Q:A->bool`
          THEN
      ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `finite_adele_valuation (ring_of_integers(k:A ring)) (Q:A->bool)
          (ring_mul (finite_adele_ring(ring_of_integers k))
              (c:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                  (f:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
        finite_adele_valuation (ring_of_integers k) Q c`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
       [ASM_SIMP_TAC[INT_ADD_RID]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `Q:A->bool` o GEN_REWRITE_RULE I [SUBSET])
          THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_INSERT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n c. ring_unit (finite_adele_ring(ring_of_integers(k:A ring))) c /\
            {Q | prime_ideal (ring_of_integers k) Q /\
                         ~(Q = {ring_0(ring_of_integers k)}) /\
                         ~(finite_adele_valuation (ring_of_integers k) Q c =
                             &0)} SUBSET (P:A->bool) INSERT S /\
            abs(finite_adele_valuation (ring_of_integers k) P c) = &n
            ==> haar_modulus
                (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                     (finite_adele_topology(ring_of_integers k))
                     (ring_mul (finite_adele_ring(ring_of_integers k)) c) =
                    finite_idele_norm (ring_of_integers k) c`
    (fun th -> X_GEN_TAC `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        STRIP_TAC THEN
               MP_TAC(SPECL
                [`num_of_int(abs(finite_adele_valuation
                    (ring_of_integers(k:A ring)) (P:A->bool)
                        (c:(A->bool)->(num->A->bool)#(num->A->bool)->bool)))`;
                 `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] th) THEN
               ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS]) THEN
    INDUCT_TAC THENL
     [X_GEN_TAC `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
         STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [INT_ABS_ZERO]) THEN DISCH_TAC
          THEN
      REMOVE_THEN "outer" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE
       `!(s:(A->bool)->bool) t (p:A->bool).
           s SUBSET p INSERT t /\ ~(p IN s) ==> s SUBSET t`) THEN
      EXISTS_TAC `P:A->bool` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      FIRST_X_ASSUM(LABEL_TAC "ih") THEN
      X_GEN_TAC `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
          STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_SUC]) THEN
      ASM_CASES_TAC
       `&0 < finite_adele_valuation (ring_of_integers(k:A ring)) (P:A->bool)
           (c:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
      THENL
       [MATCH_MP_TAC FAHM_GOOD_STEP THEN
        EXISTS_TAC `ring_inv (finite_adele_ring(ring_of_integers(k:A ring)))
            (e:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
        ASM_SIMP_TAC[RING_UNIT_INV; RING_INV_INV] THEN
        USE_THEN "ih" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
          USE_THEN "supp" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_UNIT_INV;
              INT_NEG_0];
          ASM_SIMP_TAC[RING_UNIT_INV] THEN
          UNDISCH_TAC `&0 < finite_adele_valuation (ring_of_integers(k:A ring))
              (P:A->bool) (c:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
                  THEN
          UNDISCH_TAC `abs(finite_adele_valuation (ring_of_integers(k:A ring))
              (P:A->bool) (c:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
                  &n + &1` THEN INT_ARITH_TAC];
        MATCH_MP_TAC FAHM_GOOD_STEP THEN EXISTS_TAC
            `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
                ASM_REWRITE_TAC[] THEN
        USE_THEN "ih" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_UNIT_MUL];
          USE_THEN "supp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[] THEN
          UNDISCH_TAC `~(&0 < finite_adele_valuation (ring_of_integers(k:A
              ring)) (P:A->bool)
                  (c:(A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
          UNDISCH_TAC `abs(finite_adele_valuation (ring_of_integers(k:A ring))
              (P:A->bool) (c:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
                  &n + &1` THEN INT_ARITH_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* FINITE_ADELE_SET_INTEGRAL_CHARACTER_COMPACT_SUBGROUP.                     *)
(* For a Haar measure m of the finite adeles, psi with psi(x + y) = psi x *  *)
(* psi y, a compact subgroup K and an adele xi, the integral over K of       *)
(* psi(xi * z) is the measure of K if psi(xi * z) = 1 on K, and 0 otherwise  *)
(* (the translate by z0 IN K with psi(xi * z0) <> 1 multiplies the integral  *)
(* by psi(xi * z0); a non-integrable function has integral 0).               *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_SET_INTEGRAL_CHARACTER_COMPACT_SUBGROUP =
  let FASI_TRANSLATE = prove
   (`!G (m:A measure_space) a (h:A->real^N).
          left_invariant_measure G m /\ a IN group_carrier G
          ==> (measure_integrable m (\x. h(group_mul G a x)) <=>
               measure_integrable m h) /\
              measure_integral m (\x. h(group_mul G a x)) =
              measure_integral m h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. (measure_real_integrable m (\x. (h:A->real^N)(group_mul G a x)$i) <=>
           measure_real_integrable m (\x. h x$i)) /\
          measure_real_integral m (\x. h(group_mul G a x)$i) =
          measure_real_integral m (\x. h x$i)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                     `\x. (h:A->real^N) x$i`]
             LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[measure_integrable; measure_integral]]) in
  let FASI_GENERAL = prove
   (`!(r:B ring) top (m:B measure_space) (psi:B->complex) K xi.
          haar_measure (ring_additive_group r) top m /\
          (!x y. x IN ring_carrier r /\ y IN ring_carrier r
                 ==> psi(ring_add r x y) = psi x * psi y) /\
          K subgroup_of ring_additive_group r /\ compact_in top K /\
          xi IN ring_carrier r
          ==> measure_integral m
               (\z. if z IN K then psi(ring_mul r xi z) else Cx(&0)) =
              (if (!z. z IN K ==> psi(ring_mul r xi z) = Cx(&1))
               then Cx(measure_value m K) else Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    SUBGOAL_THEN `(K:B->bool) IN measure_finite m` ASSUME_TAC THENL
     [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(K:B->bool) SUBSET ring_carrier r /\
      (!x y. x IN K /\ y IN K ==> ring_add r x y IN K) /\
      (!x. x IN K ==> ring_neg r x IN K)`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[subgroup_of; RING_ADDITIVE_GROUP]) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [MP_TAC(ISPECL [`m:B measure_space`; `K:B->bool`; `Cx(&1)`]
             MEASURE_INTEGRAL_INDICATOR_CONST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC(MESON[]
       `(c:complex) = a /\ (b:complex) = d ==> a = b ==> c = d`) THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:B` THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[COMPLEX_VEC_0];
        REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_RID]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:B` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC
     `g = \z:B. if z IN K then (psi:B->complex)(ring_mul r xi z) else Cx(&0)`
         THEN
    ASM_CASES_TAC `measure_integrable m (g:B->complex)` THENL
     [ALL_TAC; ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0]] THEN
    SUBGOAL_THEN `(z0:B) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:B. z IN ring_carrier r
            ==> (g:B->complex)(ring_add r z0 z) = psi(ring_mul r xi z0) * g z`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN EXPAND_TAC "g" THEN
      SUBGOAL_THEN `ring_add r z0 z IN K <=> (z:B) IN K` SUBST1_TAC THENL
       [EQ_TAC THEN DISCH_TAC THENL
         [SUBGOAL_THEN `z = ring_add r (ring_neg r z0) (ring_add r z0 (z:B))`
          SUBST1_TAC THENL
           [ASM_SIMP_TAC[RING_ADD_ASSOC; RING_NEG; RING_ADD_LNEG;
                         RING_ADD_LZERO];
            ASM_SMT_TAC[]];
          ASM_SMT_TAC[]];
        ALL_TAC] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
      ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_additive_group r:B group`; `m:B measure_space`;
                   `z0:B`; `g:B->complex`] FASI_TRANSLATE) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `measure_integral m (\x. (g:B->complex)(ring_add r z0 x)) =
      psi(ring_mul r xi z0) * measure_integral m g`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`m:B measure_space`; `g:B->complex`;
                     `(psi:B->complex)(ring_mul r xi z0)`]
             MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
       `!m (f:B->complex) g.
          (!x. x IN measure_carrier m ==> f x = g x)
          ==> measure_integral m f = measure_integral m g`) THEN
      BETA_TAC THEN
      SUBGOAL_THEN `measure_carrier m = ring_carrier(r:B ring)` SUBST1_TAC THENL
       [ASM_SMT_TAC[left_invariant_measure; RING_ADDITIVE_GROUP];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `!c i:complex. ~(c = Cx(&1)) ==> c * i = i ==> i = Cx(&0)`) THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!(k:A ring) m psi K xi.
         number_field k /\
         haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers
             k)))
                      (finite_adele_topology(ring_of_integers k)) m /\
         (!x y. x IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
                y IN ring_carrier(finite_adele_ring(ring_of_integers k))
                ==> psi(ring_add (finite_adele_ring(ring_of_integers k))
                        x y) = psi x * psi y) /\
         K subgroup_of
         ring_additive_group(finite_adele_ring(ring_of_integers k)) /\
         compact_in (finite_adele_topology(ring_of_integers k)) K /\
         xi IN ring_carrier(finite_adele_ring(ring_of_integers k))
         ==> measure_integral m
              (\z. if z IN K
                   then psi(ring_mul (finite_adele_ring(ring_of_integers k))
                       xi z)
                   else Cx(&0)) =
             (if (!z. z IN K
                      ==> psi(ring_mul (finite_adele_ring(ring_of_integers k))
                                 xi z) = Cx(&1))
              then Cx(measure_value m K) else Cx(&0))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FASI_GENERAL THEN
    EXISTS_TAC `finite_adele_topology(ring_of_integers(k:A ring))` THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ADELIC_FOURIER_INTEGRAL_INDICATOR_COSET_FINITE_ADELE_RING_APPLY. For a    *)
(* Haar measure m of the finite adeles, psi with psi(x + y) = psi x * psi y  *)
(* and finite adeles y, u, w, the Fourier integral at w of the indicator of  *)
(* the coset y + u * O-hat (O-hat = the integral finite adeles) is psi(-(y * *)
(* w)) times the measure of the coset times (1 if psi(u * w * z) = 1 on      *)
(* O-hat, else 0): translate by y, then the character integral over the      *)
(* compact subgroup u * O-hat                                                *)
(* (FINITE_ADELE_SET_INTEGRAL_CHARACTER_COMPACT_SUBGROUP).                   *)
(* ------------------------------------------------------------------------- *)

let ADELIC_FOURIER_INTEGRAL_INDICATOR_COSET_FINITE_ADELE_RING_APPLY =
  let AFC_COMPLEX_LMUL = prove
   (`!m (f:A->complex) a.
          measure_integral m (\x. a * f x) = a * measure_integral m f`,
    REPEAT GEN_TAC THEN
    ASM_CASES_TAC `measure_integrable m (f:A->complex)` THENL
     [ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]; ALL_TAC] THEN
    ASM_CASES_TAC `a = Cx(&0)` THENL
     [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `~measure_integrable m (\x:A. a * f x)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`;
                   `\x:A. (a:complex) * (f:A->complex) x`;
                   `inv a:complex`]
        MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
                   ETA_AX];
      ASM_REWRITE_TAC[measure_integral] THEN
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]) in

  let AFC_PSI_NEG_EQ_1 = prove
   (`!(r:B ring) (psi:B->complex) x.
       (!x y. x IN ring_carrier r /\ y IN ring_carrier r
              ==> psi(ring_add r x y) = psi x * psi y) /\
       x IN ring_carrier r
       ==> (psi(ring_neg r x) = Cx(&1) <=> psi x = Cx(&1))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_add (r:B ring) x (ring_0 r) = (x:B) /\
      ring_add r (ring_neg r x) (ring_0 r) = ring_neg r x /\
      ring_add r (ring_0 r) (ring_0 r) = ring_0 r /\
      ring_add r x (ring_neg r x) = ring_0 r /\
      ring_neg r x IN ring_carrier r /\ ring_0 r IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_ADD_RZERO; RING_NEG; RING_0; RING_ADD_RNEG];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`ring_0 r:B`; `ring_0 r:B`] th) THEN
      MP_TAC(SPECL [`x:B`; `ring_0 r:B`] th) THEN
      MP_TAC(SPECL [`ring_neg r x:B`; `ring_0 r:B`] th) THEN
      MP_TAC(SPECL [`x:B`; `ring_neg r x:B`] th)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING) in

  let AFC_IMAGE_MUL = prove
   (`!(r:B ring) top O u.
          topological_ring r top /\ O subgroup_of ring_additive_group r /\
          compact_in top O /\ u IN ring_carrier r
          ==> IMAGE (ring_mul r u) O subgroup_of ring_additive_group r /\
              compact_in top (IMAGE (ring_mul r u) O)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = ring_carrier (r:B ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_ring]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `ring_additive_group (r:B ring)` THEN
      ASM_REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP] THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_MUL; RING_MUL_RZERO;
                   RING_MUL_RNEG; RING_ADD_LDISTRIB];
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:B topology` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:B ring`; `top:B topology`; `top:B topology`;
                     `(\x. u):B->B`; `(\x. x):B->B`]
                   CONTINUOUS_MAP_RING_MUL) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST; ETA_AX]]) in

  let AFC_TRANSLATE = prove
   (`!G (m:A measure_space) a (h:A->real^N).
          left_invariant_measure G m /\ a IN group_carrier G
          ==> (measure_integrable m (\x. h(group_mul G a x)) <=>
               measure_integrable m h) /\
              measure_integral m (\x. h(group_mul G a x)) =
              measure_integral m h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. (measure_real_integrable m (\x. (h:A->real^N)(group_mul G a x)$i) <=>
           measure_real_integrable m (\x. h x$i)) /\
          measure_real_integral m (\x. h(group_mul G a x)$i) =
          measure_real_integral m (\x. h x$i)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                     `\x. (h:A->real^N) x$i`]
             LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[measure_integrable; measure_integral]]) in

  let AFC_TRANSLATE_MEASURE = prove
   (`!(r:B ring) top (m:B measure_space) K y.
          haar_measure (ring_additive_group r) top m /\
          K SUBSET ring_carrier r /\ y IN ring_carrier r
          ==> measure_value m (IMAGE (ring_add r y) K) = measure_value m K`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    MP_TAC(ISPECL [`ring_additive_group (r:B ring)`; `m:B measure_space`;
                   `y:B`; `K:B->bool`] LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
    ASM_REWRITE_TAC[LEFT_COSET_AS_IMAGE; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[]) in

  let AFC_GENERAL = prove
   (`!(r:B ring) top (m:B measure_space) (psi:B->complex) O y u w.
          topological_ring r top /\
          haar_measure (ring_additive_group r) top m /\
          (!x y. x IN ring_carrier r /\ y IN ring_carrier r
                 ==> psi(ring_add r x y) = psi x * psi y) /\
          (!K xi. K subgroup_of ring_additive_group r /\ compact_in top K /\
                  xi IN ring_carrier r
                  ==> measure_integral m
                       (\z. if z IN K then psi(ring_mul r xi z) else Cx(&0)) =
                      (if (!z. z IN K ==> psi(ring_mul r xi z) = Cx(&1))
                       then Cx(measure_value m K) else Cx(&0))) /\
          O subgroup_of ring_additive_group r /\ compact_in top O /\
          y IN ring_carrier r /\ u IN ring_carrier r /\ w IN ring_carrier r
          ==> measure_integral m
               (\v. psi(ring_neg r (ring_mul r v w)) *
                    (if v IN IMAGE (\z. ring_add r y (ring_mul r u z)) O
                     then Cx(&1) else Cx(&0))) =
              psi(ring_neg r (ring_mul r y w)) *
              Cx(measure_value m
                 (IMAGE (\z. ring_add r y (ring_mul r u z)) O)) *
              (if !z. z IN O ==> psi(ring_mul r (ring_mul r u w) z) = Cx(&1)
               then Cx(&1) else Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    MP_TAC(ISPECL [`r:B ring`; `top:B topology`; `O:B->bool`; `u:B`]
           AFC_IMAGE_MUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `K = IMAGE (ring_mul r u) (O:B->bool)` THEN
    SUBGOAL_THEN `(O:B->bool) SUBSET ring_carrier r /\
                  (K:B->bool) SUBSET ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; RING_ADDITIVE_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (\z. ring_add r y (ring_mul r u z)) O =
                  IMAGE (ring_add r y) (K:B->bool)`
    SUBST1_TAC THENL
     [EXPAND_TAC "K" THEN REWRITE_TAC[GSYM IMAGE_o; o_DEF]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:B ring`; `top:B topology`; `m:B measure_space`;
                   `K:B->bool`; `y:B`] AFC_TRANSLATE_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `measure_integral m
       (\x. (psi:B->complex)(ring_neg r (ring_mul r y w)) *
            (if x IN K then psi(ring_mul r (ring_neg r w) x) else Cx(&0)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_additive_group (r:B ring)`; `m:B measure_space`;
        `y:B`; `\v. (psi:B->complex)(ring_neg r (ring_mul r v w)) *
                    (if v IN IMAGE (ring_add r y) K then Cx(&1) else Cx(&0))`]
         AFC_TRANSLATE) THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
       `!m (f:B->complex) g.
          (!x. x IN measure_carrier m ==> f x = g x)
          ==> measure_integral m f = measure_integral m g`) THEN
      BETA_TAC THEN
      SUBGOAL_THEN `measure_carrier m = ring_carrier(r:B ring)` SUBST1_TAC THENL
       [ASM_SMT_TAC[left_invariant_measure; RING_ADDITIVE_GROUP];
        ALL_TAC] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_add r y x IN IMAGE (ring_add r y) K <=> (x:B) IN K`
      SUBST1_TAC THENL
       [REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
         [DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
          ASM_SMT_TAC[RING_ADD_LCANCEL; SUBSET];
          DISCH_TAC THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_RID] THEN
      SUBGOAL_THEN
       `ring_neg r (ring_mul r (ring_add r y x) w) =
        ring_add r (ring_neg r (ring_mul r y w))
                   (ring_mul r (ring_neg r w) (x:B))`
      SUBST1_TAC THENL
       [MP_TAC(RING_RULE
         `ring_neg r (ring_mul r (ring_add r y x) w) =
          ring_add r (ring_neg r (ring_mul r y w))
                     (ring_mul r (ring_neg r w) (x:B))`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_NEG; RING_MUL]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:B measure_space`;
      `\x. if x IN K then (psi:B->complex)(ring_mul r (ring_neg r w) x)
           else Cx(&0)`;
      `(psi:B->complex)(ring_neg r (ring_mul r y w))`] AFC_COMPLEX_LMUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`K:B->bool`; `ring_neg r (w:B)`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `(!z. z IN K
          ==> (psi:B->complex)(ring_mul r (ring_neg r w) z) = Cx(&1)) <=>
      (!z. z IN O ==> psi(ring_mul r (ring_mul r u w) z) = Cx(&1))`
    SUBST1_TAC THENL
     [EXPAND_TAC "K" THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
      SUBGOAL_THEN
       `!z. z IN O
            ==> ((psi:B->complex)(ring_mul r (ring_neg r w) (ring_mul r u z)) =
                 Cx(&1) <=> psi(ring_mul r (ring_mul r u w) z) = Cx(&1))`
       (fun th -> MESON_TAC[th]) THEN
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(z:B) IN ring_carrier r` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul r (ring_neg r w) (ring_mul r u z) =
        ring_neg r (ring_mul r (ring_mul r u w) (z:B))`
      SUBST1_TAC THENL
       [MP_TAC(RING_RULE
         `ring_mul r (ring_neg r w) (ring_mul r u z) =
          ring_neg r (ring_mul r (ring_mul r u w) (z:B))`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC AFC_PSI_NEG_EQ_1 THEN ASM_SIMP_TAC[RING_MUL]];
      ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]) in

  prove
   (`!(k:A ring) m psi y u w.
       number_field k /\
       haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                    (finite_adele_topology(ring_of_integers k)) m /\
       (!x y. x IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
              y IN ring_carrier(finite_adele_ring(ring_of_integers k))
              ==> psi(ring_add (finite_adele_ring(ring_of_integers k)) x y) =
                  psi x * psi y) /\
       y IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
       u IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
       w IN ring_carrier(finite_adele_ring(ring_of_integers k))
       ==> measure_integral m
            (\v. psi(ring_neg (finite_adele_ring(ring_of_integers k))
                      (ring_mul (finite_adele_ring(ring_of_integers k)) v w)) *
                 (if v IN IMAGE (\z. ring_add
                           (finite_adele_ring(ring_of_integers k)) y
                           (ring_mul (finite_adele_ring(ring_of_integers k))
                              u z))
                          (integral_finite_adeles(ring_of_integers k))
                  then Cx(&1) else Cx(&0))) =
           psi(ring_neg (finite_adele_ring(ring_of_integers k))
                 (ring_mul (finite_adele_ring(ring_of_integers k)) y w)) *
           Cx(measure_value m
               (IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k)) y
                            (ring_mul (finite_adele_ring(ring_of_integers k))
                               u z))
                      (integral_finite_adeles(ring_of_integers k)))) *
           (if !z. z IN integral_finite_adeles(ring_of_integers k)
                   ==> psi(ring_mul (finite_adele_ring(ring_of_integers k))
                            (ring_mul (finite_adele_ring(ring_of_integers k))
                               u w) z) = Cx(&1)
            then Cx(&1) else Cx(&0))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC AFC_GENERAL THEN
    EXISTS_TAC `finite_adele_topology(ring_of_integers(k:A ring))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC FINITE_ADELE_SET_INTEGRAL_CHARACTER_COMPACT_SUBGROUP THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN
      SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of];
      MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS]]);;

(* ------------------------------------------------------------------------- *)
(* ADELE_RING_HAAR_EXISTS                                                    *)
(* ------------------------------------------------------------------------- *)

let ADELE_RING_HAAR_EXISTS =
  let ADH_HAAR_EXISTS_PROD = prove
   (`!(G:A group) (H:B group) top top'.
       (?m. haar_measure G top m) /\ (?m. haar_measure H top' m) /\
       second_countable top /\ second_countable top'
       ==> ?m. haar_measure (prod_group G H) (prod_topology top top') m`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m1:A measure_space`)
     (CONJUNCTS_THEN2 (X_CHOOSE_TAC `m2:B measure_space`) STRIP_ASSUME_TAC))
         THEN
    EXISTS_TAC `prod_measure (m1:A measure_space) (m2:B measure_space)` THEN
    MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[]) in
  let ADH_H10_FROM_9 = prove
   (mk_imp(`!k:A ring.
          number_field k
          ==> ?m. haar_measure
                   (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                   (finite_adele_topology(ring_of_integers k)) m /\
                  measure_value m (integral_finite_adeles(ring_of_integers k)) =
                  &1`, `!k:A ring.
          number_field k
          ==> ?m. haar_measure (ring_additive_group(adele_ring k))
                               (adele_topology k) m`),
    DISCH_TAC THEN X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
    REWRITE_TAC[adele_ring; adele_topology; RING_ADDITIVE_GROUP_PROD_RING] THEN
    MATCH_MP_TAC ADH_HAAR_EXISTS_PROD THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING_HAAR;
        SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
                 SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY;
                     DEDEKIND_RING_OF_INTEGERS;
                 COUNTABLE_RING_OF_INTEGERS] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:A ring`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]) in
  prove
   (`!k:A ring.
          number_field k
          ==> ?m. haar_measure (ring_additive_group(adele_ring k))
                               (adele_topology k) m`,
    ACCEPT_TAC(MP ADH_H10_FROM_9 FINITE_ADELE_RING_HAAR));;

(* ------------------------------------------------------------------------- *)
(* ADELE_RING_HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE                          *)
(* ------------------------------------------------------------------------- *)

(* Two Haar measures on the adele ring agree up to one positive factor (the  *)
(* form of mu = c nu of HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE:               *)
(* same carrier, same finite sets, measure_value m' = a * measure_value m on *)
(* the sets measurable for both); the adeles are second countable.           *)
let ADELE_RING_HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE = prove
 (`!(k:A ring) m m'.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m'
        ==> ?a. &0 < a /\ measure_carrier m' = measure_carrier m /\
                !s. s IN measure_sets m /\ s IN measure_sets m'
                    ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                        measure_value m' s = a * measure_value m s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE THEN
  MAP_EVERY EXISTS_TAC [`ring_additive_group(adele_ring(k:A ring))`;
                        `adele_topology(k:A ring)`] THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_ADELE_TOPOLOGY]);;

(* ------------------------------------------------------------------------- *)
(* ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT                    *)
(* ------------------------------------------------------------------------- *)

(* For any Haar measure m on the adele ring, G continuous on the mixed       *)
(* space with (1 + sup norm)^n |G| <= C there, n > r1 + 2 r2, and H locally  *)
(* constant with compact support on the finite adeles, the function          *)
(* x |-> G(x_inf) H(x_fin) is integrable: the decay gives a geometric box    *)
(* majorant on the mixed space, the pushforward to the infinite adeles,      *)
(* Tonelli on the product of the two Haar measures, then any m.              *)
let ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT =
  let ADH_L198_MEAS = prove
   (`!(top:A topology) m (q:A->real^N).
       radon_measure top m /\ continuous_map (top,euclidean) q
       ==> measure_measurable m q`,
    REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure; measure_measurable] THEN
    STRIP_TAC THEN X_GEN_TAC `v:real^N->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:(real^N)topology` THEN ASM_REWRITE_TAC[GSYM
      OPEN_IN]) in
  let ADH_L198_BDD = prove
   (`!m (q:A->real^N) k B.
       measure_measurable m q /\ k IN measure_finite m /\
       (!x. x IN measure_carrier m ==> norm(q x) <= B) /\
       (!x. x IN measure_carrier m /\ ~(x IN k) ==> q x = vec 0)
       ==> measure_integrable m q`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[measure_integrable] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
    SUBGOAL_THEN `measure_measurable m (lift o (\x. (q:A->real^N) x$i))`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[MEASURE_MEASURABLE_COMPONENTWISE]) THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (&0:real)`; `k:A->bool`;
                   `abs(B:real) + &1`] MEASURE_REAL_INTEGRAL_POS_STEP) THEN
    REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO; REAL_LE_REFL] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((q:A->real^N) x$i)`;
                   `\x:A. &0 + (if x IN k then abs(B:real) + &1 else &0)`]
                  MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_ABS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
    COND_CASES_TAC THENL
     [MP_TAC(ISPECL [`(q:A->real^N) x`; `i:num`] COMPONENT_LE_NORM) THEN
      SUBGOAL_THEN `norm((q:A->real^N) x) <= B` MP_TAC THENL
       [ASM_SIMP_TAC[]; REAL_ARITH_TAC];
      ASM_SIMP_TAC[VEC_COMPONENT; REAL_ABS_0; REAL_LE_REFL; REAL_ADD_LID]]) in
  let ADH_L198_FIN = prove
   (`!(top:A topology) m (h:A->complex).
       radon_measure top m /\
       (!s. open_in top {x | x IN topspace top /\ h x IN s}) /\
       compact_in top
        (top closure_of {x | x IN topspace top /\ ~(h x = Cx(&0))})
       ==> measure_integrable m h`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `kk = top closure_of {x | x IN topspace top /\ ~((h:A->complex) x =
       Cx(&0))}` THEN
    SUBGOAL_THEN `continuous_map (top,euclidean) (h:A->complex)` ASSUME_TAC
      THENL
     [ASM_REWRITE_TAC[continuous_map; TOPSPACE_EUCLIDEAN; IN_UNIV]; ALL_TAC]
       THEN
    SUBGOAL_THEN `(kk:A->bool) IN measure_finite m /\
                  measure_carrier (m:A measure_space) = topspace top`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN topspace top /\ ~(x IN kk) ==> h x = Cx(&0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "kk" THEN
      MP_TAC(ISPECL [`top:A topology`;
        `{x | x IN topspace top /\ ~((h:A->complex) x = Cx(&0))}`]
        CLOSURE_OF_SUBSET) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`top:A topology`; `euclidean:complex topology`;
                   `h:A->complex`; `kk:A->bool`] IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC ADH_L198_BDD THEN
    MAP_EVERY EXISTS_TAC [`kk:A->bool`; `B:real`] THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[ADH_L198_MEAS]; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_CASES_TAC `(x:A) IN kk` THEN
    ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_0; REAL_LT_IMP_LE]) in
  let ADH_L198_TRANSFER = prove
   (`!(G:A group) top m m0 (f:A->real^N).
       haar_measure G top m /\ haar_measure G top m0 /\ second_countable top /\
       continuous_map (top,euclidean) f /\ measure_integrable m0 f
       ==> measure_integrable m f`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m0:A measure_space`;
                   `m:A measure_space`] HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE)
                     THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC)
      THEN
    SUBGOAL_THEN `radon_measure top (m:A measure_space) /\
                  radon_measure top (m0:A measure_space)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (m0:A measure_space) = topspace top`
    ASSUME_TAC THENL [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_measurable m (f:A->real^N)` MP_TAC THENL
     [ASM_MESON_TAC[ADH_L198_MEAS]; ALL_TAC] THEN
    REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN DISCH_TAC THEN
    UNDISCH_TAC `measure_integrable m0 (f:A->real^N)` THEN
    REWRITE_TAC[measure_integrable] THEN MATCH_MP_TAC MONO_FORALL THEN
    X_GEN_TAC `i:num` THEN
    DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!t. {x | x IN topspace top /\ t < abs((f:A->real^N) x$i)} IN
          measure_sets m /\
          {x | x IN topspace top /\ t < abs(f x$i)} IN measure_sets m0`
    ASSUME_TAC THENL
     [X_GEN_TAC `t:real` THEN
      SUBGOAL_THEN
       `open_in top {x | x IN topspace top /\ t < abs((f:A->real^N) x$i)}`
      MP_TAC THENL
       [MP_TAC(ISPECL [`\x:A. abs((f:A->real^N) x$i)`; `top:A topology`;
                       `euclideanreal`; `{y:real | y > t}`]
                      OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
        REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_HALFSPACE_GT] THEN
        REWRITE_TAC[IN_ELIM_THM; real_gt] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN
        RULE_ASSUM_TAC(REWRITE_RULE[CONTINUOUS_MAP_COMPONENTWISE_REAL]) THEN
        ASM_SIMP_TAC[];
        ASM_SMT_TAC[radon_measure; OPEN_IMP_BOREL_IN]];
      ALL_TAC] THEN
    REWRITE_TAC[measure_real_integrable] THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = topspace top`
    ASSUME_TAC THENL [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
    ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL; o_THM] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `t:real` THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `t:real`]) THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[];
      SUBGOAL_THEN
       `(\t. measure_value m {x | x IN topspace top /\
                                t < abs((f:A->real^N) x$i)}) =
        (\t. a * measure_value m0 {x | x IN topspace top /\ t < abs(f x$i)})`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[];
        MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN ASM_REWRITE_TAC[]]]) in
  let ADH_L198_NORM = prove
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
    ASM_SIMP_TAC[LE_REFL; NORM_POS_LE; NORM_LE_L1]) in
  let ADH_L198_PROD = prove
   (`!(m1:A measure_space) (m2:B measure_space) (f:A->complex) (g:B->complex).
       sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
       measure_integrable m1 f /\ measure_integrable m2 g /\
       measure_measurable (prod_measure m1 m2) (\z. f(FST z) * g(SND z))
       ==> measure_integrable (prod_measure m1 m2) (\z. f(FST z) * g(SND z))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `measure_real_integrable m1 (\x. norm((f:A->complex) x)) /\
                  measure_real_integrable m2 (\y. norm((g:B->complex) y))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ADH_L198_NORM]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable (prod_measure (m1:A measure_space)
      (m2:B measure_space))
       (\z. norm((f:A->complex)(FST z) * (g:B->complex)(SND z)))` ASSUME_TAC
         THENL
    [REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC PROD_TONELLI THEN
     ASM_REWRITE_TAC[FST; SND] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `(lift o (\z. norm((f:A->complex)(FST z)) *
       norm((g:B->complex)(SND z)))) =
                    (lift o (norm:complex->real)) o (\z. f(FST z) * g(SND z))`
                      SUBST1_TAC THENL
      [REWRITE_TAC[FUN_EQ_THM; o_THM; COMPLEX_NORM_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
      SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL];
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN
        ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL]];
     ALL_TAC] THEN
    REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
                   `\z. (f:A->complex)(FST z) * (g:B->complex)(SND z)`; `i:num`]
           MEASURE_REAL_INTEGRABLE_COMPONENT_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `lift o (\x. ((f:A->complex)(FST x) * (g:B->complex)(SND
      x))$i) =
                  (\v:complex. lift(v$i)) o (\z. f(FST z) * g(SND z))`
                    SUBST1_TAC THENL
    [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN ASM_REWRITE_TAC[]
      THEN
    GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
      REWRITE_TAC[LINEAR_LIFT_COMPONENT]) in
  let ADH_L198_RMUL = prove
   (`!(r:A ring) top a.
       topological_ring r top /\ ring_unit r a
       ==> group_automorphism (ring_additive_group r) (ring_mul r a) /\
           homeomorphic_map (top,top) (ring_mul r a)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ ring_inv r a IN ring_carrier r /\
                  ring_mul r (ring_inv r a) a = ring_1 r /\
                  ring_mul r a (ring_inv r a) = ring_1 r` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit; RING_INV; RING_MUL_LINV; RING_MUL_RINV];
       ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[group_automorphism; group_isomorphism] THEN
      EXISTS_TAC `ring_mul r (ring_inv r (a:A))` THEN
      REWRITE_TAC[group_isomorphisms; group_homomorphism; RING_ADDITIVE_GROUP]
        THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_MUL; RING_MUL_RZERO;
                   RING_MUL_RNEG; RING_ADD_LDISTRIB; RING_MUL_ASSOC;
                     RING_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `topspace top = ring_carrier (r:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_ring]; ALL_TAC] THEN
    SUBGOAL_THEN `!b:A. b IN ring_carrier r ==> continuous_map (top,top)
      (ring_mul r b)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x.
        (b,x))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (top:A topology) top` THEN CONJ_TAC THENL
       [REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID; ETA_AX]
         THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
        ASM_MESON_TAC[topological_ring]];
      ALL_TAC] THEN
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
    EXISTS_TAC `ring_mul r (ring_inv r (a:A))` THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]) in
  let ADH_L198_MIXTOP =
    let TRR = prove
     (`topological_ring real_ring euclideanreal`,
      REWRITE_TAC[topological_ring; TOPSPACE_EUCLIDEANREAL;
                  REAL_RING_CLAUSES] THEN
      MP_TAC(ISPECL [`euclideanreal`; `\x:real. x`] CONTINUOUS_MAP_REAL_NEG)
        THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THEN
      (MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD ORELSE
       MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL) THEN
      REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; ETA_AX]) in
    prove
     (`!k:A ring. topological_ring (mixed_space_ring k) (mixed_space_topology
       k)`,
      GEN_TAC THEN REWRITE_TAC[mixed_space_ring; mixed_space_topology] THEN
      MATCH_MP_TAC TOPOLOGICAL_RING_PROD_RING THEN CONJ_TAC THEN
      MATCH_MP_TAC TOPOLOGICAL_RING_PRODUCT_RING THEN
      REWRITE_TAC[TOPOLOGICAL_RING_COMPLEX_RING; TRR]) in
  let ADH_L198_MIXSC =
    let SCR = prove
     (`second_countable euclideanreal`,
      MATCH_MP_TAC(ISPEC `drop` SECOND_COUNTABLE_OPEN_MAP_IMAGE) THEN
      EXISTS_TAC `euclidean:(real^1)topology` THEN
      REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN; CONTINUOUS_MAP_DROP;
                  TOPSPACE_EUCLIDEAN; TOPSPACE_EUCLIDEANREAL] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HOMEOMORPHIC_IMP_OPEN_MAP THEN
        REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
        REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                    CONTINUOUS_MAP_DROP; LIFT_DROP];
        REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[LIFT_DROP]]) in
    prove
     (`!k:A ring. number_field k ==> second_countable (mixed_space_topology k)`,
      X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
      SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                    FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                      REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
      REWRITE_TAC[mixed_space_topology] THEN MATCH_MP_TAC
        SECOND_COUNTABLE_PROD_TOPOLOGY THEN
      CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
      ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; SCR; SECOND_COUNTABLE_EUCLIDEAN]) in
  let ADH_L198_SCALE = prove
   (`!(k:A ring) m r s.
       number_field k /\
       haar_measure (ring_additive_group(mixed_space_ring k))
         (mixed_space_topology k) m /\
       &0 < r /\ s IN measure_sets m
       ==> IMAGE (ring_mul (mixed_space_ring k)
                   (RESTRICTION (real_infinite_places k) (\v. r),
                    RESTRICTION (complex_infinite_places k) (\v. Cx r))) s IN
                      measure_sets m /\
           measure_value m (IMAGE (ring_mul (mixed_space_ring k)
                   (RESTRICTION (real_infinite_places k) (\v. r),
                    RESTRICTION (complex_infinite_places k) (\v. Cx r))) s) =
           r pow (CARD(real_infinite_places k) + 2 *
             CARD(complex_infinite_places k)) *
           measure_value m s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                  FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    ABBREV_TAC `w:((A->real)->real)#((A->real)->complex) =
      (RESTRICTION (real_infinite_places (k:A ring)) (\v. r),
       RESTRICTION (complex_infinite_places k) (\v. Cx r))` THEN
    SUBGOAL_THEN `ring_unit (mixed_space_ring (k:A ring)) w` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN
      REWRITE_TAC[mixed_space_ring; RING_UNIT_PROD_RING;
        RING_UNIT_PRODUCT_RING] THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
        IN_ELIM_THM] THEN
      SIMP_TAC[RESTRICTION] THEN
      REWRITE_TAC[ring_unit; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_UNIV]
        THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [EXISTS_TAC `inv r:real` THEN ASM_SIMP_TAC[REAL_MUL_RINV;
         REAL_LT_IMP_NZ];
        EXISTS_TAC `Cx(inv r)` THEN
        ASM_SIMP_TAC[GSYM CX_MUL; REAL_MUL_RINV; REAL_LT_IMP_NZ]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`mixed_space_ring (k:A ring)`; `mixed_space_topology (k:A
      ring)`;
                   `w:((A->real)->real)#((A->real)->complex)`] ADH_L198_RMUL)
                     THEN
    ASM_REWRITE_TAC[ADH_L198_MIXTOP] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_additive_group(mixed_space_ring (k:A ring))`;
                   `mixed_space_topology (k:A ring)`;
                   `m:(((A->real)->real)#((A->real)->complex))measure_space`;
                   `ring_mul (mixed_space_ring (k:A ring)) w`] HAAR_MODULUS)
                     THEN
    ASM_SIMP_TAC[ADH_L198_MIXSC; HAAR_MODULUS_MIXED_SPACE_MUL] THEN
    DISCH_THEN(MP_TAC o SPEC
      `s:(((A->real)->real)#((A->real)->complex))->bool` o
               CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "w" THEN REWRITE_TAC[FST; SND]
      THEN
    SUBGOAL_THEN
     `product (real_infinite_places (k:A ring))
        (\v. abs(RESTRICTION (real_infinite_places k) (\v. r) v)) =
      product (real_infinite_places k) (\v. r) /\
      product (complex_infinite_places k)
        (\v. norm(RESTRICTION (complex_infinite_places k) (\v. Cx r) v) pow 2) =
      product (complex_infinite_places k) (\v. r pow 2)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN
      ASM_SIMP_TAC[RESTRICTION; COMPLEX_NORM_CX; REAL_ABS_REFL; REAL_LT_IMP_LE;
                   REAL_POW2_ABS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRODUCT_CONST] THEN REWRITE_TAC[REAL_POW_ADD; REAL_POW_POW]) in
  let ADH_L198_PLACES = prove
   (`!k:A ring. number_field k
       ==> ~(real_infinite_places k UNION complex_infinite_places k = {})`,
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[complex_infinite_places] THEN
    SIMP_TAC[SET_RULE `(s:B->bool) SUBSET t ==> s UNION (t DIFF s) = t`;
             REAL_COMPLEX_INFINITE_PLACES_SUBSET] THEN
    REWRITE_TAC[infinite_places; IMAGE_EQ_EMPTY] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY]) in
  let ADH_L198_BOXCPT = prove
   (`!(k:A ring) r.
       compact_in (mixed_space_topology k)
        {y | y IN topspace(mixed_space_topology k) /\
             (!v. v IN real_infinite_places k ==> abs(FST y v) <= r) /\
             (!w. w IN complex_infinite_places k ==> norm(SND y w) <= r)}`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `{y | y IN topspace(mixed_space_topology (k:A ring)) /\
           (!v. v IN real_infinite_places k ==> abs(FST y v) <= r) /\
           (!w. w IN complex_infinite_places k ==> norm(SND y w) <= r)} =
      cartesian_product (real_infinite_places k) (\v. real_interval[--r,r])
        CROSS
      cartesian_product (complex_infinite_places k) (\w. cball(vec
        0:complex,r))`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                  mixed_space_topology; TOPSPACE_PROD_TOPOLOGY;
                  TOPSPACE_PRODUCT_TOPOLOGY; IN_CARTESIAN_PRODUCT; o_THM;
                  TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV;
                  IN_REAL_INTERVAL; IN_CBALL_0; REAL_ABS_BOUNDS] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[mixed_space_topology; COMPACT_IN_CROSS;
                COMPACT_IN_CARTESIAN_PRODUCT; COMPACT_IN_EUCLIDEANREAL_INTERVAL;
                REAL_COMPACT_INTERVAL; COMPACT_IN_EUCLIDEAN; COMPACT_CBALL]) in
  let ADH_L198_BOXMEAS = prove
   (`!(k:A ring) m r.
       number_field k /\
       haar_measure (ring_additive_group(mixed_space_ring k))
         (mixed_space_topology k) m /\
       &0 < r
       ==> {y | y IN topspace(mixed_space_topology k) /\
                (!v. v IN real_infinite_places k ==> abs(FST y v) <= r) /\
                (!w. w IN complex_infinite_places k ==> norm(SND y w) <= r)}
           IN measure_finite m /\
           measure_value m
            {y | y IN topspace(mixed_space_topology k) /\
                 (!v. v IN real_infinite_places k ==> abs(FST y v) <= r) /\
                 (!w. w IN complex_infinite_places k ==> norm(SND y w) <= r)} =
           r pow (CARD(real_infinite_places k) + 2 *
             CARD(complex_infinite_places k)) *
           measure_value m
            {y | y IN topspace(mixed_space_topology k) /\
                 (!v. v IN real_infinite_places k ==> abs(FST y v) <= &1) /\
                 (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &1)}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `abs(r:real) = r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `radon_measure (mixed_space_topology (k:A ring)) m`
      ASSUME_TAC THENL
     [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. {y | y IN topspace(mixed_space_topology (k:A ring)) /\
               (!v. v IN real_infinite_places k ==> abs(FST y v) <= t) /\
               (!w. w IN complex_infinite_places k ==> norm(SND y w) <= t)}
          IN measure_finite m` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC(prove
       (`!top (m:C measure_space) s.
           radon_measure top m /\ compact_in top s ==> s IN measure_finite m`,
        SIMP_TAC[radon_measure])) THEN
      EXISTS_TAC `mixed_space_topology (k:A ring)` THEN
      ASM_REWRITE_TAC[ADH_L198_BOXCPT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `m:(((A->real)->real)#((A->real)->complex))measure_space`;
       `r:real`; `{y | y IN topspace(mixed_space_topology (k:A ring)) /\
                 (!v. v IN real_infinite_places k ==> abs(FST y v) <= &1) /\
                 (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &1)}`]
       ADH_L198_SCALE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ring_mul (mixed_space_ring (k:A ring))
        (RESTRICTION (real_infinite_places k) (\v. r),
         RESTRICTION (complex_infinite_places k) (\v. Cx r)) =
      (\y. RESTRICTION (real_infinite_places k) (\v. r * FST y v),
           RESTRICTION (complex_infinite_places k) (\v. Cx r * SND y v))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; mixed_space_ring; PROD_RING;
                  PRODUCT_RING; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES;
                    PAIR_EQ] THEN
      SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; FORALL_PAIR_THM;
      EXISTS_PAIR_THM;
                PAIR_EQ; mixed_space_topology; TOPSPACE_PROD_TOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; IN_CROSS; IN_CARTESIAN_PRODUCT;
                  o_THM;
                TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`x:(A->real)->real`; `y:(A->real)->complex`] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`RESTRICTION (real_infinite_places (k:A ring)) (\v. inv(r:real) * x v)`;
        `RESTRICTION (complex_infinite_places (k:A ring)) (\v. Cx(inv r) * y
          v)`] THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN
      ASM_SIMP_TAC[RESTRICTION; FUN_EQ_THM; REAL_ABS_MUL; COMPLEX_NORM_MUL;
                   COMPLEX_NORM_CX; REAL_ABS_INV; COMPLEX_MUL_ASSOC; GSYM
                     CX_MUL;
                   REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_LID;
                   COMPLEX_MUL_LID] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [CONJ_TAC THEN X_GEN_TAC `z:A->real` THEN COND_CASES_TAC THEN
         ASM_SIMP_TAC[];
        ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
        ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_MUL_LID]];
      STRIP_TAC THEN ASM_REWRITE_TAC[REWRITE_RULE[IN]
        RESTRICTION_IN_EXTENSIONAL] THEN
      ASM_SIMP_TAC[RESTRICTION; REAL_ABS_MUL; COMPLEX_NORM_MUL;
        COMPLEX_NORM_CX] THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]) in
  let ADH_L198_POW2 = prove
   (`!x:real. &0 <= x ==> ?j. x <= &2 pow j /\ &2 pow j <= &2 * (&1 + x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `&1 + (x:real)` REAL_ARCH_POW2) THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `j:num` THEN
    DISJ_CASES_TAC(SPEC `j:num` num_CASES) THENL
    [FIRST_X_ASSUM SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[real_pow])
      THEN
     ASM_REAL_ARITH_TAC;
     FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
     RULE_ASSUM_TAC(REWRITE_RULE[real_pow]) THEN REWRITE_TAC[LT; real_pow] THEN
     ASM_REAL_ARITH_TAC]) in
  let ADH_L198_SUPF = prove
   (`!(k:A ring) (y:((A->real)->real)#((A->real)->complex)).
       number_field k
       ==> &0 <= sup({abs(FST y v) | v IN real_infinite_places k} UNION
                     {norm(SND y w) | w IN complex_infinite_places k}) /\
           (!v. v IN real_infinite_places k
                ==> abs(FST y v) <= sup({abs(FST y v) | v IN
                  real_infinite_places k} UNION
                                        {norm(SND y w) | w IN
                                          complex_infinite_places k})) /\
           (!w. w IN complex_infinite_places k
                ==> norm(SND y w) <= sup({abs(FST y v) | v IN
                  real_infinite_places k} UNION
                                         {norm(SND y w) | w IN
                                           complex_infinite_places k}))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE(real_infinite_places (k:A ring)) /\
      FINITE(complex_infinite_places k)`
    STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[complex_infinite_places] THEN
     ASM_MESON_TAC[FINITE_INFINITE_PLACES; FINITE_SUBSET; FINITE_DIFF;
                   REAL_COMPLEX_INFINITE_PLACES_SUBSET];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE({abs(FST (y:((A->real)->real)#((A->real)->complex)) v) | v IN
       real_infinite_places (k:A ring)} UNION
             {norm(SND y w) | w IN complex_infinite_places k}) /\
      ~({abs(FST y v) | v IN real_infinite_places k} UNION
        {norm(SND y w) | w IN complex_infinite_places k} = {})`
    STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNION; SIMPLE_IMAGE; FINITE_IMAGE];
      MP_TAC(ISPEC `k:A ring` ADH_L198_PLACES) THEN ASM_REWRITE_TAC[] THEN
        SET_TAC[]];
     ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_SUP_FINITE] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    MP_TAC(ISPEC `k:A ring` ADH_L198_PLACES) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_UNION] THEN
    MESON_TAC[REAL_LE_REFL; REAL_ABS_POS; NORM_POS_LE]) in
  let ADH_L198_GEO = prove
   (`!X C M n j.
       &0 <= X /\ &0 <= M /\ (&1 + M) pow n * X <= C /\ &2 pow j <= &2 * (&1 +
         M)
       ==> X <= abs C * &2 pow n * inv(&2 pow n) pow j`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[REAL_POW_INV; REAL_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    REWRITE_TAC[GSYM REAL_POW_POW; REAL_MUL_ASSOC] THEN
    SUBGOAL_THEN `&0 < ((&2:real) pow j) pow n` ASSUME_TAC THENL
    [SIMP_TAC[REAL_POW_LT; REAL_LT_POW2]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(X:real) * (&2 * (&1 + M)) pow
      n` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
     REWRITE_TAC[REAL_POW_MUL] THEN
     SUBGOAL_THEN `(X:real) * &2 pow n * (&1 + M) pow n = &2 pow n * ((&1 + M)
       pow n * X) /\
                   abs(C:real) * &2 pow n = &2 pow n * abs C` (CONJUNCTS_THEN
                     SUBST1_TAC) THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
     MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [SIMP_TAC[REAL_POW_LE; REAL_POS]; ASM_REAL_ARITH_TAC]]) in
  let ADH_L198_TERM = prove
   (`!(f:num->real) j. (!i. &0 <= f i) /\ real_summable (from 0) f
       ==> f j <= real_infsum (from 0) f`,
    (* Multivariate/realanalysis.ml *)
    ACCEPT_TAC REAL_TERM_LE_INFSUM) in
  let ADH_L198_MIXINT = prove
   (`!(k:A ring) m (G:((A->real)->real)#((A->real)->complex)->complex) n C.
       number_field k /\
       haar_measure (ring_additive_group(mixed_space_ring k))
         (mixed_space_topology k) m /\
       continuous_map (mixed_space_topology k,euclidean) G /\
       CARD(real_infinite_places k) + 2 * CARD(complex_infinite_places k) < n /\
       (!y. y IN topspace(mixed_space_topology k)
            ==> (&1 + sup({abs(FST y v) | v IN real_infinite_places k} UNION
                          {norm(SND y w) | w IN complex_infinite_places k}))
                pow n * norm(G y) <= C)
       ==> measure_integrable m G`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "dec")))))
       THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure])
      THEN
    MP_TAC(GEN `j:num` (ISPECL [`k:A ring`;
      `m:(((A->real)->real)#((A->real)->complex))measure_space`;
                                `(&2:real) pow j`] ADH_L198_BOXMEAS)) THEN
    ASM_REWRITE_TAC[REAL_LT_POW2] THEN
    ABBREV_TAC `d = CARD(real_infinite_places (k:A ring)) + 2 *
      CARD(complex_infinite_places k)` THEN
    ABBREV_TAC `b = measure_value
      (m:(((A->real)->real)#((A->real)->complex))measure_space)
       {y | y IN topspace(mixed_space_topology (k:A ring)) /\
            (!v. v IN real_infinite_places k ==> abs(FST y v) <= &1) /\
            (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &1)}` THEN
    REPEAT DISCH_TAC THEN
  (*STEP*)
    SUBGOAL_THEN `!j. &0 <= abs C * &2 pow n * inv(&2 pow n) pow j` ASSUME_TAC
      THENL
    [GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
     MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
     REWRITE_TAC[REAL_LE_INV_EQ] THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN
       REAL_ARITH_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN `&1 < (&2:real) pow n` ASSUME_TAC THENL
    [MP_TAC(ISPECL [`0`; `n:num`; `&2:real`] REAL_POW_MONO_LT) THEN
     ANTS_TAC THENL [CONJ_TAC THENL [REAL_ARITH_TAC; ASM_ARITH_TAC];
       REWRITE_TAC[real_pow]];
     ALL_TAC] THEN
  (*STEP*)
    SUBGOAL_THEN
     `!j. measure_real_integrable m
           (\y:((A->real)->real)#((A->real)->complex).
              (abs C * &2 pow n * inv(&2 pow n) pow j) *
              (if (!v. v IN real_infinite_places (k:A ring) ==> abs(FST y v)
                <= &2 pow j) /\
                  (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2
                    pow j)
               then &1 else &0)) /\
          measure_real_integral m
           (\y. (abs C * &2 pow n * inv(&2 pow n) pow j) *
              (if (!v. v IN real_infinite_places k ==> abs(FST y v) <= &2 pow
                j) /\
                  (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2
                    pow j)
               then &1 else &0)) =
          (abs C * &2 pow n * b) * (&2 pow d * inv(&2 pow n)) pow j`
    ASSUME_TAC THENL
    [GEN_TAC THEN
     MP_TAC(ISPECL [`m:(((A->real)->real)#((A->real)->complex))measure_space`;
       `\y:((A->real)->real)#((A->real)->complex).
          (!v. v IN real_infinite_places (k:A ring) ==> abs(FST y v) <= &2 pow
            j) /\
          (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2 pow j)`;
       `abs(C:real) * &2 pow n * inv(&2 pow n) pow j`]
         MEASURE_REAL_INTEGRAL_CMUL_INDICATOR) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
     SUBGOAL_THEN `((&2:real) pow j) pow d = (&2 pow d) pow j` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
     REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
  (*STEP*)
    SUBGOAL_THEN
     `!y:((A->real)->real)#((A->real)->complex).
        real_summable (from 0)
         (\j. (abs C * &2 pow n * inv(&2 pow n) pow j) *
              (if (!v. v IN real_infinite_places (k:A ring) ==> abs(FST y v)
                <= &2 pow j) /\
                  (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2
                    pow j)
               then &1 else &0))`
    ASSUME_TAC THENL
    [GEN_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
     EXISTS_TAC `\j. abs(C:real) * &2 pow n * inv(&2 pow n) pow j` THEN
       CONJ_TAC THENL
     [REWRITE_TAC[] THEN MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
      MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN MATCH_MP_TAC REAL_SUMMABLE_GP THEN
      REWRITE_TAC[REAL_ABS_INV; REAL_ABS_POW; REAL_ABS_NUM] THEN
      MATCH_MP_TAC REAL_INV_LT_1 THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `0` THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN
      REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_ABS_0] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= (x:real) ==> abs x <= x`]];
     ALL_TAC] THEN
  (*STEP*)
    MP_TAC(ISPECL [`m:(((A->real)->real)#((A->real)->complex))measure_space`;
      `\j:num (y:((A->real)->real)#((A->real)->complex)).
          (abs C * &2 pow n * inv(&2 pow n) pow j) *
          (if (!v. v IN real_infinite_places (k:A ring) ==> abs(FST y v) <= &2
            pow j) /\
              (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2 pow j)
           then &1 else &0)`] MEASURE_REAL_INTEGRAL_SERIES_POS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
    [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN MATCH_MP_TAC REAL_SUMMABLE_GP THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_POW; REAL_ABS_NUM] THEN
      SIMP_TAC[GSYM real_div; REAL_LT_LDIV_EQ; REAL_LT_POW2; REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_POW_MONO_LT THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
     DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  (*STEP*)
    SUBGOAL_THEN `measure_measurable m
      (G:((A->real)->real)#((A->real)->complex)->complex)`
    ASSUME_TAC THENL
    [MATCH_MP_TAC ADH_L198_MEAS THEN EXISTS_TAC `mixed_space_topology (k:A
      ring)` THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
  (*STEP*)
    SUBGOAL_THEN
     `!y. y IN topspace(mixed_space_topology (k:A ring))
          ==> norm((G:((A->real)->real)#((A->real)->complex)->complex) y) <=
              real_infsum (from 0)
               (\j. (abs C * &2 pow n * inv(&2 pow n) pow j) *
                    (if (!v. v IN real_infinite_places k ==> abs(FST y v) <=
                      &2 pow j) /\
                        (!w. w IN complex_infinite_places k ==> norm(SND y w)
                          <= &2 pow j)
                     then &1 else &0))`
    ASSUME_TAC THENL
    [X_GEN_TAC `y:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
     USE_THEN "dec" (MP_TAC o SPEC `y:((A->real)->real)#((A->real)->complex)`)
       THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     MP_TAC(ISPECL [`k:A ring`; `y:((A->real)->real)#((A->real)->complex)`]
       ADH_L198_SUPF) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     ABBREV_TAC `M = sup({abs(FST (y:((A->real)->real)#((A->real)->complex))
       v) |
                          v IN real_infinite_places (k:A ring)} UNION
                         {norm(SND y w) | w IN complex_infinite_places k})` THEN
     STRIP_TAC THEN DISCH_TAC THEN
     MP_TAC(SPEC `M:real` ADH_L198_POW2) THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
     MATCH_MP_TAC REAL_LE_TRANS THEN
     EXISTS_TAC `(abs C * &2 pow n * inv(&2 pow n) pow j) *
                 (if (!v. v IN real_infinite_places (k:A ring) ==>
                          abs(FST (y:((A->real)->real)#((A->real)->complex))
                            v) <= &2 pow j) /\
                     (!w. w IN complex_infinite_places k ==> norm(SND y w) <=
                       &2 pow j)
                  then &1 else &0)` THEN
     CONJ_TAC THENL
     [SUBGOAL_THEN `(!v. v IN real_infinite_places (k:A ring) ==>
                         abs(FST (y:((A->real)->real)#((A->real)->complex)) v)
                           <= &2 pow j) /\
                    (!w. w IN complex_infinite_places k ==> norm(SND y w) <=
                      &2 pow j)`
      (fun th -> REWRITE_TAC[th; REAL_MUL_RID]) THENL
      [ASM_MESON_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
      MATCH_MP_TAC ADH_L198_GEO THEN EXISTS_TAC `M:real` THEN
        ASM_REWRITE_TAC[NORM_POS_LE];
      MP_TAC(ISPECL [`\j. (abs C * &2 pow n * inv(&2 pow n) pow j) *
                 (if (!v. v IN real_infinite_places (k:A ring) ==>
                          abs(FST (y:((A->real)->real)#((A->real)->complex))
                            v) <= &2 pow j) /\
                     (!w. w IN complex_infinite_places k ==> norm(SND y w) <=
                       &2 pow j)
                  then &1 else &0)`; `j:num`] ADH_L198_TERM) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REAL_ARITH_TAC];
     ALL_TAC] THEN
  (*STEP*)
    SUBGOAL_THEN `measure_real_integrable m
                   (\y.
                     norm((G:((A->real)->real)#((A->real)->complex)->complex)
                       y))`
    ASSUME_TAC THENL
    [MP_TAC(ISPECL [`m:(((A->real)->real)#((A->real)->complex))measure_space`;
       `\y. norm((G:((A->real)->real)#((A->real)->complex)->complex) y)`;
       `\y:((A->real)->real)#((A->real)->complex). real_infsum (from 0)
         (\j. (abs C * &2 pow n * inv(&2 pow n) pow j) *
              (if (!v. v IN real_infinite_places (k:A ring) ==> abs(FST y v)
                <= &2 pow j) /\
                  (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2
                    pow j)
               then &1 else &0))`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
     ASM_SIMP_TAC[NORM_POS_LE] THEN ANTS_TAC THENL
     [SUBGOAL_THEN `lift o (\y.
       norm((G:((A->real)->real)#((A->real)->complex)->complex) y)) =
                    (lift o (norm:complex->real)) o G` SUBST1_TAC THENL
      [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
      SIMP_TAC[]];
     ALL_TAC] THEN
  (*STEP*)
    REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:(((A->real)->real)#((A->real)->complex))measure_space`;
                   `G:((A->real)->real)#((A->real)->complex)->complex`; `i:num`]
           MEASURE_REAL_INTEGRABLE_COMPONENT_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `lift o (\x.
      (G:((A->real)->real)#((A->real)->complex)->complex) x$i) =
                  (\v:complex. lift(v$i)) o G` SUBST1_TAC THENL
    [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN ASM_REWRITE_TAC[]
      THEN
    GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
      REWRITE_TAC[LINEAR_LIFT_COMPONENT]) in
  let ADH_L198_ADDISO = prove
   (`!r r' (f:A->B). ring_isomorphism(r,r') f
       ==> group_isomorphism(ring_additive_group r,ring_additive_group r') f`,
    REWRITE_TAC[ring_isomorphism; group_isomorphism; ring_isomorphisms;
                group_isomorphisms] THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    SMT_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP]) in
  let ADH_L198_INF = prove
   (`!(k:A ring) m (G:((A->real)->real)#((A->real)->complex)->complex) n C.
       number_field k /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
         (infinite_adele_topology k) m /\
       continuous_map (mixed_space_topology k,euclidean) G /\
       CARD(real_infinite_places k) + 2 * CARD(complex_infinite_places k) < n /\
       (!y. y IN topspace(mixed_space_topology k)
            ==> (&1 + sup({abs(FST y v) | v IN real_infinite_places k} UNION
                          {norm(SND y w) | w IN complex_infinite_places k}))
                pow n * norm(G y) <= C)
       ==> measure_integrable m (\x. G(mixed_space_map k x))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` INFINITE_ADELE_MIXED_SPACE_HOMEOMORPHISM) THEN
      STRIP_TAC THEN
    MP_TAC(ISPECL [`mixed_space_map (k:A ring)`;
                   `group_carrier(ring_additive_group(mixed_space_ring (k:A
                     ring)))`;
                   `m:((A->complex)->complex)measure_space`;
                   `G:((A->real)->real)#((A->real)->complex)->complex`]
           MEASURE_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL
    [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
     FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure])
       THEN
     REWRITE_TAC[RING_ADDITIVE_GROUP; TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
     FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [RING_ISOMORPHISM])
       THEN
     REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
     ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[o_DEF] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ADH_L198_MIXINT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `n:num`; `C:real`] THEN
      ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`ring_additive_group(infinite_adele_ring(k:A ring))`;
                          `infinite_adele_topology(k:A ring)`] THEN
    ASM_SIMP_TAC[ADH_L198_ADDISO]) in
  prove
   (`!(k:A ring) m (G:((A->real)->real)#((A->real)->complex)->complex) n C
     (H:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
      number_field k /\
      haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
      continuous_map (mixed_space_topology k,euclidean) G /\
      CARD(real_infinite_places k) + 2 * CARD(complex_infinite_places k) < n /\
      (!y. y IN topspace(mixed_space_topology k)
           ==> (&1 + sup({abs(FST y v) | v IN real_infinite_places k} UNION
                         {norm(SND y w) | w IN complex_infinite_places k}))
               pow n * norm(G y) <= C) /\
      (!s. open_in (finite_adele_topology (ring_of_integers k))
            {x | x IN topspace(finite_adele_topology (ring_of_integers k)) /\
                 H x IN s}) /\
      compact_in (finite_adele_topology (ring_of_integers k))
       (finite_adele_topology (ring_of_integers k) closure_of
        {x | x IN topspace(finite_adele_topology (ring_of_integers k)) /\
             ~(H x = Cx(&0))})
      ==> measure_integrable m (\x. G(mixed_space_map k (FST x)) * H(SND x))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_TAC `m1:((A->complex)->complex)measure_space` o
                MATCH_MP INFINITE_ADELE_RING_HAAR) THEN
    FIRST_ASSUM(X_CHOOSE_THEN
      `m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`
      (ASSUME_TAC o CONJUNCT1) o MATCH_MP FINITE_ADELE_RING_HAAR) THEN
    SUBGOAL_THEN `second_countable(infinite_adele_topology(k:A ring)) /\
                  second_countable(finite_adele_topology(ring_of_integers k))`
    STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
                  SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY;
                  DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS];
     ALL_TAC] THEN
    SUBGOAL_THEN `haar_measure (ring_additive_group(adele_ring (k:A ring)))
      (adele_topology k)
                   (prod_measure m1 m2)` ASSUME_TAC THENL
    [REWRITE_TAC[adele_ring; adele_topology; RING_ADDITIVE_GROUP_PROD_RING] THEN
     MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (adele_topology (k:A ring),euclidean)
       (\x.
         (G:((A->real)->real)#((A->real)->complex)->complex)(mixed_space_map k
           (FST x)) *
            (H:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)(SND
              x))`
    ASSUME_TAC THENL
    [REWRITE_TAC[adele_topology] THEN
     MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\x. (G:((A->real)->real)#((A->real)->complex)->complex)
                           (mixed_space_map (k:A ring) (FST x))) =
                    G o (mixed_space_map k o
                         (FST:((A->complex)->complex)#
                              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                              ->((A->complex)->complex)))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `mixed_space_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
      REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
      MESON_TAC[INFINITE_ADELE_MIXED_SPACE_HOMEOMORPHISM;
                HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
      SUBGOAL_THEN `(\x.
        (H:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)(SND x)) =
                    H o (SND:((A->complex)->complex)#
                             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                            ->((A->bool)->(num->A->bool)#(num->A->bool)->bool))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `finite_adele_topology(ring_of_integers(k:A ring))` THEN
      REWRITE_TAC[CONTINUOUS_MAP_SND] THEN
      REWRITE_TAC[CONTINUOUS_MAP; TOPSPACE_EUCLIDEAN; IN_UNIV; SUBSET_UNIV] THEN
      ASM_REWRITE_TAC[]];
     ALL_TAC] THEN
    MATCH_MP_TAC ADH_L198_TRANSFER THEN
    MAP_EVERY EXISTS_TAC [`ring_additive_group(adele_ring(k:A ring))`;
                          `adele_topology(k:A ring)`;
                          `prod_measure
                            (m1:((A->complex)->complex)measure_space)
         (m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space)`]
           THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [REWRITE_TAC[adele_topology] THEN MATCH_MP_TAC
      SECOND_COUNTABLE_PROD_TOPOLOGY THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    MP_TAC(ISPECL [`m1:((A->complex)->complex)measure_space`;
             `m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
                   `\x. (G:((A->real)->real)#((A->real)->complex)->complex)
                          (mixed_space_map (k:A ring) x)`;
                  `H:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
           ADH_L198_PROD) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
    [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
     MAP_EVERY EXISTS_TAC [`ring_additive_group(infinite_adele_ring(k:A ring))`;
                           `infinite_adele_topology(k:A ring)`] THEN
     ASM_REWRITE_TAC[];
     MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
     MAP_EVERY EXISTS_TAC
       [`ring_additive_group(finite_adele_ring(ring_of_integers(k:A ring)))`;
                           `finite_adele_topology(ring_of_integers(k:A
                             ring))`] THEN
     ASM_REWRITE_TAC[];
     MATCH_MP_TAC ADH_L198_INF THEN
     MAP_EVERY EXISTS_TAC [`n:num`; `C:real`] THEN ASM_REWRITE_TAC[];
     MATCH_MP_TAC ADH_L198_FIN THEN
     EXISTS_TAC `finite_adele_topology(ring_of_integers(k:A ring))` THEN
     ASM_REWRITE_TAC[] THEN
     UNDISCH_TAC `haar_measure
       (ring_additive_group(finite_adele_ring(ring_of_integers(k:A ring))))
       (finite_adele_topology(ring_of_integers k))
       (m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space)` THEN
     SIMP_TAC[haar_measure];
     MATCH_MP_TAC ADH_L198_MEAS THEN EXISTS_TAC `adele_topology(k:A ring)` THEN
     ASM_REWRITE_TAC[] THEN
     UNDISCH_TAC `haar_measure (ring_additive_group(adele_ring(k:A ring)))
       (adele_topology k)
       (prod_measure (m1:((A->complex)->complex)measure_space)
         (m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space))`
           THEN
     SIMP_TAC[haar_measure]]);;

(* ------------------------------------------------------------------------- *)
(* HAAR_MODULUS_ADELE_MUL                                                    *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_ADELE_MUL =
  let ADH_RMUL_AUT = prove
   (`!r:A ring a. ring_unit r a
       ==> group_automorphism (ring_additive_group r) (ring_mul r a)`,
    (* Library/ring_groups.ml *)
    ACCEPT_TAC RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM) in
  let ADH_PROD_RMUL = prove
   (`!r1 r2 (x:A) (y:B). ring_mul (prod_ring r1 r2) (x,y) =
       (\z. ring_mul r1 x (FST z), ring_mul r2 y (SND z))`,
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; PROD_RING]) in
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
  let ADH_HAAR_MODULUS_PROD_EX = prove
   (`!(G:A group) (H:B group) top top' f h.
       (?m. haar_measure G top m) /\ (?m. haar_measure H top' m) /\
       second_countable top /\ second_countable top' /\
       group_automorphism G f /\ homeomorphic_map (top,top) f /\
       group_automorphism H h /\ homeomorphic_map (top',top') h
       ==> haar_modulus (prod_group G H) (prod_topology top top')
                        (\z. f (FST z),h (SND z)) =
           haar_modulus G top f * haar_modulus H top' h`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m1:A measure_space`)
     (CONJUNCTS_THEN2 (X_CHOOSE_TAC `m2:B measure_space`) STRIP_ASSUME_TAC))
         THEN
    MATCH_MP_TAC HAAR_MODULUS_PROD THEN
    MAP_EVERY EXISTS_TAC [`m1:A measure_space`; `m2:B measure_space`] THEN
    ASM_REWRITE_TAC[]) in
  let ADH_FIN_HAAR_EX = prove
   (`!k:A ring. number_field k
       ==> ?m. haar_measure
                (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                (finite_adele_topology(ring_of_integers k)) m`,
    MESON_TAC[FINITE_ADELE_RING_HAAR]) in
  prove
   (`!(k:A ring) a.
        number_field k /\ ring_unit (adele_ring k) a
        ==> haar_modulus (ring_additive_group(adele_ring k)) (adele_topology k)
                         (ring_mul (adele_ring k) a) =
            idele_norm k a`,
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; adele_topology;
                RING_UNIT_PROD_RING; ADH_PROD_RMUL; FST; SND;
                RING_ADDITIVE_GROUP_PROD_RING; idele_norm] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ADH_HAAR_MODULUS_PROD_EX o
      lhand o snd) THEN
    ASM_SIMP_TAC[ADH_FIN_HAAR_EX; INFINITE_ADELE_RING_HAAR;
      SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
      SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
      COUNTABLE_RING_OF_INTEGERS; ADH_RMUL_AUT;
      ADH_TOPRING_MUL_HOMEO; TOPOLOGICAL_RING_INFINITE_ADELE_RING;
      TOPOLOGICAL_RING_FINITE_ADELE_RING; HAAR_MODULUS_INFINITE_ADELE_MUL;
      HAAR_MODULUS_FINITE_ADELE_MUL] THEN
    REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[ADH_FIN_HAAR_EX; INFINITE_ADELE_RING_HAAR;
      SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
      SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
      COUNTABLE_RING_OF_INTEGERS; ADH_RMUL_AUT;
      ADH_TOPRING_MUL_HOMEO; TOPOLOGICAL_RING_INFINITE_ADELE_RING;
      TOPOLOGICAL_RING_FINITE_ADELE_RING; HAAR_MODULUS_INFINITE_ADELE_MUL;
      HAAR_MODULUS_FINITE_ADELE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT. For a Haar measure m of the        *)
(* adeles, a unit a and an adele w, the Fourier integral of v |-> f(a *      *)
(* v) at w is the inverse Haar modulus of x |-> a * x times the Fourier      *)
(* integral of f at inv a * w (Bochner integrals, 0 if not integrable;       *)
(* psi and f need no laws).                                                  *)
(* ------------------------------------------------------------------------- *)

let ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT =
  let AFI_SET_TRANSPORT = prove
   (`!(c:A->bool) (f:A->A) g (P:A->bool).
       (!x. x IN c ==> f x IN c /\ g(f x) = x) /\
       (!y. y IN c ==> g y IN c /\ f(g y) = y)
       ==> {x | x IN c /\ P(f x)} = IMAGE g {y | y IN c /\ P y}`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_MESON_TAC[]) in

  let AFI_HAAR_SETS_TRANSPORT = prove
   (`!G top (m:A measure_space) f g.
       haar_measure G top m /\ second_countable top /\
       group_automorphism G f /\ homeomorphic_map (top,top) f /\
       group_automorphism G g /\ homeomorphic_map (top,top) g /\
       (!x. x IN group_carrier G ==> f x IN group_carrier G /\ g(f x) = x) /\
       (!y. y IN group_carrier G ==> g y IN group_carrier G /\ f(g y) = y)
       ==> !P. ({x | x IN measure_carrier m /\ P(f x)} IN measure_sets m <=>
                {y | y IN measure_carrier m /\ P y} IN measure_sets m) /\
               ({x | x IN measure_carrier m /\ P(f x)} IN measure_finite m <=>
                {y | y IN measure_carrier m /\ P y} IN measure_finite m) /\
               ({y | y IN measure_carrier m /\ P y} IN measure_sets m
                ==> measure_value m {x | x IN measure_carrier m /\ P(f x)} =
                    haar_modulus G top g *
                    measure_value m {y | y IN measure_carrier m /\ P y})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
    SUBST1_TAC THENL
     [ASM_MESON_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
    MP_TAC(ISPECL [`group_carrier G:A->bool`; `f:A->A`; `g:A->A`; `P:A->bool`]
      AFI_SET_TRANSPORT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ABBREV_TAC `s = {y | y IN group_carrier G /\ (P:A->bool) y}` THEN
    SUBGOAL_THEN `IMAGE (f:A->A) (IMAGE g s) = s` ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`; `g:A->A`]
      HAAR_MODULUS) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`; `f:A->A`]
      HAAR_MODULUS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `IMAGE (g:A->A) s` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->bool` o CONJUNCT2) THEN
    ASM_SMT_TAC[MEASURE_FINITE_IMP_SETS]) in

  let AFI_RIC = prove
   (`!(g:real->real) (s:real->bool) (c:real).
       ~(c = &0)
       ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on s)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o
        MATCH_MP REAL_INTEGRABLE_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
      ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]) in

  let AFI_HAAR_REAL_INTEGRABLE_TRANSPORT = prove
   (`!G top (m:A measure_space) f g.
       haar_measure G top m /\ second_countable top /\
       group_automorphism G f /\ homeomorphic_map (top,top) f /\
       group_automorphism G g /\ homeomorphic_map (top,top) g /\
       (!x. x IN group_carrier G ==> f x IN group_carrier G /\ g(f x) = x) /\
       (!y. y IN group_carrier G ==> g y IN group_carrier G /\ f(g y) = y)
       ==> !h:A->real.
             (measure_measurable m (lift o (h o f)) <=>
              measure_measurable m (lift o h)) /\
             (measure_real_integrable m (h o f) <=>
              measure_real_integrable m h)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP AFI_HAAR_SETS_TRANSPORT) THEN
    SUBGOAL_THEN `&0 < haar_modulus G top (g:A->A)` ASSUME_TAC THENL
     [ASM_SMT_TAC[HAAR_MODULUS]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(GEN `t:real` (BETA_RULE(SPEC `\y:A. t < (h:A->real) y` th))) THEN
      MP_TAC(GEN `t:real` (BETA_RULE(SPEC `\y:A. t < abs((h:A->real) y)` th))))
    THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(a <=> b) /\ (b ==> (c <=> d)) /\ (~b ==> ~c /\ ~d)
                       ==> (a <=> b) /\ (c <=> d)`) THEN
    REWRITE_TAC[measure_real_integrable] THEN
    ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL; o_THM] THEN
    CONJ_TAC THENL [ALL_TAC; SMT_TAC[]] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!t. {x | x IN measure_carrier m /\ t < abs((h:A->real) x)} IN
          measure_sets m`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`]
        MEASURE_MEASURABLE_REAL_ABS) THEN
      ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL; ETA_AX];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ETA_AX] THEN
    MATCH_MP_TAC(TAUT `(b <=> c) ==> (a /\ b <=> a /\ c)`) THEN
    MATCH_MP_TAC AFI_RIC THEN ASM_REAL_ARITH_TAC) in

  let AFI_HAAR_REAL_INTEGRAL_TRANSPORT = prove
   (`!G top (m:A measure_space) f g.
       haar_measure G top m /\ second_countable top /\
       group_automorphism G f /\ homeomorphic_map (top,top) f /\
       group_automorphism G g /\ homeomorphic_map (top,top) g /\
       (!x. x IN group_carrier G ==> f x IN group_carrier G /\ g(f x) = x) /\
       (!y. y IN group_carrier G ==> g y IN group_carrier G /\ f(g y) = y)
       ==> !h:A->real. measure_real_integral m (h o f) =
                       haar_modulus G top g * measure_real_integral m h`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP AFI_HAAR_REAL_INTEGRABLE_TRANSPORT) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP AFI_HAAR_SETS_TRANSPORT) THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < haar_modulus G top (g:A->A)` ASSUME_TAC THENL
     [ASM_SMT_TAC[HAAR_MODULUS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!h:A->real. (!x. x IN measure_carrier m ==> &0 <= h x) /\
                  measure_real_integrable m h
                  ==> measure_real_integral m (h o (f:A->A)) =
                      haar_modulus G top (g:A->A) * measure_real_integral m h`
    ASSUME_TAC THENL
     [X_GEN_TAC `h:A->real` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(!x. x IN measure_carrier m ==> &0 <= ((h:A->real) o (f:A->A)) x) /\
        measure_real_integrable m (h o f)`
      STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!t. {x | x IN measure_carrier m /\ t < (h:A->real) x} IN measure_sets m`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[measure_real_integrable; MEASURE_MEASURABLE_REAL];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN REWRITE_TAC[o_THM] THEN
      FIRST_X_ASSUM(fun th ->
        if is_forall(concl th) &&
           can (find_term ((=) `P:A->bool`)) (concl th)
        then MP_TAC(GEN `t:real`
               (BETA_RULE(SPEC `\y:A. t < (h:A->real) y` th)))
        else failwith "") THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
      MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
      MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`]
        MEASURE_REAL_INTEGRABLE_POS) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `h:A->real` THEN
    ASM_CASES_TAC `measure_real_integrable m (h:A->real)` THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[measure_real_integral] THEN REAL_ARITH_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(h:A->real) o (f:A->A)`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[o_THM; REAL_SUB_LDISTRIB] THEN
    BINOP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. max ((h:A->real) x) (&0)`);
      FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. max (--(h:A->real) x) (&0)`)] THEN
    ASM_REWRITE_TAC[o_DEF; REAL_LE_MAX; REAL_LE_REFL]) in

  let AFI_HAAR_INTEGRAL_TRANSPORT = prove
   (`!G top (m:A measure_space) f g.
       haar_measure G top m /\ second_countable top /\
       group_automorphism G f /\ homeomorphic_map (top,top) f /\
       group_automorphism G g /\ homeomorphic_map (top,top) g /\
       (!x. x IN group_carrier G ==> f x IN group_carrier G /\ g(f x) = x) /\
       (!y. y IN group_carrier G ==> g y IN group_carrier G /\ f(g y) = y)
       ==> !h:A->real^N.
             (measure_integrable m (h o f) <=> measure_integrable m h) /\
             measure_integral m (h o f) =
             haar_modulus G top g % measure_integral m h`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP AFI_HAAR_REAL_INTEGRABLE_TRANSPORT) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP AFI_HAAR_REAL_INTEGRAL_TRANSPORT) THEN
    SUBGOAL_THEN
     `!i. (\x. ((h:A->real^N) o (f:A->A)) x$i) = (\x. h x$i) o f`
    ASSUME_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(a <=> b) /\ ((a <=> b) ==> c) ==> (a <=> b) /\ c`) THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[measure_integrable]; DISCH_TAC] THEN
    REWRITE_TAC[measure_integral] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_RZERO] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT] THEN
    ASM_REWRITE_TAC[]) in

  let AFI_RMUL_AUT = prove
     (`!r:A ring a. ring_unit r a
         ==> group_automorphism (ring_additive_group r) (ring_mul r a)`,
      (* Library/ring_groups.ml *)
      ACCEPT_TAC RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM) in

  let AFI_TOPRING_MUL_HOMEO = prove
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

  let AFI_IDELE_NORM_1 = prove
   (`!k:A ring. number_field k ==> idele_norm k (ring_1 (adele_ring k)) = &1`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (ring_1 (adele_ring k))`
    ASSUME_TAC THENL [REWRITE_TAC[RING_UNIT_1]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1 (adele_ring (k:A ring))`;
                   `ring_1 (adele_ring (k:A ring))`] IDELE_NORM_MUL) THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1 (adele_ring (k:A ring))`]
      IDELE_NORM_POS) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`idele_norm k (ring_1 (adele_ring (k:A ring)))`,`n:real`) THEN
    CONV_TAC REAL_FIELD) in

  let AFI_RING_INTEGRAL_COMP_MUL = prove
   (`!(r:B ring) top (m:B measure_space) (psi:B->complex) (f:B->complex) a w.
       topological_ring r top /\ second_countable top /\
       haar_measure (ring_additive_group r) top m /\
       ring_unit r a /\ w IN ring_carrier r
       ==> measure_integral m
            (\v. psi(ring_neg r (ring_mul r v w)) * f(ring_mul r a v)) =
           haar_modulus (ring_additive_group r) top
             (ring_mul r (ring_inv r a)) %
           measure_integral m
            (\v. psi(ring_neg r (ring_mul r v (ring_mul r (ring_inv r a) w))) *
                 f v)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:B) IN ring_carrier r /\ ring_inv r a IN ring_carrier r /\
      ring_unit r (ring_inv r a) /\
      ring_mul r a (ring_inv r a) = ring_1 r /\
      ring_mul r (ring_inv r a) a = ring_1 r`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_unit; RING_INV; RING_MUL_LINV; RING_MUL_RINV;
                    RING_UNIT_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_additive_group (r:B ring)`; `top:B topology`;
                   `m:B measure_space`; `ring_mul (r:B ring) a`;
                   `ring_mul (r:B ring) (ring_inv r a)`]
      (INST_TYPE [`:2`,`:N`] AFI_HAAR_INTEGRAL_TRANSPORT)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[AFI_RMUL_AUT; AFI_TOPRING_MUL_HOMEO; RING_ADDITIVE_GROUP;
                   RING_MUL; RING_MUL_ASSOC; RING_MUL_LID];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o ISPEC
     `\u:B. (psi:B->complex)
              (ring_neg r (ring_mul r u (ring_mul r (ring_inv r a) w))) *
            (f:B->complex) u`) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:B measure_space) (f:B->real^2) g.
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> measure_integral m f = measure_integral m g`) THEN
    X_GEN_TAC `v:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(v:B) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r (ring_mul r a v) (ring_mul r (ring_inv r a) w) =
      ring_mul r v (w:B)`
    (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `ring_mul r a (ring_mul r (ring_inv r a) w) = (w:B)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LID]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul r a v = ring_mul r v (a:B)` SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL]) in

  let AFI_IDELE_NORM_INV = prove
   (`!(k:A ring) x.
       number_field k /\ ring_unit (adele_ring k) x
       ==> idele_norm k (ring_inv (adele_ring k) x) = inv(idele_norm k x)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `idele_norm (k:A ring)
        (ring_mul (adele_ring k) x (ring_inv (adele_ring k) x)) =
      idele_norm k x * idele_norm k (ring_inv (adele_ring k) x)`
    MP_TAC THENL
     [MATCH_MP_TAC IDELE_NORM_MUL THEN ASM_SIMP_TAC[RING_UNIT_INV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RINV; AFI_IDELE_NORM_1] THEN
    SUBGOAL_THEN `&0 < idele_norm (k:A ring) x` MP_TAC THENL
     [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD) in

  prove
   (`!(k:A ring) m psi f a w.
       number_field k /\
       haar_measure (ring_additive_group (adele_ring k)) (adele_topology k) m /\
       ring_unit (adele_ring k) a /\ w IN ring_carrier (adele_ring k)
       ==> measure_integral m
            (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
                 f(ring_mul (adele_ring k) a v)) =
           Cx(inv(haar_modulus (ring_additive_group (adele_ring k))
                    (adele_topology k) (ring_mul (adele_ring k) a))) *
           measure_integral m
            (\v. psi(ring_neg (adele_ring k)
                       (ring_mul (adele_ring k) v
                          (ring_mul (adele_ring k) (ring_inv (adele_ring k) a)
                             w))) *
                 f v)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL(ISPECL
     [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`]
      AFI_RING_INTEGRAL_COMP_MUL)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING;
                   SECOND_COUNTABLE_ADELE_TOPOLOGY];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_CMUL; HAAR_MODULUS_ADELE_MUL; RING_UNIT_INV;
                 AFI_IDELE_NORM_INV]);;

(* ------------------------------------------------------------------------- *)
(* ADELE_RING_DISTRIB_HAAR_CHAR_ADELE_MAP.                                   *)
(* Multiplication by a principal unit a of the number field k has Haar       *)
(* modulus 1 on the adele ring: the modulus is the idele norm                *)
(* (HAAR_MODULUS_ADELE_MUL), which is 1 on k^* by the product formula        *)
(* (IDELE_NORM_ADELE_MAP).                                                   *)
(* ------------------------------------------------------------------------- *)

let ADELE_RING_DISTRIB_HAAR_CHAR_ADELE_MAP = prove
 (`!(k:A ring) a.
       number_field k /\ ring_unit k a
       ==> haar_modulus (ring_additive_group(adele_ring k)) (adele_topology k)
                        (ring_mul (adele_ring k) (adele_map k a)) = &1`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HAAR_MODULUS_ADELE_MUL; RING_UNIT_ADELE_MAP] THEN
  MATCH_MP_TAC IDELE_NORM_ADELE_MAP THEN
  ASM_MESON_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* ADELE_RING_MEASURE_PRESERVING_MUL_ADELE_MAP. Multiplication by a nonzero  *)
(* principal adele preserves every Haar measure m of the adele ring (that f  *)
(* preserves m is pushforward_measure f (measure_carrier m) m = m, as in     *)
(* FLT/measurespace.ml), by ADELE_RING_DISTRIB_HAAR_CHAR_ADELE_MAP and       *)
(* HAAR_MODULUS_EQ_1.                                                        *)
(* ------------------------------------------------------------------------- *)

let ADELE_RING_MEASURE_PRESERVING_MUL_ADELE_MAP =
  let ADMP_RMUL_AUT = prove
   (`!r:A ring a. ring_unit r a
       ==> group_automorphism (ring_additive_group r) (ring_mul r a)`,
    (* Library/ring_groups.ml *)
    ACCEPT_TAC RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM) in
  let ADMP_TOPRING_MUL_HOMEO = prove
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
  prove
  
   (`!(k:A ring) m a.
         number_field k /\
         haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m
             /\
         a IN ring_carrier k /\ ~(a = ring_0 k)
         ==> pushforward_measure (ring_mul (adele_ring k) (adele_map k a))
                                 (measure_carrier m) m = m`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit k (a:A)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (adele_ring k) (adele_map k (a:A))` ASSUME_TAC
    THENL [ASM_SIMP_TAC[RING_UNIT_ADELE_MAP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_carrier m = group_carrier(ring_additive_group(adele_ring(k:A
         ring)))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
      SIMP_TAC[left_invariant_measure; topological_group];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] HAAR_MODULUS_EQ_1) th)) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_mul (adele_ring k) (adele_map k (a:A))`) THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_ADELE_TOPOLOGY; ADMP_RMUL_AUT;
                 ADMP_TOPRING_MUL_HOMEO; TOPOLOGICAL_RING_ADELE_RING;
                 ADELE_RING_DISTRIB_HAAR_CHAR_ADELE_MAP]);;
