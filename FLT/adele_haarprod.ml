(* ========================================================================= *)
(* Haar measures on GL_N of a product ring and of the adele ring:            *)
(*                                                                           *)
(*   - EXISTS_HAAR_MEASURE_GENERAL_LINEAR_PROD_RING: if GL_N(r1) and         *)
(*     GL_N(r2) have Haar measures and second countable GL_N topologies,     *)
(*     then GL_N(r1 x r2) has a Haar measure (the pushforward of the         *)
(*     product measure along the entrywise pairing of matrices);             *)
(*   - EXISTS_HAAR_MEASURE_GL_ADELE_OF_INFINITE_ADELE: GL_N of the adele     *)
(*     ring of a number field has a Haar measure once GL_N of its infinite   *)
(*     adele ring has one (the finite part is EXISTS_HAAR_MEASURE_GL_FINITE_ *)
(*     ADELE);                                                               *)
(*   - EXISTS_HAAR_MEASURE_GL2_ADELE_RATIONAL: GL_2 of the adele ring of Q   *)
(*     has a Haar measure.                                                   *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "FLT/adele_haarexist.ml";;
needs "FLT/automorphic.ml";;

(* ------------------------------------------------------------------------- *)
(* GL_N of a product ring. Local lemmas: g |-> (FST-part, SND-part) is a     *)
(* group isomorphism from GL_N(r1 x r2) onto GL_N(r1) x GL_N(r2)             *)
(* (lemma_gliso, a copy of the local lemma of                                *)
(* ADELE_GL_HAAR_PUSHFORWARD_EQ_SCALE_PROD in adele_glhaar.ml), and the      *)
(* entrywise pairing inverts it (hp_fh).                                     *)
(* ------------------------------------------------------------------------- *)

let EXISTS_HAAR_MEASURE_GENERAL_LINEAR_PROD_RING =
  let lemma_gliso = prove
   (`!(r1:A ring) (r2:B ring).
       group_isomorphism
        (general_linear_group (prod_ring r1 r2):((A#B)^N^N)group,
         prod_group (general_linear_group r1) (general_linear_group r2))
        (\g. ring_matrix_map FST g,ring_matrix_map SND g)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; CONJUNCT1 PROD_GROUP] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GROUP_HOMOMORPHISM_PAIRWISE; o_DEF; ETA_AX] THEN
      CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      REWRITE_TAC[RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND];
      REWRITE_TAC[EXTENSION; IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`m1:A^N^N`; `m2:B^N^N`] THEN EQ_TAC THENL
       [SMT_TAC[GENERAL_LINEAR_GROUP_PROD_RING];
        STRIP_TAC THEN
        EXISTS_TAC `(lambda i j. (m1:A^N^N)$i$j,(m2:B^N^N)$i$j):(A#B)^N^N` THEN
        ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP_PROD_RING;
                        RING_MATRIX_MAP_FST_SND_LAMBDA]];
      REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[RING_MATRIX_MAP_FST_SND_EQ]]) in
  let hp_fh = prove
   (`!g:(A#B)^N^N.
       (\p:(A^N^N)#(B^N^N). (lambda i j. (FST p)$i$j,(SND p)$i$j):(A#B)^N^N)
         (ring_matrix_map FST g,ring_matrix_map SND g) = g`,
    GEN_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[RING_MATRIX_MAP_FST_SND_EQ]
     `ring_matrix_map FST (x:(A#B)^N^N) = ring_matrix_map FST g /\
      ring_matrix_map SND x = ring_matrix_map SND g ==> x = g`) THEN
    REWRITE_TAC[RING_MATRIX_MAP_FST_SND_LAMBDA]) in
  prove
   (`!(r1:A ring) (r2:B ring) (top1:A topology) (top2:B topology)
      (m1:(A^N^N)measure_space) (m2:(B^N^N)measure_space).
       topspace top1 = ring_carrier r1 /\ topspace top2 = ring_carrier r2 /\
       haar_measure (general_linear_group r1)
         (general_linear_topology r1 top1) m1 /\
       haar_measure (general_linear_group r2)
         (general_linear_topology r2 top2) m2 /\
       second_countable (general_linear_topology r1 top1:(A^N^N)topology) /\
       second_countable (general_linear_topology r2 top2:(B^N^N)topology)
       ==> ?m:((A#B)^N^N)measure_space.
             haar_measure (general_linear_group (prod_ring r1 r2))
              (general_linear_topology (prod_ring r1 r2)
                (prod_topology top1 top2)) m`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `f = \p:(A^N^N)#(B^N^N).
                      (lambda i j. (FST p)$i$j,(SND p)$i$j):(A#B)^N^N` THEN
    SUBGOAL_THEN
     `!g:(A#B)^N^N. f(ring_matrix_map FST g,ring_matrix_map SND g) = g`
    ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "f" THEN
      MP_TAC(SPEC `g:(A#B)^N^N` hp_fh) THEN
      REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    EXISTS_TAC
     `pushforward_measure (f:(A^N^N)#(B^N^N)->(A#B)^N^N)
       (group_carrier
         (general_linear_group (prod_ring (r1:A ring) (r2:B ring))))
       (prod_measure (m1:(A^N^N)measure_space) (m2:(B^N^N)measure_space))`
    THEN MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC
     [`prod_group (general_linear_group (r1:A ring))
        (general_linear_group (r2:B ring)):((A^N^N)#(B^N^N))group`;
      `prod_topology (general_linear_topology (r1:A ring) top1)
        (general_linear_topology (r2:B ring) top2):
        ((A^N^N)#(B^N^N))topology`]
    THEN ASM_SIMP_TAC[HAAR_MEASURE_PROD_GROUP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ISOMORPHISM_INVERSE THEN
      EXISTS_TAC
       `\g:(A#B)^N^N. ring_matrix_map FST g,ring_matrix_map SND g` THEN
      ASM_REWRITE_TAC[lemma_gliso];
      MP_TAC(ISPECL [`r1:A ring`; `r2:B ring`; `top1:A topology`;
                     `top2:B topology`]
        HOMEOMORPHIC_MAP_GENERAL_LINEAR_PROD_RING) THEN
      ASM_REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:(A^N^N)#(B^N^N)->(A#B)^N^N`
        STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `\g:(A#B)^N^N. ring_matrix_map FST g,ring_matrix_map SND g`
      THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `!y. y IN topspace (prod_topology (general_linear_topology (r1:A ring)
               top1) (general_linear_topology (r2:B ring) top2))
            ==> (f:(A^N^N)#(B^N^N)->(A#B)^N^N) y = g y`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN ASM_SMT_TAC[CONTINUOUS_MAP_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* GL_N of the adele ring of a number field k: the product of a Haar measure *)
(* on GL_N of the infinite adeles and one on GL_N of the finite adeles.      *)
(* ------------------------------------------------------------------------- *)

let EXISTS_HAAR_MEASURE_GL_ADELE_OF_INFINITE_ADELE = prove
 (`!k:A ring.
     number_field k /\
     (?ma:(((A->complex)->complex)^N^N)measure_space.
        haar_measure (general_linear_group (infinite_adele_ring k))
          (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) ma)
     ==> ?m:((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)
             measure_space.
           haar_measure (general_linear_group (adele_ring k))
             (general_linear_topology (adele_ring k) (adele_topology k)) m`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `ma:(((A->complex)->complex)^N^N)measure_space`)) THEN
  FIRST_ASSUM(X_CHOOSE_TAC
    `mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)measure_space`
    o MATCH_MP EXISTS_HAAR_MEASURE_GL_FINITE_ADELE) THEN
  REWRITE_TAC[adele_ring; adele_topology] THEN
  MATCH_MP_TAC EXISTS_HAAR_MEASURE_GENERAL_LINEAR_PROD_RING THEN
  MAP_EVERY EXISTS_TAC
   [`ma:(((A->complex)->complex)^N^N)measure_space`;
    `mf:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)measure_space`]
  THEN ASM_SIMP_TAC[REWRITE_RULE[topological_ring]
      TOPOLOGICAL_RING_INFINITE_ADELE_RING;
    TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
    SECOND_COUNTABLE_GENERAL_LINEAR_FINITE_ADELE_TOPOLOGY;
    COUNTABLE_RING_OF_INTEGERS] THEN
  MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
  ASM_SIMP_TAC[REWRITE_RULE[topological_ring]
      TOPOLOGICAL_RING_INFINITE_ADELE_RING;
    SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY]);;

(* ------------------------------------------------------------------------- *)
(* GL_2 of the adele ring of Q, from EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_ *)
(* RATIONAL.                                                                 *)
(* ------------------------------------------------------------------------- *)

let EXISTS_HAAR_MEASURE_GL2_ADELE_RATIONAL = prove
 (`?m:((((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
        measure_space.
     haar_measure (general_linear_group (adele_ring rational_field))
       (general_linear_topology (adele_ring rational_field)
         (adele_topology rational_field)) m`,
  MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL_ADELE_OF_INFINITE_ADELE THEN
  REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
              EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_RATIONAL]);;
