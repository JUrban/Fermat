(* ========================================================================= *)
(* The Galois action on GL_2 of the adeles of a number field.                *)
(*                                                                           *)
(* For a number field l and a ring automorphism sg of l, sg acts on          *)
(* GL_2(A_l) entrywise through the adelic transport adele_transport (l,l) sg *)
(* of FLT/adele_galois.ml; the action on functions on GL_2(A_l), the         *)
(* twisted pairing against a measure, and the carrier of the twisted         *)
(* centralizer of an element of a group. Theorems: the identity acts         *)
(* trivially, composition, continuity for general_linear_topology,           *)
(* compatibility with the global points GL_2(l), and the two pairing lemmas. *)
(*                                                                           *)
(* sg is a ring automorphism of l (the identity is I, the product is sg o    *)
(* sh); statements hold on the carrier of GL_2(A_l) (complex values are      *)
(* real^2, cnj is the complex conjugate).                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 7 theorems of this file are kept.    *)

needs "Multivariate/measure.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/complexes.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/adele_galois.ml";;
needs "FLT/twistedorbital.ml";;
needs "FLT/gltopology.ml";;

(* ------------------------------------------------------------------------- *)
(* The sigma action on GL_2(A_l), on functions and the twisted pairing, and  *)
(* the twisted centralizer.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The entrywise action of sg through the adelic transport of                *)
(* FLT/adele_galois.ml.                                                      *)
let sigma_adelic_act = new_definition
 `sigma_adelic_act (l:B ring) (sg:B->B)
     (g:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) =
    ring_matrix_map (adele_transport (l,l) sg) g`;;

(* ph composed with sigma_adelic_act l sg.                                   *)
let sigma_section_act_on = new_definition
 `sigma_section_act_on (l:B ring) (sg:B->B) (ph:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex) =
    \g. ph(sigma_adelic_act l sg g)`;;

(* The carrier set of the subgroup {t | t d s(t)^-1 = d}.                    *)
let sigma_centralizer = new_definition
 `sigma_centralizer (G:A group) (s:A->A) (d:A) =
    {t | t IN group_carrier G /\
         group_mul G (group_mul G t d) (group_inv G (s t)) = d}`;;

(* The identity I acts trivially. *)
let SIGMA_ADELIC_ACT_ONE = prove
 (`!(l:B ring)
    (g:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2).
        number_field l /\ g IN group_carrier(general_linear_group(adele_ring l))
        ==> sigma_adelic_act l I g = g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; sigma_adelic_act] THEN
  STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM RING_MATRIX_MAP_ID] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_EQ THEN
  EXISTS_TAC `adele_ring (l:B ring)` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS;
              adele_transport; PAIR_EQ; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`z:(B->complex)->complex`;
    `a:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[INFINITE_ADELE_TRANSPORT_I];
    ASM_SIMP_TAC[FINITE_ADELE_TRANSPORT_I; DEDEKIND_RING_OF_INTEGERS]]);;

(* sg o sh acts as the composite of the actions; the local lemma composes    *)
(* the transports as ADELE_TRANSPORT_COMPOSE of                              *)
(* FLT/ideleclass_fundamental.ml does.                                       *)
let SIGMA_ADELIC_ACT_MUL = prove
 (`!(l:B ring) (sg:B->B) (sh:B->B)
    (g:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2).
        number_field l /\ ring_automorphism l sg /\ ring_automorphism l sh /\
        g IN group_carrier(general_linear_group(adele_ring l))
        ==> sigma_adelic_act l (sg o sh) g =
            sigma_adelic_act l sg (sigma_adelic_act l sh g)`,
  let adtc = prove
   (`!(l:B ring) (f:B->B) (g:B->B) x.
        number_field l /\ ring_isomorphism(l,l) f /\
        ring_isomorphism(l,l) g /\ x IN ring_carrier(adele_ring l)
        ==> adele_transport (l,l) g (adele_transport (l,l) f x) =
            adele_transport (l,l) (g o f) x`,
    REPEAT GEN_TAC THEN
    SPEC_TAC(`x:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`,
             `x:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS;
                adele_transport; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC
     [`z:(B->complex)->complex`;
      `a:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC INFINITE_ADELE_TRANSPORT_COMPOSE THEN
      ASM_MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC FINITE_ADELE_TRANSPORT_COMPOSE THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
                   RING_ISOMORPHISM_RING_OF_INTEGERS]]) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; sigma_adelic_act;
              ring_automorphism] THEN
  STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
  EXISTS_TAC `adele_ring (l:B ring)` THEN ASM_SIMP_TAC[adtc]);;

(* The local lemma is the matrix-map continuity of FLT/automorphic.ml, with  *)
(* the inverse step from GROUP_HOMOMORPHISM_INV.                             *)
let CONTINUOUS_SIGMA_ADELIC_ACT = prove
 (`!(l:B ring) (sg:B->B).
        number_field l /\ ring_automorphism l sg
        ==> continuous_map
             (general_linear_topology (adele_ring l) (adele_topology l)
                :((((B->complex)->complex)#
                   ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)
                 topology,
              general_linear_topology (adele_ring l) (adele_topology l))
             (sigma_adelic_act l sg)`,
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
  let cglm = prove
   (`!(r:A ring) (s:B ring) (top1:A topology) (top2:B topology) (h:A->B).
        topspace top1 = ring_carrier r /\ topspace top2 = ring_carrier s /\
        ring_homomorphism(r,s) h /\ continuous_map (top1,top2) h
        ==> continuous_map (general_linear_topology r top1:(A^N^N)topology,
                            general_linear_topology s top2)
                           (ring_matrix_map h)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!m:A^N^N. m IN group_carrier(general_linear_group r)
                ==> ring_matrix_inv s (ring_matrix_map (h:A->B) m) =
                    ring_matrix_map h (ring_matrix_inv r m)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o
        MATCH_MP GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      DISCH_THEN(fun th -> SIMP_TAC[th]);
      ALL_TAC] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
                 TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o
        MATCH_MP GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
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
      ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                   RING_MATRIX_MAP_COMPONENT] THEN
      MATCH_MP_TAC(INST_TYPE [`:A`,`:Y`] cmo) THEN
      MAP_EVERY EXISTS_TAC
       [`top1:A topology`; `\g:A^N^N. (ring_matrix_inv r g)$i$j`; `h:A->B`]]
    THEN ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_automorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sigma_adelic_act (l:B ring) sg =
    ring_matrix_map (adele_transport (l,l) sg)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; sigma_adelic_act]; ALL_TAC] THEN
  MATCH_MP_TAC cglm THEN ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY] THEN
  REWRITE_TAC[adele_ring; adele_topology; ADELE_TRANSPORT_PAIRED;
              RING_HOMOMORPHISM_PAIRED2; CONTINUOUS_MAP_PROD; ETA_AX] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT;
               RING_HOMOMORPHISM_FINITE_ADELE_TRANSPORT;
               CONTINUOUS_MAP_INFINITE_ADELE_TRANSPORT;
               CONTINUOUS_MAP_FINITE_ADELE_TRANSPORT;
               DEDEKIND_RING_OF_INTEGERS; RING_ISOMORPHISM_RING_OF_INTEGERS]);;

(* On GL_2(l), embedded by adele_map l, the action is the entrywise action   *)
(* of sg.                                                                    *)
let SIGMA_ADELIC_ACT_GLOBAL_POINTS = prove
 (`!(l:B ring) (sg:B->B) (g:B^2^2).
        number_field l /\ ring_automorphism l sg /\
        g IN group_carrier(general_linear_group l)
        ==> sigma_adelic_act l sg (ring_matrix_map (adele_map l) g) =
            ring_matrix_map (adele_map l) (ring_matrix_map sg g)`,
  let adtm = prove
   (`!(l:B ring) (sg:B->B) x.
        number_field l /\ ring_isomorphism(l,l) sg /\ x IN ring_carrier l
        ==> adele_transport (l,l) sg (adele_map l x) = adele_map l (sg x)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[adele_transport; adele_map; PAIR_EQ; FST; SND] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[INFINITE_ADELE_TRANSPORT_MAP];
      MATCH_MP_TAC FINITE_ADELE_TRANSPORT_MAP THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
                   RING_ISOMORPHISM_RING_OF_INTEGERS;
                   RING_OF_INTEGERS_FRACTION_FIELD; I_THM]]) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; sigma_adelic_act;
              ring_automorphism; ring_matrix] THEN
  STRIP_TAC THEN SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
  ASM_SIMP_TAC[adtm]);;
