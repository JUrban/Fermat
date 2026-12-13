(* ========================================================================= *)
(* Odd vanishing of norm parts (V2).                                         *)
(*                                                                           *)
(* For number fields k and l along h, sg in the Galois group of order n and  *)
(* degree n, and a function on GL_2 of the adeles of l that is odd above a   *)
(* nonzero prime p of the integers of k: the semi-local determinant order    *)
(* is invariant under the Galois action, h of the norm is the product of     *)
(* the n Galois conjugates, the kernel term at d vanishes when the p-adic    *)
(* valuation of the norm of det d is even, a norm class of a matrix with     *)
(* square determinant has that even valuation, and so the central and        *)
(* unipotent norm parts of the twisted adelic kernel vanish.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 7 theorems of this file is kept.     *)

needs "Multivariate/measure.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/complexes.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/oddvanishing.ml";;
needs "FLT/sigmaadelic.ml";;
needs "FLT/algebranormhoms.ml";;
needs "FLT/semilocalcomp.ml";;

(* ------------------------------------------------------------------------- *)
(* The Galois action on determinants over the adeles of l.                   *)
(* ------------------------------------------------------------------------- *)

let SIGMA_ADELIC_ACT_DET = prove
 (`!(l:B ring) (sg:B->B)
    (g:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2).
        number_field l /\ ring_automorphism l sg /\
        g IN group_carrier(general_linear_group(adele_ring l))
        ==> ring_homomorphism(adele_ring l,adele_ring l)
              (adele_transport (l,l) sg) /\
            sigma_adelic_act l sg g IN
              group_carrier(general_linear_group(adele_ring l)) /\
            ring_matrix_det (adele_ring l) (sigma_adelic_act l sg g) =
            adele_transport (l,l) sg (ring_matrix_det (adele_ring l) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(adele_ring l,adele_ring l)
      (adele_transport ((l:B ring),l) sg)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_automorphism]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[adele_ring; ADELE_TRANSPORT_PAIRED;
                RING_HOMOMORPHISM_PAIRED2; ETA_AX] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT;
                 RING_HOMOMORPHISM_FINITE_ADELE_TRANSPORT;
                 DEDEKIND_RING_OF_INTEGERS; RING_ISOMORPHISM_RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[sigma_adelic_act] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP
      (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_MATRIX_DET_MAP THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(g:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring(l:B ring)))` THEN
    REWRITE_TAC[CONJUNCT1 GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[]]);;
