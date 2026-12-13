(* ========================================================================= *)
(* Residue fields of adic completions and ring homomorphisms between adic    *)
(* completions: the residue field of the completion of a noetherian ring     *)
(* at a maximal ideal with finite residue field is finite of the same        *)
(* size; two ring homomorphisms out of such a completion into an adically    *)
(* separated ring that map the maximal ideal into the maximal ideal and      *)
(* agree on the ring itself are equal; every adically complete ring in       *)
(* which p lies in the ideal receives a ring homomorphism from the p-adic    *)
(* integers.                                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

needs "Algebra/completion.ml";;
needs "FLT/localfield.ml";;

(* ------------------------------------------------------------------------- *)
(* Let p be a prime and J an ideal of a ring S with S J-adically             *)
(* complete (adically_complete: the canonical map from S to its J-adic       *)
(* completion is a ring isomorphism) and p in J. Then there is a ring        *)
(* homomorphism from padic_integer_ring p to S.                              *)
(* ------------------------------------------------------------------------- *)

let PADIC_INTEGER_RING_HOMOMORPHISM_EXISTS_COMPLETE = prove
 (`!p (S:A ring) J.
        prime p /\ ring_ideal S J /\ adically_complete S J /\
        ring_of_num S p IN J
        ==> ?h. ring_homomorphism(padic_integer_ring p,S) h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[adically_complete; ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(num->A->bool)->A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `P = ideal_generated integer_ring {&p:int}` THEN
  SUBGOAL_THEN `ring_ideal integer_ring (P:int->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(integer_ring,S) (ring_of_int (S:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (ring_of_int (S:A ring)) P SUBSET J` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(P:int->bool) SUBSET
      {x | x IN ring_carrier integer_ring /\ ring_of_int (S:A ring) x IN J}`
    MP_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[RING_IDEAL_HOMOMORPHIC_PREIMAGE] THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_ELIM_THM; INTEGER_RING; IN_UNIV;
                      RING_OF_INT_OF_NUM] THEN
      MP_TAC(ISPECL [`integer_ring`; `S:A ring`; `ring_of_int (S:A ring)`;
                     `J:A->bool`] RING_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV];
      SET_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `(e:(num->A->bool)->A) o
              adic_completion_ring_hom S J (ring_of_int (S:A ring))` THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `adic_completion_ring (S:A ring) J` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[padic_integer_ring] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_ring`; `S:A ring`; `ring_of_int (S:A ring)`;
                 `P:int->bool`; `J:A->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_SIMP_TAC[]);;
