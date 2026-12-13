(* ========================================================================= *)
(* A lemma on the Galois group of a Galois extension of prime degree that    *)
(* the proofs of this repository use beside Library/galois.ml.               *)
(* ========================================================================= *)

needs "Library/galois.ml";;

let GALOIS_GROUP_PRIME_DEGREE_NONTRIVIAL = prove
 (`!(h:A->B) k l p.
        galois_extension (k,l) h /\ finite_extension (k,l) h /\
        prime p /\ extension_degree (k,l) h = p
        ==> FINITE(group_carrier(galois_group (k,l) h)) /\
            CARD(group_carrier(galois_group (k,l) h)) = p /\
            ?s. s IN group_carrier (galois_group (k,l) h) /\ ~(s = I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Gal = galois_group (k:A ring,l:B ring) h` THEN
  SUBGOAL_THEN
   `FINITE(group_carrier Gal) /\ CARD(group_carrier Gal:(B->B)->bool) = p`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Gal" THEN ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `group_id Gal = (I:B->B)` (SUBST1_TAC o SYM) THENL
   [EXPAND_TAC "Gal" THEN REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `!s a:B->B. ~(s SUBSET {a}) ==> ?x. x IN s /\ ~(x = a)`) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`group_carrier Gal:(B->B)->bool`; `{group_id Gal:B->B}`]
    CARD_SUBSET) THEN
  ASM_REWRITE_TAC[FINITE_SING; CARD_SING] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC);;
