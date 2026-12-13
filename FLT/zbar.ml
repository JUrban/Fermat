(* ========================================================================= *)
(* Every rational prime p lies in a maximal ideal of the algebraic integers. *)
(* No new constant. The algebraic integers are the ring of integers of       *)
(* complex_ring, ANT/numfield.ml's ring_of_integers complex_ring             *)
(* (ring_of_int complex_ring n = Cx(real_of_int n), COMPLEX_RING_OF_INT).    *)
(*                                                                           *)
(* RING_OF_INTEGERS_MAXIMAL_IDEAL_RING_OF_NUM_PRIME of ANT/numfield.ml       *)
(* gives, at k = complex_ring, COMPLEX_RING_OF_INTEGERS_MAXIMAL_IDEAL_PRIME. *)
(*                                                                           *)
(* needs ANT/complex_embeddings.ml (complex_ring, FIELD_COMPLEX_RING,        *)
(* RING_CHAR_COMPLEX_RING, COMPLEX_RING_OF_NUM; it loads ANT/numfield.ml,    *)
(* for ring_of_integers and                                                  *)
(* RING_OF_INTEGERS_MAXIMAL_IDEAL_RING_OF_NUM_PRIME). No definitions, no     *)
(* constants.                                                                *)
(*                                                                           *)
(* A homomorphism from the algebraic integers to an algebraically closed     *)
(* field of prime characteristic:                                            *)
(* COMPLEX_RING_OF_INTEGERS_HOMOMORPHISM_PRIME.                              *)
(* It also uses Library/fieldtheory.ml                                       *)
(* (ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) and ANT/integral.ml, both loaded  *)
(* by ANT/complex_embeddings.ml; no definitions, no constants.               *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "ANT/complex_embeddings.ml";;

(* ========================================================================= *)
(* A rational prime lies in a maximal ideal of the algebraic integers.       *)
(* ========================================================================= *)

(* Every rational prime p lies in a maximal ideal of the algebraic           *)
(* integers, the ring of integers of complex_ring.                           *)

let COMPLEX_RING_OF_INTEGERS_MAXIMAL_IDEAL_PRIME = prove
 (`!p. prime p
       ==> ?m. maximal_ideal (ring_of_integers complex_ring) m /\ Cx(&p) IN m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `p:num`]
    RING_OF_INTEGERS_MAXIMAL_IDEAL_RING_OF_NUM_PRIME) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; RING_CHAR_COMPLEX_RING;
                  COMPLEX_RING_OF_NUM]);;
