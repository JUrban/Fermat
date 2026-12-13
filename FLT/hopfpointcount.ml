(* ========================================================================= *)
(* Point counts of Hopf algebras over Z: for a commutative Hopf algebra s    *)
(* over Z that is torsion-free, finitely generated and integral over Z up to *)
(* integer multiples, if every point in an algebraically closed field of     *)
(* characteristic zero is killed by 2^m, then for every field k the k-points *)
(* form a finite group of order a power of 2.                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 9 theorems of this file is kept.     *)

needs "Library/integer.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/rational_field.ml";;
needs "Algebra/hopf.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "FLT/finflat.ml";;

let hopfpointcount_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms from Q to fields of characteristic zero.                    *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_FIELD_HOMOMORPHISM_CHAR_0_EXISTS = prove
 (`!k:A ring.
     field k /\ ring_char k = 0
     ==> ?h. ring_homomorphism(rational_field,k) h /\
             !n. h(real_of_int n) = ring_of_int k n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. ring_of_int rational_field n = real_of_int n`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_homomorphism(rational_field,real_ring) (\x:real. x)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                  REAL_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE; IN_UNIV];
      ALL_TAC] THEN
    GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `n:int` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    REWRITE_TAC[REAL_RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `?h:real->A. ring_homomorphism(rational_field,k) h`
  MP_TAC THENL
   [ONCE_REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
    MATCH_MP_TAC PRIME_SUBFIELD_HOMOMORPHISM_EXISTS THEN
    ASM_REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CHAR];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:real->A` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `n:int` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Elements killed by all points in an algebraically closed                  *)
(* field of characteristic zero are nilpotent.                               *)
(* ------------------------------------------------------------------------- *)

the_interface := hopfpointcount_saved_interface;;
