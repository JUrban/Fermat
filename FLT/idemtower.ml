(* ========================================================================= *)
(* Idempotent towers from a finite quotient: for a ring r with r/(l) finite  *)
(* and a maximal ideal p containing l, the local idempotent of p modulo (l), *)
(* lifted through the powers of (l) and transported along a ring             *)
(* homomorphism with dense image. General lemmas: stabilization of ideal     *)
(* powers and finite representatives modulo an ideal with finite quotient;   *)
(* local idempotents at a maximal ideal; lifting of idempotents through the  *)
(* powers of a principal ideal.                                              *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: num, pinned     *)
(* after the needs; real at the end; the interface is restored at the        *)
(* end.                                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

needs "ANT/ideal_arith.ml";;

let idemtower_saved_interface = !the_interface;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* FINITE_QUOTIENT_REPRESENTATIVES: if the quotient of r by an ideal i is    *)
(* finite, every subset s of r has a finite subset t such that every element *)
(* of s is congruent modulo i to an element of t (general lemma).            *)
(* ------------------------------------------------------------------------- *)

let FINITE_QUOTIENT_REPRESENTATIVES = prove
 (`!r (i:A->bool) s.
        ring_ideal r i /\ FINITE(ring_carrier(quotient_ring r i)) /\
        s SUBSET ring_carrier r
        ==> ?t. FINITE t /\ t SUBSET s /\
                !x. x IN s ==> ?y. y IN t /\ ring_sub r x y IN i`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (\c. @y:A. y IN s /\ ring_coset r i y = c)
                    (IMAGE (ring_coset r (i:A->bool)) s)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_carrier(quotient_ring r (i:A->bool))` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN ASM SET_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `?y:A. y IN s /\ ring_coset r i y = ring_coset r i x`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN SIMP_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?y:A. y IN s /\ ring_coset r i y = ring_coset r i x`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    ABBREV_TAC `z = @y:A. y IN s /\ ring_coset r i y = ring_coset r i x` THEN
    STRIP_TAC THEN EXISTS_TAC `z:A` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_coset r (i:A->bool) x` THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `i:A->bool`; `x:A`; `z:A`] RING_COSET_EQ) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* FINITE_QUOTIENT_MAXIMAL_IDEMPOTENT_TOWER: for a ring r with r/(l) finite, *)
(* a maximal ideal p containing l and a ring                                 *)
(* homomorphism h from s to r whose image is dense modulo every (l^m), there *)
(* is a sequence e in s with h(e m) idempotent modulo (l^m), h(e (m + 1))    *)
(* congruent to h(e m) modulo (l^m), 1 - h(e m) in p, h(e m) in every other  *)
(* maximal ideal containing l, and h(e m) p^N inside (l^m) for some N.       *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

the_interface := idemtower_saved_interface;;
