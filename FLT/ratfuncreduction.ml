(* ========================================================================= *)
(* The reduction of the divisor of a quotient of primitive polynomials on    *)
(* P^1, with no new constant. For l algebraically closed, av a valuation     *)
(* subring of l, red : av -> kr a ring map killing the maximal ideal and sp  *)
(* a map of the places of l(x) sending the place at a in av to the place at  *)
(* red a and the places at points outside av and at infinity to infinity,    *)
(* the image of div(p/q) under sp (frag_extend (frag_of o sp)) is div(red o  *)
(* p / red o q) when p and q are polynomials over av with a unit coefficient *)
(* each.                                                                     *)
(*                                                                           *)
(* Route: induction on deg p, one root at a time                             *)
(* (ALGEBRAICALLY_CLOSED_FIELD_DECOMPOSE: p = (X - a) q), carrying           *)
(* primitivity as red o p <> 0                                               *)
(* (VALUATION_SUBRING_REDUCTION_PRIMITIVE_NONZERO; the induction is          *)
(* RATFUNC_REDUCTION_DIVISOR_POLY). For a in av the cofactor q is over av    *)
(* (FLT/valuationext.ml's Gauss lemma                                        *)
(* VALUATION_SUBRING_POLY_DIVIDE_PRIMITIVE) and red o p is X - red a times   *)
(* red o q (VALUATION_SUBRING_REDUCTION_ROOT_INSIDE). For a outside av the   *)
(* polynomial (-a) q is over av, by a recursion on its coefficients with 1/a *)
(* in the maximal ideal, and has the same reduction as p                     *)
(* (VALUATION_SUBRING_REDUCTION_ROOT_OUTSIDE); sp sends the places at a and  *)
(* at infinity to the same place, so their contributions cancel. The divisor *)
(* of X - b is RATFUNC_ORD_X_SUB_C (RATFUNC_DIVISOR_X_SUB_C), the image of a *)
(* frag splits by DEST_FRAG_EXTEND_SPLIT_DIFFERENCE, and div(p/q) = div p -  *)
(* div q by RATFUNC_DIVISOR_POLY, CURVE_DIVISOR_EQ and CURVE_ORD_DIV. No     *)
(* factorization into products and no multisets are needed.                  *)
(*                                                                           *)
(* As in ratfuncplaces.ml and curveintmodel.ml: l(x) is                      *)
(* fraction_ring(poly_ring l (:1)), the place at a is ratfunc_place l (X -   *)
(* a) and the place at infinity is ratfunc_place_infty; a polynomial over av *)
(* is a polynomial over l with coefficients in av, its reduction is red o p; *)
(* a coefficient outside the maximal ideal is a nonzero coefficient with     *)
(* inverse in av; the image of a divisor d under sp is frag_extend (frag_of  *)
(* o sp) d. Hypotheses are kept where the proof does not need them: sp       *)
(* sending places of l(x) to places of kr(x) is discarded at the start of    *)
(* the proof.                                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 14 theorems of this file is kept.    *)

needs "FLT/ratfuncplaces.ml";;

(* ------------------------------------------------------------------------- *)
(* Polynomials over av and their reductions                                  *)
(* ------------------------------------------------------------------------- *)

(* The reduction map on av in the operations of l.                           *)
let VALUATION_SUBRING_REDUCTION_CLAUSES = prove
 (`!(l:A ring) av (kr:B ring) red.
        valuation_subring l av /\
        ring_homomorphism (subring_generated l av,kr) red
        ==> av subring_of l /\
            red(ring_0 l) = ring_0 kr /\ red(ring_1 l) = ring_1 kr /\
            (!x. x IN av ==> red x IN ring_carrier kr) /\
            (!x. x IN av ==> red(ring_neg l x) = ring_neg kr (red x)) /\
            (!x y. x IN av /\ y IN av
                   ==> red(ring_add l x y) = ring_add kr (red x) (red y)) /\
            (!x y. x IN av /\ y IN av
                   ==> red(ring_sub l x y) = ring_sub kr (red x) (red y)) /\
            (!x y. x IN av /\ y IN av
                   ==> red(ring_mul l x y) = ring_mul kr (red x) (red y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(av:A->bool) subring_of l` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  MP_TAC(ISPECL [`subring_generated l (av:A->bool)`; `kr:B ring`;
                 `red:A->B`] RING_HOMOMORPHISM_0) THEN
  MP_TAC(ISPECL [`subring_generated l (av:A->bool)`; `kr:B ring`;
                 `red:A->B`] RING_HOMOMORPHISM_1) THEN
  MP_TAC(ISPECL [`subring_generated l (av:A->bool)`; `kr:B ring`;
                 `red:A->B`] RING_HOMOMORPHISM_NEG) THEN
  MP_TAC(ISPECL [`subring_generated l (av:A->bool)`; `kr:B ring`;
                 `red:A->B`] RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`subring_generated l (av:A->bool)`; `kr:B ring`;
                 `red:A->B`] RING_HOMOMORPHISM_SUB) THEN
  MP_TAC(ISPECL [`subring_generated l (av:A->bool)`; `kr:B ring`;
                 `red:A->B`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `subring_generated l (av:A->bool)` THEN ASM_REWRITE_TAC[]);;
