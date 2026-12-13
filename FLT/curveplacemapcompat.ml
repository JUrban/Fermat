(* ========================================================================= *)
(* Maps of places compatible with pullbacks of divisors, with no new         *)
(* constant. For finite extensions j : f1 -> f2 over k1 and jb : c1 -> c2    *)
(* over k2 with every place of degree 1, and maps r1, r of places (the image *)
(* of a divisor under r is frag_extend (frag_of o r)) with r1 not constant,  *)
(* compatibility with the pullbacks on the divisors of degree 0 and the      *)
(* degree inequality for the pullbacks of v and r1 v give compatibility on   *)
(* all divisors, the restrictions of r w are r1 of the restrictions of w,    *)
(* and compatibility with the pushforwards.                                  *)
(*                                                                           *)
(* Route: the defect P(v), the image under r of the pullback of v minus the  *)
(* pullback of r1 v, is the same divisor for all places v (v - v' has degree *)
(* 0). It is effective: off the fibre of r1 v the second term vanishes, and  *)
(* on it the same holds for a v' with r1 v' <> r1 v, while images of         *)
(* effective divisors are effective (FRAG_EXTEND_FRAG_OF_NONNEG). Its degree *)
(* is at most 0, since the map r preserves degrees (curvebcgenus.ml's        *)
(* CURVE_DIVISOR_DEGREE_LIFT), so it is 0 (curvelinsys.ml's                  *)
(* CURVE_DIVISOR_EFFECTIVE_DEGREE_ZERO), and induction over the free group   *)
(* (FREE_ABELIAN_GROUP_INDUCT) gives all divisors. At a place w over v the   *)
(* image of the pullback of v has coefficient at least e(w) >= 1 at r w      *)
(* (CURVE_DIVISOR_PULLBACK_FRAG_OF_COEFF), so r w lies over r1 v. The        *)
(* pushforward of a place of degree 1 over a place of degree 1 is its        *)
(* restriction (f = 1 by CURVE_PLACE_DEGREE_RESTRICT,                        *)
(* CURVE_DIVISOR_PUSHFORWARD_FRAG_OF_RATIONAL), and with the restrictions    *)
(* this gives the pushforwards on generators.                                *)
(*                                                                           *)
(* The places of f2 are over k1 via j o h1; a map r of places is a function  *)
(* on sets of elements sending places to places. Some hypotheses are kept    *)
(* where the proof does not need them: it discards both                      *)
(* curve_has_principal_divisors and r1 sending places to places at the       *)
(* start.                                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

needs "FLT/curvebcgenus.ml";;

(* ------------------------------------------------------------------------- *)
(* Coefficients of images of frags and of pullbacks of one place             *)
(* ------------------------------------------------------------------------- *)

(* the coefficient of the image of d along f at y is a sum over the support  *)
(* of d                                                                      *)
let DEST_FRAG_EXTEND_FRAG_OF_SUM = prove
 (`!(f:A->B) d y.
        dest_frag (frag_extend (\x. frag_of (f x)) d) y =
        isum (frag_support d) (\x. if f x = y then dest_frag d x else &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[frag_extend] THEN
  SIMP_TAC[DEST_FRAG_SUM; FINITE_FRAG_SUPPORT] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[DEST_FRAG_CMUL; DEST_FRAG_OF] THEN
  ASM_CASES_TAC `(f:A->B) x = y` THEN
  ASM_REWRITE_TAC[INT_MUL_RID; INT_MUL_RZERO]);;
