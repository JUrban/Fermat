(* ========================================================================= *)
(* The dimension of pairs of L-space elements glued at finitely many pairs   *)
(* of places, with no new constant. For k algebraically closed and l a curve *)
(* over k with L(d1) and L(d2) finite dimensional, finitely many pairs of    *)
(* places (v1 i,v2 i), i in u, elements t1 i, t2 i of orders d1(v1 i), d2(v2 *)
(* i), scalars lam i, and values of t1 i p prescribable for p in L(d1): the  *)
(* pairs (p1,p2) in L(d1) x L(d2) whose values at the pairs are glued by lam *)
(* form a finite-dimensional space tt with dim tt + CARD u <= dim L(d1) +    *)
(* dim L(d2) (in fact equality holds).                                       *)
(*                                                                           *)
(* Route: every place has degree 1 (curve_over with                          *)
(* CURVE_PLACE_DEGREE_ALGCLOSED); t p lies in the valuation ring for p in    *)
(* L(d) when ord t = d (CURVE_LSPACE_TWIST_MEM_LEFT, curvebcprincipal.ml's   *)
(* CURVE_LSPACE_TWIST_MEM with the product the other way round), where the   *)
(* value is curve_eval (curvelinsys.ml's CURVE_HAS_VALUE_EVAL,               *)
(* CURVE_HAS_VALUE_EVAL_DEGREE_ONE), which is k-linear in p                  *)
(* (CURVE_LSPACE_TWIST_EVAL_LINEAR). The map (p1,p2) |-> (eval(t1 i p1) -    *)
(* lam i eval(t2 i p2))_i from the prod_module of the two spans to           *)
(* free_module k u is k-linear (CURVE_LSPACE_GLUE_HOMOMORPHISM), onto by the *)
(* prescribed values with p2 = 0, and its kernel is tt                       *)
(* (CURVE_GLUE_VALUE_CONDITION). Rank-nullity                                *)
(* (MODULE_DIMENSION_KERNEL_IMAGE) with MODULE_DIMENSION_PROD_MODULE and     *)
(* MODULE_DIMENSION_FREE_MODULE gives dim tt + CARD u = dim L(d1) + dim      *)
(* L(d2) (MODULE_DIMENSION_PROD_KERNEL_ONTO_FUNCTIONS).                      *)
(*                                                                           *)
(* Some hypotheses are kept where the proof does not need them: the two      *)
(* divisor-group memberships are not used.                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 7 theorems of this file is kept.     *)

needs "FLT/curvemaps.ml";;

(* ------------------------------------------------------------------------- *)
(* Values of twisted L-space elements at degree-1 places                     *)
(* ------------------------------------------------------------------------- *)

(* At a degree-1 place, for y in w, the residue condition y = h b \/ &0 <    *)
(* curve_ord l w (ring_sub l y (h b)) is curve_eval y = b                    *)
let CURVE_HAS_VALUE_EVAL_DEGREE_ONE = prove
 (`!k l (h:A->B) w y b.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ y IN w /\ b IN ring_carrier k
        ==> ((y = h b \/ &0 < curve_ord l w (ring_sub l y (h b))) <=>
             curve_eval (k,l) h w y = b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`;
                 `b:A`] CURVE_HAS_VALUE_EVAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]]);;
