(* ========================================================================= *)
(* A lemma on products of real numbers with finite support that the proofs   *)
(* of this repository use beside Library/products.ml.                        *)
(* ========================================================================= *)

needs "Library/products.ml";;

let PRODUCT_LE_MUL_FINITE_SUPPORT = prove
 (`!(s:B->bool) (f:B->real) g h.
     FINITE {x | x IN s /\ ~(f x = &1)} /\
     FINITE {x | x IN s /\ ~(g x = &1)} /\
     FINITE {x | x IN s /\ ~(h x = &1)} /\
     (!x. x IN s ==> &0 <= f x /\ f x <= g x * h x)
     ==> product s f <= product s g * product s h`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `t = {x:B | x IN s /\ ~((f:B->real) x = &1)} UNION
        {x | x IN s /\ ~((g:B->real) x = &1)} UNION
        {x | x IN s /\ ~((h:B->real) x = &1)}` THEN
  SUBGOAL_THEN `FINITE(t:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_REWRITE_TAC[FINITE_UNION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `product (s:B->bool) f = product t f /\ product s g = product t g /\
    product s h = product t h`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC PRODUCT_SUPERSET THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM PRODUCT_MUL] THEN MATCH_MP_TAC PRODUCT_LE THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;
