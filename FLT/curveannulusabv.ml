(* ========================================================================= *)
(* Absolute values of differences of values on an annulus.                   *)
(* For an annulus (dom,t,q) of a curve l over a field k with a valuation     *)
(* ring v (v = {a | mu a <= &1} for an absolute value mu) and component      *)
(* charts (fb,s),(w,r) and (fb',s'),(w',r') attached at the places x and x'  *)
(* for t and for t', where ring_mul l t' t = h q, and an f IN w whose        *)
(* residue has order 1 at x:                                                 *)
(* CURVE_ANNULUS_ABV_EVAL_SUB_EQ_PARAM_SUB_OF_ORD_ONE (if also the twisted f *)
(* at the far chart has a nonzero residue, then mu(f(P) - f(Q)) = mu(t(P) -  *)
(* t(Q)) on dom), CURVE_ANNULUS_ABV_EVAL_SUB_EQ_PARAM_SUB_OF_ABV_LE (the     *)
(* same for f with a constant c, the residue of ring_inv l (h c) * f of      *)
(* order 0 at x', and mu c <= mu(t(Q))) and                                  *)
(* CURVE_ANNULUS_EXISTS_ABV_EVAL_SUB_MUL_EQ_OF_ABV_LT (for mu(t(Q)) < mu c a *)
(* point Qs of dom with mu(t(Q)) * mu(t(Qs)) = mu c * mu q and mu(f(P) -     *)
(* f(Q)) * mu(t'(Qs)) = mu(t(P) - t(Q)) * mu(t'(P) - t'(Qs))). The helpers   *)
(* shared by two or more theorems come first: orders and values of t -       *)
(* h(t(Q)), the zero Q0 of f in dom, the principal units (t - h(t(R))) /     *)
(* h(-t(R)) at the far chart, the quotient f / (t - h(t(Q0))) and the        *)
(* ultrametric inequality of mu from the v/mu hypothesis, with three shared  *)
(* OCaml values (a setup tactic, a tactic for the facts of a point of dom    *)
(* and a list of terms). Route of the theorems: the divisor sum of           *)
(* curveattached.ml (CURVE_ANNULUS_ATTACHED_SUM_ORD_LOG_ABV), the bounds     *)
(* CURVE_ANNULUS_ATTACHED_ORD_ADD_NONNEG_ABV_LE_ONE and                      *)
(* CURVE_ANNULUS_ATTACHED_ABV_EVAL_LE_MAX for quotients of f by twists, and  *)
(* the ultrametric inequality. No new constants.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 14 theorems of this file are kept.   *)

needs "Multivariate/transcendentals.ml";;
needs "FLT/curveattached.ml";;
needs "Library/fieldtheory_lemmas.ml";;

(* Helper of the three theorems. At a place of degree 1, for f IN the place  *)
(* and c IN k, f - h c lies in the place and its value is the value of f     *)
(* minus c.                                                                  *)
let CURVE_EVAL_SUB_CONST_DEGREE_ONE =
  let rsa = prove
   (`!r x y:B. x IN ring_carrier r /\ y IN ring_carrier r
               ==> ring_add r (ring_sub r x y) y = x`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ring_sub; GSYM RING_ADD_ASSOC; RING_NEG; RING_ADD_LNEG;
                 RING_ADD_RZERO])
  and ras = prove
   (`!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
               ==> ring_sub r (ring_add r x y) y = x`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ring_sub; GSYM RING_ADD_ASSOC; RING_NEG; RING_ADD_RNEG;
                 RING_ADD_RZERO]) in
  prove
   (`!k l (h:A->B) w f c.
       field_extension (k,l) h /\ curve_place (k,l) h w /\
       curve_place_degree (k,l) h w = 1 /\ f IN w /\ c IN ring_carrier k
       ==> ring_sub l f (h c) IN w /\
           curve_eval (k,l) h w (ring_sub l f (h c)) =
           ring_sub k (curve_eval (k,l) h w f) c`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l /\ (h:A->B) c IN w`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[curve_place; valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l f ((h:A->B) c) IN w` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:B) IN ring_carrier l /\ (h:A->B) c IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_sub l f ((h:A->B) c)`; `(h:A->B) c`]
                  CURVE_EVAL_ADD) THEN
    ASM_SIMP_TAC[CURVE_EVAL_CONST; rsa] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ras THEN
    ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER]);;

(* Helper of the second and third theorems. The ultrametric inequality mu(x  *)
(* + y) <= max (mu x) (mu y) for an absolute value mu on a field k with v =  *)
(* {a | mu a <= &1} a valuation ring of k.                                   *)
let ABSOLUTE_VALUE_ADD_LE_MAX_OF_VALUATION_SUBRING = prove
 (`!k v (mu:A->real) x y.
     field k /\ valuation_subring k v /\ absolute_value k mu /\
     (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
     x IN ring_carrier k /\ y IN ring_carrier k
     ==> mu(ring_add k x y) <= max (mu x) (mu y)`,
  let fid = prove
   (`!k x y:A. field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k)
               ==> ring_add k x y =
                   ring_mul k x (ring_add k (ring_1 k)
                                   (ring_mul k y (ring_inv k x)))`,
    FIELD_TAC) in
  let lem = prove
   (`!k v (mu:A->real) x y.
       field k /\ valuation_subring k v /\ absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = ring_0 k) /\
       mu y <= mu x
       ==> mu(ring_add k x y) <= mu x`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[fid] THEN
    SUBGOAL_THEN `ring_inv k (x:A) IN ring_carrier k /\
                  ring_mul k (y:A) (ring_inv k x) IN ring_carrier k /\
                  ring_add k (ring_1 k) (ring_mul k (y:A) (ring_inv k x)) IN
                      ring_carrier k` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL; RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (mu:A->real) x` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k (y:A) (ring_inv k x) IN v` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV; ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV]
         THEN
      ONCE_REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_add k (ring_1 k) (ring_mul k (y:A) (ring_inv k x)) IN v`
        ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[valuation_subring; subring_of]) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(mu:A->real)(ring_add k (ring_1 k) (ring_mul k (y:A)
        (ring_inv k x))) <= &1` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_add k (ring_1 k) (ring_mul k (y:A) (ring_inv k x)) IN
         v` THEN
      ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL; RING_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `mu:A->real`; `x:A`; `ring_add k (ring_1 k)
        (ring_mul k (y:A) (ring_inv k x))`] ABSOLUTE_VALUE_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL; RING_INV]; DISCH_THEN
         SUBST1_TAC] THEN
    MP_TAC(SPECL [`(mu:A->real) x`; `(mu:A->real)(ring_add k (ring_1 k)
        (ring_mul k (y:A) (ring_inv k x)))`; `(&1:real)`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_MUL_RID]) in
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(mu:A->real) y <= mu x` THENL
   [ASM_CASES_TAC `x:A = ring_0 k` THENL
     [ASM_SIMP_TAC[RING_ADD_LZERO] THEN REAL_ARITH_TAC;
      MP_TAC(SPECL [`k:A ring`; `v:A->bool`; `mu:A->real`; `x:A`; `y:A`] lem)
          THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ASM_CASES_TAC `y:A = ring_0 k` THENL
     [ASM_SIMP_TAC[RING_ADD_RZERO] THEN REAL_ARITH_TAC;
      MP_TAC(SPECL [`k:A ring`; `v:A->bool`; `mu:A->real`; `y:A`; `x:A`] lem)
          THEN
      ASM_SIMP_TAC[RING_ADD_SYM] THEN ASM_REAL_ARITH_TAC]]);;
