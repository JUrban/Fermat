(* ========================================================================= *)
(* Node annulus engine: a valuation subring O of the function field l of a   *)
(* curve over an algebraically closed field k is a place of l at which the   *)
(* nonunits of a local subring n0 evaluate into the maximal ideal of a       *)
(* valuation subring v of k, when v is the only valuation subring over a DVR *)
(* c0 in which the uniformizer pw is a nonunit, h pw is a nonunit of n0 and  *)
(* a unit of O; the evaluation at such a place of degree 1 factors through a *)
(* ring homomorphism from the quotient of n0 by its kernel into v. Theorems: *)
(* CURVE_NODE_ENGINE_VALUATION_SUBRING_PLACE and                             *)
(* CURVE_NODE_ENGINE_QUOTIENT_EVAL_HOM. For k algebraically closed,          *)
(* y separates the places of S, takes every admissible value c at some place  *)
(* of S, and y - h c has order 1 at the place where y takes the value c.      *)
(* Theorems: CURVE_NODE_ENGINE_EVAL_INJECTIVE,                                *)
(* CURVE_NODE_ENGINE_ORD_SUB_EVAL_EQ_1 and CURVE_NODE_ENGINE_EXISTS_EVAL_EQ.  *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 17 theorems of this file are kept.  *)

needs "Library/fieldtheory.ml";;
needs "ANT/valuation_ring.ml";;
needs "FLT/curveresidue.ml";;
needs "FLT/curveplace.ml";;
needs "FLT/curvegenus.ml";;
needs "FLT/curveprolong.ml";;

(* ------------------------------------------------------------------------- *)
(* Values of y at the places of S                                             *)
(* ------------------------------------------------------------------------- *)

(* The frame of the three theorems below: l/k (via h) a field extension, v a *)
(* valuation subring of k, (w1,r1) and (w2,r2) regular prolongations of v to *)
(* l with residue fields fb1, fb2 and places x1, x2 of the residue curves, S *)
(* a set of places of l of degree 1, nn the functions in w1, w2 and every    *)
(* place of S (with values in v at S), the sum formula for the orders over S *)
(* of a function of w1 and w2 with nonzero residues, n0 a subring of l       *)
(* inside nn such that S is the set of places containing n0 at which the     *)
(* nonunits of n0 take values in the nonunits of v, and x, y, u in n0 with u *)
(* a unit, r1 x = 0, ord_x2 (r2 x) = 1, r2 y = 0, ord_x1 (r1 y) = 1 and x y  *)
(* = h pw^e0 u.                                                              *)
(* An element c of v is admissible when it is a nonzero nonunit with pw^e0 =  *)
(* c m for a nonunit m of v; the zero count Z(c) is the sum over S of the     *)
(* orders of y - h c.                                                         *)

(* Clauses for the residue map r of a regular prolongation on its integers w  *)
(* (differences, products, powers, inverses and 1), and h a IN w with r (h a) *)
(* = 0 for a nonunit a of v.                                                  *)
let CURVE_NODE_ENGINE_RESIDUE_CLAUSES = prove
 (`!k l (h:A->B) (v:A->bool) (fb:C ring) (s:A->C) (w:B->bool) (r:B->C).
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r)
     ==> (!f g. f IN w /\ g IN w
                ==> r(ring_sub l f g) = ring_sub fb (r f) (r g)) /\
         (!f g. f IN w /\ g IN w
                ==> r(ring_mul l f g) = ring_mul fb (r f) (r g)) /\
         (!f n. f IN w ==> r(ring_pow l f n) = ring_pow fb (r f) n) /\
         (!f. f IN w /\ ring_inv l f IN w /\ ~(f = ring_0 l)
              ==> ring_mul fb (r f) (r(ring_inv l f)) = ring_1 fb) /\
         r(ring_1 l) = ring_1 fb /\
         (!a. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v))
              ==> h a IN w /\ r(h a) = ring_0 fb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ ring_homomorphism(k,l) (h:A->B) /\
    (v:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism; valuation_subring];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
  SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!f g:B. f IN w /\ g IN w
             ==> (r:B->C)(ring_mul l f g) = ring_mul fb (r f) (r g)) /\
    (!f g:B. f IN w /\ g IN w
             ==> r(ring_add l f g) = ring_add fb (r f) (r g)) /\
    (!f:B. f IN w ==> r(ring_neg l f) = ring_neg fb (r f)) /\
    r(ring_1 l) = ring_1 fb`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(subring_generated l w,fb) (r:B->C)` THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_NEG th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th)) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ring_sub; IN_SUBRING_NEG];
    GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow; IN_SUBRING_POW];
    X_GEN_TAC `f:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul l (f:B) (ring_inv l f) = ring_1 l` ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_SMT_TAC[subring_of; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(r:B->C)(ring_mul l f (ring_inv l f)) =
      ring_mul fb (r f) (r(ring_inv l f))`
    (SUBST1_TAC o SYM) THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    (SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
      [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC]) THEN
    (SUBGOAL_THEN `(h:A->B) a IN w` ASSUME_TAC THENL
      [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]]) THEN
    ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; FIELD_HOMOMORPHISM_INV; RING_INV]]);;

(* In the frame below, the value of y at a place of S is admissible.          *)
let CURVE_NODE_ENGINE_EVAL_Y_ADMISSIBLE = prove
 (`!k l (h:A->B) (v:A->bool) (fb1:C ring) (s1:A->C) (w1:B->bool) (r1:B->C)
    (fb2:D ring) (s2:A->D) (w2:B->bool) (r2:B->D) (x1:C->bool) (x2:D->bool)
    (S:(B->bool)->bool) (nn:B->bool) (n0:B->bool) (pw:A) (x:B) (y:B) (u:B)
    (e0:num).
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 /\
     (!P. P IN S ==> curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     n0 subring_of l /\ n0 SUBSET nn /\
     (!P. P IN S <=>
          curve_place (k,l) h P /\ (!f. f IN n0 ==> f IN P) /\
          (!f. f IN n0 /\ (f = ring_0 l \/ ~(ring_inv l f IN n0))
               ==> curve_eval (k,l) h P f IN v /\
                   (curve_eval (k,l) h P f = ring_0 k \/
                    ~(ring_inv k (curve_eval (k,l) h P f) IN v)))) /\
     pw IN ring_carrier k /\ ~(pw = ring_0 k) /\ h pw IN n0 /\
     x IN n0 /\ y IN n0 /\ u IN n0 /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     ~(u = ring_0 l) /\ ring_inv l u IN n0 /\
     ring_mul l x y = ring_mul l (ring_pow l (h pw) e0) u
     ==> !P. P IN S
         ==> curve_eval (k,l) h P y IN v /\
         ~(curve_eval (k,l) h P y = ring_0 k) /\
         ~(ring_inv k (curve_eval (k,l) h P y) IN v) /\
         (?m. m IN v /\ (m = ring_0 k \/ ~(ring_inv k m IN v)) /\
              ring_pow k pw e0 = ring_mul k (curve_eval (k,l) h P y) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) P /\ curve_place_degree (k,l) h P = 1 /\
    (!f:B. f IN n0 ==> f IN P) /\
    (!f:B. f IN n0 /\ (f = ring_0 l \/ ~(ring_inv l f IN n0))
           ==> curve_eval (k,l) h P f IN v /\
               (curve_eval (k,l) h P f = ring_0 k \/
                ~(ring_inv k (curve_eval (k,l) h P f) IN v)))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ ring_homomorphism(k,l) (h:A->B) /\
    integral_domain k /\ (v:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism;
                  FIELD_IMP_INTEGRAL_DOMAIN; valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:B. f IN n0 ==> f IN w1 /\ f IN w2 /\ f IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z:B. z IN w1 ==> ((r1:B->C) z = ring_0 fb1 <=>
                        z = ring_0 l \/ ~(ring_inv l z IN w1))) /\
    (!z:B. z IN w2 ==> ((r2:B->D) z = ring_0 fb2 <=>
                        z = ring_0 l \/ ~(ring_inv l z IN w2)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `regular_prolongation (k,l) (h:A->B) v
                     (fb1:C ring,s1:A->C) (w1:B->bool,r1:B->C)`) THEN
    MP_TAC(ASSUME `regular_prolongation (k,l) (h:A->B) v
                     (fb2:D ring,s2:A->D) (w2:B->bool,r2:B->D)`) THEN
    REWRITE_TAC[regular_prolongation] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((y:B) = ring_0 l \/ ~(ring_inv l y IN n0)) /\
                ((x:B) = ring_0 l \/ ~(ring_inv l x IN n0))`
  (CONJUNCTS_THEN ASSUME_TAC) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (k,l) (h:A->B) P y IN v /\
    (curve_eval (k,l) h P y = ring_0 k \/
     ~(ring_inv k (curve_eval (k,l) h P y) IN v)) /\
    curve_eval (k,l) h P x IN v /\
    (curve_eval (k,l) h P x = ring_0 k \/
     ~(ring_inv k (curve_eval (k,l) h P x) IN v))`
  (CONJUNCTS_THEN ASSUME_TAC) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN P /\ (y:B) IN P /\ (u:B) IN P /\
                ring_inv l (u:B) IN P /\ (u:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l P (u:B) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `u:B`]
      CURVE_PLACE_UNIT_ORD) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (k,l) (h:A->B) P (ring_inv l u) =
    ring_inv k (curve_eval (k,l) h P u)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_EVAL_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(curve_eval (k,l) (h:A->B) P u = ring_0 k)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `u:B`]
      CURVE_EVAL_EQ_0) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_ARITH `~(&1 <= &0:int)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (curve_eval (k,l) (h:A->B) P u) IN v`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (curve_eval (k,l) (h:A->B) P x) (curve_eval (k,l) h P y) =
    ring_mul k (ring_pow k pw e0) (curve_eval (k,l) h P u)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(ring_pow k pw e0:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) (ring_pow k pw e0) IN P` ASSUME_TAC THENL
     [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow l ((h:A->B) pw) e0 = h (ring_pow k pw e0)`
    SUBST_ALL_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_POW]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_mul l (x:B) y = ring_mul l ((h:A->B) (ring_pow k pw e0)) u` THEN
    DISCH_THEN(MP_TAC o AP_TERM `curve_eval (k,l) (h:A->B) P`) THEN
    ASM_SIMP_TAC[CURVE_EVAL_MUL; CURVE_EVAL_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(curve_eval (k,l) (h:A->B) P y = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `ring_mul k (curve_eval (k,l) (h:A->B) P x) (curve_eval (k,l) h P y) =
      ring_mul k (ring_pow k pw e0) (curve_eval (k,l) h P u)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; CURVE_EVAL_IN_CARRIER] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0; RING_POW;
                 CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul k (curve_eval (k,l) (h:A->B) P x)
                         (ring_inv k (curve_eval (k,l) h P u))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_MUL];
    ASM_CASES_TAC `curve_eval (k,l) (h:A->B) P x = ring_0 k` THENL
     [DISJ1_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; CURVE_EVAL_IN_CARRIER];
      ALL_TAC] THEN
    DISJ2_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(ring_inv k (curve_eval (k,l) (h:A->B) P x) IN v)`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_inv k (curve_eval (k,l) (h:A->B) P x) =
      ring_mul k (ring_inv k (curve_eval (k,l) h P u))
        (ring_inv k (ring_mul k (curve_eval (k,l) h P x)
                     (ring_inv k (curve_eval (k,l) h P u))))`
    SUBST1_TAC THENL
     [ALL_TAC; ASM_SMT_TAC[IN_SUBRING_MUL]] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b c d:A. a IN ring_carrier r /\ b IN ring_carrier r /\
         c IN ring_carrier r /\ d IN ring_carrier r /\
         ring_mul r (ring_mul r a b) c = ring_1 r /\ ring_mul r d a = ring_1 r
         ==> d = ring_mul r b c`) THEN
    EXISTS_TAC `curve_eval (k,l) (h:A->B) P x` THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL; CURVE_EVAL_IN_CARRIER; FIELD_MUL_LINV] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; CURVE_EVAL_IN_CARRIER;
                 INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_INV_EQ_0];
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL; CURVE_EVAL_IN_CARRIER] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b c d e:A. a IN ring_carrier r /\ b IN ring_carrier r /\
         c IN ring_carrier r /\ d IN ring_carrier r /\ e IN ring_carrier r /\
         ring_mul r a b = ring_mul r c d /\ ring_mul r d e = ring_1 r
         ==> ring_mul r (ring_mul r b a) e = c`) THEN
    EXISTS_TAC `curve_eval (k,l) (h:A->B) P u` THEN
    ASM_SIMP_TAC[RING_INV; RING_POW; CURVE_EVAL_IN_CARRIER; FIELD_MUL_RINV]]);;

(* For a nonunit a of v and P in S, y - h a is nonzero, its order at P is     *)
(* nonnegative, and this order is nonzero exactly when y takes the value a at *)
(* P.                                                                         *)
let CURVE_NODE_ENGINE_ORD_YSUB_NONZERO_IFF = prove
 (`!k l (h:A->B) (v:A->bool) (fb1:C ring) (s1:A->C) (w1:B->bool) (r1:B->C)
    (fb2:D ring) (s2:A->D) (w2:B->bool) (r2:B->D) (x1:C->bool) (x2:D->bool)
    (S:(B->bool)->bool) (nn:B->bool) (n0:B->bool) (pw:A) (x:B) (y:B) (u:B)
    (e0:num).
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 /\
     (!P. P IN S ==> curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     n0 subring_of l /\ n0 SUBSET nn /\
     (!P. P IN S <=>
          curve_place (k,l) h P /\ (!f. f IN n0 ==> f IN P) /\
          (!f. f IN n0 /\ (f = ring_0 l \/ ~(ring_inv l f IN n0))
               ==> curve_eval (k,l) h P f IN v /\
                   (curve_eval (k,l) h P f = ring_0 k \/
                    ~(ring_inv k (curve_eval (k,l) h P f) IN v)))) /\
     pw IN ring_carrier k /\ ~(pw = ring_0 k) /\ h pw IN n0 /\
     x IN n0 /\ y IN n0 /\ u IN n0 /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     ~(u = ring_0 l) /\ ring_inv l u IN n0 /\
     ring_mul l x y = ring_mul l (ring_pow l (h pw) e0) u
     ==> !a P. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v)) /\ P IN S
               ==> ~(ring_sub l y (h a) = ring_0 l) /\
                   &0 <= curve_ord l P (ring_sub l y (h a)) /\
                   (~(curve_ord l P (ring_sub l y (h a)) = &0) <=>
                    curve_eval (k,l) h P y = a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `P:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) P /\ curve_place_degree (k,l) h P = 1 /\
    (y:B) IN P`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ ring_homomorphism(k,l) (h:A->B) /\
    (v:A->bool) subring_of k /\ (P:B->bool) subring_of l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism; valuation_subring;
                  CURVE_PLACE_IMP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (y:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) a IN P` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~((y:B) = (h:A->B) a)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN w1 /\ ~((r1:B->C) y = ring_0 fb1)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN DISCH_TAC THEN
      UNDISCH_TAC `curve_ord fb1 x1 ((r1:B->C) y) = &1` THEN
      ASM_REWRITE_TAC[curve_ord] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ASSUME `regular_prolongation (k,l) (h:A->B) v
                     (fb1:C ring,s1:A->C) (w1:B->bool,r1:B->C)`) THEN
    REWRITE_TAC[regular_prolongation] THEN STRIP_TAC THEN
    UNDISCH_TAC `~((r1:B->C) y = ring_0 fb1)` THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; FIELD_HOMOMORPHISM_INV; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= curve_ord l P (ring_sub l (y:B) (h(a:A)))` ASSUME_TAC
  THENL
   [MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_SMT_TAC[IN_SUBRING_SUB];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `y:B`; `a:A`]
    CURVE_EVAL_EQ_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ASSUME `&0 <= curve_ord l P (ring_sub l (y:B) (h(a:A)))`) THEN
  INT_ARITH_TAC);;

(* For a nonzero nonunit a of v with pw^e0 = a ma, y - h a = h a * wa with wa *)
(* in w2 and r2 wa = -1.                                                      *)
let CURVE_NODE_ENGINE_YSUB_W2_FORM = prove
 (`!k l (h:A->B) (v:A->bool) (fb1:C ring) (s1:A->C) (w1:B->bool) (r1:B->C)
    (fb2:D ring) (s2:A->D) (w2:B->bool) (r2:B->D) (x1:C->bool) (x2:D->bool)
    (S:(B->bool)->bool) (nn:B->bool) (n0:B->bool) (pw:A) (x:B) (y:B) (u:B)
    (e0:num).
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 /\
     (!P. P IN S ==> curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     n0 subring_of l /\ n0 SUBSET nn /\
     (!P. P IN S <=>
          curve_place (k,l) h P /\ (!f. f IN n0 ==> f IN P) /\
          (!f. f IN n0 /\ (f = ring_0 l \/ ~(ring_inv l f IN n0))
               ==> curve_eval (k,l) h P f IN v /\
                   (curve_eval (k,l) h P f = ring_0 k \/
                    ~(ring_inv k (curve_eval (k,l) h P f) IN v)))) /\
     pw IN ring_carrier k /\ ~(pw = ring_0 k) /\ h pw IN n0 /\
     x IN n0 /\ y IN n0 /\ u IN n0 /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     ~(u = ring_0 l) /\ ring_inv l u IN n0 /\
     ring_mul l x y = ring_mul l (ring_pow l (h pw) e0) u
     ==> !a ma. a IN v /\ ~(a = ring_0 k) /\ ma IN v /\
                (ma = ring_0 k \/ ~(ring_inv k ma IN v)) /\
                ring_pow k pw e0 = ring_mul k a ma
                ==> ring_sub l y (h a) =
                    ring_mul l (h a)
                     (ring_sub l (ring_mul l (ring_mul l (h ma) u)
                       (ring_inv l x)) (ring_1 l)) /\
                    ring_sub l (ring_mul l (ring_mul l (h ma) u)
                      (ring_inv l x)) (ring_1 l) IN w2 /\
                    r2 (ring_sub l (ring_mul l (ring_mul l (h ma) u)
                      (ring_inv l x)) (ring_1 l)) =
                    ring_neg fb2 (ring_1 fb2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `ma:A`] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ ring_homomorphism(k,l) (h:A->B) /\
    (v:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `field_extension (k,l) (h:A->B)`) THEN
    MP_TAC(ASSUME `valuation_subring k (v:A->bool)`) THEN
    REWRITE_TAC[field_extension; ring_monomorphism; valuation_subring] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `valuation_subring l (w2:B->bool) /\
    IMAGE (r2:B->D) w2 = ring_carrier fb2 /\
    (!z:B. z IN w2 ==> ((r2:B->D) z = ring_0 fb2 <=>
                        z = ring_0 l \/ ~(ring_inv l z IN w2)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `regular_prolongation (k,l) (h:A->B) v
                     (fb2:D ring,s2:A->D) (w2:B->bool,r2:B->D)`) THEN
    REWRITE_TAC[regular_prolongation] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w2:B->bool) subring_of l` ASSUME_TAC THENL
   [MP_TAC(ASSUME `valuation_subring l (w2:B->bool)`) THEN
    MESON_TAC[valuation_subring];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb2:D ring`;
                 `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    CURVE_NODE_ENGINE_RESIDUE_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) ma IN w2 /\ (r2:B->D)(h ma) = ring_0 fb2`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!f:B. f IN n0 ==> f IN w1 /\ f IN w2 /\ f IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B) IN w2 /\ (y:B) IN w2 /\ (u:B) IN w2 /\ (x:B) IN ring_carrier l /\
    (y:B) IN ring_carrier l /\ (u:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((r2:B->D) x = ring_0 fb2)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord fb2 x2 ((r2:B->D) x) = &1` THEN
    ASM_REWRITE_TAC[curve_ord; INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((x:B) = ring_0 l) /\ ring_inv l (x:B) IN w2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MP (SPEC `x:B` (ASSUME
     `!z:B. z IN w2 ==> ((r2:B->D) z = ring_0 fb2 <=>
                         z = ring_0 l \/ ~(ring_inv l z IN w2))`))
     (ASSUME `(x:B) IN w2`)) THEN
    ASM_REWRITE_TAC[DE_MORGAN_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (ma:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `(v:A->bool) subring_of k`) THEN
    REWRITE_TAC[subring_of; SUBSET] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC(CONJUNCT1 th) THEN
                         ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier l /\ (h:A->B) ma IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l ((h:A->B) pw) e0 = ring_mul l (h a) (h ma)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`pw:A`; `e0:num`] (MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
    MP_TAC(SPECL [`a:A`; `ma:A`] (MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_1 l IN (w2:B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) ma) u IN w2 /\
    ring_mul l (ring_mul l ((h:A->B) ma) u) (ring_inv l x) IN w2`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN w2 ==> (r2:B->D) z IN ring_carrier fb2`
  ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (r2:B->D) w2 = ring_carrier fb2` THEN SET_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_mul l x y = ring_mul l (ring_pow l ((h:A->B) pw) e0) u` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!r x y a m u ix:B.
         x IN ring_carrier r /\ y IN ring_carrier r /\ a IN ring_carrier r /\
         m IN ring_carrier r /\ u IN ring_carrier r /\ ix IN ring_carrier r /\
         ring_mul r x y = ring_mul r (ring_mul r a m) u /\
         ring_mul r x ix = ring_1 r
         ==> ring_sub r y a =
             ring_mul r a (ring_sub r (ring_mul r (ring_mul r m u) ix)
                                      (ring_1 r))`) THEN
    EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV];
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b:D. a IN ring_carrier r /\ b IN ring_carrier r
                ==> ring_sub r (ring_mul r (ring_mul r (ring_0 r) a) b)
                               (ring_1 r) = ring_neg r (ring_1 r)`) THEN
    ASM_SIMP_TAC[]]);;

(* A nonzero nonunit d of a subring v of a field is not its own n-th power    *)
(* for 2 <= n.                                                                *)
let CURVE_NODE_ENGINE_POW_NE_SELF = prove
 (`!k (v:A->bool) d n.
     field k /\ v subring_of k /\ d IN v /\ ~(d = ring_0 k) /\
     ~(ring_inv k d IN v) /\ 2 <= n
     ==> ~(ring_pow k d n = d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [LE_EXISTS]) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `2 + m = SUC(SUC m)`; ring_pow] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(ring_inv k (d:A) IN v)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_inv k (d:A) = ring_pow k d m` SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r d e i:A. d IN ring_carrier r /\ e IN ring_carrier r /\
                  i IN ring_carrier r /\ ring_mul r i d = ring_1 r /\
                  ring_mul r d (ring_mul r d e) = d
                  ==> i = e`) THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `d:A`] THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_MUL_LINV];
    ASM_SIMP_TAC[IN_SUBRING_POW]]);;

(* For admissible c and d, G = (y - h d)^n * inv (y - h c) is in w1, and r1 G *)
(* is nonzero with order n - 1 at x1.                                         *)
let CURVE_NODE_ENGINE_G_W1 = prove
 (`!k l (h:A->B) (v:A->bool) (fb1:C ring) (s1:A->C) (w1:B->bool) (r1:B->C)
    (fb2:D ring) (s2:A->D) (w2:B->bool) (r2:B->D) (x1:C->bool) (x2:D->bool)
    (S:(B->bool)->bool) (nn:B->bool) (n0:B->bool) (pw:A) (x:B) (y:B) (u:B)
    (e0:num).
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 /\
     (!P. P IN S ==> curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     n0 subring_of l /\ n0 SUBSET nn /\
     (!P. P IN S <=>
          curve_place (k,l) h P /\ (!f. f IN n0 ==> f IN P) /\
          (!f. f IN n0 /\ (f = ring_0 l \/ ~(ring_inv l f IN n0))
               ==> curve_eval (k,l) h P f IN v /\
                   (curve_eval (k,l) h P f = ring_0 k \/
                    ~(ring_inv k (curve_eval (k,l) h P f) IN v)))) /\
     pw IN ring_carrier k /\ ~(pw = ring_0 k) /\ h pw IN n0 /\
     x IN n0 /\ y IN n0 /\ u IN n0 /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     ~(u = ring_0 l) /\ ring_inv l u IN n0 /\
     ring_mul l x y = ring_mul l (ring_pow l (h pw) e0) u
     ==> !c d n. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v)) /\
                 d IN v /\ (d = ring_0 k \/ ~(ring_inv k d IN v))
                 ==> ~(ring_sub l y (h c) = ring_0 l) /\
                     ring_mul l (ring_pow l (ring_sub l y (h d)) n)
                       (ring_inv l (ring_sub l y (h c))) IN w1 /\
                     ~(r1 (ring_mul l (ring_pow l (ring_sub l y (h d)) n)
                       (ring_inv l (ring_sub l y (h c)))) = ring_0 fb1) /\
                     curve_ord fb1 x1
                      (r1 (ring_mul l (ring_pow l (ring_sub l y (h d)) n)
                       (ring_inv l (ring_sub l y (h c))))) = &n - &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `d:A`; `n:num`] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ ring_homomorphism(k,l) (h:A->B) /\
    (v:A->bool) subring_of k /\ field (fb1:C ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `field_extension (k,l) (h:A->B)`) THEN
    MP_TAC(ASSUME `valuation_subring k (v:A->bool)`) THEN
    MP_TAC(ASSUME `curve_place (subfield_generated fb1 (IMAGE (s1:A->C) v),
                                fb1) I (x1:C->bool)`) THEN
    REWRITE_TAC[field_extension; ring_monomorphism; valuation_subring;
                curve_place] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `valuation_subring l (w1:B->bool) /\
    IMAGE (r1:B->C) w1 = ring_carrier fb1 /\
    (!z:B. z IN w1 ==> ((r1:B->C) z = ring_0 fb1 <=>
                        z = ring_0 l \/ ~(ring_inv l z IN w1)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `regular_prolongation (k,l) (h:A->B) v
                     (fb1:C ring,s1:A->C) (w1:B->bool,r1:B->C)`) THEN
    REWRITE_TAC[regular_prolongation] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w1:B->bool) subring_of l` ASSUME_TAC THENL
   [MP_TAC(ASSUME `valuation_subring l (w1:B->bool)`) THEN
    MESON_TAC[valuation_subring];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
                 `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    CURVE_NODE_ENGINE_RESIDUE_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN w1 /\ (r1:B->C)(h c) = ring_0 fb1`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) d IN w1 /\ (r1:B->C)(h d) = ring_0 fb1`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!f:B. f IN n0 ==> f IN w1 /\ f IN w2 /\ f IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN w1 /\ (y:B) IN ring_carrier l` STRIP_ASSUME_TAC
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN w1 ==> (r1:B->C) z IN ring_carrier fb1`
  ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (r1:B->C) w1 = ring_carrier fb1` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((r1:B->C) y = ring_0 fb1)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord fb1 x1 ((r1:B->C) y) = &1` THEN
    ASM_REWRITE_TAC[curve_ord; INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l y ((h:A->B) c) IN w1 /\
    (r1:B->C)(ring_sub l y (h c)) = r1 y /\
    ring_sub l y ((h:A->B) d) IN w1 /\
    (r1:B->C)(ring_sub l y (h d)) = r1 y`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_SUB; RING_SUB_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub l y ((h:A->B) c) = ring_0 l) /\
    ring_inv l (ring_sub l y ((h:A->B) c)) IN w1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MP (SPEC `ring_sub l y ((h:A->B) c)` (ASSUME
     `!z:B. z IN w1 ==> ((r1:B->C) z = ring_0 fb1 <=>
                         z = ring_0 l \/ ~(ring_inv l z IN w1))`))
     (ASSUME `ring_sub l y ((h:A->B) c) IN w1`)) THEN
    ASM_REWRITE_TAC[DE_MORGAN_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul fb1 ((r1:B->C) y)
      (r1(ring_inv l (ring_sub l y ((h:A->B) c)))) = ring_1 fb1`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(r1:B->C)(ring_sub l y ((h:A->B) c)) = r1 y` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r1:B->C)(ring_inv l (ring_sub l y ((h:A->B) c))) IN ring_carrier fb1 /\
    ~((r1:B->C)(ring_inv l (ring_sub l y ((h:A->B) c))) = ring_0 fb1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ring_mul fb1 ((r1:B->C) y)
        (r1(ring_inv l (ring_sub l y ((h:A->B) c)))) = ring_1 fb1` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    MP_TAC(MATCH_MP FIELD_NONTRIVIAL (ASSUME `field (fb1:C ring)`)) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r1:B->C)(ring_mul l (ring_pow l (ring_sub l y ((h:A->B) d)) n)
                          (ring_inv l (ring_sub l y (h c)))) =
    ring_mul fb1 (ring_pow fb1 (r1 y) n)
                 (r1(ring_inv l (ring_sub l y (h c))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_POW; RING_SUB_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_pow fb1 ((r1:B->C) y) n = ring_0 fb1)` ASSUME_TAC
  THENL [ASM_SIMP_TAC[FIELD_POW_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW; FIELD_MUL_EQ_0; RING_POW] THEN
  SUBGOAL_THEN
   `curve_ord fb1 x1
     (ring_mul fb1 (ring_pow fb1 ((r1:B->C) y) n)
                   (r1(ring_inv l (ring_sub l y ((h:A->B) c))))) =
    curve_ord fb1 x1 (ring_pow fb1 (r1 y) n) +
    curve_ord fb1 x1 (r1(ring_inv l (ring_sub l y (h c))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ISPECL [`subfield_generated fb1 (IMAGE (s1:A->C) v)`;
                          `fb1:C ring`; `I:C->C`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord fb1 x1 ((r1:B->C)(ring_inv l (ring_sub l y ((h:A->B) c)))) =
    -- &1`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated fb1 (IMAGE (s1:A->C) v)`; `fb1:C ring`;
                   `I:C->C`; `x1:C->bool`; `(r1:B->C) y`;
                   `(r1:B->C)(ring_inv l (ring_sub l y ((h:A->B) c)))`]
      CURVE_ORD_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subfield_generated fb1 (IMAGE (s1:A->C) v)`; `fb1:C ring`;
                   `I:C->C`; `x1:C->bool`] CURVE_ORD_1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated fb1 (IMAGE (s1:A->C) v)`; `fb1:C ring`;
                 `I:C->C`; `x1:C->bool`; `(r1:B->C) y`; `n:num`]
    CURVE_ORD_POW) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* For admissible c and d with d^n = c and 2 <= n, G is in w2, and r2 G is    *)
(* nonzero with order 0 at x2.                                                *)
let CURVE_NODE_ENGINE_G_W2 = prove
 (`!k l (h:A->B) (v:A->bool) (fb1:C ring) (s1:A->C) (w1:B->bool) (r1:B->C)
    (fb2:D ring) (s2:A->D) (w2:B->bool) (r2:B->D) (x1:C->bool) (x2:D->bool)
    (S:(B->bool)->bool) (nn:B->bool) (n0:B->bool) (pw:A) (x:B) (y:B) (u:B)
    (e0:num).
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 /\
     (!P. P IN S ==> curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     n0 subring_of l /\ n0 SUBSET nn /\
     (!P. P IN S <=>
          curve_place (k,l) h P /\ (!f. f IN n0 ==> f IN P) /\
          (!f. f IN n0 /\ (f = ring_0 l \/ ~(ring_inv l f IN n0))
               ==> curve_eval (k,l) h P f IN v /\
                   (curve_eval (k,l) h P f = ring_0 k \/
                    ~(ring_inv k (curve_eval (k,l) h P f) IN v)))) /\
     pw IN ring_carrier k /\ ~(pw = ring_0 k) /\ h pw IN n0 /\
     x IN n0 /\ y IN n0 /\ u IN n0 /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     ~(u = ring_0 l) /\ ring_inv l u IN n0 /\
     ring_mul l x y = ring_mul l (ring_pow l (h pw) e0) u
     ==> !c d n mc md.
           c IN v /\ ~(c = ring_0 k) /\ mc IN v /\
           (mc = ring_0 k \/ ~(ring_inv k mc IN v)) /\
           ring_pow k pw e0 = ring_mul k c mc /\
           d IN v /\ ~(d = ring_0 k) /\ md IN v /\
           (md = ring_0 k \/ ~(ring_inv k md IN v)) /\
           ring_pow k pw e0 = ring_mul k d md /\
           ~(ring_sub l y (h c) = ring_0 l) /\ ring_pow k d n = c
           ==> ring_mul l (ring_pow l (ring_sub l y (h d)) n)
                       (ring_inv l (ring_sub l y (h c))) IN w2 /\
               ~(r2 (ring_mul l (ring_pow l (ring_sub l y (h d)) n)
                       (ring_inv l (ring_sub l y (h c)))) = ring_0 fb2) /\
               curve_ord fb2 x2
                (r2 (ring_mul l (ring_pow l (ring_sub l y (h d)) n)
                       (ring_inv l (ring_sub l y (h c))))) = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `d:A`; `n:num`; `mc:A`; `md:A`] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_NODE_ENGINE_YSUB_W2_FORM) THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`d:A`; `md:A`] th) THEN
                       MP_TAC(SPECL [`c:A`; `mc:A`] th)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `wc = ring_sub l (ring_mul l (ring_mul l ((h:A->B) mc) u) (ring_inv l x))
                    (ring_1 l)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
                             (MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `wd = ring_sub l (ring_mul l (ring_mul l ((h:A->B) md) u) (ring_inv l x))
                    (ring_1 l)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
                             (MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ ring_homomorphism(k,l) (h:A->B) /\
    (v:A->bool) subring_of k /\ field (fb2:D ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `field_extension (k,l) (h:A->B)`) THEN
    MP_TAC(ASSUME `valuation_subring k (v:A->bool)`) THEN
    MP_TAC(ASSUME `curve_place (subfield_generated fb2 (IMAGE (s2:A->D) v),
                                fb2) I (x2:D->bool)`) THEN
    REWRITE_TAC[field_extension; ring_monomorphism; valuation_subring;
                curve_place] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `valuation_subring l (w2:B->bool) /\
    IMAGE (r2:B->D) w2 = ring_carrier fb2 /\
    (!z:B. z IN w2 ==> ((r2:B->D) z = ring_0 fb2 <=>
                        z = ring_0 l \/ ~(ring_inv l z IN w2)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `regular_prolongation (k,l) (h:A->B) v
                     (fb2:D ring,s2:A->D) (w2:B->bool,r2:B->D)`) THEN
    REWRITE_TAC[regular_prolongation] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w2:B->bool) subring_of l` ASSUME_TAC THENL
   [MP_TAC(ASSUME `valuation_subring l (w2:B->bool)`) THEN
    MESON_TAC[valuation_subring];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb2:D ring`;
                 `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    CURVE_NODE_ENGINE_RESIDUE_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k /\ (d:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `(v:A->bool) subring_of k`) THEN
    REWRITE_TAC[subring_of; SUBSET] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC(CONJUNCT1 th) THEN
                         ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) c IN ring_carrier l /\ (h:A->B) d IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN w2 ==> z IN ring_carrier l` ASSUME_TAC THENL
   [MP_TAC(ASSUME `(w2:B->bool) subring_of l`) THEN
    REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN w2 ==> (r2:B->D) z IN ring_carrier fb2`
  ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (r2:B->D) w2 = ring_carrier fb2` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [MP_TAC(ASSUME `(n0:B->bool) subring_of l`) THEN
    REWRITE_TAC[subring_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(wc:B) IN ring_carrier l /\ (wd:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_neg fb2 (ring_1 fb2) = ring_0 (fb2:D ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG_EQ_0; RING_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(wc:B = ring_0 l) /\ ring_inv l wc IN w2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MP (SPEC `wc:B` (ASSUME
     `!z:B. z IN w2 ==> ((r2:B->D) z = ring_0 fb2 <=>
                         z = ring_0 l \/ ~(ring_inv l z IN w2))`))
     (ASSUME `(wc:B) IN w2`)) THEN
    ASM_REWRITE_TAC[DE_MORGAN_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l ((h:A->B) d) n = h c` ASSUME_TAC THENL
   [MP_TAC(SPECL [`d:A`; `n:num`] (MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_pow l (ring_sub l y ((h:A->B) d)) n)
               (ring_inv l (ring_sub l y (h c))) =
    ring_mul l (ring_pow l wd n) (ring_inv l wc)`
  SUBST1_TAC THENL
   [SUBST1_TAC(SYM(ASSUME `ring_mul l ((h:A->B) d) wd = ring_sub l y (h d)`))
    THEN
    SIMP_TAC[RING_MUL_POW; ASSUME `(h:A->B) d IN ring_carrier l`;
             ASSUME `(wd:B) IN ring_carrier l`] THEN
    REWRITE_TAC[ASSUME `ring_pow l ((h:A->B) d) n = h c`] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b p z iz ib:B.
        a IN ring_carrier r /\ b IN ring_carrier r /\ p IN ring_carrier r /\
        iz IN ring_carrier r /\ ib IN ring_carrier r /\ z IN ring_carrier r /\
        z = ring_mul r a b /\ ring_mul r iz z = ring_1 r /\
        ring_mul r ib b = ring_1 r
        ==> ring_mul r (ring_mul r a p) iz = ring_mul r p ib`) THEN
    MAP_EVERY EXISTS_TAC [`wc:B`; `ring_sub l y ((h:A->B) c)`] THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_MUL_LINV; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l (wd:B) n IN w2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (fb2:D ring) (ring_neg fb2 (ring_1 fb2))
             ((r2:B->D)(ring_inv l wc)) = ring_1 fb2`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(r2:B->D) wc = ring_neg fb2 (ring_1 fb2)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r2:B->D)(ring_inv l wc) = ring_neg fb2 (ring_1 fb2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r b:D. b IN ring_carrier r /\
              ring_mul r (ring_neg r (ring_1 r)) b = ring_1 r
              ==> b = ring_neg r (ring_1 r)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r2:B->D)(ring_mul l (ring_pow l wd n) (ring_inv l wc)) =
    ring_mul fb2 (ring_pow fb2 (ring_neg fb2 (ring_1 fb2)) n)
                 (ring_neg fb2 (ring_1 fb2))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_pow fb2 (ring_neg fb2 (ring_1 fb2)) n = ring_0 (fb2:D ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_EQ_0; RING_NEG; RING_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL; FIELD_MUL_EQ_0; RING_POW; RING_NEG; RING_1] THEN
  SUBGOAL_THEN `curve_ord fb2 x2 (ring_neg fb2 (ring_1 (fb2:D ring))) = &0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated fb2 (IMAGE (s2:A->D) v)`; `fb2:D ring`;
     `I:D->D`; `x2:D->bool`;
                   `ring_1 (fb2:D ring)`] CURVE_ORD_NEG) THEN
    MP_TAC(ISPECL [`subfield_generated fb2 (IMAGE (s2:A->D) v)`; `fb2:D ring`;
      `I:D->D`; `x2:D->bool`]
      CURVE_ORD_1) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated fb2 (IMAGE (s2:A->D) v)`; `fb2:D ring`;
    `I:D->D`; `x2:D->bool`;
                 `ring_pow fb2 (ring_neg fb2 (ring_1 (fb2:D ring))) n`;
                 `ring_neg fb2 (ring_1 (fb2:D ring))`] CURVE_ORD_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_NEG; RING_1]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`subfield_generated fb2 (IMAGE (s2:A->D) v)`; `fb2:D ring`;
    `I:D->D`; `x2:D->bool`;
                 `ring_neg fb2 (ring_1 (fb2:D ring))`; `n:num`]
    CURVE_ORD_POW) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_1]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* Integer sums over S: if g = n fd - fc on S, the supports of fd and fc are  *)
(* the points where e takes the values d and c (c <> d), and g has finite     *)
(* support with sum n - 1, then n times the sum of fd minus the sum of fc is  *)
(* n - 1.                                                                     *)
let CURVE_NODE_ENGINE_ISUM_RELATION = prove
 (`!S (e:X->Y) (fd:X->int) fc g c d n.
     ~(c = d) /\ ~(n = 0) /\
     (!P. P IN S ==> g P = &n * fd P - fc P) /\
     (!P. P IN S
          ==> (~(fd P = &0) <=> e P = d) /\ (~(fc P = &0) <=> e P = c)) /\
     FINITE {P | P IN S /\ ~(g P = &0)} /\
     isum {P | P IN S /\ ~(g P = &0)} g = &n - &1
     ==> FINITE {P | P IN S /\ ~(fd P = &0)} /\
         FINITE {P | P IN S /\ ~(fc P = &0)} /\
         &n * isum {P | P IN S /\ ~(fd P = &0)} fd -
         isum {P | P IN S /\ ~(fc P = &0)} fc = &n - &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!P:X. P IN S ==>
    (fd:X->int) P = &0 \/ (fc:X->int) P = &0` ASSUME_TAC THENL
   [X_GEN_TAC `P:X` THEN DISCH_TAC THEN
    MP_TAC(SPEC `P:X` (ASSUME
     `!P:X. P IN S
            ==> (~((fd:X->int) P = &0) <=> (e:X->Y) P = d) /\
                (~((fc:X->int) P = &0) <=> e P = c)`)) THEN
    MP_TAC(ASSUME `~(c:Y = d)`) THEN MP_TAC(ASSUME `(P:X) IN S`) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{P:X | P IN S /\ ~((fd:X->int) P = &0)} SUBSET {P:X | P IN S /\
     ~((g:X->int) P = &0)} /\
    {P:X | P IN S /\ ~((fc:X->int) P = &0)} SUBSET {P:X | P IN S /\
      ~((g:X->int) P = &0)}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `P:X` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(MP (SPEC `P:X` (ASSUME `!P:X. P IN S ==>
      (fd:X->int) P = &0 \/ (fc:X->int) P = &0`))
      (ASSUME `(P:X) IN S`)) THEN
    MP_TAC(MP (SPEC `P:X` (ASSUME `!P:X. P IN S ==>
      (g:X->int) P = &n * (fd:X->int) P - (fc:X->int) P`))
      (ASSUME `(P:X) IN S`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[INT_SUB_RZERO; INT_ENTIRE; INT_OF_NUM_EQ; INT_MUL_RZERO;
                    INT_SUB_LZERO; INT_NEG_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {P:X | P IN S /\ ~((fd:X->int) P = &0)} /\
    FINITE {P:X | P IN S /\ ~((fc:X->int) P = &0)}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{P:X | P IN S /\ ~((g:X->int) P = &0)}` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `isum {P:X | P IN S /\
    ~((g:X->int) P = &0)} (g:X->int) = isum {P:X | P IN S /\
      ~((g:X->int) P = &0)} (\P. &n * (fd:X->int) P - (fc:X->int) P)`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:X` THEN STRIP_TAC THEN
    ACCEPT_TAC(MP (SPEC `P:X` (ASSUME `!P:X. P IN S ==>
      (g:X->int) P = &n * (fd:X->int) P - (fc:X->int) P`))
      (ASSUME `(P:X) IN S`));
    ALL_TAC] THEN
  UNDISCH_TAC `isum {P:X | P IN S /\
    ~((g:X->int) P = &0)} (\P:X. &n * (fd:X->int) P - (fc:X->int) P) = &n - &1`
      THEN
  ASM_SIMP_TAC[ISUM_SUB; ISUM_LMUL] THEN
  SUBGOAL_THEN
   `isum {P:X | P IN S /\
     ~((g:X->int) P = &0)} (fd:X->int) = isum {P | P IN S /\ ~(fd P = &0)} fd /\
    isum {P:X | P IN S /\
      ~((g:X->int) P = &0)} (fc:X->int) = isum {P | P IN S /\ ~(fc P = &0)} fc`
  (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC ISUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

(* The order of G at a place P of S is n ord_P (y - h d) - ord_P (y - h c).   *)
let CURVE_NODE_ENGINE_G_ORD_AT = prove
 (`!k l (h:A->B) (v:A->bool) (fb1:C ring) (s1:A->C) (w1:B->bool) (r1:B->C)
    (fb2:D ring) (s2:A->D) (w2:B->bool) (r2:B->D) (x1:C->bool) (x2:D->bool)
    (S:(B->bool)->bool) (nn:B->bool) (n0:B->bool) (pw:A) (x:B) (y:B) (u:B)
    (e0:num).
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 /\
     (!P. P IN S ==> curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     n0 subring_of l /\ n0 SUBSET nn /\
     (!P. P IN S <=>
          curve_place (k,l) h P /\ (!f. f IN n0 ==> f IN P) /\
          (!f. f IN n0 /\ (f = ring_0 l \/ ~(ring_inv l f IN n0))
               ==> curve_eval (k,l) h P f IN v /\
                   (curve_eval (k,l) h P f = ring_0 k \/
                    ~(ring_inv k (curve_eval (k,l) h P f) IN v)))) /\
     pw IN ring_carrier k /\ ~(pw = ring_0 k) /\ h pw IN n0 /\
     x IN n0 /\ y IN n0 /\ u IN n0 /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     ~(u = ring_0 l) /\ ring_inv l u IN n0 /\
     ring_mul l x y = ring_mul l (ring_pow l (h pw) e0) u
     ==> !c d n. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v)) /\
                 d IN v /\ (d = ring_0 k \/ ~(ring_inv k d IN v))
                 ==> !P. P IN S
                         ==> curve_ord l P
                              (ring_mul l (ring_pow l (ring_sub l y (h d)) n)
                       (ring_inv l (ring_sub l y (h c)))) =
                             &n * curve_ord l P (ring_sub l y (h d)) -
                             curve_ord l P (ring_sub l y (h c))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `d:A`; `n:num`] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_NODE_ENGINE_ORD_YSUB_NONZERO_IFF) THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`d:A`; `P:B->bool`] th) THEN
                       MP_TAC(SPECL [`c:A`; `P:B->bool`] th)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> MP_TAC(EQ_MP (SPEC `P:B->bool` th)
                                   (ASSUME `(P:B->bool) IN S`))) THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ ring_homomorphism(k,l) (h:A->B) /\
    (v:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `field_extension (k,l) (h:A->B)`) THEN
    MP_TAC(ASSUME `valuation_subring k (v:A->bool)`) THEN
    REWRITE_TAC[field_extension; ring_monomorphism; valuation_subring] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k /\ (d:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `(v:A->bool) subring_of k`) THEN
    REWRITE_TAC[subring_of; SUBSET] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC(CONJUNCT1 th) THEN
                         ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) c IN ring_carrier l /\ (h:A->B) d IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [MP_TAC(ASSUME `(n0:B->bool) subring_of l`) THEN
    REWRITE_TAC[subring_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l y ((h:A->B) c) IN ring_carrier l /\
    ring_sub l y ((h:A->B) d) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                 `ring_pow l (ring_sub l y ((h:A->B) d)) n`;
                 `ring_inv l (ring_sub l y ((h:A->B) c))`] CURVE_ORD_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_POW_EQ_0; FIELD_INV_EQ_0];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                 `ring_sub l y ((h:A->B) d)`; `n:num`] CURVE_ORD_POW) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                 `ring_sub l y ((h:A->B) c)`] CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN INT_ARITH_TAC);;

(* For admissible c and d with d^n = c and 2 <= n, the zero counts have       *)
(* finite supports and n Z(d) - Z(c) = n - 1.                                 *)
let CURVE_NODE_ENGINE_ZERO_COUNT_RELATION = prove
 (`!k l (h:A->B) (v:A->bool) (fb1:C ring) (s1:A->C) (w1:B->bool) (r1:B->C)
    (fb2:D ring) (s2:A->D) (w2:B->bool) (r2:B->D) (x1:C->bool) (x2:D->bool)
    (S:(B->bool)->bool) (nn:B->bool) (n0:B->bool) (pw:A) (x:B) (y:B) (u:B)
    (e0:num).
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 /\
     (!P. P IN S ==> curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     n0 subring_of l /\ n0 SUBSET nn /\
     (!P. P IN S <=>
          curve_place (k,l) h P /\ (!f. f IN n0 ==> f IN P) /\
          (!f. f IN n0 /\ (f = ring_0 l \/ ~(ring_inv l f IN n0))
               ==> curve_eval (k,l) h P f IN v /\
                   (curve_eval (k,l) h P f = ring_0 k \/
                    ~(ring_inv k (curve_eval (k,l) h P f) IN v)))) /\
     pw IN ring_carrier k /\ ~(pw = ring_0 k) /\ h pw IN n0 /\
     x IN n0 /\ y IN n0 /\ u IN n0 /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     ~(u = ring_0 l) /\ ring_inv l u IN n0 /\
     ring_mul l x y = ring_mul l (ring_pow l (h pw) e0) u
     ==> !c d n. c IN v /\
                 ~(c = ring_0 k) /\
                 ~(ring_inv k c IN v) /\
                 (?m. m IN v /\ (m = ring_0 k \/ ~(ring_inv k m IN v)) /\
                      ring_pow k pw e0 = ring_mul k c m) /\
                 d IN v /\
                 ~(d = ring_0 k) /\
                 ~(ring_inv k d IN v) /\
                 (?m. m IN v /\ (m = ring_0 k \/ ~(ring_inv k m IN v)) /\
                      ring_pow k pw e0 = ring_mul k d m) /\
                 ring_pow k d n = c /\ 2 <= n
                 ==> FINITE {P | P IN S /\
                   ~(curve_ord l P (ring_sub l y (h d)) = &0)} /\
                     FINITE {P | P IN S /\
                       ~(curve_ord l P (ring_sub l y (h c)) = &0)} /\
                     &n * isum {P | P IN S /\
                       ~(curve_ord l P (ring_sub l y (h d)) = &0)} (\P.
                         curve_ord l P (ring_sub l y (h d))) -
                     isum {P | P IN S /\
                       ~(curve_ord l P (ring_sub l y (h c)) = &0)} (\P.
                         curve_ord l P (ring_sub l y (h c))) = &n - &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `d:A`; `n:num`] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `mc:A` (MAP_EVERY ASSUME_TAC o CONJUNCTS) o
    check (fun th -> is_exists(concl th) && vfree_in `c:A` (concl th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `md:A` (MAP_EVERY ASSUME_TAC o CONJUNCTS) o
    check (fun th -> is_exists(concl th) && vfree_in `d:A` (concl th))) THEN
  SUBGOAL_THEN `field (k:A ring) /\ (v:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `field_extension (k,l) (h:A->B)`) THEN
    MP_TAC(ASSUME `valuation_subring k (v:A->bool)`) THEN
    REWRITE_TAC[field_extension; ring_monomorphism; valuation_subring] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = d)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `d:A`; `n:num`]
      CURVE_NODE_ENGINE_POW_NE_SELF) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c = ring_0 k \/ ~(ring_inv k (c:A) IN v)) /\
                (d = ring_0 k \/ ~(ring_inv k (d:A) IN v))`
  (CONJUNCTS_THEN ASSUME_TAC) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_NODE_ENGINE_G_W1) THEN
  DISCH_THEN(MP_TAC o SPECL [`c:A`; `d:A`; `n:num`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_NODE_ENGINE_G_W2) THEN
  DISCH_THEN(MP_TAC o SPECL [`c:A`; `d:A`; `n:num`; `mc:A`; `md:A`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_NODE_ENGINE_G_ORD_AT) THEN
  DISCH_THEN(MP_TAC o SPECL [`c:A`; `d:A`; `n:num`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE {P | P IN S /\
     ~(curve_ord l P (ring_mul l (ring_pow l (ring_sub l y ((h:A->B) d)) n)
       (ring_inv l (ring_sub l y (h c)))) = &0)} /\
    isum {P | P IN S /\
      ~(curve_ord l P (ring_mul l (ring_pow l (ring_sub l y ((h:A->B) d)) n)
       (ring_inv l (ring_sub l y (h c)))) = &0)}
         (\P. curve_ord l P (ring_mul l (ring_pow l (ring_sub l y ((h:A->B) d))
           n)
       (ring_inv l (ring_sub l y (h c))))) =
    curve_ord fb1 x1 ((r1:B->C) (ring_mul l (ring_pow l (ring_sub l y ((h:A->B)
      d)) n)
       (ring_inv l (ring_sub l y (h c))))) + curve_ord fb2 x2 ((r2:B->D)
         (ring_mul l (ring_pow l (ring_sub l y ((h:A->B) d)) n)
       (ring_inv l (ring_sub l y (h c)))))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`S:(B->bool)->bool`; `\P:B->bool. curve_eval (k,l) (h:A->B) P y`;
    `\P:B->bool. curve_ord l P (ring_sub l y ((h:A->B) d))`;
    `\P:B->bool. curve_ord l P (ring_sub l y ((h:A->B) c))`;
    `\P:B->bool. curve_ord l P (ring_mul l (ring_pow l (ring_sub l y ((h:A->B)
      d)) n)
       (ring_inv l (ring_sub l y (h c))))`; `c:A`; `d:A`; `n:num`]
   CURVE_NODE_ENGINE_ISUM_RELATION) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `2 <= n` THEN ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_NODE_ENGINE_ORD_YSUB_NONZERO_IFF) THEN
      DISCH_THEN(fun th -> CONJ_TAC THENL
       [MP_TAC(SPECL [`d:A`; `P:B->bool`] th);
        MP_TAC(SPECL [`c:A`; `P:B->bool`] th)]) THEN
      (ANTS_TAC THENL
        [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
         DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)]);
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[INT_ADD_RID]];
    DISCH_THEN ACCEPT_TAC]);;

(* For k algebraically closed and 2 <= n, an admissible c has an admissible   *)
(* n-th root d.                                                               *)
let CURVE_NODE_ENGINE_ADM_ROOT = prove
 (`!k (v:A->bool) pw e0 c n.
     algebraically_closed_field k /\ valuation_subring k v /\ 2 <= n /\
     c IN v /\ ~(c = ring_0 k) /\ ~(ring_inv k c IN v) /\
     (?m. m IN v /\ (m = ring_0 k \/ ~(ring_inv k m IN v)) /\
          ring_pow k pw e0 = ring_mul k c m)
     ==> ?d. (d IN v /\ ~(d = ring_0 k) /\ ~(ring_inv k d IN v) /\
              (?m. m IN v /\ (m = ring_0 k \/ ~(ring_inv k m IN v)) /\
                   ring_pow k pw e0 = ring_mul k d m)) /\
             ring_pow k d n = c`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `mc:A` (MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ (v:A->bool) subring_of k /\
    (!x:A. x IN ring_carrier k /\ ~(x = ring_0 k)
           ==> x IN v \/ ring_inv k x IN v)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring k (v:A->bool)` THEN
    REWRITE_TAC[valuation_subring] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN v ==> x IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:A->bool) subring_of k` THEN
    REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `2 <= n` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:A` THEN REWRITE_TAC[ASSUME `ring_pow k (d:A) n = c`] THEN
  SUBGOAL_THEN `~(d:A = ring_0 k)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `d:A`; `n:num`] FIELD_POW_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_inv k (d:A) IN v)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_inv k (c:A) IN v)` THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_pow k (d:A) n = c` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_INV_POW; IN_SUBRING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:A) IN v` ASSUME_TAC THENL
   [MP_TAC(MP (SPEC `d:A` (ASSUME
     `!x:A. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> x IN v \/ ring_inv k x IN v`))
     (CONJ (ASSUME `(d:A) IN ring_carrier k`) (ASSUME `~(d:A = ring_0 k)`)))
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `(d:A) IN v`; ASSUME `~(d:A = ring_0 k)`;
              ASSUME `~(ring_inv k (d:A) IN v)`] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [LE_EXISTS]) THEN
  EXISTS_TAC `ring_mul k (ring_pow k (d:A) (SUC j)) mc` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW];
    ASM_CASES_TAC `ring_mul k (ring_pow k (d:A) (SUC j)) mc = ring_0 k` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_inv k (d:A) IN v)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_inv k (d:A) =
      ring_mul k (ring_mul k (ring_pow k d j) mc)
                 (ring_inv k (ring_mul k (ring_pow k d (SUC j)) mc))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r d p p1 q i im:A.
          d IN ring_carrier r /\ p IN ring_carrier r /\
          p1 IN ring_carrier r /\ q IN ring_carrier r /\
          i IN ring_carrier r /\ im IN ring_carrier r /\
          p1 = ring_mul r d p /\ ring_mul r d i = ring_1 r /\
          ring_mul r (ring_mul r p1 q) im = ring_1 r
          ==> i = ring_mul r (ring_mul r p q) im`) THEN
      MAP_EVERY EXISTS_TAC [`d:A`; `ring_pow k (d:A) (SUC j)`] THEN
      ASM_SIMP_TAC[RING_POW; RING_INV; RING_MUL; FIELD_MUL_RINV] THEN
      REWRITE_TAC[ring_pow];
      ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW]];
    REWRITE_TAC[ASSUME `ring_pow k pw e0 = ring_mul k (c:A) mc`] THEN
    SUBST1_TAC(SYM(ASSUME `ring_pow k (d:A) (2 + j) = c`)) THEN
    REWRITE_TAC[ARITH_RULE `2 + j = SUC(SUC j)`; ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_MUL]]);;

(* For k algebraically closed, the zero count Z(c) of an admissible c has     *)
(* finite support and equals 1 (from the relation with n = 2, Z(c) is odd and *)
(* positive; with n = Z(c) + 1, Z(c) = 1).                                    *)
let CURVE_NODE_ENGINE_ZERO_COUNT_EQ_1 =
  let lemb = prove
   (`!zc zd:int. &2 * zd - zc = &2 - &1 ==> &0 <= zc ==> &0 <= zd
                 ==> ?m. zc = &m /\ 1 <= m`,
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    MP_TAC(SPEC `zc:int` INT_OF_NUM_EXISTS) THEN
    MP_TAC(SPEC `zd:int` INT_OF_NUM_EXISTS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
    EXISTS_TAC `m:num` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `2 * i = m + 1` MP_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL;
                  GSYM INT_OF_NUM_ADD] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THENL
     [DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
      REWRITE_TAC[EVEN_DOUBLE; ARITH];
      UNDISCH_TAC `~(m = 0)` THEN ARITH_TAC])
  and lemn = prove
   (`!m j. 1 <= m /\ (m + 1) * j = 2 * m ==> m = 1`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `2 <= j` THENL
     [MP_TAC(SPECL [`m + 1`; `2`; `j:num`] LE_MULT_LCANCEL) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      SUBGOAL_THEN `j = 0 \/ j = 1` (DISJ_CASES_THEN SUBST_ALL_TAC) THEN
      ASM_ARITH_TAC]) in
  let lemc = prove
   (`!m ze:int. &(m + 1) * ze - &m = &(m + 1) - &1 ==> 1 <= m ==> &0 <= ze
                ==> m = 1`,
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    MP_TAC(SPEC `ze:int` INT_OF_NUM_EXISTS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `(m + 1) * j = 2 * m` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL;
                  GSYM INT_OF_NUM_ADD] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
      MATCH_MP_TAC lemn THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]]) in
  prove
 (`!k l (h:A->B) (v:A->bool) (fb1:C ring) (s1:A->C) (w1:B->bool) (r1:B->C)
    (fb2:D ring) (s2:A->D) (w2:B->bool) (r2:B->D) (x1:C->bool) (x2:D->bool)
    (S:(B->bool)->bool) (nn:B->bool) (n0:B->bool) (pw:A) (x:B) (y:B) (u:B)
    (e0:num).
     algebraically_closed_field k /\
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 /\
     (!P. P IN S ==> curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     n0 subring_of l /\ n0 SUBSET nn /\
     (!P. P IN S <=>
          curve_place (k,l) h P /\ (!f. f IN n0 ==> f IN P) /\
          (!f. f IN n0 /\ (f = ring_0 l \/ ~(ring_inv l f IN n0))
               ==> curve_eval (k,l) h P f IN v /\
                   (curve_eval (k,l) h P f = ring_0 k \/
                    ~(ring_inv k (curve_eval (k,l) h P f) IN v)))) /\
     pw IN ring_carrier k /\ ~(pw = ring_0 k) /\ h pw IN n0 /\
     x IN n0 /\ y IN n0 /\ u IN n0 /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     ~(u = ring_0 l) /\ ring_inv l u IN n0 /\
     ring_mul l x y = ring_mul l (ring_pow l (h pw) e0) u
     ==> !c. c IN v /\
             ~(c = ring_0 k) /\
             ~(ring_inv k c IN v) /\
             (?m. m IN v /\ (m = ring_0 k \/ ~(ring_inv k m IN v)) /\
                  ring_pow k pw e0 = ring_mul k c m)
             ==> FINITE {P | P IN S /\
               ~(curve_ord l P (ring_sub l y (h c)) = &0)} /\
                 isum {P | P IN S /\ ~(curve_ord l P (ring_sub l y (h c)) = &0)}
                      (\P. curve_ord l P (ring_sub l y (h c))) = &1`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun hyp ->
    let rel = MATCH_MP CURVE_NODE_ENGINE_ZERO_COUNT_RELATION hyp
    and ord = MATCH_MP CURVE_NODE_ENGINE_ORD_YSUB_NONZERO_IFF hyp in
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 hyp)) THEN
    SUBGOAL_THEN
     `!a:A. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v))
            ==> &0 <= isum {P | P IN (S:(B->bool)->bool) /\
                                ~(curve_ord l P (ring_sub l y ((h:A->B) a)) =
                                  &0)}
                           (\P. curve_ord l P (ring_sub l y ((h:A->B) a)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `a:A` THEN DISCH_TAC THEN MATCH_MP_TAC ISUM_POS_LE THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`a:A`; `P:B->bool`] ord) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `pw:A`; `e0:num`; `c:A`; `2`]
      CURVE_NODE_ENGINE_ADM_ROOT) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    MP_TAC(SPECL [`c:A`; `d:A`; `2`] rel) THEN ASM_REWRITE_TAC[LE_REFL] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP lemb) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `pw:A`; `e0:num`; `c:A`; `m + 1`]
      CURVE_NODE_ENGINE_ADM_ROOT) THEN
    ASM_REWRITE_TAC[ARITH_RULE `2 <= m + 1 <=> 1 <= m`] THEN
    DISCH_THEN(X_CHOOSE_THEN `d':A` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
      THEN
    MP_TAC(SPECL [`c:A`; `d':A`; `m + 1`] rel) THEN
    ASM_REWRITE_TAC[ARITH_RULE `2 <= m + 1 <=> 1 <= m`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP lemc) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN REWRITE_TAC[]));;

(* For k algebraically closed, two places of S at which y takes the same      *)
(* value are equal.                                                           *)
let CURVE_NODE_ENGINE_EVAL_INJECTIVE = prove
 (`!k l (h:A->B) (v:A->bool) (fb1:C ring) (s1:A->C) (w1:B->bool) (r1:B->C)
    (fb2:D ring) (s2:A->D) (w2:B->bool) (r2:B->D) (x1:C->bool) (x2:D->bool)
    (S:(B->bool)->bool) (nn:B->bool) (n0:B->bool) (pw:A) (x:B) (y:B) (u:B)
    (e0:num).
     algebraically_closed_field k /\
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 /\
     (!P. P IN S ==> curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     n0 subring_of l /\ n0 SUBSET nn /\
     (!P. P IN S <=>
          curve_place (k,l) h P /\ (!f. f IN n0 ==> f IN P) /\
          (!f. f IN n0 /\ (f = ring_0 l \/ ~(ring_inv l f IN n0))
               ==> curve_eval (k,l) h P f IN v /\
                   (curve_eval (k,l) h P f = ring_0 k \/
                    ~(ring_inv k (curve_eval (k,l) h P f) IN v)))) /\
     pw IN ring_carrier k /\ ~(pw = ring_0 k) /\ h pw IN n0 /\
     x IN n0 /\ y IN n0 /\ u IN n0 /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     ~(u = ring_0 l) /\ ring_inv l u IN n0 /\
     ring_mul l x y = ring_mul l (ring_pow l (h pw) e0) u
     ==> !P Q. P IN S /\ Q IN S /\
               curve_eval (k,l) h P y = curve_eval (k,l) h Q y
               ==> P = Q`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let eq1 = MATCH_MP CURVE_NODE_ENGINE_ZERO_COUNT_EQ_1 th
    and ord = MATCH_MP CURVE_NODE_ENGINE_ORD_YSUB_NONZERO_IFF (CONJUNCT2 th)
    and adm = MATCH_MP CURVE_NODE_ENGINE_EVAL_Y_ADMISSIBLE (CONJUNCT2 th) in
    MAP_EVERY X_GEN_TAC [`P:B->bool`; `Q:B->bool`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o GSYM) THEN
    MP_TAC(SPEC `P:B->bool` adm) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `c = curve_eval (k,l) (h:A->B) P y` THEN DISCH_TAC THEN
    MP_TAC(SPEC `c:A` eq1) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:A`; `P:B->bool`] ord) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`c:A`; `Q:B->bool`] ord) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `&0 <= isum (({P | P IN (S:(B->bool)->bool) /\
         ~(curve_ord l P (ring_sub l y ((h:A->B) c)) = &0)} DELETE (P:B->bool))
           DELETE Q)
                 (\P. curve_ord l P (ring_sub l y ((h:A->B) c)))`
    MP_TAC THENL
     [MATCH_MP_TAC ISUM_POS_LE THEN REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
      X_GEN_TAC `R:B->bool` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`c:A`; `R:B->bool`] ord) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(\P. curve_ord l P (ring_sub l y ((h:A->B) c)))`;
                   `{P | P IN (S:(B->bool)->bool) /\
         ~(curve_ord l P (ring_sub l y ((h:A->B) c)) = &0)} DELETE (P:B->bool)`;
                   `Q:B->bool`] ISUM_DELETE) THEN
    ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE; IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`(\P. curve_ord l P (ring_sub l y ((h:A->B) c)))`;
      `{P | P IN (S:(B->bool)->bool) /\
         ~(curve_ord l P (ring_sub l y ((h:A->B) c)) = &0)}`;
           `P:B->bool`] ISUM_DELETE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(INT_ARITH
     `!x z:int. ~(x = &0) /\ &0 <= x /\ ~(z = &0) /\ &0 <= z
                ==> ~(&0 <= (&1 - x) - z)`) THEN
    ASM_REWRITE_TAC[]));;

(* For k algebraically closed, y - h (y(P)) has order 1 at every place P of   *)
(* S.                                                                         *)
let CURVE_NODE_ENGINE_ORD_SUB_EVAL_EQ_1 = prove
 (`!k l (h:A->B) (v:A->bool) (fb1:C ring) (s1:A->C) (w1:B->bool) (r1:B->C)
    (fb2:D ring) (s2:A->D) (w2:B->bool) (r2:B->D) (x1:C->bool) (x2:D->bool)
    (S:(B->bool)->bool) (nn:B->bool) (n0:B->bool) (pw:A) (x:B) (y:B) (u:B)
    (e0:num).
     algebraically_closed_field k /\
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 /\
     (!P. P IN S ==> curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     n0 subring_of l /\ n0 SUBSET nn /\
     (!P. P IN S <=>
          curve_place (k,l) h P /\ (!f. f IN n0 ==> f IN P) /\
          (!f. f IN n0 /\ (f = ring_0 l \/ ~(ring_inv l f IN n0))
               ==> curve_eval (k,l) h P f IN v /\
                   (curve_eval (k,l) h P f = ring_0 k \/
                    ~(ring_inv k (curve_eval (k,l) h P f) IN v)))) /\
     pw IN ring_carrier k /\ ~(pw = ring_0 k) /\ h pw IN n0 /\
     x IN n0 /\ y IN n0 /\ u IN n0 /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     ~(u = ring_0 l) /\ ring_inv l u IN n0 /\
     ring_mul l x y = ring_mul l (ring_pow l (h pw) e0) u
     ==> !P. P IN S
             ==> curve_ord l P (ring_sub l y (h (curve_eval (k,l) h P y))) =
                 &1`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let eq1 = MATCH_MP CURVE_NODE_ENGINE_ZERO_COUNT_EQ_1 th
    and ord = MATCH_MP CURVE_NODE_ENGINE_ORD_YSUB_NONZERO_IFF (CONJUNCT2 th)
    and adm = MATCH_MP CURVE_NODE_ENGINE_EVAL_Y_ADMISSIBLE (CONJUNCT2 th) in
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(SPEC `P:B->bool` adm) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `c = curve_eval (k,l) (h:A->B) P y` THEN DISCH_TAC THEN
    MP_TAC(SPEC `c:A` eq1) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:A`; `P:B->bool`] ord) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= isum ({P | P IN (S:(B->bool)->bool) /\
         ~(curve_ord l P (ring_sub l y ((h:A->B) c)) = &0)} DELETE (P:B->bool))
           (\P. curve_ord l P (ring_sub l y ((h:A->B) c)))`
    MP_TAC THENL
     [MATCH_MP_TAC ISUM_POS_LE THEN REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
      X_GEN_TAC `R:B->bool` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`c:A`; `R:B->bool`] ord) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(\P. curve_ord l P (ring_sub l y ((h:A->B) c)))`;
      `{P | P IN (S:(B->bool)->bool) /\
         ~(curve_ord l P (ring_sub l y ((h:A->B) c)) = &0)}`;
           `P:B->bool`] ISUM_DELETE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(INT_ARITH
     `!x:int. ~(x = &0) /\ &0 <= x ==> &0 <= &1 - x ==> x = &1`) THEN
    ASM_REWRITE_TAC[]));;

(* For k algebraically closed, every admissible c is the value of y at a      *)
(* place of S.                                                                *)
let CURVE_NODE_ENGINE_EXISTS_EVAL_EQ = prove
 (`!k l (h:A->B) (v:A->bool) (fb1:C ring) (s1:A->C) (w1:B->bool) (r1:B->C)
    (fb2:D ring) (s2:A->D) (w2:B->bool) (r2:B->D) (x1:C->bool) (x2:D->bool)
    (S:(B->bool)->bool) (nn:B->bool) (n0:B->bool) (pw:A) (x:B) (y:B) (u:B)
    (e0:num).
     algebraically_closed_field k /\
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
     regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
     curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
     curve_place (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 /\
     (!P. P IN S ==> curve_place_degree (k,l) h P = 1) /\
     (!f. f IN nn <=> f IN w1 /\ f IN w2 /\ !P. P IN S ==> f IN P) /\
     (!f P. f IN nn /\ P IN S ==> curve_eval (k,l) h P f IN v) /\
     (!f. f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
          ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
              isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)) /\
     n0 subring_of l /\ n0 SUBSET nn /\
     (!P. P IN S <=>
          curve_place (k,l) h P /\ (!f. f IN n0 ==> f IN P) /\
          (!f. f IN n0 /\ (f = ring_0 l \/ ~(ring_inv l f IN n0))
               ==> curve_eval (k,l) h P f IN v /\
                   (curve_eval (k,l) h P f = ring_0 k \/
                    ~(ring_inv k (curve_eval (k,l) h P f) IN v)))) /\
     pw IN ring_carrier k /\ ~(pw = ring_0 k) /\ h pw IN n0 /\
     x IN n0 /\ y IN n0 /\ u IN n0 /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     ~(u = ring_0 l) /\ ring_inv l u IN n0 /\
     ring_mul l x y = ring_mul l (ring_pow l (h pw) e0) u
     ==> !c. c IN v /\
             ~(c = ring_0 k) /\
             ~(ring_inv k c IN v) /\
             (?m. m IN v /\ (m = ring_0 k \/ ~(ring_inv k m IN v)) /\
                  ring_pow k pw e0 = ring_mul k c m)
             ==> ?P. P IN S /\ curve_eval (k,l) h P y = c`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let eq1 = MATCH_MP CURVE_NODE_ENGINE_ZERO_COUNT_EQ_1 th
    and ord = MATCH_MP CURVE_NODE_ENGINE_ORD_YSUB_NONZERO_IFF (CONJUNCT2 th) in
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(SPEC `c:A` eq1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC(INT_ARITH `!x:int. x = &0 ==> ~(x = &1)`) THEN
    MATCH_MP_TAC ISUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:A`; `P:B->bool`] ord) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]));;
