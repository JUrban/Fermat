(* ========================================================================= *)
(* Theorems on evaluations, valuation subrings, residue fields,              *)
(* approximation and the values of divisors, with no new constant:           *)
(* membership from a polynomial relation with a unit leading coefficient,    *)
(* values along a map of places, finitely many poles or prescribed values;   *)
(* places over a valuation subring of a subfield and dominating a local      *)
(* subring, finite residue fields over a restriction, restriction along a    *)
(* twisted power map; integral elements with prescribed orders; and the      *)
(* values of divisors under pushforward and pullback.                        *)
(*                                                                           *)
(* Evaluations: a root of a polynomial whose leading coefficient is a unit   *)
(* at v lies in v (INTEGRAL_ELEMENT_LEADING_MULTIPLE,                        *)
(* VALUATION_SUBRING_INTEGRAL_ELEMENT, CURVE_EVAL_POLY_EXTEND); j carries    *)
(* maximal ideals into maximal ideals (CURVE_PLACE_LIES_OVER_IDEAL), and     *)
(* values are unique (CURVE_EVAL_UNIQUE); poles and prescribed values lie in *)
(* finitely many divisor supports. Valuation subrings:                       *)
(* VALUATION_SUBRING_EXTENSION and Chevalley's VALUATION_SUBRING_DOMINATES   *)
(* give the places, curve places by CURVE_PLACE_FUNCTION_FIELD; the residue  *)
(* extension is finite by CURVE_INERTIA_DEGREE_FINITE (curverestrict.ml's    *)
(* CURVE_INERTIA_DEGREE_POS states the same as 0 < residue_degree); x^p lies *)
(* in a valuation ring only with x. Approximation: strong approximation away *)
(* from a pole of x (CURVE_STRONG_APPROXIMATION) gives an element integral   *)
(* over k[x] (CURVE_INTEGRAL_ADJOIN_OF_PLACES); in a fibre, weak             *)
(* approximation and PRIMITIVE_ELEMENT_TWO_GENERATORS give a primitive       *)
(* uniformizer, integral over the restriction                                *)
(* (CURVE_INTEGRAL_CLOSURE_OF_ORD_GEN). Divisors: both value identities      *)
(* reduce to single places by CURVE_DIVISOR_EVAL_TRANSFER, an induction over *)
(* the free group on the support; at a place they are                        *)
(* CURVE_DIVISOR_PUSHFORWARD_RATIONAL with CURVE_EVAL_RESTRICT, and          *)
(* CURVE_EVAL_NORM_FIBRE.                                                    *)
(*                                                                           *)
(* Some hypotheses are kept where the proofs do not need them.               *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 21 theorems of this file are kept.  *)

needs "FLT/curvemaps.ml";;

(* ------------------------------------------------------------------------- *)
(* Places over a valuation subring and dominating a local subring            *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_OVER_VALUATION_SUBRING = prove
 (`!k l l' (h:A->B) (j:B->C) x w.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        algebraic_extension (l,l') j /\ x IN ring_carrier l' /\
        finite_extension
         (subfield_generated l' (x INSERT IMAGE (j o h) (ring_carrier k)),l')
             I /\
        valuation_subring l w /\ ~(w = ring_carrier l) /\
        (!c. c IN ring_carrier k ==> h c IN w)
        ==> ?w'. curve_place (k,l') (j o h)
            w' /\ {y | y IN ring_carrier l /\ j y IN w'} = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `w:B->bool`;
                 `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`]
    VALUATION_SUBRING_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':C->bool` (X_CHOOSE_THEN `n:C->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
  EXISTS_TAC `w':C->bool` THEN
  SUBGOAL_THEN `field_extension (k,l') ((j:B->C) o (h:A->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN ring_carrier l ==> (j:B->C) y IN ring_carrier l'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w':C->bool`; `x:C`] CURVE_PLACE_FUNCTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:A->B) c IN w` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `~(w:B->bool = ring_carrier l)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
      ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `w':C->bool`)) (concl th))) THEN
      ASM_SIMP_TAC[]];
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `y:B` THEN
    ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN ASM_SIMP_TAC[] THEN
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Orders of sums and memberships at a place                                 *)
(* ------------------------------------------------------------------------- *)

(* ord(a + b) = ord a when b is 0 or of larger order than a                  *)
let CURVE_ORD_ADD_SMALL = prove
 (`!k l (h:A->B) w a b.
        curve_place (k,l) h w /\
        a IN ring_carrier l /\ ~(a = ring_0 l) /\ b IN ring_carrier l /\
        (b = ring_0 l \/ curve_ord l w a < curve_ord l w b)
        ==> curve_ord l w (ring_add l a b) = curve_ord l w a`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `b:B = ring_0 l` THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `a:B`; `b:B`]
    CURVE_ORD_ADD_STRICT) THEN
  ASM_REWRITE_TAC[]);;

(* ord f = ord a when a - f is 0 or of larger order than a                   *)
let CURVE_ORD_SUB_CLOSE = prove
 (`!k l (h:A->B) w a f.
        curve_place (k,l) h w /\
        a IN ring_carrier l /\ ~(a = ring_0 l) /\ f IN ring_carrier l /\
        (ring_sub l a f = ring_0 l \/
         curve_ord l w a < curve_ord l w (ring_sub l a f))
        ==> curve_ord l w f = curve_ord l w a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_sub l a f:B`] CURVE_ORD_NEG) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `a:B`;
                 `ring_neg l (ring_sub l a f):B`] CURVE_ORD_ADD_SMALL) THEN
  ASM_SIMP_TAC[RING_NEG; RING_SUB; RING_NEG_EQ_0] THEN
  ASM_SIMP_TAC[RING_RULE
   `ring_add (r:B ring) a (ring_neg r (ring_sub r a f)) = f`]);;

(* f lies in w when b does and b - f is 0 or of order at least -dd >= 0      *)
let CURVE_PLACE_SUB_MEM = prove
 (`!k l (h:A->B) w b f (dd:int).
        curve_place (k,l) h w /\ b IN w /\ f IN ring_carrier l /\ dd <= &0
        ==> (ring_sub l b f = ring_0 l \/
             &0 <= curve_ord l w (ring_sub l b f) + dd)
            ==> f IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(b:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_sub l b f IN (w:B->bool)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN ASSUME_TAC o check (is_disj o concl)) THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_SUB] THEN
      UNDISCH_TAC `&0 <= curve_ord l w (ring_sub l b f:B) + dd` THEN
      UNDISCH_TAC `(dd:int) <= &0` THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `f:B = ring_sub l b (ring_sub l b f)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_RULE `ring_sub (r:B ring) b (ring_sub r b f) = f`];
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An integral uniformizer at p, a unit at the other places of s             *)
(* ------------------------------------------------------------------------- *)

let CURVE_INTEGRAL_UNIFORMIZER_AVOIDING = prove
 (`!k l (h:A->B) x s p.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
            (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
            (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        FINITE s /\ (!q. q IN s ==> curve_place (k,l) h q) /\ p IN s /\
        (!q. q IN s ==> x IN q)
        ==> ?y. integral_element
                 (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
                     y /\
                curve_ord l p y = &1 /\
                !q. q IN s /\ ~(q = p) ==> curve_ord l q y = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_PLACE_POLE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~((x:B) IN v0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v0:B->bool`; `x:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `curve_ord l v0 (x:B) < &0` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v0:B->bool) IN s)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((x:B) IN v0)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p:B->bool = v0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((v0:B->bool) IN s)` THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_OVER_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_GENUS_EXISTS_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `g:int` (X_CHOOSE_THEN `d0:(B->bool)frag`
      STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`; `&1:int`]
    CURVE_ORD_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(u:B) IN p` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `d = mk_frag (\w:B->bool. if w IN s then --(&2) else &0:int)` THEN
  SUBGOAL_THEN
   `!w:B->bool. dest_frag d w = if w IN s then --(&2) else &0:int`
  ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    SUBGOAL_THEN
     `dest_frag (mk_frag (\w:B->bool. if w IN s then --(&2) else &0:int)) =
      (\w. if w IN s then --(&2) else &0)`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(B->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `w:B->bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `d IN group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; frag_support; SUBSET] THEN
    X_GEN_TAC `w:B->bool` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`; `d0:(B->bool)frag`;
    `{w | curve_place (k,l) (h:A->B) w /\ ~(w = v0)}`; `v0:B->bool`;
    `d:(B->bool)frag`;
    `\w:B->bool. if w = p then (u:B) else if w IN s then ring_1 (l:B ring)
                 else ring_0 (l:B ring)`]
    CURVE_STRONG_APPROXIMATION)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[IN_ELIM_THM];
      GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0; RING_1];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(B->bool)->bool` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `w:B->bool` THEN ASM_CASES_TAC `(w:B->bool) IN s` THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~((w:B->bool) IN s)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ap"))) THEN
  EXISTS_TAC `f:B` THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `x:B`; `f:B`]
      CURVE_INTEGRAL_ADJOIN_OF_PLACES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(w:B->bool = v0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `(x:B) IN w` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "ap" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_PLACE_SUB_MEM) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
        CURVE_PLACE_IMP) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      COND_CASES_TAC THEN INT_ARITH_TAC];
    USE_THEN "ap" (MP_TAC o SPEC `p:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`; `u:B`;
                   `f:B`] CURVE_ORD_SUB_CLOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    MATCH_MP_TAC(TAUT `(b ==> c) ==> (a \/ b ==> a \/ c)`) THEN
    INT_ARITH_TAC;
    X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) q /\ ~(q = v0)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        DISCH_TAC THEN UNDISCH_TAC `(q:B->bool) IN s` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "ap" (MP_TAC o SPEC `q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`]
      CURVE_ORD_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`;
                   `ring_1 l:B`; `f:B`] CURVE_ORD_SUB_CLOSE) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    MATCH_MP_TAC(TAUT `(b ==> c) ==> (a \/ b ==> a \/ c)`) THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Values of divisors: single places, differences, a transfer principle      *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_EVAL_OF = prove
 (`!k l (h:A->B) x w.
        curve_divisor_eval (k,l) h x (frag_of w) = curve_eval (k,l) h w x`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[FRAG_MODULE
   `frag_of (w:B->bool) = frag_cmul (&1) (frag_of w)`] THEN
  REWRITE_TAC[CURVE_DIVISOR_EVAL_SINGLE; UNIT_GROUP_ZPOW_POW] THEN
  SIMP_TAC[RING_POW_1; CURVE_EVAL_IN_CARRIER]);;

let CURVE_DIVISOR_EVAL_SUB = prove
 (`!k l (h:A->B) x d e.
        field k /\
        (!w. w IN frag_support d ==> ~(curve_eval (k,l) h w x = ring_0 k)) /\
        (!w. w IN frag_support e ==> ~(curve_eval (k,l) h w x = ring_0 k))
        ==> curve_divisor_eval (k,l) h x (frag_sub d e) =
            ring_mul k (curve_divisor_eval (k,l) h x d)
             (group_zpow (unit_group k) (curve_divisor_eval (k,l) h x e)
                         (-- &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FRAG_MODULE
   `frag_sub (d:(B->bool)frag) e = frag_add d (frag_cmul (-- &1) e)`] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CURVE_DIVISOR_EVAL_ADD o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[FRAG_SUPPORT_CMUL; SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_EVAL_CMUL]);;

(* Two evaluations composed with additive maps q1, q2 of divisor groups      *)
(* agree on the free group over s when they agree at each frag_of a and all  *)
(* values on the supports are nonzero.                                       *)
let CURVE_DIVISOR_EVAL_TRANSFER = prove
 (`!k l1 l2 (h1:A->B) (h2:A->C) x1 x2
    (q1:D frag->(B->bool)frag) (q2:D frag->(C->bool)frag) s.
        field k /\
        q1 frag_0 = frag_0 /\ q2 frag_0 = frag_0 /\
        (!a b. q1 (frag_sub a b) = frag_sub (q1 a) (q1 b)) /\
        (!a b. q2 (frag_sub a b) = frag_sub (q2 a) (q2 b)) /\
        (!d w. d IN group_carrier(free_abelian_group s) /\
               w IN frag_support (q1 d)
               ==> ~(curve_eval (k,l1) h1 w x1 = ring_0 k)) /\
        (!d w. d IN group_carrier(free_abelian_group s) /\
               w IN frag_support (q2 d)
               ==> ~(curve_eval (k,l2) h2 w x2 = ring_0 k)) /\
        (!a. a IN s
             ==> curve_divisor_eval (k,l1) h1 x1 (q1 (frag_of a)) =
                 curve_divisor_eval (k,l2) h2 x2 (q2 (frag_of a)))
        ==> !d. d IN group_carrier(free_abelian_group s)
                ==> curve_divisor_eval (k,l1) h1 x1 (q1 d) =
                    curve_divisor_eval (k,l2) h2 x2 (q2 d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_EVAL_0] THEN
  MAP_EVERY X_GEN_TAC [`a:D frag`; `b:D frag`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l1:B ring`; `h1:A->B`; `x1:B`;
                 `(q1:D frag->(B->bool)frag) a`;
                 `(q1:D frag->(B->bool)frag) b`] CURVE_DIVISOR_EVAL_SUB) THEN
  MP_TAC(ISPECL [`k:A ring`; `l2:C ring`; `h2:A->C`; `x2:C`;
                 `(q2:D frag->(C->bool)frag) a`;
                 `(q2:D frag->(C->bool)frag) b`] CURVE_DIVISOR_EVAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The value of a divisor under pushforward                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_EVAL_PUSHFORWARD = prove
 (`!k l l' (h:A->B) (j:B->C) g d.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        algebraic_extension (l,l') j /\
        g IN ring_carrier l /\ ~(g = ring_0 l) /\
        d IN group_carrier(free_abelian_group
                           {w | curve_place (k,l') (j o h) w}) /\
        (!w. w IN frag_support d ==> curve_place_degree (k,l') (j o h) w =
         1) /\
        (!w. w IN frag_support d
             ==> curve_place_degree (k,l) h
                 {y | y IN ring_carrier l /\ j y IN w} = 1) /\
        (!w. w IN frag_support d
             ==> curve_ord l {y | y IN ring_carrier l /\ j y IN w} g = &0)
        ==> curve_divisor_eval (k,l') (j o h) (j g) d =
            curve_divisor_eval (k,l) h g
                (curve_divisor_pushforward (l,l') j d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN frag_support d
        ==> curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
            curve_place (k,l) h {y | y IN ring_carrier l /\ j y IN w} /\
            curve_eval (k,l') (j o h) w (j g) =
            curve_eval (k,l) h {y | y IN ring_carrier l /\ j y IN w} g /\
            ~(curve_eval (k,l) h {y | y IN ring_carrier l /\ j y IN w} g =
              ring_0 k)`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l') ((j:B->C) o (h:A->B)) w` ASSUME_TAC
    THENL
     [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `d:(C->bool)frag`; `w:C->bool`]
        CURVE_DIVISOR_SUPPORT_PLACE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_place (k,l) (h:A->B) {y | y IN ring_carrier l /\ (j:B->C) y IN w}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':C ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:B) IN {y | y IN ring_carrier l /\ (j:B->C) y IN w}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[INT_LE_REFL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_EVAL_RESTRICT THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      MATCH_MP_TAC CURVE_EVAL_NONZERO THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l':C ring`; `l:B ring`; `(j:B->C) o (h:A->B)`; `h:A->B`;
    `(j:B->C) g`; `g:B`; `\e:(C->bool)frag. e`;
    `curve_divisor_pushforward (l,l') (j:B->C)`;
    `frag_support (d:(C->bool)frag)`] CURVE_DIVISOR_EVAL_TRANSFER) THEN
  REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_LINEAR] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
      MAP_EVERY X_GEN_TAC [`d':(C->bool)frag`; `w:C->bool`] THEN
      STRIP_TAC THEN
      USE_THEN "key" (MP_TAC o SPEC `w:C->bool`) THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`d':(C->bool)frag`; `w:B->bool`] THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `d':(C->bool)frag`]
        CURVE_DIVISOR_PUSHFORWARD_SUPPORT) THEN
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w0:C->bool` STRIP_ASSUME_TAC) THEN
      USE_THEN "key" (MP_TAC o SPEC `w0:C->bool`) THEN ASM_SIMP_TAC[];
      X_GEN_TAC `a:C->bool` THEN
      DISCH_THEN(fun ath -> ASSUME_TAC ath THEN
        USE_THEN "key" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th ath))) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                     `j:B->C`; `a:C->bool`]
        CURVE_DIVISOR_PUSHFORWARD_RATIONAL) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[CURVE_DIVISOR_EVAL_OF]];
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The value of a divisor under pullback                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_EVAL_PULLBACK = prove
 (`!k l l' (h:A->B) (j:B->C) f d.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        curve_has_principal_divisors (k,l') (j o h) /\
        f IN ring_carrier l' /\ ~(f = ring_0 l') /\
        d IN group_carrier(free_abelian_group {v | curve_place (k,l) h v}) /\
        (!v. v IN frag_support d ==> curve_place_degree (k,l) h v = 1) /\
        (!v w. v IN frag_support d /\ curve_place (k,l') (j o h) w /\
               {y | y IN ring_carrier l /\ j y IN w} = v
               ==> curve_place_degree (k,l') (j o h) w = 1) /\
        (!v w. v IN frag_support d /\ curve_place (k,l') (j o h) w /\
               {y | y IN ring_carrier l /\ j y IN w} = v
               ==> curve_ord l' w f = &0)
        ==> curve_divisor_eval (k,l') (j o h) f
             (curve_divisor_pullback (k,l,l') h j d) =
            curve_divisor_eval (k,l) h (algebra_norm (l,l') j f) d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k,l') ((j:B->C) o (h:A->B))` ASSUME_TAC
  THENL [ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN frag_support d ==> curve_place (k,l) (h:A->B) v`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `d:(B->bool)frag`; `v:B->bool`]
      CURVE_DIVISOR_SUPPORT_PLACE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v w. v IN frag_support d
          ==> ((!z. z IN ring_carrier l ==> ((j:B->C) z IN w <=> z IN v)) <=>
               {y | y IN ring_carrier l /\ j y IN w} = v)`
  (LABEL_TAC "fib") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(v:B->bool) SUBSET ring_carrier l` MP_TAC THENL
     [ASM_SMT_TAC[CURVE_PLACE_IMP];
      REWRITE_TAC[SUBSET; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v w. v IN frag_support d /\
          curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
          {y | y IN ring_carrier l /\ j y IN w} = v
          ==> ~(curve_eval (k,l') (j o h) w f = ring_0 k)`
  (LABEL_TAC "nz") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `f:C`] CURVE_EVAL_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN frag_support d
        ==> curve_eval (k,l) h v (algebra_norm (l,l') j f) =
            ring_product k
             {w | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
                  !z. z IN ring_carrier l ==> (j z IN w <=> z IN v)}
             (\w. ring_pow k (curve_eval (k,l') (j o h) w f)
                   (ramification_index
                     (subring_generated l v,subring_generated l' w) j
                     {u | u IN w /\
                          (u = ring_0 l' \/ ~(ring_inv l' u IN w))})) /\
            ~(curve_eval (k,l) h v (algebra_norm (l,l') j f) = ring_0 k)`
  (LABEL_TAC "norm") THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_EVAL_NORM_FIBRE THEN ASM_SIMP_TAC[] THEN
      CONJ_TAC THEN X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
      ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   CURVE_PLACE_RESTRICT_FIBER_FINITE; FIELD_POW_EQ_0;
                   CURVE_EVAL_IN_CARRIER] THEN
      REWRITE_TAC[NOT_EXISTS_THM; IN_ELIM_THM] THEN
      X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l':C ring`; `l:B ring`; `(j:B->C) o (h:A->B)`; `h:A->B`;
    `f:C`; `algebra_norm (l,l') (j:B->C) f`;
    `curve_divisor_pullback (k,l,l') (h:A->B) (j:B->C)`;
    `\e:(B->bool)frag. e`;
    `frag_support (d:(B->bool)frag)`] CURVE_DIVISOR_EVAL_TRANSFER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`]
    CURVE_DIVISOR_PULLBACK_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`d':(B->bool)frag`; `w:C->bool`] THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                     `j:B->C`; `d':(B->bool)frag`]
        CURVE_DIVISOR_PULLBACK_SUPPORT) THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `w:C->bool`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN USE_THEN "nz" MATCH_MP_TAC THEN
      EXISTS_TAC `{y | y IN ring_carrier l /\ (j:B->C) y IN w}` THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`d':(B->bool)frag`; `w:B->bool`] THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(w:B->bool) IN frag_support d`
       (fun th -> USE_THEN "norm" (fun th' ->
          ACCEPT_TAC(CONJUNCT2(MATCH_MP th' th)))) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `a:B->bool` THEN REWRITE_TAC[CURVE_DIVISOR_EVAL_OF] THEN
      DISCH_THEN(fun ath -> ASSUME_TAC ath THEN
        USE_THEN "norm" (fun th ->
          REWRITE_TAC[CONJUNCT1(MATCH_MP th ath)]) THEN
        USE_THEN "fib" (fun th ->
          REWRITE_TAC[MATCH_MP (SPEC `a:B->bool` th) ath])) THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `f:C`;
                     `curve_divisor_pullback (k,l,l') (h:A->B) (j:B->C)
                       (frag_of a)`;
                     `{w | curve_place (k,l') ((j:B->C) o (h:A->B)) w /\
                           {y | y IN ring_carrier l /\ j y IN w} = a}`]
        CURVE_DIVISOR_EVAL_SUPERSET) THEN
      ANTS_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                       `j:B->C`; `frag_of (a:B->bool)`]
          CURVE_DIVISOR_PULLBACK_SUPPORT) THEN
        ASM_REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `w:C->bool` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK; DEST_FRAG_OF; INT_MUL_RID;
                   UNIT_GROUP_ZPOW_POW]];
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET_REFL]]);;
