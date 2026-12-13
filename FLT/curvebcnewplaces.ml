(* ========================================================================= *)
(* The new places of a constant field extension l' = k'(l) of a curve l over *)
(* an algebraically closed k, with k' algebraically closed: an element       *)
(* integral at every new place lies in the k'-span of l, L'(lp_* d) lies in  *)
(* the k'-span of L(d), and the dimensions agree. A new place of l' is a     *)
(* place w whose restriction {y | j y IN w} is no place of l; then j(l) lies *)
(* inside w.                                                                 *)
(*                                                                           *)
(* New places of k'(t) (RATFUNC_NEW_PLACES_INTEGRAL_SPAN): the place of      *)
(* k'(t) at t = c contains k(t) exactly when c is not in k, and an element   *)
(* integral at all of these has a denominator with roots in k, so it lies in *)
(* the k'-span of k(t). The places come from the ratfunc places of the       *)
(* fraction field of k'[X] along RATFUNC_SUBFIELD_ISOMORPHISM, and the span  *)
(* is built by induction on the degree of the denominator                    *)
(* (RATFUNC_NEW_PLACES_SPAN_INDUCT).                                         *)
(*                                                                           *)
(* Elements integral at the new places (CURVE_BASE_CHANGE_NEW_INTEGRAL_      *)
(* SPAN): with t separating and y primitive, the powers of j y form a basis  *)
(* of l' over k'(j t) (CURVE_BASE_CHANGE_FREE_BASIS_IMAGE); at a place u of  *)
(* k'(j t) containing k(j t), every place of l' over u is new, so the traces *)
(* of z times the basis are integral (CURVE_TRACE_INTEGRAL), and the         *)
(* discriminant, the image of that of l over k(t), is a unit there: the      *)
(* coordinates of z are integral at u (CURVE_BASE_CHANGE_COORD_IN_PLACE,     *)
(* BASIS_DISCRIMINANT_TIMES_COORD) and lie in the k'-span of k(j t).         *)
(*                                                                           *)
(* L-spaces: an element of L'(lp_* d) is integral at the new places, hence   *)
(* in the k'-span of j(l), and its coefficients over a k-independent family  *)
(* lie in L(d) (CURVE_BASE_CHANGE_LSPACE_COEFFS of curvebcalgclosed.ml). A   *)
(* k-basis of L(d) maps into L'(lp_* d) and stays independent (linear        *)
(* disjointness), so ell'(lp_* d) = ell(d). Independent families are indexed *)
(* by num (RING_INDEPENDENT_ENUM_EXTEND), as the linear disjointness         *)
(* theorems quantify over the whole index type.                              *)
(*                                                                           *)
(* The fields k, l, k', l' come with homomorphisms h, h', i, j and j(h c) =  *)
(* h'(i c); the k'-span of an image is the set of finite sums of h'(c x) j(g *)
(* x) indexed by num; ell D is module_dimension k of submodule_generated k   *)
(* (algebra_module (k,l) h) (curve_lspace (k,l) h d); the lifted divisor     *)
(* lp_* d is frag_extend (\v. frag_of (lp v)) d. Some hypotheses are kept    *)
(* where the proofs do not need them.                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 29 theorems of this file are kept.  *)

needs "FLT/curvebcalgclosed.ml";;
needs "FLT/curvepoles.ml";;
needs "FLT/curvetrace.ml";;

(* ------------------------------------------------------------------------- *)
(* New places of k'(t)                                                       *)
(* ------------------------------------------------------------------------- *)

(* At the place of k(X) at X = c, a nonzero polynomial p has order >= 0,     *)
(* and order >= 1 exactly when p(c) = 0                                      *)
let RATFUNC_PLACE_POINT_POLY_ORD = prove
 (`!(k:A ring) c p.
        field k /\ c IN ring_carrier k /\
        p IN ring_carrier(poly_ring k (:1)) /\
        ~(p = ring_0(poly_ring k (:1)))
        ==> &0 <= curve_ord (fraction_ring(poly_ring k (:1)))
                   (ratfunc_place k
                     (ring_sub (poly_ring k (:1)) (poly_var k one)
                               (poly_const k c)))
                   (ring_fractionate (poly_ring k (:1))
                      {y | ring_regular (poly_ring k (:1)) y} p) /\
            (poly_eval k p c = ring_0 k <=>
             &1 <= curve_ord (fraction_ring(poly_ring k (:1)))
                    (ratfunc_place k
                      (ring_sub (poly_ring k (:1)) (poly_var k one)
                                (poly_const k c)))
                    (ring_fractionate (poly_ring k (:1))
                       {y | ring_regular (poly_ring k (:1)) y} p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`] RATFUNC_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k c):
     (1->num)->A`] CURVE_PLACE_RATFUNC_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k c):
     (1->num)->A`; `p:(1->num)->A`] RATFUNC_POLY_IN_RATFUNC_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_ORD_NONNEG]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `p:(1->num)->A`]
    RATFUNC_EVAL_POINT_POLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CURVE_EVAL_EQ_0 THEN
  ASM_SIMP_TAC[RATFUNC_PLACE_POINT_DEGREE; RATFUNC_FRACTIONATE_POLY]);;

(* For c in k' outside i(k), a place u of f1 = k'(t) at t = c (from the      *)
(* place of k'(X) at X - c along k'(X) = f1): u contains f0 = k(t), and      *)
(* an r in u with r Q(t) = P(t) and Q(c) = 0 forces P(c) = 0                 *)
let RATFUNC_SUBFIELD_NEW_PLACE = prove
 (`!k k' l (i:A->C) (h:C->D) t f0 f1 c.
        algebraically_closed_field k /\ field_extension (k,k') i /\
        field_extension (k',l) h /\ transcendental_over (k',l) h t /\
        f0 = subfield_generated l (t INSERT IMAGE (h o i) (ring_carrier k)) /\
        f1 = subfield_generated l (t INSERT IMAGE h (ring_carrier k')) /\
        c IN ring_carrier k' /\ ~(c IN IMAGE i (ring_carrier k))
        ==> ?u. curve_place (k',f1) h u /\
                (!y. y IN ring_carrier f0 ==> y IN u) /\
                (!r P Q.
                   r IN u /\ P IN ring_carrier(poly_ring k' (:1)) /\
                   Q IN ring_carrier(poly_ring k' (:1)) /\
                   poly_eval k' Q c = ring_0 k' /\
                   ring_mul l r (poly_extend (k',l) h (\v. t) Q) =
                   poly_extend (k',l) h (\v. t) P
                   ==> poly_eval k' P c = ring_0 k')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check (fun th -> is_eq(concl th) && is_var(lhs(concl th))))) THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (k':C ring) /\ field (l:D ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,k') (i:A->C) /\ ring_homomorphism (k',l) (h:C->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:D) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier(poly_ring k (:1)) /\
        poly_extend (k,k') (i:A->C) (\v. c) q = ring_0 k'
        ==> q = poly_0 k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`; `c:C`]
      TRANSCENDENTAL_OVER_ALGEBRAICALLY_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[TRANSCENDENTAL_POLY_EXTEND_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l:D ring`; `h:C->D`; `t:D`]
    RATFUNC_SUBFIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(((1->num)->C)#((1->num)->C)->bool)->D`
    (CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN MP_TAC th)
      STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':D->(((1->num)->C)#((1->num)->C)->bool)`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `field(f1:D ring) /\ ring_carrier f1 SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "f1" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (fraction_ring(poly_ring (k':C ring) (:1)),l)
     (g:(((1->num)->C)#((1->num)->C)->bool)->D)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`g:(((1->num)->C)#((1->num)->C)->bool)->D`;
                   `fraction_ring(poly_ring (k':C ring) (:1))`; `l:D ring`;
                   `ring_carrier(f1:D ring)`]
      RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN) THEN
    EXPAND_TAC "f1" THEN
    REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k':C ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring k' (:1))
        ==> (g:(((1->num)->C)#((1->num)->C)->bool)->D)
             (ring_fractionate (poly_ring k' (:1))
               {y | ring_regular (poly_ring k' (:1)) y} p) =
            poly_extend (k',l) (h:C->D) (\v. t) p`
  (LABEL_TAC "gev") THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k':C ring`; `l:D ring`; `(:1)`; `h:C->D`;
      `\v:1. (t:D)`;
      `(g:(((1->num)->C)#((1->num)->C)->bool)->D) o
       ring_fractionate (poly_ring k' (:1))
               {y | ring_regular (poly_ring k' (:1)) y}`;
      `p:(1->num)->C`] POLY_EXTEND_UNIQUE) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_UNIV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `fraction_ring(poly_ring (k':C ring) (:1))` THEN
      ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[one] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `c:C`] RATFUNC_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (k',fraction_ring(poly_ring (k':C ring) (:1)))
     (ring_fractionate (poly_ring k' (:1))
        {y | ring_regular (poly_ring k' (:1)) y} o poly_const k')
     (ratfunc_place k'
       (ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' c)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RATFUNC_PLACE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `fraction_ring(poly_ring (k':C ring) (:1))`;
    `f1:D ring`;
    `ring_fractionate (poly_ring k' (:1))
        {y | ring_regular (poly_ring k' (:1)) y} o poly_const (k':C ring)`;
    `g:(((1->num)->C)#((1->num)->C)->bool)->D`;
    `ratfunc_place (k':C ring)
       (ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' c))`]
    CURVE_PLACE_RESTRICT_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:D->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
  EXISTS_TAC `u:D->bool` THEN
  SUBGOAL_THEN `curve_place (k',f1) (h:C->D) u` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `f1:D ring`;
      `(g:(((1->num)->C)#((1->num)->C)->bool)->D) o
       ring_fractionate (poly_ring k' (:1))
        {y | ring_regular (poly_ring k' (:1)) y} o poly_const (k':C ring)`;
      `h:C->D`] CURVE_PLACE_CONG) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!Y. Y IN ring_carrier(fraction_ring(poly_ring (k':C ring) (:1)))
        ==> ((g:(((1->num)->C)#((1->num)->C)->bool)->D) Y IN u <=>
             Y IN ratfunc_place k'
              (ring_sub (poly_ring k' (:1)) (poly_var k' one)
                        (poly_const k' c)))`
  (LABEL_TAC "key") THENL
   [REMOVE_THEN "eq" (MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:D` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:D ring`; `(h:C->D) o (i:A->C)`; `t:D`;
                   `{y:D}`] SIMPLE_TRANSCENDENTAL_DENOMINATOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET] THEN
      ASM_SMT_TAC[FIELD_EXTENSION_TRANS];
      ALL_TAC] THEN
    REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q0:(1->num)->A`
     (X_CHOOSE_THEN `P0:D->(1->num)->A` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `y:D`)) THEN
    SUBGOAL_THEN
     `(i:A->C) o (Q0:(1->num)->A) IN ring_carrier(poly_ring k' (:1)) /\
      (i:A->C) o (P0:D->(1->num)->A) y IN ring_carrier(poly_ring k' (:1))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l:D ring`; `i:A->C`; `h:C->D`;
                   `\v:1. (t:D)`; `Q0:(1->num)->A`]
      POLY_EXTEND_COMPOSE_COEFFS) THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l:D ring`; `i:A->C`; `h:C->D`;
                   `\v:1. (t:D)`; `(P0:D->(1->num)->A) y`]
      POLY_EXTEND_COMPOSE_COEFFS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN
     `~(poly_eval k' ((i:A->C) o (Q0:(1->num)->A)) c = ring_0 k')`
    ASSUME_TAC THENL
     [REWRITE_TAC[poly_eval] THEN
      MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`; `\v:1. (c:C)`;
                     `Q0:(1->num)->A`] POLY_EXTEND_EVALUATE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
      SUBGOAL_THEN `(Q0:(1->num)->A) = poly_0 (k:A ring)` SUBST_ALL_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC
       `~(poly_extend (k,l) ((h:C->D) o (i:A->C)) (\v:1. t) (poly_0 k) =
          ring_0 l)` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:D ring`; `(:1)`; `(h:C->D) o (i:A->C)`;
                     `\v:1. (t:D)`] RING_HOMOMORPHISM_POLY_EXTEND) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      REWRITE_TAC[POLY_RING_CLAUSES];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rand(lhs(concl th)) = `Q0:(1->num)->A`)) THEN
    SUBGOAL_THEN
     `~((i:A->C) o (Q0:(1->num)->A) = ring_0(poly_ring k' (:1)))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC
       `~(poly_eval k' ((i:A->C) o (Q0:(1->num)->A)) c = ring_0 k')` THEN
      ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_EVAL_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `c:C`; `(i:A->C) o (Q0:(1->num)->A)`]
      RATFUNC_PLACE_POINT_POLY_ORD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `(i:A->C) o (Q0:(1->num)->A)`]
      RATFUNC_FRACTIONATE_POLY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `(i:A->C) o (P0:D->(1->num)->A) y`]
      RATFUNC_FRACTIONATE_POLY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_iff(concl th))) THEN
    SUBGOAL_THEN
     `ring_div l (poly_extend (k',l) (h:C->D) (\v. t)
                   ((i:A->C) o (P0:D->(1->num)->A) y))
                 (poly_extend (k',l) h (\v. t) (i o (Q0:(1->num)->A))) =
      (g:(((1->num)->C)#((1->num)->C)->bool)->D)
       (ring_div (fraction_ring(poly_ring k' (:1)))
         (ring_fractionate (poly_ring k' (:1))
            {y | ring_regular (poly_ring k' (:1)) y} (i o P0 y))
         (ring_fractionate (poly_ring k' (:1))
            {y | ring_regular (poly_ring k' (:1)) y} (i o Q0)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`fraction_ring(poly_ring (k':C ring) (:1))`; `l:D ring`;
        `g:(((1->num)->C)#((1->num)->C)->bool)->D`]
        FIELD_HOMOMORPHISM_DIV) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_div (fraction_ring(poly_ring k' (:1)))
         (ring_fractionate (poly_ring k' (:1))
            {y | ring_regular (poly_ring k' (:1)) y}
            ((i:A->C) o (P0:D->(1->num)->A) y))
         (ring_fractionate (poly_ring k' (:1))
            {y | ring_regular (poly_ring k' (:1)) y} (i o (Q0:(1->num)->A)))
      IN ring_carrier(fraction_ring(poly_ring k' (:1)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "key" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    REWRITE_TAC[ring_div] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[CURVE_PLACE_IMP];
      MATCH_MP_TAC RATFUNC_POLY_IN_RATFUNC_PLACE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(ISPECL [`k':C ring`;
        `fraction_ring(poly_ring (k':C ring) (:1))`;
        `ring_fractionate (poly_ring k' (:1))
          {y | ring_regular (poly_ring k' (:1)) y} o poly_const (k':C ring)`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_INV] THEN
      MP_TAC(ISPECL [`k':C ring`; `fraction_ring(poly_ring (k':C ring) (:1))`;
        `ring_fractionate (poly_ring k' (:1))
          {y | ring_regular (poly_ring k' (:1)) y} o poly_const (k':C ring)`;
        `ratfunc_place (k':C ring)
          (ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' c))`;
        `ring_fractionate (poly_ring k' (:1))
            {y | ring_regular (poly_ring k' (:1)) y}
            ((i:A->C) o (Q0:(1->num)->A))`] CURVE_ORD_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(INT_ARITH
       `!x:int. &0 <= x /\ ~(&1 <= x) ==> &0 <= --x`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:D`; `P:(1->num)->C`; `Q:(1->num)->C`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(r:D) IN ring_carrier f1` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g':D->(((1->num)->C)#((1->num)->C)->bool)) r IN
    ring_carrier(fraction_ring(poly_ring (k':C ring) (:1))) /\
    (g:(((1->num)->C)#((1->num)->C)->bool)->D) (g' r) = r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `R = (g':D->(((1->num)->C)#((1->num)->C)->bool)) r` THEN
  SUBGOAL_THEN
   `R IN ratfunc_place (k':C ring)
          (ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' c))`
  ASSUME_TAC THENL
   [USE_THEN "key" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `R IN ring_carrier(fraction_ring(poly_ring (k':C ring) (:1)))`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(P = ring_0(poly_ring (k':C ring) (:1)))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(poly_eval k' P (c:C) = ring_0 k')` THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_EVAL_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `P:(1->num)->C`] RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `Q:(1->num)->C`] RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fq0")) THEN
  SUBGOAL_THEN
   `ring_mul (fraction_ring(poly_ring k' (:1))) R
     (ring_fractionate (poly_ring k' (:1))
        {y | ring_regular (poly_ring k' (:1)) y} Q) =
    ring_fractionate (poly_ring (k':C ring) (:1))
        {y | ring_regular (poly_ring k' (:1)) y} P`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(g:(((1->num)->C)#((1->num)->C)->bool)->D)
       (ring_mul (fraction_ring(poly_ring k' (:1))) R
         (ring_fractionate (poly_ring k' (:1))
           {y | ring_regular (poly_ring k' (:1)) y} Q)) =
      g (ring_fractionate (poly_ring (k':C ring) (:1))
           {y | ring_regular (poly_ring k' (:1)) y} P)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`fraction_ring(poly_ring (k':C ring) (:1))`; `l:D ring`;
        `g:(((1->num)->C)#((1->num)->C)->bool)->D`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
      DISCH_THEN(MP_TAC o AP_TERM
        `g':D->(((1->num)->C)#((1->num)->C)->bool)`) THEN
      ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(R = ring_0(fraction_ring(poly_ring (k':C ring) (:1)))) /\
    ~(ring_fractionate (poly_ring k' (:1))
        {y | ring_regular (poly_ring k' (:1)) y} Q =
      ring_0(fraction_ring(poly_ring (k':C ring) (:1))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_fractionate (poly_ring k' (:1))
         {y | ring_regular (poly_ring k' (:1)) y} P =
        ring_0(fraction_ring(poly_ring (k':C ring) (:1))))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      is_comb(rator(lhs(concl th))) &&
      rator(rator(lhs(concl th))) =
        `ring_mul (fraction_ring(poly_ring (k':C ring) (:1)))`)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Q = ring_0(poly_ring (k':C ring) (:1)))` ASSUME_TAC THENL
   [REMOVE_THEN "fq0" (fun th -> ASM_SMT_TAC[th]); ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `c:C`; `P:(1->num)->C`]
    RATFUNC_PLACE_POINT_POLY_ORD) THEN
  MP_TAC(ISPECL [`k':C ring`; `c:C`; `Q:(1->num)->C`]
    RATFUNC_PLACE_POINT_POLY_ORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `fraction_ring(poly_ring (k':C ring) (:1))`;
      `ring_fractionate (poly_ring k' (:1))
        {y | ring_regular (poly_ring k' (:1)) y} o poly_const (k':C ring)`;
      `ratfunc_place (k':C ring)
        (ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' c))`;
      `R:((1->num)->C)#((1->num)->C)->bool`;
      `ring_fractionate (poly_ring k' (:1))
          {y | ring_regular (poly_ring k' (:1)) y} (Q:(1->num)->C)`]
    CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `fraction_ring(poly_ring (k':C ring) (:1))`;
      `ring_fractionate (poly_ring k' (:1))
        {y | ring_regular (poly_ring k' (:1)) y} o poly_const (k':C ring)`;
      `ratfunc_place (k':C ring)
        (ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' c))`;
      `R:((1->num)->C)#((1->num)->C)->bool`] CURVE_PLACE_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (INT_ARITH
   `!a b c:int. a = b + c ==> &0 <= b ==> &1 <= c ==> &1 <= a`) o
   check (is_eq o concl)) THEN
  ASM_REWRITE_TAC[]);;

(* Induction on the degree of a denominator Q of r, r Q(t) = P(t): split     *)
(* off a root a of Q; for a in i(k) divide by t - a, which lies in f0,       *)
(* and otherwise P(a) = 0 by the new place at t = a, so X - a cancels        *)
let RATFUNC_NEW_PLACES_SPAN_INDUCT = prove
 (`!k k' l (i:A->C) (h:C->D) t f0 f1.
        algebraically_closed_field k /\ algebraically_closed_field k' /\
        field_extension (k,k') i /\ field_extension (k',l) h /\
        transcendental_over (k',l) h t /\
        f0 = subfield_generated l (t INSERT IMAGE (h o i) (ring_carrier k)) /\
        f1 = subfield_generated l (t INSERT IMAGE h (ring_carrier k'))
        ==> !n r P Q.
              P IN ring_carrier(poly_ring k' (:1)) /\
              Q IN ring_carrier(poly_ring k' (:1)) /\ poly_deg k' Q = n /\
              ~(poly_extend (k',l) h (\v. t) Q = ring_0 l) /\
              r IN ring_carrier l /\
              ring_mul l r (poly_extend (k',l) h (\v. t) Q) =
              poly_extend (k',l) h (\v. t) P /\
              (!u. curve_place (k',f1) h u /\
                   (!y. y IN ring_carrier f0 ==> y IN u)
                   ==> r IN u)
              ==> ?s (c:num->C) (g:num->D).
                    FINITE s /\
                    (!x. x IN s
                         ==> c x IN ring_carrier k' /\
                             g x IN ring_carrier f0) /\
                    r = ring_sum l s (\x. ring_mul l (h(c x)) (g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check (fun th -> is_eq(concl th) && is_var(lhs(concl th))))) THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (k':C ring) /\ field (l:D ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,k') (i:A->C) /\ ring_homomorphism (k',l) (h:C->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:D) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(f0:D ring) /\ ring_carrier f0 SUBSET ring_carrier l /\
    (t:D) IN ring_carrier f0 /\
    (!a. a IN ring_carrier k ==> (h:C->D)((i:A->C) a) IN ring_carrier f0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "f0" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_INSERT; IN_IMAGE; o_THM] THEN
      ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring k' (:1),l)
     (poly_extend (k',l) (h:C->D) (\v. t))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k'
        ==> ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' a)
            IN ring_carrier(poly_ring k' (:1)) /\
            poly_extend (k',l) (h:C->D) (\v. t)
             (ring_sub (poly_ring k' (:1)) (poly_var k' one)
                       (poly_const k' a)) =
            ring_sub l t (h a)`
  (LABEL_TAC "evx") THENL
   [X_GEN_TAC `a:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `poly_var (k':C ring) one IN ring_carrier(poly_ring k' (:1)) /\
      poly_const (k':C ring) a IN ring_carrier(poly_ring k' (:1))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[POLY_VAR_UNIV; POLY_CONST]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
    ASM_SIMP_TAC[POLY_EXTEND_VAR; POLY_EXTEND_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  MAP_EVERY X_GEN_TAC [`r:D`; `P:(1->num)->C`; `Q:(1->num)->C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "new"))))))) THEN
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `n = 0`)) THEN
    MP_TAC(ISPECL [`k':C ring`; `Q:(1->num)->C`] POLY_DEG_EQ_0) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:C`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN
     `poly_extend (k',l) (h:C->D) (\v:1. t) (poly_const k' q) = h q`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [MATCH_MP_TAC POLY_EXTEND_CONST THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k' ==> (h:C->D) x IN ring_carrier l`
    ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `~(q = ring_0 (k':C ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((h:C->D) q = ring_0 l)` THEN
      MP_TAC(ISPECL [`k':C ring`; `l:D ring`; `h:C->D`]
        RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:C->D)(ring_inv k' q) = ring_inv l (h q)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k':C ring`; `l:D ring`; `h:C->D`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `0..poly_deg k' (P:(1->num)->C)` THEN
    EXISTS_TAC
     `\x. ring_mul k' (coeff x (P:(1->num)->C)) (ring_inv k' (q:C))` THEN
    EXISTS_TAC `\x. ring_pow l (t:D) x` THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN
        ASM_SIMP_TAC[RING_INV; RATFUNC_POLY_COEFF_IN_CARRIER];
        EXPAND_TAC "f0" THEN MATCH_MP_TAC RING_POW_IN_SUBFIELD_GENERATED THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(r:D) = ring_mul l (poly_extend (k',l) (h:C->D) (\v:1. t) P)
                         (h(ring_inv k' q))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `poly_extend (k',l) (h:C->D) (\v:1. t) P`)) THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; FIELD_MUL_RINV; RING_MUL_RID;
                   RING_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l:D ring`; `h:C->D`; `\v:1. (t:D)`;
                   `P:(1->num)->C`] POLY_EXTEND_UNIVARIATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FINITE_NUMSEG; RING_MUL; RING_POW;
                   RATFUNC_POLY_COEFF_IN_CARRIER];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    BETA_TAC THEN
    SUBGOAL_THEN
     `(h:C->D)(ring_mul k' (coeff j P) (ring_inv k' q)) =
      ring_mul l (h(coeff j P)) (ring_inv l (h q))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k':C ring`; `l:D ring`; `h:C->D`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[RING_INV; RATFUNC_POLY_COEFF_IN_CARRIER];
      ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:D ring) (ring_mul r a b) c =
      ring_mul r (ring_mul r a c) b`) THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; RATFUNC_POLY_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `Q:(1->num)->C`]
    ALGEBRAICALLY_CLOSED_FIELD_DECOMPOSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `q1:(1->num)->C`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `Q:(1->num)->C`)) THEN
  SUBGOAL_THEN
   `poly_mul k' (poly_sub k' (poly_var k' one) (poly_const k' a))
             (q1:(1->num)->C) =
    ring_mul (poly_ring k' (:1))
     (ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' a)) q1`
  SUBST_ALL_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  USE_THEN "evx" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
    (ASSUME `(a:C) IN ring_carrier k'`))) THEN
  SUBGOAL_THEN
   `poly_extend (k',l) (h:C->D) (\v:1. t)
     (ring_mul (poly_ring k' (:1))
       (ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' a))
       q1) =
    ring_mul l (ring_sub l t (h a)) (poly_extend (k',l) h (\v. t) q1)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [MP_TAC(ISPECL [`poly_ring (k':C ring) (:1)`; `l:D ring`;
      `poly_extend (k',l) (h:C->D) (\v:1. t)`] RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:C->D) a IN ring_carrier l /\ ring_sub l t (h a) IN ring_carrier l /\
    poly_extend (k',l) h (\v:1. t) q1 IN ring_carrier l /\
    poly_extend (k',l) h (\v:1. t) P IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(h:C->D) a IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (k':C ring) (:1)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub l t ((h:C->D) a) = ring_0 l) /\
    ~(poly_extend (k',l) h (\v:1. t) q1 = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN UNDISCH_TAC
     `~(ring_mul l (ring_sub l t ((h:C->D) a))
          (poly_extend (k',l) h (\v:1. t) q1) = ring_0 l)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg (k':C ring) (q1:(1->num)->C) < n` ASSUME_TAC THENL
   [UNDISCH_TAC `poly_deg (k':C ring) (q1:(1->num)->C) + 1 = n` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `(a:C) IN IMAGE (i:A->C) (ring_carrier k)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `b:A`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) o REWRITE_RULE[IN_IMAGE]) THEN
    SUBGOAL_THEN `ring_carrier (f0:D ring) subring_of l` ASSUME_TAC THENL
     [EXPAND_TAC "f0" THEN REWRITE_TAC[SUBRING_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l t ((h:C->D)((i:A->C) b)) IN ring_carrier f0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv l (ring_sub l t ((h:C->D)((i:A->C) b))) IN ring_carrier f0`
    ASSUME_TAC THENL
     [EXPAND_TAC "f0" THEN MATCH_MP_TAC RING_INV_IN_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "ih"
      (MP_TAC o SPEC `poly_deg (k':C ring) (q1:(1->num)->C)`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_mul l (ring_sub l t ((h:C->D)((i:A->C) b))) r`;
      `P:(1->num)->C`; `q1:(1->num)->C`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
          rand(concl th) = `poly_extend (k',l) (h:C->D) (\v:1. t) P`)) THEN
        MATCH_MP_TAC(RING_RULE
         `ring_mul (r:D ring) (ring_mul r a b) c =
          ring_mul r b (ring_mul r a c)`) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `u:D->bool` THEN STRIP_TAC THEN
        SUBGOAL_THEN `u subring_of (f1:D ring) /\
                      (!c. c IN ring_carrier k' ==> (h:C->D) c IN u)`
        STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
        SUBGOAL_THEN `ring_mul (f1:D ring) = ring_mul l /\
                      ring_sub (f1:D ring) = ring_sub l`
        (CONJUNCTS_THEN (SUBST1_TAC o SYM)) THENL
         [EXPAND_TAC "f1" THEN
          REWRITE_TAC[SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED];
          ALL_TAC] THEN
        MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[] THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_MESON_TAC[FIELD_EXTENSION_CARRIER];
          USE_THEN "new" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `c:num->C`
      (X_CHOOSE_THEN `g:num->D` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "cg") ASSUME_TAC))))) THEN
    EXISTS_TAC `s:num->bool` THEN EXISTS_TAC `c:num->C` THEN
    EXISTS_TAC `\x. ring_mul l ((g:num->D) x)
                     (ring_inv l (ring_sub l t ((h:C->D)((i:A->C) b))))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      USE_THEN "cg" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(x:num) IN s`))) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN s
          ==> (h:C->D)((c:num->C) x) IN ring_carrier l /\
              (g:num->D) x IN ring_carrier l`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      USE_THEN "cg" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(x:num) IN s`))) THEN
      ASM_SMT_TAC[FIELD_EXTENSION_CARRIER; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv l (ring_sub l t ((h:C->D)((i:A->C) b))) IN ring_carrier l`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum l s
       (\x. ring_mul l ((h:C->D)((c:num->C) x))
             (ring_mul l ((g:num->D) x)
               (ring_inv l (ring_sub l t (h((i:A->C) b)))))) =
      ring_sum l s
       (\x. ring_mul l (ring_mul l (h(c x)) (g x))
             (ring_inv l (ring_sub l t (h(i b)))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_RMUL o rand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) =
       `ring_sum l s
         (\x. ring_mul l ((h:C->D)((c:num->C) x)) ((g:num->D) x))`)) THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`l:D ring`; `r:D`;
                   `ring_sub l t ((h:C->D)((i:A->C) b))`]
      FIELD_FRACTION_MUL_CANCEL) THEN
    ASM_REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l:D ring`; `i:A->C`; `h:C->D`;
                 `t:D`; `f0:D ring`; `f1:D ring`; `a:C`]
    RATFUNC_SUBFIELD_NEW_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:D->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(MP_TAC o SPECL [`r:D`; `P:(1->num)->C`;
    `ring_mul (poly_ring k' (:1))
      (ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' a))
      (q1:(1->num)->C)`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN
    SUBGOAL_THEN `ring_polynomial (k':C ring) (q1:(1->num)->C)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_EVAL_MUL; POLY_EVAL_SUB; POLY_EVAL_VAR;
                 POLY_EVAL_CONST; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
                 RING_POLYNOMIAL_CONST; RING_SUB_REFL; RING_MUL_LZERO;
                 POLY_EVAL];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `a:C`; `P:(1->num)->C`]
    POLY_DIVIDES_X_MINUS_A) THEN
  ASM_SIMP_TAC[POLY_CONST_0;
    GSYM(ISPECL [`k':C ring`; `(:1)`] (el 5 (CONJUNCTS POLY_RING_CLAUSES)));
    GSYM(ISPECL [`k':C ring`; `(:1)`] (el 1 (CONJUNCTS POLY_RING_CLAUSES)));
    RING_SUB_RZERO] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `P1:(1->num)->C` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `P:(1->num)->C`)) THEN
  SUBGOAL_THEN
   `poly_extend (k',l) (h:C->D) (\v:1. t)
     (ring_mul (poly_ring k' (:1))
       (ring_sub (poly_ring k' (:1)) (poly_var k' one) (poly_const k' a))
       P1) =
    ring_mul l (ring_sub l t (h a)) (poly_extend (k',l) h (\v. t) P1)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MP_TAC(ISPECL [`poly_ring (k':C ring) (:1)`; `l:D ring`;
      `poly_extend (k',l) (h:C->D) (\v:1. t)`] RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (k',l) (h:C->D) (\v:1. t) P1 IN ring_carrier l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (k':C ring) (:1)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ih"
    (MP_TAC o SPEC `poly_deg (k':C ring) (q1:(1->num)->C)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `P1:(1->num)->C` THEN EXISTS_TAC `q1:(1->num)->C` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:D ring`; `ring_sub l t ((h:C->D) a)`;
    `ring_mul l r (poly_extend (k',l) (h:C->D) (\v:1. t) q1)`;
    `poly_extend (k',l) (h:C->D) (\v:1. t) P1`]
    INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    is_comb(rand(concl th)) &&
    rand(rand(concl th)) = `poly_extend (k',l) (h:C->D) (\v:1. t) P1`)) THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (r:D ring) a (ring_mul r b c) =
    ring_mul r b (ring_mul r a c)`) THEN
  ASM_REWRITE_TAC[]);;

(* For k, k' algebraically closed and t transcendental over k', an           *)
(* element of f1 = k'(t) integral at every place of f1 over k' that          *)
(* contains f0 = k(t) lies in the k'-span of f0 (internal)                   *)
let RATFUNC_NEW_PLACES_INTEGRAL_SPAN = prove
 (`!k k' l (i:A->C) (h:C->D) t f0 f1 r.
        algebraically_closed_field k /\ algebraically_closed_field k' /\
        field_extension (k,k') i /\ field_extension (k',l) h /\
        transcendental_over (k',l) h t /\
        f0 = subfield_generated l (t INSERT IMAGE (h o i) (ring_carrier k)) /\
        f1 = subfield_generated l (t INSERT IMAGE h (ring_carrier k')) /\
        r IN ring_carrier f1 /\
        (!u. curve_place (k',f1) h u /\ (!y. y IN ring_carrier f0 ==> y IN u)
             ==> r IN u)
        ==> ?s (c:num->C) (g:num->D).
                FINITE s /\
                (!x. x IN s
                     ==> c x IN ring_carrier k' /\ g x IN ring_carrier f0) /\
                r = ring_sum l s (\x. ring_mul l (h(c x)) (g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check (fun th -> is_eq(concl th) && is_var(lhs(concl th))))) THEN
  SUBGOAL_THEN
   `field (l:D ring) /\ (t:D) IN ring_carrier l /\
    ring_homomorphism (k',l) (h:C->D) /\ (r:D) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[field_extension];
      ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER];
      ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      UNDISCH_TAC `(r:D) IN ring_carrier f1` THEN EXPAND_TAC "f1" THEN
      SPEC_TAC(`r:D`,`r:D`) THEN REWRITE_TAC[GSYM SUBSET] THEN
      REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l:D ring`; `h:C->D`; `t:D`; `{r:D}`]
    SIMPLE_TRANSCENDENTAL_DENOMINATOR) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(1->num)->C`
   (X_CHOOSE_THEN `P:D->(1->num)->C` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `P1 = (P:D->(1->num)->C) r` THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring k' (:1),l)
     (poly_extend (k',l) (h:C->D) (\v:1. t))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (k',l) (h:C->D) (\v:1. t) Q IN ring_carrier l /\
    poly_extend (k',l) (h:C->D) (\v:1. t) P1 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (k':C ring) (:1)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l r (poly_extend (k',l) (h:C->D) (\v:1. t) Q) =
    poly_extend (k',l) h (\v:1. t) (P1:(1->num)->C)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `r:D`)) THEN
    ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; FIELD_MUL_LINV; RING_MUL_RID;
                 RING_INV];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `r:D`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l:D ring`; `i:A->C`; `h:C->D`;
                 `t:D`; `f0:D ring`; `f1:D ring`]
    RATFUNC_NEW_PLACES_SPAN_INDUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`poly_deg (k':C ring) (Q:(1->num)->C)`; `r:D`; `P1:(1->num)->C`;
    `Q:(1->num)->C`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The setting: a separating t, a primitive y, and the fields k(t),          *)
(* k'(j t) and k(j t)                                                        *)
(* ------------------------------------------------------------------------- *)

(* A separating t of l with j t transcendental over k', l' finite and        *)
(* separable over k'(j t), and a primitive element y of l over k(t)          *)
let CURVE_BASE_CHANGE_SEPARABLE_SETUP = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l'
        ==> ?t y. t IN ring_carrier l /\
                  transcendental_over (k',l') h' (j t) /\
                  finite_extension
                   (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
                   I /\
                  separable_extension
                   (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
                   I /\
                  finite_extension
                   (subfield_generated l'
                     (j t INSERT IMAGE h' (ring_carrier k')),l') I /\
                  separable_extension
                   (subfield_generated l'
                     (j t INSERT IMAGE h' (ring_carrier k')),l') I /\
                  y IN ring_carrier l /\
                  algebraic_over
                   (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
                   I y /\
                  subring_generated l
                   (y INSERT IMAGE I
                     (ring_carrier
                       (subfield_generated l
                         (t INSERT IMAGE h (ring_carrier k))))) = l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    FUNCTION_FIELD_SEPARATING) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `t:B`]
    CURVE_BASE_CHANGE_SEPARATING_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`;
                 `subfield_generated l ((t:B) INSERT IMAGE (h:A->B)
                                                (ring_carrier k))`;
                 `l:B ring`] PRIMITIVE_ELEMENT_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`t:B`; `y:B`] THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; algebraic_extension]);;

(* k(t) inside l, k'(j t) and k(j t) inside l': k(j t) is j(k(t)) and lies   *)
(* in k'(j t)                                                                *)
let CURVE_BASE_CHANGE_SUBFIELDS_FACTS = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) t F0 F1 f0.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        t IN ring_carrier l /\
        F0 = subfield_generated l (t INSERT IMAGE h (ring_carrier k)) /\
        F1 = subfield_generated l' (j t INSERT IMAGE h' (ring_carrier k')) /\
        f0 = subfield_generated l' (j t INSERT IMAGE (h' o i) (ring_carrier k))
        ==> field F0 /\ field F1 /\
            field_extension (F0,l) I /\ field_extension (F1,l') I /\
            field_extension (F0,l') j /\ field_extension (F0,F1) j /\
            field_extension (k',F1) h' /\
            ring_carrier f0 = IMAGE j (ring_carrier F0) /\
            IMAGE j (ring_carrier F0) SUBSET ring_carrier F1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (l:B ring) /\ field (l':D ring) /\ ring_monomorphism (l,l') (j:B->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field (F0:B ring) /\ field (F1:D ring) /\
    field_extension (F0,l) (I:B->B) /\ field_extension (F1,l') (I:D->D) /\
    field_extension (F0,l') (j:B->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_EXTENSION_SUBFIELD_GENERATED;
                 FIELD_EXTENSION_FROM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
                           then SYM th else th) THEN
  SUBGOAL_THEN `ring_carrier f0 = IMAGE (j:B->D) (ring_carrier F0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (j:B->D) (t INSERT IMAGE (h:A->B) (ring_carrier k)) =
      j t INSERT IMAGE ((h':C->D) o (i:A->C)) (ring_carrier k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IMAGE_CLAUSES; GSYM IMAGE_o] THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`;
                   `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k)`]
      SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[INSERT_SUBSET] THEN ASM_SIMP_TAC[FIELD_EXTENSION_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (j:B->D) (ring_carrier F0) SUBSET ring_carrier F1`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check (fun th -> lhand(concl th) = `ring_carrier (f0:D ring)`)) THEN
    MAP_EVERY EXPAND_TAC ["f0"; "F1"] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    MATCH_MP_TAC(SET_RULE
     `s SUBSET t ==> (a:D) INSERT s SUBSET a INSERT t`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    MP_TAC(ISPECL [`i:A->C`; `k:A ring`; `k':C ring`; `c:A`]
      FIELD_EXTENSION_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (F0,F1) (j:B->D)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->D`; `F0:B ring`; `l':D ring`;
                   `ring_carrier(F1:D ring)`]
      FIELD_EXTENSION_INTO_SUBFIELD_GENERATED) THEN
    EXPAND_TAC "F1" THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k',F1) (h':C->D)` ASSUME_TAC THENL
   [EXPAND_TAC "F1" THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The power basis of y over k(t) maps to a basis of l' over k'(j t)         *)
(* ------------------------------------------------------------------------- *)

(* A simple algebraic extension is spanned by the powers below the degree of *)
(* the minimal polynomial (proved here from                                  *)
(* RING_SIMPLE_ALGEBRAIC_EXTENSION_SPAN)                                     *)
let SIMPLE_ALGEBRAIC_EXTENSION_SPANNED_BY_POWERS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) x.
        field_extension (k,l) h /\
        algebraic_over (k,l) h x
        ==> ring_carrier
              (subring_generated l (x INSERT IMAGE h (ring_carrier k))) =
            ring_span (k,l) h
              {ring_pow l x n | n |
               n < poly_deg k (minimal_polynomial (k,l) h x)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
         MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_SIMPLE_ALGEBRAIC_EXTENSION_SPAN THEN
  ASM_REWRITE_TAC[POLY_RING_CLAUSES]);;

(* Independence is CURVE_BASE_CHANGE_POWERS_INDEPENDENT; the powers span     *)
(* since l' is k'(j t)(j y) and the minimal polynomial of j y over k'(j t)   *)
(* has degree at most that of y                                              *)
let CURVE_BASE_CHANGE_FREE_BASIS_IMAGE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) t y F0 F1.
        algebraically_closed_field k /\
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!a. a IN ring_carrier k ==> j(h a) = h'(i a)) /\
        t IN ring_carrier l /\ transcendental_over (k',l') h' (j t) /\
        F0 = subfield_generated l (t INSERT IMAGE h (ring_carrier k)) /\
        F1 = subfield_generated l' (j t INSERT IMAGE h' (ring_carrier k')) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        y IN ring_carrier l /\ algebraic_over (F0,l) I y /\
        subring_generated l (y INSERT IMAGE I (ring_carrier F0)) = l
        ==> IMAGE j (ring_carrier F0) SUBSET ring_carrier F1 /\
            free_basis (F0,l) I
             (poly_deg F0 (minimal_polynomial (F0,l) I y)) (ring_pow l y) /\
            free_basis (F1,l') I
             (poly_deg F0 (minimal_polynomial (F0,l) I y))
             (j o ring_pow l y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `t:B`; `y:B`;
                 `F0:B ring`; `F1:D ring`]
    CURVE_BASE_CHANGE_POWERS_INDEPENDENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `field (l:B ring) /\ field (l':D ring) /\
    ring_homomorphism (l,l') (j:B->D) /\ ring_monomorphism (l,l') j /\
    (!c. c IN ring_carrier k' ==> (h':C->D) c IN ring_carrier l')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  FIELD_EXTENSION_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (F0:B ring) /\ field (F1:D ring) /\
    field_extension (F0,l) (I:B->B) /\ field_extension (F1,l') (I:D->D) /\
    field_extension (F0,l') (j:B->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_EXTENSION_SUBFIELD_GENERATED;
                 FIELD_EXTENSION_FROM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
                           then SYM th else th) THEN
  SUBGOAL_THEN `field_extension (F0,F1) (j:B->D)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->D`; `F0:B ring`; `l':D ring`;
                   `ring_carrier(F1:D ring)`]
      FIELD_EXTENSION_INTO_SUBFIELD_GENERATED) THEN
    EXPAND_TAC "F1" THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (F0,l') (j:B->D) (j y)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `j:B->D`; `F0:B ring`; `l:B ring`; `l':D ring`;
                   `y:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[I_O_ID; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (F1,l') (I:D->D) ((j:B->D) y)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->D`; `I:D->D`; `F0:B ring`; `F1:D ring`;
                   `l':D ring`; `(j:B->D) y`]
      ALGEBRAIC_OVER_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`F0:B ring`; `l:B ring`; `I:B->B`; `y:B`]
    FREE_BASIS_SIMPLE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(minimal_polynomial (F0,l) (I:B->B) y) IN
    ring_carrier(poly_ring F0 (:1)) /\
    ~(minimal_polynomial (F0,l) (I:B->B) y = poly_0 F0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_IN_CARRIER; MINIMAL_POLYNOMIAL_NONZERO];
    ALL_TAC] THEN
  ABBREV_TAC `p = minimal_polynomial (F0,l) (I:B->B) y` THEN
  ABBREV_TAC `N = poly_deg (F0:B ring) (p:(1->num)->B)` THEN
  SUBGOAL_THEN
   `poly_deg (F1:D ring) (minimal_polynomial (F1,l') I ((j:B->D) y)) <= N`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_monomorphism (F0,F1) (j:B->D)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`F0:B ring`; `F1:D ring`; `j:B->D`; `p:(1->num)->B`]
      POLY_DEG_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MINIMAL_POLYNOMIAL_DEG_LE THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `F0:B ring` THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      MP_TAC(ISPECL [`F0:B ring`; `F1:D ring`; `j:B->D`; `p:(1->num)->B`]
        POLY_EQ_0_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL];
      MP_TAC(ISPECL [`I:B->B`; `j:B->D`; `F0:B ring`; `l:B ring`;
                     `l':D ring`; `y:B`]
        MINIMAL_POLYNOMIAL_VANISHES_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[I_O_ID; poly_eval] THEN
      ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; FIELD_EXTENSION_IMP_HOMOMORPHISM;
                   I_O_ID]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FREE_BASIS_FIELD; FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  REWRITE_TAC[ring_basis] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `IMAGE ((j:B->D) o ring_pow l y) {i | i < N} =
      IMAGE j {ring_pow l y n | n | n < N}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; o_THM] THEN MESON_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC;
    REWRITE_TAC[o_THM] THEN MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`F0:B ring`; `l:B ring`; `I:B->B`; `y:B`; `a:num`; `b:num`]
      POWER_INJECTIVE_BELOW_MINPOLY_DEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`; `ring_pow l (y:B) a`;
                   `ring_pow l (y:B) b`] RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ASM_SIMP_TAC[RING_POW]] THEN
  REWRITE_TAC[ring_spanning; GSYM SUBSET_ANTISYM_EQ; RING_SPAN_SUBSET] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; IN_ELIM_THM] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`j:B->D`; `l:B ring`; `l':D ring`; `ring_pow l (y:B) m`]
      FIELD_EXTENSION_CARRIER) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `ring_carrier(subring_generated l'
     ((j:B->D) y INSERT IMAGE (I:D->D) (ring_carrier F1)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`F1:D ring`; `l':D ring`; `I:D->D`; `(j:B->D) y`]
      SIMPLE_ALGEBRAIC_EXTENSION_SPANNED_BY_POWERS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SPAN_MONO THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; o_THM] THEN
    X_GEN_TAC `w:D` THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `m:num` THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
                  (ASSUME `ring_homomorphism (l,l') (j:B->D)`)] THEN
    ASM_ARITH_TAC] THEN
  MP_TAC(ISPECL [`I:D->D`; `F1:D ring`; `l':D ring`; `(j:B->D) y`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
    check (fun th -> is_eq(concl th) &&
                     rand(concl th) = `l':D ring` &&
                     not(is_var(lhs(concl th))))) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
  REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:C` THEN
    DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    SUBGOAL_THEN `(h':C->D) c IN ring_carrier F1` ASSUME_TAC THENL
     [EXPAND_TAC "F1" THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_CARRIER; IN_INSERT; FUN_IN_IMAGE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_CARRIER; IN_INSERT; IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated l (y INSERT IMAGE (I:B->B) (ring_carrier F0)) = l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `F0:B ring`; `l:B ring`; `y:B`]
      SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`;
                 `(y:B) INSERT IMAGE (I:B->B) (ring_carrier F0)`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[INSERT_SUBSET; FIELD_EXTENSION_IMP_SUBSET];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
  REWRITE_TAC[IMAGE_CLAUSES; IMAGE_I] THEN
  MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (a:D) INSERT s SUBSET a INSERT t`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates at the new places of k'(j t)                                  *)
(* ------------------------------------------------------------------------- *)

(* Coordinates in a basis whose discriminant is a unit at a place u of the   *)
(* base are integral at u when the element and the basis are integral at     *)
(* every place over u                                                        *)
let CURVE_BASE_CHANGE_COORD_IN_PLACE = prove
 (`!k' f1 l' (h':C->D) n G u e z.
        field_extension (k',f1) h' /\ finite_extension (f1,l') I /\
        separable_extension (f1,l') I /\ curve_place (k',f1) h' u /\
        free_basis (f1,l') I n G /\
        e IN u /\
        ring_mul f1 e (basis_discriminant (f1,l') I n G) = ring_1 f1 /\
        z IN ring_carrier l' /\
        (!w. curve_place (k',l') (I o h') w /\
             (!y. y IN ring_carrier f1 ==> (I y IN w <=> y IN u))
             ==> z IN w /\ !i. i < n ==> G i IN w)
        ==> !m. m < n ==> basis_coordinates (f1,l') I n G z m IN u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k':C ring,f1:D ring) h' u`)) THEN
  SUBGOAL_THEN `field_extension (f1,l') (I:D->D)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier l' /\
        (!w. curve_place (k',l') ((I:D->D) o (h':C->D)) w /\
             (!y. y IN ring_carrier f1 ==> (I y IN w <=> y IN u))
             ==> f IN w)
        ==> algebra_trace (f1,l') I f IN u`
  (LABEL_TAC "tr") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k':C ring`; `f1:D ring`; `l':D ring`; `h':C->D`;
                         `I:D->D`] CURVE_TRACE_INTEGRAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  MP_TAC(ISPECL [`I:D->D`; `f1:D ring`; `l':D ring`; `n:num`; `G:num->D`;
                 `u:D->bool`; `z:D`] BASIS_DISCRIMINANT_TIMES_COORD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN USE_THEN "tr" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `w:D->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:D->bool` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
      check (fun th -> concl th =
                       `curve_place (k':C ring,l':D ring) (I o h') w`)) THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `(e:D) IN ring_carrier f1 /\
    basis_discriminant (f1,l') (I:D->D) n G IN ring_carrier f1 /\
    basis_coordinates (f1,l') (I:D->D) n G z m IN ring_carrier f1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[basis_discriminant; RING_DET;
                 BASIS_COORDINATES_IN_CARRIER] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `basis_coordinates (f1,l') (I:D->D) n G z m =
    ring_mul f1 e (ring_mul f1 (basis_discriminant (f1,l') I n G)
                   (basis_coordinates (f1,l') I n G z m))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID];
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]]);;

(* A place of l' over a place u of k'(j t) containing j(k(t)) contains j(l), *)
(* so its restriction to l is all of l and the place is new                  *)
let CURVE_BASE_CHANGE_NEW_PLACES_COVER = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) F0 F1 u z.
        field_extension (l,l') j /\ algebraic_extension (F0,l) I /\
        IMAGE j (ring_carrier F0) SUBSET u /\
        IMAGE j (ring_carrier F0) SUBSET ring_carrier F1 /\
        (!w. curve_place (k',l') h' w /\
             (!v. curve_place (k,l) h v
                  ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
             ==> z IN w)
        ==> !w. curve_place (k',l') (I o h') w /\
                (!y. y IN ring_carrier F1 ==> (I y IN w <=> y IN u))
                ==> z IN w /\ !x. x IN ring_carrier l ==> j x IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:D->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th =
                     `curve_place (k':C ring,l':D ring) (I o h') w`)) THEN
  SUBGOAL_THEN `field_extension (F0,l) (I:B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `!b. b IN ring_carrier F0 ==> (j:B->D) b IN w` ASSUME_TAC THENL
   [X_GEN_TAC `b:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(j:B->D) b IN ring_carrier F1 /\ j b IN u`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(j:B->D) b` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `u:D->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier l ==> (j:B->D) x IN w` ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`F0:B ring`; `l':D ring`; `j:B->D`]
      VALUATION_SUBRING_ALGEBRAIC_IN) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`I:B->B`; `j:B->D`; `F0:B ring`; `l:B ring`;
                     `l':D ring`] FIELD_EXTENSION_TRANS) THEN
      ASM_REWRITE_TAC[I_O_ID];
      MP_TAC(ISPECL [`I:B->B`; `j:B->D`; `F0:B ring`; `l:B ring`; `l':D ring`;
                     `x:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[I_O_ID; FIELD_EXTENSION_IMP_HOMOMORPHISM;
                   FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[algebraic_extension]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `curve_place (k',l') ((I:D->D) o (h':C->D)) w` THEN
    REWRITE_TAC[I_O_ID];
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{y | y IN ring_carrier l /\ (j:B->D) y IN w} = ring_carrier l`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      UNDISCH_TAC `curve_place (k,l) (h:A->B) v` THEN
      REWRITE_TAC[curve_place] THEN MESON_TAC[]]]);;

(* Re-indexing a double sum over num by NUMPAIR                              *)
let CURVE_BASE_CHANGE_SPAN_REINDEX = prove
 (`!k' l l' (h':C->D) (j:B->D) n (r:num->D) (b:num->B).
        ring_homomorphism (l,l') j /\
        (!c. c IN ring_carrier k' ==> h' c IN ring_carrier l') /\
        (!m. m < n ==> b m IN ring_carrier l) /\
        (!m. m < n
             ==> ?s (c:num->C) (g:num->B).
                   FINITE s /\
                   (!x. x IN s
                        ==> c x IN ring_carrier k' /\ g x IN ring_carrier l) /\
                   r m = ring_sum l' s (\x. ring_mul l' (h'(c x)) (j(g x))))
        ==> ?s (c:num->C) (g:num->B).
                FINITE s /\
                (!x. x IN s
                     ==> c x IN ring_carrier k' /\ g x IN ring_carrier l) /\
                ring_sum l' {m | m < n} (\m. ring_mul l' (r m) (j(b m))) =
                ring_sum l' s (\x. ring_mul l' (h'(c x)) (j(g x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:num->num->bool`
   (X_CHOOSE_THEN `cc:num->num->C` (X_CHOOSE_THEN `gg:num->num->B`
     (LABEL_TAC "ss"))) o
   REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN `!z. z IN ring_carrier l ==> (j:B->D) z IN ring_carrier l'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m x. m < n /\ x IN (ss:num->num->bool) m
          ==> (h':C->D)((cc:num->num->C) m x) IN ring_carrier l' /\
              (gg:num->num->B) m x IN ring_carrier l /\
              (j:B->D)(gg m x) IN ring_carrier l' /\
              ring_mul l (gg m x) ((b:num->B) m) IN ring_carrier l /\
              j(ring_mul l (gg m x) (b m)) IN ring_carrier l' /\
              ring_mul l' (h'(cc m x)) (j(ring_mul l (gg m x) (b m))) IN
              ring_carrier l'`
  (LABEL_TAC "car") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "ss" (fun th ->
      MP_TAC(MATCH_MP (SPEC `m:num` th) (ASSUME `m:num < n`))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(b:num->B) m IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l ((gg:num->num->B) m x) ((b:num->B) m) IN ring_carrier l`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = {m,x | m IN {m:num | m < n} /\ x IN (ss:num->num->bool) m}` THEN
  SUBGOAL_THEN `FINITE (P:num#num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    USE_THEN "ss" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m x. (m,x) IN P <=> m < n /\ x IN (ss:num->num->bool) m`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_PAIR_THM; IN_ELIM_THM];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (\(m,x). NUMPAIR m x) (P:num#num->bool)` THEN
  EXISTS_TAC `\p. (cc:num->num->C) (NUMFST p) (NUMSND p)` THEN
  EXISTS_TAC `\p. ring_mul l ((gg:num->num->B) (NUMFST p) (NUMSND p))
                    ((b:num->B) (NUMFST p))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE];
    ASM_SIMP_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; NUMPAIR_DEST];
    REWRITE_TAC[]] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; NUMPAIR_INJ] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum l' {m | m < n}
     (\m. ring_sum l' ((ss:num->num->bool) m)
       (\x. ring_mul l' ((h':C->D)((cc:num->num->C) m x))
              ((j:B->D)
                (ring_mul l ((gg:num->num->B) m x) ((b:num->B) m)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    USE_THEN "ss" (fun th ->
      MP_TAC(MATCH_MP (SPEC `m:num` th) (ASSUME `m:num < n`))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC)) THEN
    SUBGOAL_THEN `(j:B->D)((b:num->B) m) IN ring_carrier l'` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL THEN
      USE_THEN "car" (fun th -> ASM_SMT_TAC[th]);
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "car" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP (SPECL [`m:num`; `x:num`] th)
        (CONJ (ASSUME `m:num < n`) (ASSUME `x IN (ss:num->num->bool) m`))))
    THEN
    SUBGOAL_THEN
     `(j:B->D)(ring_mul l ((gg:num->num->B) m x) ((b:num->B) m)) =
      ring_mul l' (j(gg m x)) (j(b m))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUM_PRODUCT o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    USE_THEN "ss" (fun th -> USE_THEN "car" (fun th' ->
      SMT_TAC[th; th']));
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; o_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[NUMPAIR_DEST]);;

(* ------------------------------------------------------------------------- *)
(* Elements integral at the new places: the theorems                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_BASE_CHANGE_NEW_INTEGRAL_SPAN = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) z.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        z IN ring_carrier l' /\
        (!w. curve_place (k',l') h' w /\
             (!v. curve_place (k,l) h v
                  ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
             ==> z IN w)
        ==> ?s (c:num->C) (g:num->B).
                FINITE s /\
                (!x. x IN s
                     ==> c x IN ring_carrier k' /\
                         g x IN ring_carrier l) /\
                z = ring_sum l' s (\x. ring_mul l' (h'(c x)) (j(g x)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
                     CURVE_BASE_CHANGE_SEPARABLE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `field (l:B ring) /\ field (l':D ring) /\
    ring_homomorphism (l,l') (j:B->D) /\ ring_monomorphism (l,l') j /\
    (!c. c IN ring_carrier k' ==> (h':C->D) c IN ring_carrier l')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  FIELD_EXTENSION_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `F0 = subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`
  THEN
  ABBREV_TAC
   `F1 = subfield_generated l'
          ((j:B->D) t INSERT IMAGE (h':C->D) (ring_carrier k'))` THEN
  ABBREV_TAC
   `f0 = subfield_generated l'
          ((j:B->D) t INSERT IMAGE ((h':C->D) o (i:A->C)) (ring_carrier k))`
  THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `t:B`;
                 `F0:B ring`; `F1:D ring`; `f0:D ring`]
                     CURVE_BASE_CHANGE_SUBFIELDS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `t:B`; `a:B`;
                 `F0:B ring`; `F1:D ring`] CURVE_BASE_CHANGE_FREE_BASIS_IMAGE)
                     THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `n = poly_deg F0 (minimal_polynomial (F0,l) (I:B->B) a)` THEN
  SUBGOAL_THEN
   `ring_homomorphism (F0,F1) (j:B->D) /\
    ring_carrier F0 SUBSET ring_carrier l /\
    (!m. ring_pow l (a:B) m IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; RING_POW] THEN
    MP_TAC(ISPECL [`I:B->B`; `F0:B ring`; `l:B ring`]
      FIELD_EXTENSION_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `F0:B ring`; `l:B ring`; `n:num`;
                 `ring_pow l (a:B)`] BASIS_DISCRIMINANT_NONZERO_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:B->B`; `I:D->D`; `j:B->D`; `j:B->D`; `F0:B ring`;
                 `l:B ring`; `F1:D ring`; `l':D ring`; `n:num`;
                 `ring_pow l (a:B)`] BASIS_DISCRIMINANT_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; I_THM] THEN DISCH_TAC THEN
  ABBREV_TAC `d0 = basis_discriminant (F0,l) (I:B->B) n (ring_pow l a)` THEN
  SUBGOAL_THEN `(d0:B) IN ring_carrier F0` ASSUME_TAC THENL
   [EXPAND_TAC "d0" THEN REWRITE_TAC[basis_discriminant; RING_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?e0. e0 IN ring_carrier F0 /\ ring_mul F0 e0 d0 = ring_1 (F0:B ring)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_inv F0 (d0:B)` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul F1 ((j:B->D) e0)
     (basis_discriminant (F1,l') (I:D->D) n (j o ring_pow l a)) =
    ring_1 F1`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `(j:B->D) (ring_mul F0 e0 d0)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism (F0,F1) (j:B->D)`)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m < n
        ==> ?s (c:num->C) (g:num->B).
              FINITE s /\
              (!x. x IN s
                   ==> c x IN ring_carrier k' /\ g x IN ring_carrier l) /\
              basis_coordinates (F1,l') (I:D->D) n
                ((j:B->D) o ring_pow l a) z m =
              ring_sum l' s (\x. ring_mul l' ((h':C->D)(c x)) (j(g x)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l':D ring`; `i:A->C`;
                   `h':C->D`; `(j:B->D) t`; `f0:D ring`; `F1:D ring`;
                   `basis_coordinates (F1,l') (I:D->D) n
                     ((j:B->D) o ring_pow l a) z m`]
      RATFUNC_NEW_PLACES_INTEGRAL_SPAN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER]; ALL_TAC] THEN
      X_GEN_TAC `u:D->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `F1:D ring`; `l':D ring`; `h':C->D`;
                     `n:num`; `(j:B->D) o ring_pow l a`; `u:D->bool`;
                     `(j:B->D) e0`; `z:D`] CURVE_BASE_CHANGE_COORD_IN_PLACE)
                         THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        X_GEN_TAC `w:D->bool` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                       `h:A->B`; `h':C->D`; `j:B->D`; `F0:B ring`;
                       `F1:D ring`; `u:D->bool`; `z:D`]
          CURVE_BASE_CHANGE_NEW_PLACES_COVER) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
          ASM_REWRITE_TAC[SUBSET];
          DISCH_THEN(MP_TAC o SPEC `w:D->bool`) THEN ASM_REWRITE_TAC[] THEN
          STRIP_TAC THEN ASM_SIMP_TAC[o_THM]];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `c:num->C`
      (X_CHOOSE_THEN `g:num->D` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `?g'. !x. x IN s
               ==> (g':num->B) x IN ring_carrier l /\
                   (g:num->D) x = (j:B->D) (g' x)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `!x. x IN s
            ==> (c:num->C) x IN ring_carrier k' /\
                (g:num->D) x IN ring_carrier f0` THEN
      DISCH_THEN(MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
      EXISTS_TAC `b:B` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(b:B) IN ring_carrier F0` THEN
      UNDISCH_TAC `ring_carrier F0 SUBSET ring_carrier (l:B ring)` THEN
      SET_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`s:num->bool`; `c:num->C`; `g':num->B`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l:B ring`; `l':D ring`; `h':C->D`; `j:B->D`;
                 `n:num`;
                 `basis_coordinates (F1,l') (I:D->D) n
                   ((j:B->D) o ring_pow l a) z`;
                 `ring_pow l (a:B)`] CURVE_BASE_CHANGE_SPAN_REINDEX) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:num->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->C` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:num->B` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`I:D->D`; `F1:D ring`; `l':D ring`; `n:num`;
                 `(j:B->D) o ring_pow l a`; `z:D`]
    BASIS_COORDINATES_EXPAND) THEN
  ASM_REWRITE_TAC[I_THM; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Lifted divisors, restrictions and new places                              *)
(* ------------------------------------------------------------------------- *)

(* the push-forward of a divisor along f vanishes at a point that f does not *)
(* reach from the support set                                                *)
let DEST_FRAG_EXTEND_FRAG_OF_NOT_IMAGE = prove
 (`!(f:A->B) s d a.
        d IN group_carrier(free_abelian_group s) /\
        (!x. x IN s ==> ~(f x = a))
        ==> dest_frag (frag_extend (\x. frag_of (f x)) d) a = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `d IN group_carrier(free_abelian_group (s:A->bool))` THEN
  SPEC_TAC(`d:A frag`,`d:A frag`) THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF; DEST_FRAG_0;
              DEST_FRAG_SUB; DEST_FRAG_OF] THEN
  CONJ_TAC THENL [SIMP_TAC[INT_SUB_REFL]; ALL_TAC] THEN
  X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(a:B = f(b:A))` (fun th -> REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[]);;

(* lp v restricts to v, since the orders of lp v on j(l) are those of v      *)
let CURVE_BASE_CHANGE_LIFT_RESTRICT = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) lp v.
        field_extension (l,l') j /\
        (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
        (!P f. curve_place (k,l) h P /\ f IN ring_carrier l
               ==> curve_ord l' (lp P) (j f) = curve_ord l P f) /\
        curve_place (k,l) h v
        ==> {y | y IN ring_carrier l /\ j y IN lp v} = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (k',l') (h':C->D) ((lp:(B->bool)->D->bool) v)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o snd o dest_forall o concl))
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:B` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]] THEN
  ASM_CASES_TAC `y:B = ring_0 l` THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
      CURVE_PLACE_IMP) THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                   `(lp:(B->bool)->D->bool) v`] CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((j:B->D) y = ring_0 l') /\ j y IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`; `y:B`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                 `(lp:(B->bool)->D->bool) v`; `(j:B->D) y`]
    CURVE_PLACE_MEM_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `y:B`]
    CURVE_PLACE_MEM_ORD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `y:B`] o
    check (fun th -> is_forall(concl th) &&
                     length(fst(strip_forall(concl th))) = 2 &&
                     is_eq(rand(snd(strip_forall(concl th)))))) THEN
  ASM_SIMP_TAC[]);;

(* g is in L(d) when j g is in L(lp_* d)                                     *)
let CURVE_BASE_CHANGE_LSPACE_DESCENT = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) lp d g.
        field_extension (l,l') j /\
        (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
        (!P f. curve_place (k,l) h P /\ f IN ring_carrier l
               ==> curve_ord l' (lp P) (j f) = curve_ord l P f) /\
        (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
               lp P = lp Q ==> P = Q) /\
        d IN group_carrier (free_abelian_group {w | curve_place (k,l) h w}) /\
        g IN ring_carrier l /\
        j g IN curve_lspace (k',l') h' (frag_extend (\v. frag_of (lp v)) d)
        ==> g IN curve_lspace (k,l) h d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `g:B = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`; `g:B`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`lp:(B->bool)->D->bool`;
                 `{w | curve_place (k,l) (h:A->B) w}`;
                 `d:(B->bool)frag`; `v:B->bool`]
    DEST_FRAG_EXTEND_FRAG_OF_INJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (can (find_term (fun t ->
    is_const t && fst(dest_const t) = "curve_lspace")) o concl)) THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(lp:(B->bool)->D->bool) v` o CONJUNCT2) THEN
  ASM_SIMP_TAC[]);;

(* j maps L(d) into L(lp_* d): at a place lp v by the orders, and any other  *)
(* place is new, so it contains j(l) (CURVE_PLACE_RESTRICT_NE) and the       *)
(* lifted divisor vanishes there                                             *)
let CURVE_BASE_CHANGE_LSPACE_LIFT = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) lp d f.
        field_extension (k,l) h /\ field_extension (k,k') i /\
        field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
        (!P f. curve_place (k,l) h P /\ f IN ring_carrier l
               ==> curve_ord l' (lp P) (j f) = curve_ord l P f) /\
        (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
               lp P = lp Q ==> P = Q) /\
        (!w. curve_place (k',l') h' w /\
             (!v. curve_place (k,l) h v ==> ~(lp v = w))
             ==> (!v. curve_place (k,l) h v
                      ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))) /\
        d IN group_carrier (free_abelian_group {w | curve_place (k,l) h w}) /\
        f IN curve_lspace (k,l) h d
        ==> j f IN
            curve_lspace (k',l') h' (frag_extend (\v. frag_of (lp v)) d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "new" o check (fun th ->
    can (find_term is_abs) (concl th) &&
    free_in `lp:(B->bool)->D->bool` (concl th))) THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k,k') (i:A->C) /\
    ring_homomorphism (l,l') (j:B->D) /\ ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                 FIELD_EXTENSION_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (can (find_term (fun t ->
    is_const t && fst(dest_const t) = "curve_lspace")) o concl)) THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
                  (ASSUME `ring_homomorphism (l,l') (j:B->D)`); RING_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    DISJ2_TAC] THEN
  X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `?v. curve_place (k,l) (h:A->B) v /\ (lp:(B->bool)->D->bool) v = w`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v:B->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    MP_TAC(ISPECL [`lp:(B->bool)->D->bool`;
                   `{w | curve_place (k,l) (h:A->B) w}`;
                   `d:(B->bool)frag`; `v:B->bool`]
      DEST_FRAG_EXTEND_FRAG_OF_INJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. curve_place (k,l) (h:A->B) v ==> ~((lp:(B->bool)->D->bool) v = w)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (j:B->D)((h:A->B) c) IN w`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o el 6 o CONJUNCTS) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->D) f IN w` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{y | y IN ring_carrier l /\ (j:B->D) y IN w} = ring_carrier l`
    MP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `h:A->B`; `h':C->D`; `j:B->D`; `w:D->bool`]
        CURVE_PLACE_RESTRICT_NE) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `~q ==> (~p ==> q) ==> p`) THEN
      REMOVE_THEN "new" (MP_TAC o SPEC `w:D->bool`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `{y | y IN ring_carrier l /\ (j:B->D) y IN w}`)
      THEN REWRITE_TAC[];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `f:B`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lp:(B->bool)->D->bool`;
                 `{w | curve_place (k,l) (h:A->B) w}`;
                 `d:(B->bool)frag`; `w:D->bool`]
    DEST_FRAG_EXTEND_FRAG_OF_NOT_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM];
    DISCH_THEN(fun th -> REWRITE_TAC[th; INT_ADD_RID])] THEN
  MATCH_MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
    CURVE_PLACE_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[]);;

(* an element of L(lp_* d) lies in every new place: a new place is no lp v   *)
(* (CURVE_BASE_CHANGE_LIFT_RESTRICT), so the lifted divisor vanishes there   *)
let CURVE_BASE_CHANGE_LSPACE_NEW_PLACE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) lp d f' w.
        field_extension (l,l') j /\
        (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
        (!P f. curve_place (k,l) h P /\ f IN ring_carrier l
               ==> curve_ord l' (lp P) (j f) = curve_ord l P f) /\
        d IN group_carrier (free_abelian_group {w | curve_place (k,l) h w}) /\
        f' IN curve_lspace (k',l') h' (frag_extend (\v. frag_of (lp v)) d) /\
        curve_place (k',l') h' w /\
        (!v. curve_place (k,l) h v
             ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
        ==> f' IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. curve_place (k,l) (h:A->B) v ==> ~((lp:(B->bool)->D->bool) v = w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `j:B->D`; `lp:(B->bool)->D->bool`;
                   `v:B->bool`] CURVE_BASE_CHANGE_LIFT_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool` o check (fun th ->
      is_forall(concl th) && can (find_term is_abs) (concl th) &&
      free_in `j:B->D` (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lp:(B->bool)->D->bool`;
                 `{w | curve_place (k,l) (h:A->B) w}`;
                 `d:(B->bool)frag`; `w:D->bool`]
    DEST_FRAG_EXTEND_FRAG_OF_NOT_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (can (find_term (fun t ->
    is_const t && fst(dest_const t) = "curve_lspace")) o concl)) THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `w:D->bool`) THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Independent families indexed by num                                       *)
(* ------------------------------------------------------------------------- *)

(* a finite independent set b of an extension that is not finite extends to  *)
(* an injective family u indexed by num with independent image and u({n | n  *)
(* < CARD b}) = b: a basis containing b is infinite                          *)
let RING_INDEPENDENT_ENUM_EXTEND = prove
 (`!k l (h:A->B) b.
        field_extension (k,l) h /\ ~finite_extension (k,l) h /\
        FINITE b /\ ring_independent (k,l) h b
        ==> ?u:num->B. (!m n. u m = u n ==> m = n) /\
                       IMAGE u {n | n < CARD b} = b /\
                       ring_independent (k,l) h (IMAGE u (:num))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`ring_matroid (k,l) (h:A->B)`; `b:B->bool`]
    MATROID_INDEPENDENT_EXTENDS_TO_BASIS) THEN
  ASM_SIMP_TAC[RING_MATROID_INDEPENDENT; RING_MATROID_BASIS] THEN
  DISCH_THEN(X_CHOOSE_THEN `bb:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `INFINITE(bb:B->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[INFINITE] THEN DISCH_TAC THEN
    UNDISCH_TAC `~finite_extension (k,l) (h:A->B)` THEN
    REWRITE_TAC[FINITE_EXTENSION_BASIS] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`bb:B->bool`; `b:B->bool`] INFINITE_DIFF_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INFINITE_CARD_LE; le_c; IN_UNIV; IN_DIFF] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`b:B->bool`; `CARD(b:B->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\n. if n < CARD(b:B->bool) then (f:num->B) n else e(n - CARD b)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN
    ASM_CASES_TAC `m < CARD(b:B->bool)` THEN
    ASM_CASES_TAC `n < CARD(b:B->bool)` THEN ASM_REWRITE_TAC[] THENL
     [ASM_MESON_TAC[];
      ASM_MESON_TAC[];
      ASM_MESON_TAC[];
      DISCH_TAC THEN
      SUBGOAL_THEN `m - CARD(b:B->bool) = n - CARD b` MP_TAC THENL
       [ASM_MESON_TAC[]; ASM_ARITH_TAC]];
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
      ASM_SMT_TAC[];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC o CONJUNCT1 o
        REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC RING_INDEPENDENT_MONO THEN EXISTS_TAC `bb:B->bool` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[ring_basis]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
    X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN ASM SET_TAC[]]);;

(* an injective family with independent image is independent in the          *)
(* coefficient form                                                          *)
let RING_FAMILY_INDEPENDENT_SUBSETS = prove
 (`!k l (h:A->B) (u:X->B).
        field k /\ ring_homomorphism (k,l) h /\
        (!m n. u m = u n ==> m = n) /\
        ring_independent (k,l) h (IMAGE u (:X))
        ==> (!x. u x IN ring_carrier l) /\
            (!s c. FINITE s /\ (!x. x IN s ==> c x IN ring_carrier k) /\
                   ring_sum l s (\x. ring_mul l (h(c x)) (u x)) = ring_0 l
                   ==> !x. x IN s ==> c x = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_INDEPENDENT_IMP_SUBSET) THEN SET_TAC[];
    MAP_EVERY X_GEN_TAC [`s:X->bool`; `c:X->A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:X->B`;
                         `s:X->bool`; `c:X->A`]
      RING_INDEPENDENT_IMAGE_SUM) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_INDEPENDENT_MONO THEN
      EXISTS_TAC `IMAGE (u:X->B) (:X)` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      ASM_MESON_TAC[]]]);;

(* conversely, on a finite index set where the family is injective           *)
let RING_IMAGE_FAMILY_INDEPENDENT = prove
 (`!k l (h:A->B) (v:X->B) s.
        field k /\ ring_homomorphism (k,l) h /\ FINITE s /\
        (!x. x IN s ==> v x IN ring_carrier l) /\
        (!x y. x IN s /\ y IN s /\ v x = v y ==> x = y) /\
        (!c. (!x. x IN s ==> c x IN ring_carrier k) /\
             ring_sum l s (\x. ring_mul l (h(c x)) (v x)) = ring_0 l
             ==> !x. x IN s ==> c x = ring_0 k)
        ==> ring_independent (k,l) h (IMAGE v s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `IMAGE (v:X->B) s`]
    RING_INDEPENDENT_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `c:B->A` THEN STRIP_TAC THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(c:B->A) o (v:X->B)`) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[FORALL_IN_IMAGE]) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`l:B ring`; `v:X->B`;
                   `\y. ring_mul l ((h:A->B)((c:B->A) y)) y`; `s:X->bool`]
      RING_SUM_IMAGE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[]]);;

(* an element of the span of u(0), ..., u(n - 1) is a combination indexed by *)
(* m < n                                                                     *)
let RING_SPAN_ENUM_EXPAND = prove
 (`!k l (h:A->B) (u:num->B) n y.
        ring_homomorphism (k,l) h /\
        (!m. m < n ==> u m IN ring_carrier l) /\
        (!m m'. m < n /\ m' < n /\ u m = u m' ==> m = m') /\
        y IN ring_span (k,l) h (IMAGE u {m | m < n})
        ==> ?a. (!m. m < n ==> a m IN ring_carrier k) /\
                y = ring_sum l {m | m < n} (\m. ring_mul l (h(a m)) (u m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `IMAGE (u:num->B) {m | m < n}`] RING_SPAN_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE;
                 IN_ELIM_THM];
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_exists o concl) o
    REWRITE_RULE[IN_ELIM_THM] o check (fun th ->
      can (find_term (fun t ->
        is_const t && fst(dest_const t) = "ring_sum")) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(c:B->A) o (u:num->B)` THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[FORALL_IN_IMAGE; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[o_THM];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `u:num->B`;
                   `\y. ring_mul l ((h:A->B)((c:B->A) y)) y`;
                   `{m:num | m < n}`] RING_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

(* j maps the k-span of s into the k'-span of j(s)                           *)
let RING_SPAN_LIFT_IMAGE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) s y.
        ring_homomorphism (k,k') i /\ ring_homomorphism (l,l') j /\
        ring_homomorphism (k',l') h' /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        y IN ring_span (k,l) h s
        ==> j y IN ring_span (k',l') h' (IMAGE j s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  SPEC_TAC(`y:B`,`y:B`) THEN
  SUBGOAL_THEN
   `!y. y IN ring_span (k,l) (h:A->B) s
        ==> y IN ring_carrier l /\
            (j:B->D) y IN ring_span (k',l') (h':C->D) (IMAGE j s)`
  (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC ring_span_INDUCT THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_0; MATCH_MP RING_HOMOMORPHISM_0
     (ASSUME `ring_homomorphism (l,l') (j:B->D)`); RING_SPAN_0];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; MATCH_MP RING_HOMOMORPHISM_ADD
     (ASSUME `ring_homomorphism (l,l') (j:B->D)`)] THEN
    MATCH_MP_TAC RING_SPAN_ADD THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL
     (ASSUME `ring_homomorphism (l,l') (j:B->D)`)] THEN
    MATCH_MP_TAC RING_SPAN_MUL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(i:A->C) a IN ring_carrier k'` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k':C ring` THEN ASM_REWRITE_TAC[]]);;

(* the sum of h(z x) j(g x) with z x = sum of i(a x n) u n, regrouped by n   *)
let RING_SUM_REEXPAND_BASIS = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) s (z:X->C) (g:X->B) t
    (u:Y->C) a.
        ring_homomorphism (k,l) h /\ ring_homomorphism (k',l') h' /\
        ring_homomorphism (k,k') i /\ ring_homomorphism (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        FINITE s /\ FINITE t /\
        (!x. x IN s ==> g x IN ring_carrier l) /\
        (!n. n IN t ==> u n IN ring_carrier k') /\
        (!x n. x IN s /\ n IN t ==> a x n IN ring_carrier k) /\
        (!x. x IN s
             ==> z x = ring_sum k' t (\n. ring_mul k' (i(a x n)) (u n)))
        ==> ring_sum l' s (\x. ring_mul l' (h'(z x)) (j(g x))) =
            ring_sum l' t
             (\n. ring_mul l' (h'(u n))
                   (j(ring_sum l s (\x. ring_mul l (h(a x n)) (g x)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN s ==> (j:B->D)((g:X->B) x) IN ring_carrier l') /\
    (!n. n IN t ==> (h':C->D)((u:Y->C) n) IN ring_carrier l') /\
    (!x n. x IN s /\ n IN t
           ==> (i:A->C)((a:X->Y->A) x n) IN ring_carrier k' /\
               (h:A->B)(a x n) IN ring_carrier l /\
               h'(i(a x n)) IN ring_carrier l' /\
               j(h(a x n)) = h'(i(a x n)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum l' s
     (\x. ring_sum l' t
           (\n. ring_mul l' ((h':C->D)((u:Y->C) n))
                 (ring_mul l' (h'((i:A->C)((a:X->Y->A) x n)))
                   ((j:B->D)((g:X->B) x)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(x:X) IN s`)]) o
      check (fun th -> is_forall(concl th) &&
        (try lhs(rand(snd(strip_forall(concl th)))) = `(z:X->C) x`
         with Failure _ -> false))) THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `t:Y->bool`;
                   `\n. (i:A->C)((a:X->Y->A) x n)`; `u:Y->C`]
      RING_HOMOMORPHISM_SUM_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC]
    THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:Y` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:D ring) (ring_mul r p q) w =
      ring_mul r q (ring_mul r p w)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:Y` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`; `s:X->bool`;
                 `\x. (h:A->B)((a:X->Y->A) x n)`; `g:X->B`]
    RING_HOMOMORPHISM_SUM_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC]
  THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Dimensions of subspaces with finite bases                                 *)
(* ------------------------------------------------------------------------- *)

(* the bases of a k-subspace s of l, as a module, are the independent sets   *)
(* spanning s                                                                *)
let SUBMODULE_GENERATED_BASIS_EQ = prove
 (`!k l (h:A->B) s b.
        field k /\ ring_homomorphism (k,l) h /\
        submodule k (algebra_module (k,l) h) s /\ b SUBSET s
        ==> (module_basis k
              (submodule_generated k (algebra_module (k,l) h) s) b <=>
             ring_independent (k,l) h b /\ ring_span (k,l) h b = s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] MODULE_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b:B->bool`]
    MODULE_SPAN_ALGEBRA_MODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b:B->bool`]
    MODULE_INDEPENDENT_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  UNDISCH_TAC `module k (algebra_module (k,l) (h:A->B))` THEN
  UNDISCH_TAC `submodule k (algebra_module (k,l) (h:A->B)) s` THEN
  REWRITE_TAC[algebra_module] THEN
  SPEC_TAC(`\a x. ring_mul l ((h:A->B) a) x`,`e:A->B->B`) THEN
  SPEC_TAC(`ring_additive_group(l:B ring)`,`G:B group`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `module_span k (G:B group,e:A->B->B) s = s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  ASM_REWRITE_TAC[submodule_generated; module_basis] THEN
  ASM_SIMP_TAC[MODULE_INDEPENDENT_SUBGROUP_GENERATED;
               MODULE_SPAN_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

(* the dimension of a subspace with a finite independent spanning set        *)
let SUBMODULE_GENERATED_DIMENSION_BASIS = prove
 (`!k l (h:A->B) s b.
        field k /\ ring_homomorphism (k,l) h /\
        submodule k (algebra_module (k,l) h) s /\
        FINITE b /\ ring_independent (k,l) h b /\ ring_span (k,l) h b = s
        ==> module_dimension k
             (submodule_generated k (algebra_module (k,l) h) s) = CARD b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET s` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_span (k,l) (h:A->B) b = s` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SPAN_SUPERSET THEN
    ASM_MESON_TAC[RING_INDEPENDENT_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `FST(submodule_generated k (algebra_module (k,l) (h:A->B)) s)`;
    `SND(submodule_generated k (algebra_module (k,l) (h:A->B)) s)`;
    `b:B->bool`] MODULE_DIMENSION_EQ_CARD) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SUBMODULE_GENERATED_BASIS_EQ] THEN
  MATCH_MP_TAC MODULE_SUBMODULE_GENERATED THEN
  MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN ASM_REWRITE_TAC[]);;

(* a finitely generated subspace has a finite independent spanning set       *)
let SUBMODULE_GENERATED_FINITE_BASIS = prove
 (`!k l (h:A->B) s.
        field k /\ ring_homomorphism (k,l) h /\
        submodule k (algebra_module (k,l) h) s /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h) s)
        ==> ?b. FINITE b /\ ring_independent (k,l) h b /\
                ring_span (k,l) h b = s /\
                module_dimension k
                 (submodule_generated k (algebra_module (k,l) h) s) =
                CARD b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module k (submodule_generated k (algebra_module (k,l) (h:A->B)) s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE_GENERATED THEN
    MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `FST(submodule_generated k (algebra_module (k,l) (h:A->B)) s)`;
    `SND(submodule_generated k (algebra_module (k,l) (h:A->B)) s)`]
   FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET s` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `FST(submodule_generated k (algebra_module (k,l) (h:A->B)) s)`;
      `SND(submodule_generated k (algebra_module (k,l) (h:A->B)) s)`;
      `b:B->bool`] MODULE_BASIS_SUBSET) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,l) (h:A->B)`; `s:B->bool`]
      CARRIER_SUBMODULE_GENERATED) THEN
    MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,l) (h:A->B)`; `s:B->bool`]
      MODULE_SPAN_EQ_SELF) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE];
    ALL_TAC] THEN
  EXISTS_TAC `b:B->bool` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->bool`; `b:B->bool`]
    SUBMODULE_GENERATED_BASIS_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBMODULE_GENERATED_DIMENSION_BASIS THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* L-spaces of lifted divisors and their dimensions: the theorems            *)
(* ------------------------------------------------------------------------- *)

let CURVE_BASE_CHANGE_LSPACE_SUBSET_SPAN = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) lp d f'.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
        (!P f. curve_place (k,l) h P /\ f IN ring_carrier l
               ==> curve_ord l' (lp P) (j f) = curve_ord l P f) /\
        (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
               lp P = lp Q ==> P = Q) /\
        (!w. curve_place (k',l') h' w /\
             (!v. curve_place (k,l) h v ==> ~(lp v = w))
             ==> (!v. curve_place (k,l) h v
                      ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))) /\
        d IN group_carrier (free_abelian_group {w | curve_place (k,l) h w}) /\
        f' IN curve_lspace (k',l') h' (frag_extend (\v. frag_of (lp v)) d)
        ==> ?s (c:num->C) (g:num->B).
                FINITE s /\
                (!x. x IN s
                     ==> c x IN ring_carrier k' /\
                         g x IN curve_lspace (k,l) h d) /\
                f' = ring_sum l' s (\x. ring_mul l' (h'(c x)) (j(g x)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\ ring_homomorphism (k,l) (h:A->B) /\
    ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (k,k') (i:A->C) /\
    ring_homomorphism (l,l') (j:B->D) /\ ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`field_extension (k,l) (h:A->B)`; `field_extension (k',l') (h':C->D)`;
      `field_extension (k,k') (i:A->C)`; `field_extension (l,l') (j:B->D)`]
    THEN SMT_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP
      (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) (ASSUME t)))
   [`ring_homomorphism (k,l) (h:A->B)`; `ring_homomorphism (k',l') (h':C->D)`;
    `ring_homomorphism (k,k') (i:A->C)`; `ring_homomorphism (l,l') (j:B->D)`]
  THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `f':D`]
    CURVE_BASE_CHANGE_NEW_INTEGRAL_SPAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `(f':D) IN curve_lspace (k',l') (h':C->D)
          (frag_extend (\v. frag_of ((lp:(B->bool)->D->bool) v)) d)` THEN
      SIMP_TAC[curve_lspace; IN_ELIM_THM];
      X_GEN_TAC `w:D->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                           `h:A->B`; `h':C->D`; `j:B->D`;
                           `lp:(B->bool)->D->bool`; `d:(B->bool)frag`;
                           `f':D`; `w:D->bool`]
                               CURVE_BASE_CHANGE_LSPACE_NEW_PLACE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `c:num->C`
    (X_CHOOSE_THEN `g:num->B` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))) THEN
  ASM_CASES_TAC `finite_extension (k,k') (i:A->C)` THENL
   [SUBGOAL_THEN `IMAGE (i:A->C) (ring_carrier k) = ring_carrier k'`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`]
        ALGEBRAICALLY_CLOSED_FIELD_NO_PROPER_ALGEBRAIC_EXTENSION) THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; RING_ISOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN s ==> ?b. b IN ring_carrier k /\ (c:num->C) x = (i:A->C) b`
    MP_TAC THENL
     [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(c:num->C) x IN IMAGE (i:A->C) (ring_carrier k)`
      MP_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
      DISCH_THEN(X_CHOOSE_TAC `a:num->A` o
        REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
    ABBREV_TAC
     `G = ring_sum l s (\x. ring_mul l ((h:A->B)((a:num->A) x))
                                      ((g:num->B) x))` THEN
    SUBGOAL_THEN `(G:B) IN ring_carrier l` ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum l' s (\x. ring_mul l' ((h':C->D)((c:num->C) x))
                                    ((j:B->D)((g:num->B) x))) = j(G:B)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
     [EXPAND_TAC "G" THEN
      MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`; `s:num->bool`;
                     `\x. (h:A->B)((a:num->A) x)`; `g:num->B`]
        RING_HOMOMORPHISM_SUM_MUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC]
      THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(G:B) IN curve_lspace (k,l) (h:A->B) d` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                           `h:A->B`; `h':C->D`; `j:B->D`;
                           `lp:(B->bool)->D->bool`; `d:(B->bool)frag`;
                           `G:B`] CURVE_BASE_CHANGE_LSPACE_DESCENT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`{0:num}`; `\n:num. ring_1 k':C`; `\n:num. (G:B)`]
    THEN REWRITE_TAC[FINITE_SING; IN_SING; RING_SUM_SING] THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LID; RING_MUL; MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism (k',l') (h':C->D)`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_matroid (k,k') (i:A->C)`; `IMAGE (c:num->C) s`]
    MATROID_SUBSET_CONTAINS_BASIS) THEN
  ASM_SIMP_TAC[RING_MATROID; RING_MATROID_INDEPENDENT] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:C->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(b0:C->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`; `b0:C->bool`]
    RING_INDEPENDENT_ENUM_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:num->C` STRIP_ASSUME_TAC)
  THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`; `u:num->C`]
    RING_FAMILY_INDEPENDENT_SUBSETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ind" o ONCE_REWRITE_RULE[GSYM I_THM])) THEN
  ABBREV_TAC `N = CARD(b0:C->bool)` THEN
  SUBGOAL_THEN
   `!x. x IN s
        ==> ?a:num->A. (!m. m < N ==> a m IN ring_carrier k) /\
                       (c:num->C) x =
                       ring_sum k' {m | m < N}
                        (\m. ring_mul k' ((i:A->C)(a m)) ((u:num->C) m))`
  MP_TAC THENL
   [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`; `u:num->C`;
                         `N:num`; `(c:num->C) x`] RING_SPAN_ENUM_EXPAND) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
    DISCH_THEN(X_CHOOSE_TAC `aa:num->num->A` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    aconv (concl th) `!m n. (u:num->C) m = u n ==> m = n`)) THEN
  ABBREV_TAC
   `G = \n. if n < N
            then ring_sum l s (\x. ring_mul l ((h:A->B)((aa:num->num->A) x n))
                                              ((g:num->B) x))
            else ring_0 l` THEN
  SUBGOAL_THEN `!n. (G:num->B) n IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN GEN_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[RING_SUM; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ~((G:num->B) n = ring_0 l) ==> n < N` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN GEN_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum l' s (\x. ring_mul l' ((h':C->D)((c:num->C) x))
                                  ((j:B->D)((g:num->B) x))) =
    ring_sum l' {n | n < N}
     (\n. ring_mul l' (h'((u:num->C) n)) (j((G:num->B) n)))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `s:num->bool`;
                   `c:num->C`; `g:num->B`; `{n:num | n < N}`; `u:num->C`;
                   `aa:num->num->A`] RING_SUM_REEXPAND_BASIS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN EXPAND_TAC "G" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REMOVE_THEN "ind" (ASSUME_TAC o REWRITE_RULE[I_THM]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                 `h':C->D`; `i:A->C`; `j:B->D`; `lp:(B->bool)->D->bool`;
                 `d:(B->bool)frag`; `u:num->C`; `G:num->B`]
    CURVE_BASE_CHANGE_LSPACE_COEFFS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{n:num | n < N}` THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM];
      SUBGOAL_THEN
       `ring_sum l' {x | ~((G:num->B) x = ring_0 l)}
         (\x. ring_mul l' ((h':C->D)((u:num->C) x)) ((j:B->D)(G x))) =
        ring_sum l' {n | n < N} (\n. ring_mul l' (h'(u n)) (j(G n)))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
        ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; RING_MUL_RZERO; MATCH_MP
          RING_HOMOMORPHISM_0 (ASSUME `ring_homomorphism (l,l') (j:B->D)`)];
        ASM_REWRITE_TAC[]]];
    DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC [`{n:num | n < N}`; `u:num->C`; `G:num->B`] THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let CURVE_BASE_CHANGE_ELL_EQ = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) lp d.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
        (!P f. curve_place (k,l) h P /\ f IN ring_carrier l
               ==> curve_ord l' (lp P) (j f) = curve_ord l P f) /\
        (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
               lp P = lp Q ==> P = Q) /\
        (!w. curve_place (k',l') h' w /\
             (!v. curve_place (k,l) h v ==> ~(lp v = w))
             ==> (!v. curve_place (k,l) h v
                      ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))) /\
        d IN group_carrier (free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
          (curve_lspace (k,l) h d))
        ==> module_dimension k'
             (submodule_generated k' (algebra_module (k',l') h')
               (curve_lspace (k',l') h'
                (frag_extend (\v. frag_of (lp v)) d))) =
            module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\ ring_homomorphism (k,l) (h:A->B) /\
    ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (k,k') (i:A->C) /\
    ring_homomorphism (l,l') (j:B->D) /\ ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`field_extension (k,l) (h:A->B)`; `field_extension (k',l') (h':C->D)`;
      `field_extension (k,k') (i:A->C)`; `field_extension (l,l') (j:B->D)`]
    THEN SMT_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP
      (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) (ASSUME t)))
   [`ring_homomorphism (k,l) (h:A->B)`; `ring_homomorphism (k',l') (h':C->D)`;
    `ring_homomorphism (k,k') (i:A->C)`; `ring_homomorphism (l,l') (j:B->D)`]
  THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
    CURVE_LSPACE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                 `frag_extend (\v. frag_of ((lp:(B->bool)->D->bool) v))
                    (d:(B->bool)frag)`]
    CURVE_LSPACE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `curve_lspace (k,l) (h:A->B) d`]
    SUBMODULE_GENERATED_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  SUBGOAL_THEN `~finite_extension (k,l) (h:A->B)` ASSUME_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC o check (fun th ->
      is_exists(concl th) &&
      type_of(fst(dest_exists(concl th))) = `:B`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
    REWRITE_TAC[algebraic_extension] THEN
    UNDISCH_TAC `transcendental_over (k,l) (h:A->B) x` THEN
    REWRITE_TAC[transcendental_over] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b:B->bool`]
    RING_INDEPENDENT_ENUM_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:num->B` STRIP_ASSUME_TAC)
  THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:num->B`]
    RING_FAMILY_INDEPENDENT_SUBSETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `N = CARD(b:B->bool)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `u:num->B`]
    CURVE_BASE_CHANGE_INDEPENDENT_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!y. y IN b ==> (y:B) IN curve_lspace (k,l) (h:A->B) d`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_span (k,l) (h:A->B) b = curve_lspace (k,l) h d` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM SUBSET] THEN
    MATCH_MP_TAC RING_SPAN_SUPERSET THEN
    ASM_SMT_TAC[RING_INDEPENDENT_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_independent (k',l') (h':C->D) (IMAGE (j:B->D) b)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (j:B->D) b = IMAGE (\n. j((u:num->B) n)) {n | n < N}`
    SUBST1_TAC THENL
     [UNDISCH_TAC `IMAGE (u:num->B) {n | n < N} = b` THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th])
      THEN REWRITE_TAC[GSYM IMAGE_o; o_DEF];
      ALL_TAC] THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`k':C ring`; `l':D ring`; `h':C->D`; `\n. (j:B->D)((u:num->B) n)`;
      `{n:num | n < N}`] RING_IMAGE_FAMILY_INDEPENDENT)) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `u:num->B` (concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        is_eq(rand(snd(strip_forall(concl th)))))) THEN
      UNDISCH_TAC `ring_monomorphism (l,l') (j:B->D)` THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `c:num->C` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`{n:num | n < N}`; `c:num->C`] o
        check (fun th -> is_forall(concl th) &&
                         free_in `l':D ring` (concl th) &&
                         free_in `u:num->B` (concl th))) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) && free_in `u:num->B` (concl th)))) THEN
  SUBGOAL_THEN
   `ring_span (k',l') (h':C->D) (IMAGE (j:B->D) b) =
    curve_lspace (k',l') h'
     (frag_extend (\v. frag_of ((lp:(B->bool)->D->bool) v)) d)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                     `IMAGE (j:B->D) b`] MODULE_SPAN_ALGEBRA_MODULE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC
       `submodule k' (algebra_module (k',l') (h':C->D))
         (curve_lspace (k',l') h'
           (frag_extend (\v. frag_of ((lp:(B->bool)->D->bool) v)) d))` THEN
      REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE `(t:D->bool) SUBSET u ==> g INTER t SUBSET u`) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                           `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                           `lp:(B->bool)->D->bool`; `d:(B->bool)frag`;
                           `y:B`] CURVE_BASE_CHANGE_LSPACE_LIFT) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(y:B) IN b` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f':D` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                     `lp:(B->bool)->D->bool`; `d:(B->bool)frag`; `f':D`]
        CURVE_BASE_CHANGE_LSPACE_SUBSET_SPAN) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `c:num->C`
        (X_CHOOSE_THEN `g:num->B` (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
      MATCH_MP_TAC RING_SPAN_SUM THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC RING_SPAN_MUL THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                           `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                           `b:B->bool`; `(g:num->B) x`]
        RING_SPAN_LIFT_IMAGE) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                 `curve_lspace (k',l') (h':C->D)
                   (frag_extend (\v. frag_of ((lp:(B->bool)->D->bool) v))
                     (d:(B->bool)frag))`;
                 `IMAGE (j:B->D) b`] SUBMODULE_GENERATED_DIMENSION_BASIS) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "N" THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_monomorphism (l,l') (j:B->D)` THEN
  REWRITE_TAC[ring_monomorphism] THEN ASM SET_TAC[]);;
