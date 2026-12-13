(* ========================================================================= *)
(* Riemann's inequality and the genus.                                       *)
(*                                                                           *)
(* A curve over a perfect k that is finitely generated over k is finite      *)
(* over some k(x) with x transcendental (CURVE_OVER_TRANSCENDENTAL_EXISTS:   *)
(* transcendence degree 0 would make the Kahler module trivial, degree 2     *)
(* or more would give a place of degree 0), and then over some separating    *)
(* k(t) (CURVE_OVER_SEPARATING). For l finite over k(x), the pole divisor    *)
(* of x has degree [l:k(x)] (CURVE_POLE_DIVISOR_DEGREE, l separable over     *)
(* k(x)), L(m B + C) has dimension at least (m+1)[l:k(x)]                    *)
(* (CURVE_LSPACE_POLE_LOWER_BOUND), and every divisor moves below a          *)
(* multiple of B (CURVE_DIVISOR_SHIFT_BELOW_POLES); hence Riemann's          *)
(* inequality, deg D - ell D bounded (CURVE_RIEMANN_BOUNDED), and a divisor  *)
(* reaching the bound g - 1 (CURVE_GENUS_REACHED_EXISTS): the genus exists   *)
(* for l finite and separable over k(x) (CURVE_GENUS_EXISTS_TRANSCENDENTAL,  *)
(* _RATFUNC) and for curves over perfect fields (CURVE_GENUS_EXISTS). A      *)
(* divisor above one that reaches the genus reaches it too                   *)
(* (CURVE_GENUS_REACHED_GE), and so does a multiple of any place             *)
(* (CURVE_GENUS_REACHED_MULTIPLE). Corollaries: the powers of a              *)
(* transcendental element are independent (RING_INDEPENDENT_POWERS_          *)
(* TRANSCENDENTAL); x has a pole when l is finite over k(x)                  *)
(* (CURVE_PLACE_POLE_EXISTS); a curve finitely generated over any k is       *)
(* finite over k(t) for every transcendental t (CURVE_OVER_FINITE_           *)
(* TRANSCENDENTAL); over a perfect k, curve_over holds exactly when l is     *)
(* finite and separable over some k(t) (CURVE_OVER_EQ_SEPARATING).           *)
(*                                                                           *)
(* The two canonical texts (written out, the same text in every statement,   *)
(* with k, l, h, g, d0 instantiated):                                        *)
(*   d0 reaches the genus g:                                                 *)
(*     d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})   *)
(*     /\ finitely_generated_module k (submodule_generated k (algebra_       *)
(*     module (k,l) h) (curve_lspace (k,l) h d0)) /\ curve_divisor_degree    *)
(*     (k,l) h d0 - &(module_dimension k (submodule_generated k (algebra_    *)
(*     module (k,l) h) (curve_lspace (k,l) h d0))) = g - &1 /\ (!d. d IN     *)
(*     group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\      *)
(*     finitely_generated_module k (submodule_generated k (algebra_module    *)
(*     (k,l) h) (curve_lspace (k,l) h d)) ==> curve_divisor_degree (k,l) h   *)
(*     d - &(module_dimension k (submodule_generated k (algebra_module       *)
(*     (k,l) h) (curve_lspace (k,l) h d))) <= g - &1)                        *)
(*   the genus exists:                                                       *)
(*     (?w. curve_place (k,l) h w) /\ finitely_generated_module k            *)
(*     (submodule_generated k (algebra_module (k,l) h) (curve_lspace (k,l)   *)
(*     h frag_0)) /\ ?g d0. d0 reaches the genus g                           *)
(* with g:int. ell is module_dimension of the span of curve_lspace; the text *)
(* ranges over the divisors with L(D) finite dimensional, which is every     *)
(* divisor in the settings of the theorems (curve_over and L(0) finite       *)
(* dimensional, CURVE_LSPACE_FINITE). Riemann's inequality is ?c. !d. d IN   *)
(* Div /\ L(d) finite ==> deg d - ell d <= c.                                *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 27 theorems of this file are kept.  *)

needs "FLT/curvecurve.ml";;

(* ------------------------------------------------------------------------- *)
(* Transcendence degree 1 and separating elements                            *)
(* ------------------------------------------------------------------------- *)

(* A curve over k is not separable algebraic over k: its Kahler module is    *)
(* isomorphic to l, which is not trivial                                     *)
let CURVE_OVER_NOT_SEPARABLE = prove
 (`!k l (h:A->B).
        field l /\ curve_over (k,l) h ==> ~separable_extension (k,l) h`,
  let lemma = prove
   (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_isomorphism r (M,N) f ==> group_isomorphism (FST M,FST N) f`,
    REWRITE_TAC[FORALL_PAIR_THM; module_isomorphism] THEN SIMP_TAC[]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_over] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP lemma) THEN
  REWRITE_TAC[ring_module] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FST(kahler_module (k,l) (h:A->B)) isomorphic_group
    ring_additive_group (l:B ring)`
  MP_TAC THENL
   [REWRITE_TAC[isomorphic_group] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY) THEN
  DISCH_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TRIVIAL_KAHLER_MODULE_SEPARABLE_EXTENSION) THEN
  ASM_REWRITE_TAC[trivial_group; RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `l:B ring` FIELD_NONTRIVIAL) THEN
  MP_TAC(ISPEC `l:B ring` RING_1) THEN ASM_REWRITE_TAC[IN_SING]);;

(* l finitely generated over k is finite over each intermediate field over   *)
(* which it is algebraic                                                     *)
let FINITELY_GENERATED_EXTENSION_ALGEBRAIC_FINITE = prove
 (`!k l (h:A->B) t.
        finitely_generated_extension (k,l) h /\
        IMAGE h (ring_carrier k) SUBSET t /\
        algebraic_extension (subfield_generated l t,l) I
        ==> finite_extension (subfield_generated l t,l) I`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FINITE_EQ_FINITELY_GENERATED_ALGEBRAIC_EXTENSION] THEN
  REWRITE_TAC[finitely_generated_extension] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  EXISTS_TAC `b:B->bool` THEN
  ASM_REWRITE_TAC[IMAGE_I; SUBFIELD_GENERATED_UNION_LEFT] THEN
  REWRITE_TAC[SUBFIELD_GENERATED_SUPERSET] THEN
  MP_TAC(ISPECL [`l:B ring`; `IMAGE (h:A->B) (ring_carrier k) UNION b`;
                 `(t:B->bool) UNION b`] SUBFIELD_GENERATED_MONO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[]);;

(* A place of l containing an intermediate field s that has an element y     *)
(* transcendental over k has degree 0: for p(y) in the maximal ideal, p(y)   *)
(* is a nonzero element of s, so a unit of the place                         *)
let CURVE_PLACE_DEGREE_TRANSCENDENTAL_SUBFIELD = prove
 (`!k l (h:A->B) w s y.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        s subfield_of l /\ IMAGE h (ring_carrier k) SUBSET s /\
        s SUBSET w /\ y IN s /\ transcendental_over (k,l) h y
        ==> curve_place_degree (k,l) h w = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `m = {z:B | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l w) (m:B->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `m:B->bool`] CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l w) = (w:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,subring_generated l w) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN w` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `m:B->bool`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_PLACE_FINITE_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `~p ==> (p <=> ~q) ==> q`) THEN
  DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  REWRITE_TAC[algebraic_extension] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_coset (subring_generated l w) m (y:B)` o
    CONJUNCT2) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (subring_generated l w,
        quotient_ring (subring_generated l w) m)
        (ring_coset (subring_generated l w) (m:B->bool))` THEN
    ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[algebraic_over] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `subring_generated l (w:B->bool)`;
                 `quotient_ring (subring_generated l (w:B->bool)) m`;
                 `h:A->B`; `(:1)`; `\v:1. (y:B)`;
                 `ring_coset (subring_generated l (w:B->bool)) m`;
                 `p:(1->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated l w) m o (\v:1. (y:B)) =
    (\v. ring_coset (subring_generated l w) m y)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `w:B->bool`; `h:A->B`; `(:1)`;
                 `\v:1. (y:B)`; `p:(1->num)->A`]
    POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `m:B->bool`;
                 `poly_extend (k,l) (h:A->B) (\v:1. y) p`]
    RING_COSET_EQ_IDEAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `subring_generated l (w:B->bool)`;
                   `h:A->B`; `p:(1->num)->A`; `\v:1. (y:B)`] POLY_EXTEND) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `w:B->bool`; `h:A->B`; `(:1)`;
                   `\v:1. (y:B)`; `p:(1->num)->A`]
      POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  EXPAND_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `~(poly_extend (k,l) (h:A->B) (\v:1. y) p = ring_0 l)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (k,l) (h:A->B) y` THEN
    REWRITE_TAC[transcendental_over; algebraic_over] THEN
    ASM_SMT_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `poly_extend (k,l) (h:A->B) (\v:1. y) p IN s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `y:B`]
      IMAGE_POLY_EXTEND_1) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (SET_RULE
     `IMAGE (f:((1->num)->A)->B) c = d ==> !x. x IN c ==> f x IN d`)) THEN
    DISCH_THEN(MP_TAC o SPEC `p:(1->num)->A`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
     `(t:B->bool) SUBSET s ==> (x:B) IN t ==> x IN s`) THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->bool`;
                 `poly_extend (k,l) (h:A->B) (\v:1. y) p`]
    IN_SUBFIELD_INV) THEN
  ASM SET_TAC[]);;

(* A curve over a perfect k, finitely generated over k, is finite over some *)
(* k(x) with x transcendental (transcendence degree 1: degree 0 would make   *)
(* the Kahler module trivial, degree 2 or more would give a place of         *)
(* degree 0)                                                                 *)
let CURVE_OVER_TRANSCENDENTAL_EXISTS = prove
 (`!k l (h:A->B).
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h
        ==> ?x. transcendental_over (k,l) h x /\
                finite_extension
                 (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                     I`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [finitely_generated_extension]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `algebraically_spanning (k,l) (h:A->B) b` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_SPANNING; ALGEBRAIC_EXTENSION_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    ALGEBRAICALLY_SPANNING_CONTAINS_TRANSCENDENCE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [transcendence_basis]) THEN
  SUBGOAL_THEN
   `c:B->bool = {} \/ (?x:B. c = {x}) \/
    (?x1 x2:B. x1 IN c /\ x2 IN c /\ ~(x1 = x2))`
  MP_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_SING; NOT_IN_EMPTY] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (DISJ_CASES_THEN2
    (X_CHOOSE_THEN `x:B` SUBST_ALL_TAC)
    (X_CHOOSE_THEN `x1:B` (X_CHOOSE_THEN `x2:B` STRIP_ASSUME_TAC)))) THENL
   [MATCH_MP_TAC(TAUT `F ==> p`) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_OVER_NOT_SEPARABLE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN
    ASM_REWRITE_TAC[algebraic_extension] THEN
    UNDISCH_TAC `algebraically_spanning (k,l) (h:A->B) {}` THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_SPANNING_SPAN; FIELD_IMP_NONTRIVIAL_RING;
                 ALGEBRAIC_SPAN_EMPTY; EMPTY_SUBSET] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
    EXISTS_TAC `x:B` THEN
    UNDISCH_TAC `algebraically_independent (k,l) (h:A->B) {x}` THEN
    REWRITE_TAC[ALGEBRAICALLY_INDEPENDENT_SING] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `algebraically_spanning (k,l) (h:A->B) {x}` THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_SPANNING] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:B) INSERT IMAGE (h:A->B) (ring_carrier k) =
      IMAGE h (ring_carrier k) UNION {x}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `IMAGE (h:A->B) (ring_carrier k) UNION {x:B}`]
      FINITELY_GENERATED_EXTENSION_ALGEBRAIC_FINITE) THEN
    ASM_REWRITE_TAC[SUBSET_UNION];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  SUBGOAL_THEN
   `transcendental_over
     (subfield_generated l
       (IMAGE (h:A->B) (ring_carrier k) UNION (c DELETE x1)),l) I x1`
  ASSUME_TAC THENL
   [UNDISCH_TAC `algebraically_independent (k,l) (h:A->B) c` THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_INDEPENDENT_SPAN; ALGEBRAIC_SPAN_FIELD] THEN
    DISCH_THEN(MP_TAC o SPEC `x1:B` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; transcendental_over] THEN
    DISCH_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated l
       (x1 INSERT IMAGE I (ring_carrier (subfield_generated l
         (IMAGE (h:A->B) (ring_carrier k) UNION (c DELETE x1))))),l) I`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_I; SUBFIELD_GENERATED_INSERT] THEN
    SUBGOAL_THEN
     `(x1:B) INSERT (IMAGE (h:A->B) (ring_carrier k) UNION (c DELETE x1)) =
      IMAGE h (ring_carrier k) UNION c`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `IMAGE (h:A->B) (ring_carrier k) UNION c`]
      FINITELY_GENERATED_EXTENSION_ALGEBRAIC_FINITE) THEN
    ASM_REWRITE_TAC[SUBSET_UNION] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `algebraically_spanning (k,l) (h:A->B) c` THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_SPANNING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated l
      (IMAGE (h:A->B) (ring_carrier k) UNION (c DELETE x1))`;
    `l:B ring`; `I:B->B`; `x1:B`] CURVE_PLACE_EXISTS_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_TAC `w:B->bool`) THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier k) SUBSET
    ring_carrier (subfield_generated l
      (IMAGE h (ring_carrier k) UNION (c DELETE x1)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (subfield_generated l
      (IMAGE (h:A->B) (ring_carrier k) UNION (c DELETE x1))) SUBSET w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated l
        (IMAGE (h:A->B) (ring_carrier k) UNION (c DELETE x1))`;
      `l:B ring`; `I:B->B`; `w:B->bool`] CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[I_THM; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) w` ASSUME_TAC THENL
   [UNDISCH_TAC
     `curve_place
       (subfield_generated l
         (IMAGE (h:A->B) (ring_carrier k) UNION (c DELETE x1)),l) I w` THEN
    REWRITE_TAC[curve_place; I_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:B->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `ring_carrier (subfield_generated l
       (IMAGE (h:A->B) (ring_carrier k) UNION (c DELETE x1)))`; `x2:B`]
    CURVE_PLACE_DEGREE_TRANSCENDENTAL_SUBFIELD) THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM SET_TAC[];
    MATCH_MP_TAC ALGEBRAICALLY_INDEPENDENT_IMP_TRANSCENDENTAL THEN
    EXISTS_TAC `c:B->bool` THEN ASM_REWRITE_TAC[]]);;

let CURVE_OVER_SEPARATING = prove
 (`!k l (h:A->B).
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h
        ==> ?t. transcendental_over (k,l) h t /\
                finite_extension
                 (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
                 I /\
                separable_extension
                 (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
                 I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    FUNCTION_FIELD_SEPARATING) THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_IMP_FIELD_EXTENSION]);;

(* ------------------------------------------------------------------------- *)
(* The degree of the pole divisor of x                                       *)
(* ------------------------------------------------------------------------- *)

(* The pole divisor of x has degree [l:k(x)] (Stichtenoth 1.4.11)            *)
let CURVE_POLE_DIVISOR_DEGREE = prove
 (`!k l (h:A->B) x b.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        b IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag b w = max (&0) (--(curve_ord l w x)))
        ==> curve_divisor_degree (k,l) h b =
            &(extension_degree
               (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
               I)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    RATFUNC_SUBFIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(((1->num)->A)#((1->num)->A)->bool)->B`
    (STRIP_ASSUME_TAC o REWRITE_RULE[o_THM])) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`;
    `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `h:A->B`] CURVE_PLACE_CONG) THEN
  ASM_REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
  ASSUME_TAC THENL [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (fraction_ring(poly_ring (k:A ring) (:1)),
      subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)))
     (g:(((1->num)->A)#((1->num)->A)->bool)->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension (fraction_ring(poly_ring (k:A ring) (:1)),l)
     (g:(((1->num)->A)#((1->num)->A)->bool)->B) /\
    separable_extension (fraction_ring(poly_ring (k:A ring) (:1)),l)
     (g:(((1->num)->A)#((1->num)->A)->bool)->B) /\
    extension_degree (fraction_ring(poly_ring (k:A ring) (:1)),l)
     (g:(((1->num)->A)#((1->num)->A)->bool)->B) =
    extension_degree
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`g:(((1->num)->A)#((1->num)->A)->bool)->B`; `I:B->B`;
        `fraction_ring(poly_ring (k:A ring) (:1))`;
        `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`] FINITE_EXTENSION_TRANS) THEN
      ASM_REWRITE_TAC[I_O_ID];
      MP_TAC(ISPECL
       [`g:(((1->num)->A)#((1->num)->A)->bool)->B`; `I:B->B`;
        `fraction_ring(poly_ring (k:A ring) (:1))`;
        `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`] SEPARABLE_EXTENSION_TRANS) THEN
      ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SEPARABLE_EXTENSION_ISOMORPHISM THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`g:(((1->num)->A)#((1->num)->A)->bool)->B`; `I:B->B`;
        `fraction_ring(poly_ring (k:A ring) (:1))`;
        `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`] EXTENSION_DEGREE_TOWER_LAW) THEN
      ASM_SIMP_TAC[I_O_ID; FINITE_IMP_FIELD_EXTENSION;
                   EXTENSION_DEGREE_ISOMORPHISM; MULT_CLAUSES]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (fraction_ring(poly_ring (k:A ring) (:1)),l)
     (g:(((1->num)->A)#((1->num)->A)->bool)->B)`
  ASSUME_TAC THENL [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `frag_of (ratfunc_place_infty (k:A ring))`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pb")) THEN
  SUBGOAL_THEN
   `b = curve_divisor_pullback
         (k,fraction_ring(poly_ring (k:A ring) (:1)),l)
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
         (g:(((1->num)->A)#((1->num)->A)->bool)->B)
         (frag_of (ratfunc_place_infty k))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `b:(B->bool)frag`;
      `curve_divisor_pullback
        (k,fraction_ring(poly_ring (k:A ring) (:1)),l)
        (ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
        (g:(((1->num)->A)#((1->num)->A)->bool)->B)
        (frag_of (ratfunc_place_infty k))`] CURVE_DIVISOR_EQ) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    USE_THEN "pb" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[DEST_FRAG_OF] THEN
    ABBREV_TAC
     `v = {y | y IN ring_carrier(fraction_ring(poly_ring (k:A ring) (:1))) /\
               (g:(((1->num)->A)#((1->num)->A)->bool)->B) y IN w}` THEN
    SUBGOAL_THEN
     `curve_place (k,fraction_ring(poly_ring (k:A ring) (:1)))
       (ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} o poly_const k) v`
    ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN
      MP_TAC(ISPECL
       [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
        `ring_fractionate (poly_ring (k:A ring) (:1))
           {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
        `g:(((1->num)->A)#((1->num)->A)->bool)->B`; `w:B->bool`]
       CURVE_PLACE_RESTRICT) THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
      `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
      `v:(((1->num)->A)#((1->num)->A)->bool)->bool`; `w:B->bool`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)`]
     CURVE_ORD_RESTRICT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RATFUNC_X] THEN EXPAND_TAC "v" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `v = ratfunc_place_infty (k:A ring)` THENL
     [ASM_SIMP_TAC[RATFUNC_ORD_INFTY_X] THEN
      MATCH_ACCEPT_TAC(INT_ARITH
       `!n:num. max (&0:int) (--(&n * -- &1)) = &n * &1`);
      MP_TAC(ISPECL [`k:A ring`;
                     `v:(((1->num)->A)#((1->num)->A)->bool)->bool`]
        RATFUNC_ORD_X_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC(INT_ARITH
       `!x y:int. &0 <= x ==> max (&0) (--x) = y * &0`) THEN
      MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[INT_POS]];
    MP_TAC(ISPECL
     [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
      `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
      `ratfunc_place_infty (k:A ring)`]
     CURVE_DIVISOR_DEGREE_PULLBACK_PLACE) THEN
    ASM_SIMP_TAC[CURVE_PLACE_RATFUNC_PLACE_INFTY; RATFUNC_PLACE_DEGREE_INFTY;
                 INT_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* A lower bound for dim L(m B + C)                                          *)
(* ------------------------------------------------------------------------- *)

(* Every element of l has finitely many poles when l is finite over k(x) (no *)
(* separability: CURVE_POLES_FINITE over B1's k(x))                          *)
let CURVE_POLES_FINITE_TRANSCENDENTAL = prove
 (`!k l (h:A->B) x y.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        y IN ring_carrier l
        ==> FINITE {w | curve_place (k,l) h w /\ ~(y IN w)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`] RATFUNC_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(((1->num)->A)#((1->num)->A)->bool)->B`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`;
    `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `h:A->B`] CURVE_PLACE_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`] CURVE_POLES_FINITE) THEN
  ASM_SIMP_TAC[RATFUNC_FIELD_EXTENSION] THEN
  X_GEN_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{v | curve_place (k,fraction_ring(poly_ring k (:1)))
          (ring_fractionate (poly_ring k (:1))
             {y | ring_regular (poly_ring k (:1)) y} o poly_const k) v /\
         ~(curve_ord (fraction_ring(poly_ring (k:A ring) (:1))) v z = &0)}`
  THEN
  ASM_SIMP_TAC[RATFUNC_ORD_FINITE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `v:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `~((z:((1->num)->A)#((1->num)->A)->bool) IN v)` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `v:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `z:((1->num)->A)#((1->num)->A)->bool`]
   CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[INT_LE_REFL]);;

(* The pole divisor of any element of l (CURVE_POLE_DIVISOR_EXISTS is the    *)
(* case y = x)                                                               *)
let CURVE_POLE_DIVISOR_EXISTS_GEN = prove
 (`!k l (h:A->B) x y.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        y IN ring_carrier l
        ==> ?d. d IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
                !w. curve_place (k,l) h w
                    ==> dest_frag d w = max (&0) (--(curve_ord l w y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `y:B`]
    CURVE_POLES_FINITE_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC
   `mk_frag (\w. if curve_place (k,l) (h:A->B) w
                 then max (&0) (--(curve_ord l w y)) else &0)` THEN
  SUBGOAL_THEN
   `dest_frag (mk_frag (\w. if curve_place (k,l) (h:A->B) w
                            then max (&0) (--(curve_ord l w y)) else &0)) =
    (\w. if curve_place (k,l) (h:A->B) w
         then max (&0) (--(curve_ord l w y)) else &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{w | curve_place (k,l) (h:A->B) w /\ ~(y IN w)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `w:B->bool` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
    X_GEN_TAC `w:B->bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

(* A divisor C >= 0 with a given finite subset of l inside L(C)              *)
let CURVE_LSPACE_CONTAINS_FINITE_SET = prove
 (`!k l (h:A->B) x s.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        FINITE s /\ s SUBSET ring_carrier l
        ==> ?c. c IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
                (!w. curve_place (k,l) h w ==> &0 <= dest_frag c w) /\
                s SUBSET curve_lspace (k,l) h c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `frag_0:(B->bool)frag` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP_CLOSURE; DEST_FRAG_0; INT_LE_REFL;
                EMPTY_SUBSET];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:B`; `s:B->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `y:B`]
    CURVE_POLE_DIVISOR_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `frag_add c d:(B->bool)frag` THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[DEST_FRAG_ADD] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`)) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_ADD] THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`)) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `curve_lspace (k,l) (h:A->B) c` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_LSPACE_MONO THEN
    REWRITE_TAC[DEST_FRAG_ADD] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`)) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* x^i has no poles beyond m B for i <= m: the arithmetic                    *)
let INT_POLE_ORDER_BOUND = prove
 (`!i m (q:int). i <= m ==> &0 <= &i * q + &m * max (&0) (--q)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `&0 <= (q:int)` THENL
   [SUBGOAL_THEN `max (&0) (--q) = &0:int` SUBST1_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID] THEN
    MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[INT_POS];
    SUBGOAL_THEN `max (&0) (--q) = --q:int` SUBST1_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&i * q + &m * --q = (&m - &i) * --q:int` SUBST1_TAC THENL
     [INT_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC INT_LE_MUL THEN
    ASM_REWRITE_TAC[INT_SUB_LE; INT_OF_NUM_LE] THEN ASM_INT_ARITH_TAC]);;

(* The elements x^i u_j (i <= m, u_j a basis of l over k(x)) lie in          *)
(* L(m B + C) and are independent over k (Stichtenoth 1.4.15)                *)
let CURVE_LSPACE_POLE_LOWER_BOUND = prove
 (`!k l (h:A->B) x b.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        b IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag b w = max (&0) (--(curve_ord l w x)))
        ==> ?c. c IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
                (!w. curve_place (k,l) h w ==> &0 <= dest_frag c w) /\
                !m. finitely_generated_module k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h
                         (frag_add (frag_cmul (&m) b) c)))
                    ==> (m + 1) *
                        extension_degree
                         (subfield_generated l
                           (x INSERT IMAGE h (ring_carrier k)),l) I <=
                        module_dimension k
                         (submodule_generated k (algebra_module (k,l) h)
                           (curve_lspace (k,l) h
                             (frag_add (frag_cmul (&m) b) c)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
  ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (k,subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN REWRITE_TAC[IN_INSERT] THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  UNDISCH_TAC
   `finite_extension
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
  THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(GEN_REWRITE_RULE I [FINITE_EXTENSION_BASIS] th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_independent
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I u /\
    u SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_basis; RING_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `u:B->bool`]
    CURVE_LSPACE_CONTAINS_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:(B->bool)frag` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  ABBREV_TAC `P = IMAGE (\i. ring_pow l (x:B) i) {i | i < (m:num) + 1}` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `(m:num) + 1`]
    TRANSCENDENTAL_POWERS_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `P SUBSET ring_carrier
      (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `x:B`; `i:num`] RING_POW) THEN
    ASM_REWRITE_TAC[RING_POW_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_independent
     (k,subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))) h P`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`;
      `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`; `P:B->bool`] RING_INDEPENDENT_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[I_O_ID; IMAGE_I] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`;
      `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`; `P:B->bool`; `u:B->bool`] RING_INDEPENDENT_TRANS) THEN
  MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`;
      `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`; `P:B->bool`; `u:B->bool`] RING_INDEPENDENT_PRODUCTS) THEN
  ASM_REWRITE_TAC[I_O_ID; I_THM] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `extension_degree
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l) I =
    CARD(u:B->bool)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EXTENSION_DEGREE_EQ_CARD_BASIS THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(P:B->bool) /\ CARD(P:B->bool) = (m:num) + 1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {ring_mul l p y | p IN P /\ y IN u} = ((m:num) + 1) * CARD(u:B->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{ring_mul l p y | p IN P /\ y IN u} =
      IMAGE (\z:B#B. ring_mul l (FST z) (SND z))
            ((P:B->bool) CROSS (u:B->bool))`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
                  IN_CROSS] THEN MESON_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_CROSS] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`p1:B`; `y1:B`; `p2:B`; `y2:B`] THEN
      STRIP_TAC THEN UNDISCH_TAC `ring_mul l p1 y1:B = ring_mul l p2 y2` THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[CARD_CROSS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{ring_mul l p y | p IN P /\ y IN u} SUBSET
    curve_lspace (k,l) (h:A->B) (frag_add (frag_cmul (&m) b) c)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_LSPACE_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_CMUL] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISJ2_TAC] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                   `i:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC INT_POLE_ORDER_BOUND THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_add (frag_cmul (&m) b) c:(B->bool)frag`]
    CURVE_LSPACE_SUBMODULE_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_add (frag_cmul (&m) b) c:(B->bool)frag`]
    CURVE_LSPACE_SUBMODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] MODULE_ALGEBRA_MODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `{ring_mul (l:B ring) p y | p IN P /\ y IN u}`]
    MODULE_INDEPENDENT_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[algebra_module] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (ring_additive_group l)
      (curve_lspace (k,l) (h:A->B) (frag_add (frag_cmul (&m) b) c))`;
    `\a x. ring_mul l ((h:A->B) a) x`;
    `{ring_mul (l:B ring) p y | p IN P /\ y IN u}`]
   MODULE_INDEPENDENT_CARD_LE_DIMENSION) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; MODULE_INDEPENDENT_SUBGROUP_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* Moving a divisor below a multiple of the pole divisor of x                *)
(* ------------------------------------------------------------------------- *)

(* A place w of l over B1's k(x) (through g) restricts to the place          *)
(* {z | g z IN w} of k(x), with ord_w (g y) = e ord y there for some         *)
(* e > 0 (CURVE_PLACE_RESTRICT, CURVE_ORD_RESTRICT,                          *)
(* CURVE_RAMIFICATION_INDEX_POS)                                             *)
let RATFUNC_PLACE_RESTRICT_ORD = prove
 (`!(k:A ring) (l:B ring) g w.
        field k /\ finite_extension (fraction_ring(poly_ring k (:1)),l) g /\
        curve_place (k,l)
         (g o ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w
        ==> curve_place (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
             {z | z IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
                  g z IN w} /\
            ?e. 0 < e /\
                !y. y IN ring_carrier(fraction_ring(poly_ring k (:1)))
                    ==> curve_ord l w (g y) =
                        &e * curve_ord (fraction_ring(poly_ring k (:1)))
                              {z | z IN ring_carrier
                                         (fraction_ring(poly_ring k (:1))) /\
                                   g z IN w} y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (fraction_ring(poly_ring (k:A ring) (:1)),l)
     (g:(((1->num)->A)#((1->num)->A)->bool)->B)`
  ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
      `g:(((1->num)->A)#((1->num)->A)->bool)->B`; `w:B->bool`]
     CURVE_PLACE_RESTRICT) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(fraction_ring(poly_ring (k:A ring) (:1)))
        ==> ((g:(((1->num)->A)#((1->num)->A)->bool)->B) y IN w <=>
             y IN {z | z IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
                       g z IN w})`
  ASSUME_TAC THENL [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  EXISTS_TAC
   `ramification_index
     (subring_generated (fraction_ring(poly_ring (k:A ring) (:1)))
       {z | z IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
            (g:(((1->num)->A)#((1->num)->A)->bool)->B) z IN w},
      subring_generated l w) g
     {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
      `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
      `{z | z IN ring_carrier(fraction_ring(poly_ring (k:A ring) (:1))) /\
            (g:(((1->num)->A)#((1->num)->A)->bool)->B) z IN w}`;
      `w:B->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
      `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
      `{z | z IN ring_carrier(fraction_ring(poly_ring (k:A ring) (:1))) /\
            (g:(((1->num)->A)#((1->num)->A)->bool)->B) z IN w}`;
      `w:B->bool`; `y:((1->num)->A)#((1->num)->A)->bool`]
     CURVE_ORD_RESTRICT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* One place v: frag_of v - div z <= m B for some nonzero z. If x is in      *)
(* v, then v lies over the place of an irreducible p of k[x], and            *)
(* z = g(p), m = deg p work; otherwise z = 1 and m = 1.                      *)
let CURVE_DIVISOR_SHIFT_BELOW_POLES_PLACE = prove
 (`!k l (h:A->B) x b v.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        (!w. curve_place (k,l) h w
             ==> dest_frag b w = max (&0) (--(curve_ord l w x))) /\
        curve_place (k,l) h v
        ==> ?z m. z IN ring_carrier l /\ ~(z = ring_0 l) /\
                  !w. curve_place (k,l) h w
                      ==> dest_frag (frag_of v) w - curve_ord l w z <=
                          &m * dest_frag b w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ ~(x = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[transcendental_over; ALGEBRAIC_OVER_0]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  REWRITE_TAC[DEST_FRAG_OF] THEN
  ASM_CASES_TAC `(x:B) IN v` THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`ring_1 l:B`; `1:num`] THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; INT_MUL_LID] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_ORD_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `x:B`]
        CURVE_PLACE_MEM_ORD) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      INT_ARITH_TAC]] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`] RATFUNC_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(((1->num)->A)#((1->num)->A)->bool)->B`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`;
    `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `h:A->B`] CURVE_PLACE_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_monomorphism (fraction_ring(poly_ring (k:A ring) (:1)),l)
     (g:(((1->num)->A)#((1->num)->A)->bool)->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> curve_place (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
             {z | z IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
                  (g:(((1->num)->A)#((1->num)->A)->bool)->B) z IN w} /\
            ?e. 0 < e /\
                !y. y IN ring_carrier(fraction_ring(poly_ring k (:1)))
                    ==> curve_ord l w (g y) =
                        &e * curve_ord (fraction_ring(poly_ring k (:1)))
                              {z | z IN ring_carrier
                                         (fraction_ring(poly_ring k (:1))) /\
                                   g z IN w} y`
  (LABEL_TAC "rd") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RATFUNC_PLACE_RESTRICT_ORD
       THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "rd" (MP_TAC o SPEC `v:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ev:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ordv")))) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{z | z IN ring_carrier(fraction_ring(poly_ring (k:A ring) (:1))) /\
          (g:(((1->num)->A)#((1->num)->A)->bool)->B) z IN v}`]
   RATFUNC_PLACE_X) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RATFUNC_X] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `(g:(((1->num)->A)#((1->num)->A)->bool)->B)
     (ring_fractionate (poly_ring (k:A ring) (:1))
        {y | ring_regular (poly_ring k (:1)) y} p)` THEN
  EXISTS_TAC `poly_deg (k:A ring) (p:(1->num)->A)` THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  USE_THEN "rd" (MP_TAC o SPEC `w:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `R = {z | z IN ring_carrier(fraction_ring(poly_ring (k:A ring) (:1))) /\
             (g:(((1->num)->A)#((1->num)->A)->bool)->B) z IN w}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `e:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ordw")))) THEN
  REMOVE_THEN "ordw" (fun th ->
    MP_TAC(SPEC `ring_fractionate (poly_ring (k:A ring) (:1))
                   {y | ring_regular (poly_ring k (:1)) y} p` th) THEN
    MP_TAC(SPEC `ring_fractionate (poly_ring (k:A ring) (:1))
                   {y | ring_regular (poly_ring k (:1)) y}
                   (poly_var k one)` th)) THEN
  ASM_SIMP_TAC[RATFUNC_X] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &e:int` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `(x:B) IN w` THENL
   [SUBGOAL_THEN
     `ring_fractionate (poly_ring (k:A ring) (:1))
        {y | ring_regular (poly_ring k (:1)) y} (poly_var k one) IN R`
    ASSUME_TAC THENL
     [EXPAND_TAC "R" THEN ASM_SIMP_TAC[IN_ELIM_THM; RATFUNC_X]; ALL_TAC] THEN
    SUBGOAL_THEN `~(R = ratfunc_place_infty (k:A ring))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
        `ring_fractionate (poly_ring (k:A ring) (:1))
           {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
        `ratfunc_place_infty (k:A ring)`;
        `ring_fractionate (poly_ring (k:A ring) (:1))
           {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)`]
       CURVE_PLACE_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RATFUNC_ORD_INFTY_X] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
      `R:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} p`]
     CURVE_PLACE_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RATFUNC_POLY_IN_PLACE] THEN DISCH_TAC THEN
    MATCH_MP_TAC(INT_ARITH `!a c:int. a <= &0 /\ &0 <= c ==> a <= c`) THEN
    CONJ_TAC THENL
     [COND_CASES_TAC THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        SUBGOAL_THEN `R = ratfunc_place (k:A ring) p` SUBST_ALL_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RATFUNC_ORD_PLACE_SELF] THEN ASM_INT_ARITH_TAC;
        MATCH_MP_TAC(INT_ARITH `!y:int. &0 <= y ==> &0 - y <= &0`) THEN
        MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[INT_POS]];
      MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_POS] THEN
      MATCH_ACCEPT_TAC(INT_ARITH `!y:int. &0 <= max (&0) y`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_fractionate (poly_ring (k:A ring) (:1))
        {y | ring_regular (poly_ring k (:1)) y} (poly_var k one) IN R)`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[IN_ELIM_THM; RATFUNC_X]; ALL_TAC] THEN
  SUBGOAL_THEN `R = ratfunc_place_infty (k:A ring)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC RATFUNC_PLACE_NOT_X THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(w:B->bool = v)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RATFUNC_ORD_INFTY_X; RATFUNC_ORD_INFTY_POLY] THEN
  INT_ARITH_TAC);;

(* Every divisor moves below a multiple of the pole divisor of x             *)
(* (Stichtenoth 1.4.16): a - div z <= m b for some nonzero z                 *)
let CURVE_DIVISOR_SHIFT_BELOW_POLES = prove
 (`!k l (h:A->B) x a b.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        a IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        b IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag b w = max (&0) (--(curve_ord l w x)))
        ==> ?z m. z IN ring_carrier l /\ ~(z = ring_0 l) /\
                  !w. curve_place (k,l) h w
                      ==> dest_frag a w - curve_ord l w z <= &m * dest_frag b
                          w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w ==> &0 <= dest_frag b w`
  ASSUME_TAC THENL [ASM_SIMP_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN
        group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        ==> (?z m. z IN ring_carrier l /\ ~(z = ring_0 l) /\
                   !w. curve_place (k,l) h w
                       ==> dest_frag a w - curve_ord l w z <=
                           &m * dest_frag b w) /\
            (?z m. z IN ring_carrier l /\ ~(z = ring_0 l) /\
                   !w. curve_place (k,l) h w
                       ==> --(dest_frag a w) - curve_ord l w z <=
                           &m * dest_frag b w)`
  (fun th -> DISCH_THEN(MP_TAC o MATCH_MP th) THEN SIMP_TAC[]) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w ==> curve_ord l w (ring_1 l) = &0`
  ASSUME_TAC THENL [ASM_MESON_TAC[CURVE_ORD_1]; ALL_TAC] THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[DEST_FRAG_0] THEN CONJ_TAC THEN
    MAP_EVERY EXISTS_TAC [`ring_1 l:B`; `0:num`] THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
                     `b:(B->bool)frag`; `v:B->bool`]
                         CURVE_DIVISOR_SHIFT_BELOW_POLES_PLACE) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`ring_1 l:B`; `0:num`] THEN
      ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; DEST_FRAG_OF] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN INT_ARITH_TAC]] THEN
  MAP_EVERY X_GEN_TAC [`d1:(B->bool)frag`; `d2:(B->bool)frag`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `z1:B` (X_CHOOSE_THEN `m1:num` STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `z2:B` (X_CHOOSE_THEN `m2:num` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `z3:B` (X_CHOOSE_THEN `m3:num` STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `z4:B`
         (X_CHOOSE_THEN `m4:num` STRIP_ASSUME_TAC)))))) THEN
  REWRITE_TAC[DEST_FRAG_SUB] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`ring_mul l z1 z4:B`; `m1 + m4:num`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; ASM_SIMP_TAC[FIELD_MUL_EQ_0]; ALL_TAC] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `z1:B`;
                   `z4:B`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`)) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD; INT_ADD_RDISTRIB] THEN
    INT_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`ring_mul l z2 z3:B`; `m2 + m3:num`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; ASM_SIMP_TAC[FIELD_MUL_EQ_0]; ALL_TAC] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `z2:B`;
                   `z3:B`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`)) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD; INT_ADD_RDISTRIB] THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Riemann's inequality and the genus                                        *)
(* ------------------------------------------------------------------------- *)

(* Riemann's inequality: deg D - ell D is bounded (Stichtenoth 1.4.14)       *)
let CURVE_RIEMANN_BOUNDED = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> ?c. !d. d IN group_carrier
                          (free_abelian_group {w | curve_place (k,l) h w}) /\
                    finitely_generated_module k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h d))
                    ==> curve_divisor_degree (k,l) h d -
                        &(module_dimension k
                           (submodule_generated k (algebra_module (k,l) h)
                             (curve_lspace (k,l) h d))) <= c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_HAS_PRINCIPAL_DIVISORS_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pd") THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w ==> ~(curve_place_degree (k,l) h w = 0)`
  (LABEL_TAC "nz") THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`]
      CURVE_PLACE_DEGREE_NONZERO_FUNCTION_FIELD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_LSPACE_ZERO_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_POLE_DIVISOR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `b:(B->bool)frag`]
    CURVE_POLE_DIVISOR_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `b:(B->bool)frag`]
    CURVE_LSPACE_POLE_LOWER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(B->bool)frag` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cn") (LABEL_TAC "lb")))) THEN
  ABBREV_TAC
   `n = extension_degree
         (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l)
         I` THEN
  EXISTS_TAC `curve_divisor_degree (k,l) (h:A->B) c - &n` THEN
  X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `d:(B->bool)frag`;
                 `b:(B->bool)frag`] CURVE_DIVISOR_SHIFT_BELOW_POLES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `m:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "sh"))))) THEN
  USE_THEN "pd" (MP_TAC o SPEC `z:B` o
    REWRITE_RULE[curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(B->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pz")
     ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `frag_sub d (p:(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    frag_add (frag_cmul (&m) b) (c:(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    frag_sub (frag_add (frag_cmul (&m) b) c) (frag_sub d (p:(B->bool)frag)) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_add (frag_cmul (&m) b) c)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_sub d (p:(B->bool)frag)`;
                 `frag_add (frag_cmul (&m) b) (c:(B->bool)frag)`]
    CURVE_LSPACE_DIMENSION_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `w:B->bool` THEN
    DISCH_THEN(LABEL_TAC "wp") THENL
     [REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_ADD; DEST_FRAG_CMUL] THEN
      USE_THEN "wp" (fun wp ->
        USE_THEN "pz" (fun th -> REWRITE_TAC[MATCH_MP th wp]) THEN
        MAP_EVERY (fun s -> USE_THEN s (MP_TAC o C MATCH_MP wp))
         ["sh"; "cn"]) THEN
      INT_ARITH_TAC;
      USE_THEN "nz" MATCH_MP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`;
        `frag_sub (frag_add (frag_cmul (&m) b) c)
                  (frag_sub d (p:(B->bool)frag))`]
       CURVE_DIVISOR_SUPPORT_PLACE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_sub d (p:(B->bool)frag)`; `p:(B->bool)frag`; `z:B`]
    CURVE_LSPACE_DIMENSION_PRINCIPAL) THEN
  ASM_REWRITE_TAC[FRAG_MODULE
   `frag_add (frag_sub d p) (p:(B->bool)frag) = d`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "lb" (MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; CURVE_DIVISOR_DEGREE_SUB;
              CURVE_DIVISOR_DEGREE_CMUL] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL;
              GSYM INT_OF_NUM_ADD] THEN
  INT_ARITH_TAC);;

let CURVE_GENUS_REACHED_EXISTS = prove
 (`!k l (h:A->B) c.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= c)
        ==> ?g d0. d0 IN group_carrier
                          (free_abelian_group {w | curve_place (k,l) h w}) /\
                   finitely_generated_module k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d0)) /\
                   curve_divisor_degree (k,l) h d0 -
                   &(module_dimension k
                      (submodule_generated k (algebra_module (k,l) h)
                        (curve_lspace (k,l) h d0))) = g - &1 /\
                   (!d. d IN group_carrier
                              (free_abelian_group {w | curve_place (k,l) h w})
                                  /\
                        finitely_generated_module k
                         (submodule_generated k (algebra_module (k,l) h)
                           (curve_lspace (k,l) h d))
                        ==> curve_divisor_degree (k,l) h d -
                            &(module_dimension k
                               (submodule_generated k (algebra_module (k,l) h)
                                 (curve_lspace (k,l) h d))) <= g - &1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd")))) THEN
  MP_TAC(BETA_RULE(ISPEC
   `\n:num. ?d. d IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
                /\
                finitely_generated_module k
                 (submodule_generated k (algebra_module (k,l) h)
                   (curve_lspace (k,l) h d)) /\
                c - (curve_divisor_degree (k,l) h d -
                     &(module_dimension k
                        (submodule_generated k (algebra_module (k,l) h)
                          (curve_lspace (k,l) h d)))) = &n`
   num_WOP)) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN
    EXISTS_TAC `frag_0:(B->bool)frag` THEN
    ASM_REWRITE_TAC[FREE_ABELIAN_GROUP_CLOSURE; INT_OF_NUM_EXISTS;
                    INT_SUB_LE] THEN
    USE_THEN "bd" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FREE_ABELIAN_GROUP_CLOSURE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d0:(B->bool)frag` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))))
   (LABEL_TAC "min"))) THEN
  MAP_EVERY EXISTS_TAC [`c - &n + &1:int`; `d0:(B->bool)frag`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "eq" MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?m. c - (curve_divisor_degree (k,l) (h:A->B) d -
             &(module_dimension k
                (submodule_generated k (algebra_module (k,l) h)
                  (curve_lspace (k,l) h d)))) = &m`
  (X_CHOOSE_THEN `m:num` (LABEL_TAC "m")) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS; INT_SUB_LE] THEN
    USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "min" (MP_TAC o SPEC `m:num`) THEN
  MATCH_MP_TAC(TAUT `(~p ==> r) /\ q ==> (p ==> ~q) ==> r`) THEN
  CONJ_TAC THENL
   [USE_THEN "m" MP_TAC THEN REWRITE_TAC[NOT_LT; GSYM INT_OF_NUM_LE] THEN
    INT_ARITH_TAC;
    EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[]]);;

(* The genus exists for l finite and separable over k(x)                     *)
let CURVE_GENUS_EXISTS_TRANSCENDENTAL = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> (?w. curve_place (k,l) h w) /\
            finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h frag_0)) /\
            ?g d0. d0 IN group_carrier
                          (free_abelian_group {w | curve_place (k,l) h w}) /\
                   finitely_generated_module k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d0)) /\
                   curve_divisor_degree (k,l) h d0 -
                   &(module_dimension k
                      (submodule_generated k (algebra_module (k,l) h)
                        (curve_lspace (k,l) h d0))) = g - &1 /\
                   (!d. d IN group_carrier
                              (free_abelian_group {w | curve_place (k,l) h w})
                                  /\
                        finitely_generated_module k
                         (submodule_generated k (algebra_module (k,l) h)
                           (curve_lspace (k,l) h d))
                        ==> curve_divisor_degree (k,l) h d -
                            &(module_dimension k
                               (submodule_generated k (algebra_module (k,l) h)
                                 (curve_lspace (k,l) h d))) <= g - &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_LSPACE_ZERO_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      CURVE_PLACE_EXISTS_FUNCTION_FIELD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_RIEMANN_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:int`) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_OVER_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:int`]
    CURVE_GENUS_REACHED_EXISTS) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_GENUS_EXISTS = prove
 (`!k l (h:A->B).
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h
        ==> (?w. curve_place (k,l) h w) /\
            finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h frag_0)) /\
            ?g d0. d0 IN group_carrier
                          (free_abelian_group {w | curve_place (k,l) h w}) /\
                   finitely_generated_module k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d0)) /\
                   curve_divisor_degree (k,l) h d0 -
                   &(module_dimension k
                      (submodule_generated k (algebra_module (k,l) h)
                        (curve_lspace (k,l) h d0))) = g - &1 /\
                   (!d. d IN group_carrier
                              (free_abelian_group {w | curve_place (k,l) h w})
                                  /\
                        finitely_generated_module k
                         (submodule_generated k (algebra_module (k,l) h)
                           (curve_lspace (k,l) h d))
                        ==> curve_divisor_degree (k,l) h d -
                            &(module_dimension k
                               (submodule_generated k (algebra_module (k,l) h)
                                 (curve_lspace (k,l) h d))) <= g - &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_SEPARATING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    CURVE_GENUS_EXISTS_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Divisors reaching the genus                                               *)
(* ------------------------------------------------------------------------- *)

(* A nonzero dimension of L(D) gives a nonzero element of L(D)               *)
let CURVE_LSPACE_DIMENSION_NONZERO = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h /\
        ~(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d)) = 0)
        ==> ?z. z IN curve_lspace (k,l) h d /\ ~(z = ring_0 l)`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ ~q ==> r <=> p /\ ~r ==> q`] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h d)`] MODULE_DIMENSION_TRIVIAL) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[field_extension];
    MATCH_MP_TAC MODULE_SUBMODULE_GENERATED THEN
    MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP CURVE_LSPACE_SUBMODULE_GENERATED th]) THEN
    REWRITE_TAC[FST] THEN
    MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET; IN_SING]]);;

let CURVE_GENUS_REACHED_GE = prove
 (`!k l (h:A->B) g d0 d.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag d0 w <= dest_frag d w)
        ==> curve_divisor_degree (k,l) h d -
            &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d))) = g - &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h d))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d0:(B->bool)frag`;
                 `d:(B->bool)frag`] CURVE_LSPACE_DIMENSION_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `frag_sub d d0 IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
    MP_TAC THENL [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `curve_divisor_degree (k,l) (h:A->B) d0 -
    &(module_dimension k
       (submodule_generated k (algebra_module (k,l) h)
         (curve_lspace (k,l) h d0))) = g - &1` THEN
  INT_ARITH_TAC);;

let CURVE_GENUS_REACHED_MULTIPLE = prove
 (`!k l (h:A->B) g d0 q.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        curve_place (k,l) h q
        ==> ?n. frag_cmul (&n) (frag_of q) IN
                group_carrier(free_abelian_group {w | curve_place (k,l) h w})
                    /\
                finitely_generated_module k
                 (submodule_generated k (algebra_module (k,l) h)
                   (curve_lspace (k,l) h (frag_cmul (&n) (frag_of q)))) /\
                curve_divisor_degree (k,l) h (frag_cmul (&n) (frag_of q)) -
                &(module_dimension k
                   (submodule_generated k (algebra_module (k,l) h)
                     (curve_lspace (k,l) h (frag_cmul (&n) (frag_of q))))) =
                g - &1 /\
                (!d. d IN group_carrier
                           (free_abelian_group {w | curve_place (k,l) h w}) /\
                     finitely_generated_module k
                      (submodule_generated k (algebra_module (k,l) h)
                        (curve_lspace (k,l) h d))
                     ==> curve_divisor_degree (k,l) h d -
                         &(module_dimension k
                            (submodule_generated k (algebra_module (k,l) h)
                              (curve_lspace (k,l) h d))) <= g - &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  SUBGOAL_THEN `?n:num. curve_divisor_degree (k,l) (h:A->B) d0 + g <= &n`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `num_of_int(abs(curve_divisor_degree (k,l) (h:A->B) d0 + g))` THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN
  SUBGOAL_THEN
   `frag_cmul (&n) (frag_of q) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    frag_sub (frag_cmul (&n) (frag_of q)) d0 IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_LSPACE_FINITE] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_sub (frag_cmul (&n) (frag_of q)) (d0:(B->bool)frag)`]
    CURVE_LSPACE_DIMENSION_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC
     `frag_sub (frag_cmul (&n) (frag_of q)) (d0:(B->bool)frag)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[CURVE_LSPACE_FINITE]; ALL_TAC] THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_SINGLE] THEN
    SUBGOAL_THEN
     `&0:int <= &n * (&(curve_place_degree (k,l) (h:A->B) q) - &1)`
    MP_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN
      REWRITE_TAC[INT_POS; INT_SUB_LE; INT_OF_NUM_LE] THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`];
      ALL_TAC] THEN
    UNDISCH_TAC `curve_divisor_degree (k,l) (h:A->B) d0 + g <= &n` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2
    (MP_TAC o REWRITE_RULE[curve_lspace; IN_ELIM_THM]) ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:B` o
    GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frag_sub d0 p IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_degree (k,l) (h:A->B) (frag_sub d0 p) -
    &(module_dimension k
       (submodule_generated k (algebra_module (k,l) h)
         (curve_lspace (k,l) h (frag_sub d0 p)))) = g - &1`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; INT_SUB_RZERO] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `frag_sub d0 (p:(B->bool)frag)`; `p:(B->bool)frag`; `z:B`]
      CURVE_LSPACE_DIMENSION_PRINCIPAL) THEN
    ASM_REWRITE_TAC[FRAG_MODULE
     `frag_add (frag_sub d0 p) p:(B->bool)frag = d0`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> dest_frag (frag_sub d0 p) w <=
            dest_frag (frag_cmul (&n) (frag_of q)) w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o
      check (free_in `p:(B->bool)frag` o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o
      check (free_in `z:B` o concl)) THEN
    ASM_REWRITE_TAC[DEST_FRAG_SUB] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `frag_sub d0 (p:(B->bool)frag)`;
                 `frag_cmul (&n) (frag_of(q:B->bool))`]
    CURVE_GENUS_REACHED_GE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CURVE_LSPACE_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* Transcendental elements; the curve criterion                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_POLE_EXISTS = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> ?w. curve_place (k,l) h w /\ curve_ord l w x < &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`] RATFUNC_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(((1->num)->A)#((1->num)->A)->bool)->B`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `ratfunc_place_infty (k:A ring)`] CURVE_PLACE_RESTRICT_EXISTS) THEN
  ASM_SIMP_TAC[CURVE_PLACE_RATFUNC_PLACE_INFTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:B->bool` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`;
    `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `h:A->B`] CURVE_PLACE_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
                 `g:(((1->num)->A)#((1->num)->A)->bool)->B`; `w:B->bool`]
    RATFUNC_PLACE_RESTRICT_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `ring_fractionate (poly_ring (k:A ring) (:1))
                     {y | ring_regular (poly_ring k (:1)) y}
                     (poly_var k one)`)) o CONJUNCT2) THEN
  ASM_SIMP_TAC[RATFUNC_X; RATFUNC_ORD_INFTY_X] THEN
  DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `0 < (e:num)` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  INT_ARITH_TAC);;

(* A transcendence basis of a curve finitely generated over k has at most    *)
(* one element: for x1, x2 distinct in it, l is finite over K'(x1) with      *)
(* K' = k(c - {x1}), and a place of l over K' has degree 0 over k since it   *)
(* contains x2 (the argument of CURVE_OVER_TRANSCENDENTAL_EXISTS)            *)
let CURVE_OVER_TRANSCENDENCE_BASIS_AT_MOST_ONE = prove
 (`!k l (h:A->B) c x1 x2.
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        transcendence_basis (k,l) h c /\ x1 IN c /\ x2 IN c
        ==> x1 = x2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENCE_BASIS_IMP_SUBSET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [transcendence_basis]) THEN
  ASM_CASES_TAC `x1:B = x2` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `transcendental_over
     (subfield_generated l
       (IMAGE (h:A->B) (ring_carrier k) UNION (c DELETE x1)),l) I x1`
  ASSUME_TAC THENL
   [UNDISCH_TAC `algebraically_independent (k,l) (h:A->B) c` THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_INDEPENDENT_SPAN; ALGEBRAIC_SPAN_FIELD] THEN
    DISCH_THEN(MP_TAC o SPEC `x1:B`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; transcendental_over] THEN
    DISCH_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated l
       (x1 INSERT IMAGE I (ring_carrier (subfield_generated l
         (IMAGE (h:A->B) (ring_carrier k) UNION (c DELETE x1))))),l) I`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_I; SUBFIELD_GENERATED_INSERT] THEN
    SUBGOAL_THEN
     `(x1:B) INSERT (IMAGE (h:A->B) (ring_carrier k) UNION (c DELETE x1)) =
      IMAGE h (ring_carrier k) UNION c`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `IMAGE (h:A->B) (ring_carrier k) UNION c`]
      FINITELY_GENERATED_EXTENSION_ALGEBRAIC_FINITE) THEN
    ASM_REWRITE_TAC[SUBSET_UNION] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `algebraically_spanning (k,l) (h:A->B) c` THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_SPANNING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated l
      (IMAGE (h:A->B) (ring_carrier k) UNION (c DELETE x1))`;
    `l:B ring`; `I:B->B`; `x1:B`] CURVE_PLACE_EXISTS_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_TAC `w:B->bool`) THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier k) SUBSET
    ring_carrier (subfield_generated l
      (IMAGE h (ring_carrier k) UNION (c DELETE x1)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (subfield_generated l
      (IMAGE (h:A->B) (ring_carrier k) UNION (c DELETE x1))) SUBSET w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated l
        (IMAGE (h:A->B) (ring_carrier k) UNION (c DELETE x1))`;
      `l:B ring`; `I:B->B`; `w:B->bool`] CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[I_THM; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) w` ASSUME_TAC THENL
   [UNDISCH_TAC
     `curve_place
       (subfield_generated l
         (IMAGE (h:A->B) (ring_carrier k) UNION (c DELETE x1)),l) I w` THEN
    REWRITE_TAC[curve_place; I_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:B->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `ring_carrier (subfield_generated l
       (IMAGE (h:A->B) (ring_carrier k) UNION (c DELETE x1)))`; `x2:B`]
    CURVE_PLACE_DEGREE_TRANSCENDENTAL_SUBFIELD) THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM SET_TAC[];
    MATCH_MP_TAC ALGEBRAICALLY_INDEPENDENT_IMP_TRANSCENDENTAL THEN
    EXISTS_TAC `c:B->bool` THEN ASM_REWRITE_TAC[]]);;

let CURVE_OVER_FINITE_TRANSCENDENTAL = prove
 (`!k l (h:A->B) t.
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        transcendental_over (k,l) h t
        ==> finite_extension
             (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [finitely_generated_extension]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `algebraically_spanning (k,l) (h:A->B) b` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_SPANNING; ALGEBRAIC_EXTENSION_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`algebraic_matroid (k,l) (h:A->B)`; `{t:B}`; `b:B->bool`]
    MATROID_INTERMEDIATE_BASIS) THEN
  ASM_SIMP_TAC[ALGEBRAIC_MATROID_INDEPENDENT; ALGEBRAIC_MATROID_SPANNING;
               ALGEBRAIC_MATROID_BASIS; ALGEBRAICALLY_INDEPENDENT_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `c = {t:B}` SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `y:B` THEN
    EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM SET_TAC[]] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:B->bool`; `y:B`;
                   `t:B`] CURVE_OVER_TRANSCENDENCE_BASIS_AT_MOST_ONE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `transcendence_basis (k,l) (h:A->B) {t}` THEN
  ASM_SIMP_TAC[transcendence_basis; ALGEBRAICALLY_SPANNING] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k) =
    IMAGE h (ring_carrier k) UNION {t}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `IMAGE (h:A->B) (ring_carrier k) UNION {t:B}`]
    FINITELY_GENERATED_EXTENSION_ALGEBRAIC_FINITE) THEN
  ASM_REWRITE_TAC[SUBSET_UNION]);;
