(* ========================================================================= *)
(* Degrees and the genus under constant field extensions, with no new        *)
(* constant. For k perfect, k'/k algebraic, l' = l[k'] and the constants of  *)
(* l in k, the places of l' over a place v have degrees over k' summing to   *)
(* deg v, so the pullback of divisors preserves degrees; for k'/k finite     *)
(* separable the genus is preserved (here for any algebraic separable k'/k   *)
(* in CURVE_CONSTANT_EXTENSION_GENUS_SEPARABLE).                             *)
(*                                                                           *)
(* Degrees: for k' finite, the power layer                                   *)
(* CURVE_CONSTANT_EXTENSION_POWER_LAYER gives [l':l] = [k':k] = n and        *)
(* CURVE_CONSTANT_EXTENSION_UNRAMIFIED gives e = 1; the degree of each place *)
(* over k is n times its degree over k', and the fundamental identity gives  *)
(* the sum (CURVE_CONSTANT_EXTENSION_FIBRE_DEGREE_SUM_FINITE). In general    *)
(* the degree over k' of a fibre place is the least degree of a polynomial   *)
(* over k' killing the residue of a primitive element of k(v)                *)
(* (CURVE_PLACE_DEGREE_MINPOLY); a finite layer containing those             *)
(* coefficients and separating the fibre gives a degree-preserving bijection *)
(* of fibres (CURVE_CONSTANT_EXTENSION_RESTRICT_LAYER). Genus: with a        *)
(* transcendental element and the genus data on both curves                  *)
(* (CURVE_GENUS_DATA_TRANSCENDENTAL), ell is preserved through the L-space   *)
(* span and linear disjointness (CURVE_CONSTANT_EXTENSION_ELL_EQ), and       *)
(* comparing the genus formulas at n P and (n + 1) P on both curves gives    *)
(* both deg' pullback(P) = deg P and g' = g (CURVE_GENUS_COMPARE_ARITH),     *)
(* with no perfect field.                                                    *)
(*                                                                           *)
(* Some hypotheses are kept where the proofs do not need them                *)
(* (CURVE_CONSTANT_EXTENSION_FIBRE_DEGREE_SUM does not use finite            *)
(* generation; the genus theorem needs neither finite_extension (k,k') i nor *)
(* algebraic_extension (l,l') j beyond separability and generation).         *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 23 theorems of this file are kept.  *)

needs "FLT/curveconstlspace.ml";;

(* ------------------------------------------------------------------------- *)
(* Degrees of fibres and of pulled-back divisors                             *)
(* ------------------------------------------------------------------------- *)

(* The residue of a polynomial value is the polynomial evaluated at the      *)
(* residue                                                                   *)
let RING_COSET_POLY_EXTEND = prove
 (`!k l (h:A->B) w m t g.
        ring_homomorphism (k,l) h /\ w subring_of l /\
        (!c. c IN ring_carrier k ==> h c IN w) /\
        ring_ideal (subring_generated l w) m /\ t IN w /\
        g IN ring_carrier(poly_ring k (:1))
        ==> poly_extend (k,l) h (\u. t) g IN w /\
            ring_coset (subring_generated l w) m
              (poly_extend (k,l) h (\u. t) g) =
            poly_extend (k,quotient_ring (subring_generated l w) m)
              (ring_coset (subring_generated l w) m o h)
              (\u. ring_coset (subring_generated l w) m t) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k,subring_generated l w) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `w:B->bool`; `h:A->B`; `(:1)`;
                 `\u:1. (t:B)`; `g:(1->num)->A`]
    POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `subring_generated l (w:B->bool)`; `h:A->B`;
                   `g:(1->num)->A`; `\u:1. (t:B)`] POLY_EXTEND) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subring_generated l (w:B->bool)`;
                 `quotient_ring (subring_generated l w) (m:B->bool)`;
                 `h:A->B`; `(:1)`; `\u:1. (t:B)`;
                 `ring_coset (subring_generated l w) (m:B->bool)`;
                 `g:(1->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM]);;

(* Over a perfect k a place of finite degree has an element t whose residue  *)
(* generates the residue field: every y in v is a polynomial in t modulo m_v *)
(* and t is a root of a nonzero polynomial modulo m_v                        *)
let CURVE_RESIDUE_FIELD_PRIMITIVE = prove
 (`!k l (h:A->B) v.
        field_extension (k,l) h /\ perfect_field k /\ curve_place (k,l) h v /\
        ~(curve_place_degree (k,l) h v = 0)
        ==> ?t. t IN v /\
                (?p. p IN ring_carrier(poly_ring k (:1)) /\ ~(p = poly_0 k) /\
                     poly_extend (k,l) h (\u. t) p IN
                     {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}) /\
                (!y. y IN v
                     ==> ?g. g IN ring_carrier(poly_ring k (:1)) /\
                             ring_sub l y (poly_extend (k,l) h (\u. t) g) IN
                             {z | z IN v /\
                                  (z = ring_0 l \/ ~(ring_inv l z IN v))})`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  ABBREV_TAC
   `m = {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`]
    CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`]
    CURVE_PLACE_FINITE_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_coset (subring_generated l v) (m:B->bool) o (h:A->B)`;
    `k:A ring`; `quotient_ring (subring_generated l v) (m:B->bool)`]
    PRIMITIVE_ELEMENT_THEOREM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    DISCH_THEN(X_CHOOSE_THEN `a:B->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `?t:B. t IN v /\ a = ring_coset (subring_generated l v) m t`
  (X_CHOOSE_THEN `t:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC
     `(a:B->bool) IN
      ring_carrier (quotient_ring (subring_generated l v) m)` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier(poly_ring k (:1))
        ==> poly_extend (k,l) (h:A->B) (\u. t) g IN v /\
            ring_coset (subring_generated l v) m
              (poly_extend (k,l) h (\u. t) g) =
            poly_extend (k,quotient_ring (subring_generated l v) m)
              (ring_coset (subring_generated l v) m o h)
              (\u. ring_coset (subring_generated l v) m t) g`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_COSET_POLY_EXTEND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `algebraic_over (k,quotient_ring (subring_generated l v) m)
        (ring_coset (subring_generated l v) m o (h:A->B))
        (ring_coset (subring_generated l v) m t)`
    MP_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
      REWRITE_TAC[algebraic_extension] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[algebraic_over; CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC o
      CONJUNCT2) THEN
    EXISTS_TAC `p:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:(1->num)->A`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`;
                   `poly_extend (k,l) (h:A->B) (\u:1. t) (p:(1->num)->A)`]
      RING_COSET_EQ_IDEAL) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated l v) m (y:B) IN
    IMAGE (poly_extend (k,quotient_ring (subring_generated l v) m)
            (ring_coset (subring_generated l v) m o (h:A->B))
            (\u. ring_coset (subring_generated l v) m t))
          (ring_carrier(poly_ring k (:1)))`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`ring_coset (subring_generated l v) (m:B->bool) o (h:A->B)`;
      `k:A ring`; `quotient_ring (subring_generated l v) (m:B->bool)`;
      `ring_coset (subring_generated l v) (m:B->bool) t`]
      IMAGE_POLY_EXTEND_1) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(1->num)->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:(1->num)->A`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`; `y:B`;
                 `poly_extend (k,l) (h:A->B) (\u:1. t) (g:(1->num)->A)`]
    RING_COSET_EQ) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               RING_SUB_SUBRING_GENERATED]);;

(* For w over v, with t as in CURVE_RESIDUE_FIELD_PRIMITIVE, the degree of w *)
(* over                                                                      *)
(* k' is the least degree of a nonzero g over k' with g(j t) in m_w          *)
let CURVE_PLACE_DEGREE_MINPOLY = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) v w t.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
        algebraic_extension (l,l') j /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        curve_place (k,l) h v /\ t IN v /\
        (?p. p IN ring_carrier(poly_ring k (:1)) /\ ~(p = poly_0 k) /\
             poly_extend (k,l) h (\u. t) p IN
             {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}) /\
        (!y. y IN v
             ==> ?g. g IN ring_carrier(poly_ring k (:1)) /\
                     ring_sub l y (poly_extend (k,l) h (\u. t) g) IN
                     {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))}) /\
        curve_place (k',l') h' w /\ {y | y IN ring_carrier l /\ j y IN w} = v
        ==> (?g. g IN ring_carrier(poly_ring k' (:1)) /\ ~(g = poly_0 k') /\
                 poly_deg k' g = curve_place_degree (k',l') h' w /\
                 poly_extend (k',l') h' (\u. j t) g IN
                 {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) /\
            (!g. g IN ring_carrier(poly_ring k' (:1)) /\ ~(g = poly_0 k') /\
                 poly_extend (k',l') h' (\u. j t) g IN
                 {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}
                 ==> curve_place_degree (k',l') h' w <= poly_deg k' g)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,l) (h:A->B) /\ ring_homomorphism(k',l') (h':C->D) /\
    ring_homomorphism(k,k') (i:A->C) /\ ring_homomorphism(l,l') (j:B->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l') ((j:B->D) o (h:A->B)) w` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_CONSTANT_EXTENSION_PLACE THEN
    MAP_EVERY EXISTS_TAC [`k':C ring`; `h':C->D`; `i:A->C`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k',l') (h':C->D) w`)) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l ==> ((j:B->D) y IN w <=> y IN v)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `j:B->D`; `v:B->bool`; `w:D->bool`]
      CURVE_FIBRE_SET_EQ_CONDITION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `j:B->D`;
                 `v:B->bool`; `w:D->bool`] CURVE_PLACE_RESTRICT_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`]
    CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `mw = {y:D | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}` THEN
  ABBREV_TAC
   `mv = {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `field(quotient_ring (subring_generated l' w) (mw:D->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                 `mw:D->bool`] CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field_extension (k,l') ((j:B->D) o (h:A->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) o (h:A->B)`; `w:D->bool`;
                 `mw:D->bool`] CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(j:B->D) t IN w` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN mv ==> (j:B->D) x IN mw` ASSUME_TAC THENL
   [UNDISCH_TAC
     `{x | x IN ring_carrier (subring_generated l v) /\ (j:B->D) x IN mw} =
      mv` THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,l') ((j:B->D) o (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:D. x IN w
          ==> (ring_coset (subring_generated l' w) mw x =
               ring_0 (quotient_ring (subring_generated l' w) mw) <=>
               x IN mw)`
  (LABEL_TAC "z") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
    MATCH_MP_TAC RING_COSET_EQ_IDEAL THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier(poly_ring k' (:1))
        ==> poly_extend (k',l') (h':C->D) (\u. (j:B->D) t) g IN w /\
            (poly_extend (k',quotient_ring (subring_generated l' w) mw)
              (ring_coset (subring_generated l' w) mw o h')
              (\u. ring_coset (subring_generated l' w) mw (j t)) g =
             ring_0 (quotient_ring (subring_generated l' w) mw) <=>
             poly_extend (k',l') h' (\u. j t) g IN mw)`
  (LABEL_TAC "e1") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                   `mw:D->bool`; `(j:B->D) t`; `g:(1->num)->C`]
      RING_COSET_POLY_EXTEND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "z" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier(poly_ring k (:1))
        ==> (j:B->D) (poly_extend (k,l) (h:A->B) (\u. t) g) IN w /\
            ring_coset (subring_generated l' w) mw
              (j (poly_extend (k,l) h (\u. t) g)) =
            poly_extend (k,quotient_ring (subring_generated l' w) mw)
              (ring_coset (subring_generated l' w) mw o j o h)
              (\u. ring_coset (subring_generated l' w) mw (j t)) g`
  (LABEL_TAC "e2") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `(:1)`;
                   `\u:1. (t:B)`; `j:B->D`; `g:(1->num)->A`]
      POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(j:B->D) o (\u:1. t) = (\u. j t)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_COSET_POLY_EXTEND THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) o (h:A->B)`;
                   `w:D->bool`] CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (i:A->C) c IN ring_carrier k'`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(k,k') (i:A->C)` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (k',quotient_ring (subring_generated l' w) mw)
      (ring_coset (subring_generated l' w) mw o (h':C->D))
      (ring_coset (subring_generated l' w) mw ((j:B->D) t))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`i:A->C`; `ring_coset (subring_generated l' w) mw o (h':C->D)`;
      `k:A ring`; `k':C ring`;
      `quotient_ring (subring_generated l' w) (mw:D->bool)`;
      `ring_coset (subring_generated l' w) mw ((j:B->D) t)`]
     ALGEBRAIC_OVER_ALGEBRAIC_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_EQ THEN
    EXISTS_TAC
     `ring_coset (subring_generated l' w) mw o (j:B->D) o (h:A->B)` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; o_THM] THEN
    REWRITE_TAC[algebraic_over; CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER;
                   CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `(j:B->D) t` THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `p:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "e2" (fun th -> MP_TAC(MATCH_MP (SPEC `p:(1->num)->A` th)
        (ASSUME `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))`))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      USE_THEN "z" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(j:B->D) (poly_extend (k,l) (h:A->B) (\u:1. t)
                  (p:(1->num)->A)) IN w`)]) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (quotient_ring (subring_generated l' w) mw)
     (ring_coset (subring_generated l' w) mw ((j:B->D) t) INSERT
      IMAGE (ring_coset (subring_generated l' w) mw o (h':C->D))
            (ring_carrier k')) =
    quotient_ring (subring_generated l' w) mw`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `w:D->bool`;
                   `mw:D->bool`] CURVE_CONSTANT_EXTENSION_RESIDUE_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[SUBFIELD_GENERATED_SUPERSET] THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:C` THEN
      DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      CONJ_TAC THENL
       [REWRITE_TAC[o_THM] THEN
        ASM_SIMP_TAC[QUOTIENT_RING_CARRIER;
                     CARRIER_SUBRING_GENERATED_SUBRING] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `(h':C->D) c` THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[IN_INSERT] THEN DISJ2_TAC THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "ring_sub")) (concl th)
      then MP_TAC(MP (SPEC `y:B` th) (ASSUME `(y:B) IN v`))
      else failwith "ring_sub") THEN
    DISCH_THEN(X_CHOOSE_THEN `g:(1->num)->A` STRIP_ASSUME_TAC) THEN
    USE_THEN "e2" (fun th -> MP_TAC(MATCH_MP (SPEC `g:(1->num)->A` th)
      (ASSUME `(g:(1->num)->A) IN ring_carrier(poly_ring k (:1))`))) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_coset (subring_generated l' w) mw ((j:B->D) y) =
      ring_coset (subring_generated l' w) mw
        (j (poly_extend (k,l) (h:A->B) (\u:1. t) (g:(1->num)->A)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`subring_generated l' (w:D->bool)`; `mw:D->bool`;
                     `(j:B->D) y`;
                     `(j:B->D) (poly_extend (k,l) (h:A->B) (\u:1. t)
                        (g:(1->num)->A))`]
        RING_COSET_EQ) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                   RING_SUB_SUBRING_GENERATED] THEN
      DISCH_THEN(K ALL_TAC) THEN
      MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`y:B`; `poly_extend (k,l) (h:A->B) (\u:1. t) (g:(1->num)->A)`]) THEN
      ASM_REWRITE_TAC[POLY_EXTEND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `poly_extend (k,quotient_ring (subring_generated l' w) mw)
       (ring_coset (subring_generated l' w) mw o (j:B->D) o (h:A->B))
       (\u:1. ring_coset (subring_generated l' w) mw (j t))
       (g:(1->num)->A) IN
      ring_carrier(subring_generated
        (quotient_ring (subring_generated l' w) mw)
        (ring_coset (subring_generated l' w) mw (j t) INSERT
         IMAGE (ring_coset (subring_generated l' w) mw o j o h)
               (ring_carrier k)))`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`ring_coset (subring_generated l' w) mw o (j:B->D) o (h:A->B)`;
        `k:A ring`; `quotient_ring (subring_generated l' w) (mw:D->bool)`;
        `ring_coset (subring_generated l' w) mw ((j:B->D) t)`]
       IMAGE_POLY_EXTEND_1) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
        ASM_SIMP_TAC[QUOTIENT_RING_CARRIER;
                     CARRIER_SUBRING_GENERATED_SUBRING] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `(j:B->D) t` THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `g:(1->num)->A` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE
     `!(s:(D->bool)->bool) t x. s SUBSET t ==> x IN s ==> x IN t`) THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ring_carrier(subring_generated
        (quotient_ring (subring_generated l' w) mw)
        (ring_coset (subring_generated l' w) mw ((j:B->D) t) INSERT
         IMAGE (ring_coset (subring_generated l' w) mw o (h':C->D))
               (ring_carrier k')))` THEN
    REWRITE_TAC[SUBRING_SUBSET_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
    MATCH_MP_TAC(SET_RULE
     `!(a:D->bool) s t. s SUBSET t ==> a INSERT s SUBSET a INSERT t`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE; o_THM] THEN
    EXISTS_TAC `(i:A->C) c` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_coset (subring_generated l' w) mw o (h':C->D)`; `k':C ring`;
    `quotient_ring (subring_generated l' w) (mw:D->bool)`;
    `ring_coset (subring_generated l' w) mw ((j:B->D) t)`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                 `mw:D->bool`] CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`ring_coset (subring_generated l' w) mw o (h':C->D)`; `k':C ring`;
    `quotient_ring (subring_generated l' w) (mw:D->bool)`;
    `ring_coset (subring_generated l' w) mw ((j:B->D) t)`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [EXISTS_TAC
     `minimal_polynomial (k',quotient_ring (subring_generated l' w) mw)
       (ring_coset (subring_generated l' w) mw o (h':C->D))
       (ring_coset (subring_generated l' w) mw ((j:B->D) t))` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "e1" (fun th -> MP_TAC(MATCH_MP (SPEC
     `minimal_polynomial (k',quotient_ring (subring_generated l' w) mw)
       (ring_coset (subring_generated l' w) mw o (h':C->D))
       (ring_coset (subring_generated l' w) mw ((j:B->D) t))` th)
      (ASSUME
        `minimal_polynomial (k',quotient_ring (subring_generated l' w) mw)
          (ring_coset (subring_generated l' w) mw o (h':C->D))
          (ring_coset (subring_generated l' w) mw ((j:B->D) t)) IN
         ring_carrier(poly_ring k' (:1))`))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `g:(1->num)->C` THEN STRIP_TAC THEN
    MATCH_MP_TAC MINIMAL_POLYNOMIAL_DEG_LE THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "e1" (fun th -> MP_TAC(MATCH_MP (SPEC `g:(1->num)->C` th)
      (ASSUME `(g:(1->num)->C) IN ring_carrier(poly_ring k' (:1))`))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    ASM_REWRITE_TAC[]]);;

(* The fibre of v in the targets' form is the fundamental identity's form    *)
let CURVE_CONSTANT_EXTENSION_FIBRE_SET_EQ = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) v.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\ curve_place (k,l) h v
        ==> {w | curve_place (k',l') h' w /\
                 {y | y IN ring_carrier l /\ j y IN w} = v} =
            {w | curve_place (k,l') (j o h) w /\
                 !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `w:D->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `w:D->bool`]
    CURVE_CONSTANT_EXTENSION_PLACE_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `j:B->D`; `v:B->bool`; `w:D->bool`]
    CURVE_FIBRE_SET_EQ_CONDITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* A place of l' over k' has degree [k':k] times its degree over k' when     *)
(* seen over k through a map agreeing with h' o i                            *)
let CURVE_CONSTANT_EXTENSION_PLACE_DEGREE_TOWER = prove
 (`!k k' l' (i:A->C) (h':C->D) (g:A->D) w.
        field_extension (k,k') i /\ field_extension (k',l') h' /\
        (!c. c IN ring_carrier k ==> g c = h'(i c)) /\
        curve_place (k',l') h' w
        ==> curve_place_degree (k,l') g w =
            extension_degree (k,k') i * curve_place_degree (k',l') h' w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `g:A->D`; `(h':C->D) o (i:A->C)`]
    CURVE_PLACE_CONG) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `field_extension (k,l') ((h':C->D) o (i:A->C))` ASSUME_TAC
  THENL [ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l') ((h':C->D) o (i:A->C)) w` ASSUME_TAC
  THENL
   [UNDISCH_TAC `curve_place (k',l') (h':C->D) w` THEN
    REWRITE_TAC[curve_place; o_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`]
    CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `mw = {y:D | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(h':C->D) o (i:A->C)`; `w:D->bool`;
                 `mw:D->bool`] CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                 `mw:D->bool`] CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[o_ASSOC] THEN MATCH_MP_TAC EXTENSION_DEGREE_TOWER_LAW THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_PLACE_RESIDUE_FIELD_EXTENSION THEN
  ASM_REWRITE_TAC[]);;

(* Cancelling a nonzero factor in a sum                                      *)
let NSUM_MUL_CANCEL_EQ = prove
 (`!s (f:X->num) g n d.
        ~(n = 0) /\ (!x. x IN s ==> f x = n * g x)
        ==> nsum s f = n * d ==> nsum s g = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nsum s (f:X->num) = n * nsum s g` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM NSUM_LMUL] THEN MATCH_MP_TAC NSUM_EQ THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[EQ_MULT_LCANCEL]]);;

(* The finite case: with k' = k(a) the layer l' = l[h'(a)] has degree [k':k] *)
(* over l, e = 1 on the fibre, and deg_k w = [k':k] deg_k' w, so the         *)
(* fundamental identity gives [k':k] times the sum                           *)
let CURVE_CONSTANT_EXTENSION_FIBRE_DEGREE_SUM_FINITE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) v.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        finite_extension (k,k') i /\ separable_extension (k,k') i /\
        algebraic_extension (l,l') j /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        (!y. algebraic_over (k,l) h y ==> y IN IMAGE h (ring_carrier k)) /\
        curve_place (k,l) h v
        ==> nsum {w | curve_place (k',l') h' w /\
                      {y | y IN ring_carrier l /\ j y IN w} = v}
                 (\w. curve_place_degree (k',l') h' w) =
            curve_place_degree (k,l) h v`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `algebraic_extension (k,k') (i:A->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,l) (h:A->B) /\ ring_homomorphism(k',l') (h':C->D) /\
    ring_homomorphism(k,k') (i:A->C) /\ ring_homomorphism(l,l') (j:B->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`i:A->C`; `k:A ring`; `k':C ring`]
    PRIMITIVE_ELEMENT_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `subring_generated l'
     ((h':C->D) a INSERT IMAGE (j:B->D) (ring_carrier l)) = l'`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBRING_GENERATED_EQ] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
    FIRST_ASSUM((fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
        rand(lhs(concl th)) =
        `IMAGE (j:B->D) (ring_carrier l) UNION
         IMAGE (h':C->D) (ring_carrier k')`)) THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    REWRITE_TAC[SUBRING_SUBRING_GENERATED; UNION_SUBSET] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    FIRST_ASSUM((fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
        rand(lhs(concl th)) = `(a:C) INSERT IMAGE (i:A->C) (ring_carrier k)`))
    THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                   `(a:C) INSERT IMAGE (i:A->C) (ring_carrier k)`]
      SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                         `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `a:C`]
      CURVE_CONSTANT_EXTENSION_IMAGE_SIMPLE_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `l':D ring`; `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `a:C`;
                 `poly_deg k (minimal_polynomial (k,k') (i:A->C) a)`]
    CURVE_CONSTANT_EXTENSION_POWER_LAYER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->D`; `l:B ring`; `l':D ring`;
                 `poly_deg k (minimal_polynomial (k,k') (i:A->C) a)`;
                 `ring_pow (l':D ring) ((h':C->D) a)`]
    FREE_BASIS_EXTENSION_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[field_extension]; DISCH_THEN(ASSUME_TAC o SYM)] THEN
  MP_TAC(ISPECL [`i:A->C`; `k:A ring`; `k':C ring`; `a:C`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `extension_degree (l,l') (j:B->D) = extension_degree (k,k') (i:A->C)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(extension_degree (k,k') (i:A->C) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `j:B->D`;
                 `v:B->bool`] CURVE_FUNDAMENTAL_IDENTITY_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`]
    CURVE_CONSTANT_EXTENSION_FIBRE_SET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NSUM_MUL_CANCEL_EQ THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `~(extension_degree (k,k') (i:A->C) = 0)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:D->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `w:D->bool`]
    CURVE_CONSTANT_EXTENSION_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l':D ring`; `i:A->C`; `h':C->D`;
                 `(j:B->D) o (h:A->B)`; `w:D->bool`]
    CURVE_CONSTANT_EXTENSION_PLACE_DEGREE_TOWER) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MULT_CLAUSES]);;

(* Polynomials over a generated subfield                                     *)
let POLY_RING_SUBFIELD_GENERATED_FACTS = prove
 (`!(r:A ring) s.
        field r
        ==> (!p. p IN ring_carrier(poly_ring (subfield_generated r s) (:1)) <=>
                 p IN ring_carrier(poly_ring r (:1)) /\
                 !m. p m IN ring_carrier(subfield_generated r s)) /\
            poly_0 (subfield_generated r s) = (poly_0 r:(1->num)->A) /\
            (!p. poly_deg (subfield_generated r s) (p:(1->num)->A) =
                 poly_deg r p)`,
  REPEAT STRIP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[RING_CARRIER_POLY_SUBRING_GENERATED; SUBFIELD_IMP_SUBRING_OF;
                 SUBFIELD_SUBFIELD_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING; IN_INTER; IN_ELIM_THM];
    REWRITE_TAC[poly_0; poly_const; CONJUNCT2 SUBFIELD_GENERATED];
    REWRITE_TAC[poly_deg; CONJUNCT2 SUBFIELD_GENERATED]]);;

(* Evaluation on a layer agrees with evaluation in l'                        *)
let CURVE_CONSTANT_EXTENSION_POLY_EXTEND_LAYER = prove
 (`!(k':C ring) (l':D ring) cs xs (h':C->D) x g.
        ring_homomorphism
         (subfield_generated k' cs,subring_generated l' xs) h' /\
        x IN ring_carrier(subring_generated l' xs) /\
        g IN ring_carrier(poly_ring (subfield_generated k' cs) (:1))
        ==> poly_extend (subfield_generated k' cs,subring_generated l' xs) h'
              (\u. x) g =
            poly_extend (k',l') h' (\u. x) g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k' (cs:C->bool)`; `l':D ring`;
                 `xs:D->bool`; `h':C->D`; `(:1)`; `\u:1. (x:D)`;
                 `g:(1->num)->C`] POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[poly_extend; CONJUNCT2 SUBFIELD_GENERATED]);;

(* On a layer l1 = l[k1] inside l', with k1 containing the coefficients of   *)
(* a polynomial of least degree for w, the restriction of w to l1 lies over  *)
(* v and has the same degree                                                 *)
let CURVE_CONSTANT_EXTENSION_LAYER_DEGREE = prove
 (`!k l k' l' k1 l1 (h:A->B) (h':C->D) (i:A->C) (j:B->D) v w t q cs xs.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
        algebraic_extension (l,l') j /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        field_extension (k,k1) i /\ field_extension (k1,l1) h' /\
        field_extension (l,l1) j /\ field_extension (l1,l') I /\
        algebraic_extension (k,k1) i /\ separable_extension (k,k1) i /\
        algebraic_extension (l,l1) j /\ algebraic_extension (l1,l') I /\
        subring_generated l1
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k1)) = l1 /\
        k1 = subfield_generated k' cs /\ l1 = subring_generated l' xs /\
        curve_place (k,l) h v /\ t IN v /\
        (?p. p IN ring_carrier(poly_ring k (:1)) /\ ~(p = poly_0 k) /\
             poly_extend (k,l) h (\u. t) p IN
             {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}) /\
        (!y. y IN v
             ==> ?g. g IN ring_carrier(poly_ring k (:1)) /\
                     ring_sub l y (poly_extend (k,l) h (\u. t) g) IN
                     {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))}) /\
        curve_place (k',l') h' w /\
        {y | y IN ring_carrier l /\ j y IN w} = v /\
        q IN ring_carrier(poly_ring k' (:1)) /\ ~(q = poly_0 k') /\
        poly_deg k' q = curve_place_degree (k',l') h' w /\
        poly_extend (k',l') h' (\u. j t) q IN
        {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} /\
        (!m. q m IN ring_carrier k1)
        ==> curve_place (k1,l1) h' {x | x IN ring_carrier l1 /\ I x IN w} /\
            {y | y IN ring_carrier l /\
                 j y IN {x | x IN ring_carrier l1 /\ I x IN w}} = v /\
            curve_place_degree (k1,l1) h'
             {x | x IN ring_carrier l1 /\ I x IN w} =
            curve_place_degree (k',l') h' w`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `k1:C ring`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `l1:D ring`)) THEN
  ABBREV_TAC `w1 = {x:D | x IN ring_carrier l1 /\ I x IN w}` THEN
  ABBREV_TAC
   `mw = {y:D | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}` THEN
  MP_TAC(ISPECL [`k':C ring`; `cs:C->bool`]
    RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k1,l') (h':C->D) w` ASSUME_TAC THENL
   [UNDISCH_TAC `curve_place (k',l') (h':C->D) w` THEN
    REWRITE_TAC[curve_place] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:C` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `ring_carrier k1 SUBSET ring_carrier (k':C ring)` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k1:C ring`; `l1:D ring`; `l':D ring`; `h':C->D`;
                 `I:D->D`; `w:D->bool`] CURVE_PLACE_RESTRICT) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN DISCH_TAC THEN
  SUBGOAL_THEN `{y | y IN ring_carrier l /\ (j:B->D) y IN w1} = v`
  ASSUME_TAC THENL
   [EXPAND_TAC "w1" THEN
    MP_TAC(ISPECL [`l:B ring`; `l1:D ring`; `j:B->D`; `I:D->D`; `w:D->bool`]
      CURVE_PLACE_RESTRICT_TRANS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
                    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k1,l1) (h':C->D) w1`)) THEN
  MP_TAC(ISPECL [`k1:C ring`; `l1:D ring`; `l':D ring`; `h':C->D`;
                 `I:D->D`; `w1:D->bool`; `w:D->bool`]
    CURVE_PLACE_RESTRICT_DATA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_O_ID] THEN EXPAND_TAC "w1" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; I_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
    can (find_term ((=) `mw:D->bool`)) (lhs(concl th)))) THEN
  SUBGOAL_THEN `!x:D. x IN w1 <=> x IN ring_carrier l1 /\ x IN w`
  (LABEL_TAC "w1m") THENL
   [EXPAND_TAC "w1" THEN REWRITE_TAC[IN_ELIM_THM; I_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:D. x IN mw ==> x IN w` (LABEL_TAC "mws") THENL
   [EXPAND_TAC "mw" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `field(k':C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `cs:C->bool`] POLY_RING_SUBFIELD_GENERATED_FACTS)
      THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pc") STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  SUBGOAL_THEN `(j:B->D) t IN ring_carrier l1` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:B ring` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier(poly_ring k1 (:1))
        ==> poly_extend (k1,l1) (h':C->D) (\u. (j:B->D) t) g IN
            ring_carrier l1 /\
            poly_extend (k1,l1) h' (\u. j t) g =
            poly_extend (k',l') h' (\u. j t) g`
  (LABEL_TAC "pe") THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[POLY_EXTEND] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `cs:C->bool`; `xs:D->bool`;
                   `h':C->D`; `(j:B->D) t`; `g:(1->num)->C`]
      CURVE_CONSTANT_EXTENSION_POLY_EXTEND_LAYER) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`;
                 `w:D->bool`; `t:B`] CURVE_PLACE_DEGREE_MINPOLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "b0" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k1:C ring`; `l1:D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`;
                 `w1:D->bool`; `t:B`] CURVE_PLACE_DEGREE_MINPOLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `g1:(1->num)->C`
    STRIP_ASSUME_TAC) (LABEL_TAC "b1")) THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
   [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) &&
        rand(concl th) = `curve_place_degree (k',l') (h':C->D) w` &&
        is_comb(lhs(concl th)))) THEN
    USE_THEN "b1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(q:(1->num)->C) IN ring_carrier(poly_ring k1 (:1))`
    ASSUME_TAC THENL
     [USE_THEN "pc" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "pe" (fun th -> MP_TAC(MATCH_MP (SPEC `q:(1->num)->C` th)
      (ASSUME `(q:(1->num)->C) IN ring_carrier(poly_ring k1 (:1))`))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "mws" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `curve_place_degree (k1,l1) (h':C->D) w1`)) THEN
    USE_THEN "b0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(g1:(1->num)->C) IN ring_carrier(poly_ring k1 (:1))`
    ASSUME_TAC THENL
     [USE_THEN "pc" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "pe" (fun th -> MP_TAC(MATCH_MP (SPEC `g1:(1->num)->C` th)
      (ASSUME `(g1:(1->num)->C) IN ring_carrier(poly_ring k1 (:1))`))) THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `g1:(1->num)->C`)) (concl th) &&
      can (find_term ((=) `mw:D->bool`)) (concl th))) THEN
    SIMP_TAC[IN_ELIM_THM]]);;

(* The restriction to l of the restriction of w to a layer l1                *)
let CURVE_CONSTANT_EXTENSION_RESTRICT_LAYER = prove
 (`!(l:B ring) (l1:D ring) j w.
        ring_homomorphism (l,l1) j
        ==> {y | y IN ring_carrier l /\
                 j y IN {x | x IN ring_carrier l1 /\ I x IN w}} =
            {y | y IN ring_carrier l /\ j y IN w}`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; I_THM] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let CURVE_CONSTANT_EXTENSION_FIBRE_DEGREE_SUM = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) v.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        perfect_field k /\ algebraic_extension (k,k') i /\
        algebraic_extension (l,l') j /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        curve_over (k',l') h' /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        (!y. algebraic_over (k,l) h y ==> y IN IMAGE h (ring_carrier k)) /\
        curve_place (k,l) h v
        ==> nsum {w | curve_place (k',l') h' w /\
                      {y | y IN ring_carrier l /\ j y IN w} = v}
                 (\w. curve_place_degree (k',l') h' w) =
            curve_place_degree (k,l) h v`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `separable_extension (k,k') (i:A->C)` ASSUME_TAC THENL
   [MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,l) (h:A->B) /\ ring_homomorphism(k',l') (h':C->D) /\
    ring_homomorphism(k,k') (i:A->C) /\ ring_homomorphism(l,l') (j:B->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `~(curve_place_degree (k,l) (h:A->B) v = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `curve_over (k,l) (h:A->B)` THEN REWRITE_TAC[curve_over] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_has_principal_divisors (k',l') (h':C->D)` ASSUME_TAC
  THENL
   [UNDISCH_TAC `curve_over (k',l') (h':C->D)` THEN
    SIMP_TAC[curve_over];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  ABBREV_TAC
   `fib = {w | curve_place (k',l') (h':C->D) w /\
               {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v}` THEN
  SUBGOAL_THEN
   `!w. w IN fib
        <=> curve_place (k',l') (h':C->D) w /\
            {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v`
  (LABEL_TAC "fibm") THENL
   [EXPAND_TAC "fib" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`]
    CURVE_CONSTANT_EXTENSION_FIBRE_SET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`]
    CURVE_CONSTANT_EXTENSION_FIBRE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_RESIDUE_FIELD_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `?gg:(D->bool)->(1->num)->C.
      !w. w IN fib
          ==> gg w IN ring_carrier(poly_ring k' (:1)) /\ ~(gg w = poly_0 k') /\
              poly_deg k' (gg w) = curve_place_degree (k',l') h' w /\
              poly_extend (k',l') h' (\u. (j:B->D) t) (gg w) IN
              {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  (X_CHOOSE_THEN `gg:(D->bool)->(1->num)->C` (LABEL_TAC "gg")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `w:D->bool` THEN USE_THEN "fibm" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`;
                   `w:D->bool`; `t:B`] CURVE_PLACE_DEGREE_MINPOLY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?cc:(D->bool)->(D->bool)->C->bool.
      !w1 w2. FINITE (cc w1 w2) /\ cc w1 w2 SUBSET ring_carrier k' /\
              (w1 IN fib /\ w2 IN fib /\ ~(w1 = w2)
               ==> ?z. z IN w1 /\ ~(z IN w2) /\
                       z IN ring_carrier(subring_generated l'
                         (IMAGE (j:B->D) (ring_carrier l) UNION
                          IMAGE (h':C->D) (cc w1 w2))))`
  (X_CHOOSE_THEN `cc:(D->bool)->(D->bool)->C->bool` (LABEL_TAC "cc")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN
    X_GEN_TAC `w1:D->bool` THEN X_GEN_TAC `w2:D->bool` THEN
    ASM_CASES_TAC `(w1:D->bool) IN fib /\ w2 IN fib /\ ~(w1 = w2)` THENL
     [POP_ASSUM STRIP_ASSUME_TAC;
      EXISTS_TAC `{}:C->bool` THEN ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET]]
    THEN
    UNDISCH_TAC `(w1:D->bool) IN fib` THEN
    UNDISCH_TAC `(w2:D->bool) IN fib` THEN
    USE_THEN "fibm" (fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?z:D. z IN w1 /\ ~(z IN w2)`
    (X_CHOOSE_THEN `z:D` STRIP_ASSUME_TAC) THENL
     [MATCH_MP_TAC(MESON[SUBSET]
       `~((w1:D->bool) SUBSET w2) ==> ?z:D. z IN w1 /\ ~(z IN w2)`) THEN
      DISCH_TAC THEN UNDISCH_TAC `~(w1:D->bool = w2)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
        CURVE_PLACE_SUBSET_EQ) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(z:D) IN ring_carrier(subring_generated l'
        (IMAGE (j:B->D) (ring_carrier l) UNION
         IMAGE (h':C->D) (ring_carrier k')))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE
       `!(s:D->bool) t x. s SUBSET t /\ x IN s ==> x IN t`) THEN
      EXISTS_TAC `w1:D->bool` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w1:D->bool`]
        CURVE_PLACE_IMP) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o
      MATCH_MP IN_SUBRING_GENERATED_UNION_IMAGE_FINITARY) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `cs:C->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:D` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN fib
        ==> FINITE {m | ~((gg:(D->bool)->(1->num)->C) w m = ring_0 k')} /\
            !m. gg w m IN ring_carrier k'`
  (LABEL_TAC "ggc") THENL
   [X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    USE_THEN "gg" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(w:D->bool) IN fib`))) THEN
    REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `cset = UNIONS (IMAGE (\w. IMAGE ((gg:(D->bool)->(1->num)->C) w)
                                    {m | ~(gg w m = ring_0 k')}) fib) UNION
           UNIONS (IMAGE (\w1. UNIONS (IMAGE
                    ((cc:(D->bool)->(D->bool)->C->bool) w1) fib)) fib)` THEN
  SUBGOAL_THEN
   `(!w. w IN fib
         ==> IMAGE ((gg:(D->bool)->(1->num)->C) w)
                   {m | ~(gg w m = ring_0 k')} SUBSET cset) /\
    (!w1 w2. w1 IN fib /\ w2 IN fib
             ==> (cc:(D->bool)->(D->bool)->C->bool) w1 w2 SUBSET cset)`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "cset" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (cset:C->bool) /\ cset SUBSET ring_carrier k'`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "cset" THEN
    REWRITE_TAC[FINITE_UNION; UNION_SUBSET; FINITE_UNIONS; UNIONS_SUBSET;
                FORALL_IN_IMAGE] THEN
    USE_THEN "ggc" (fun th1 -> USE_THEN "cc" (fun th2 ->
      SIMP_TAC[th1; th2; FINITE_IMAGE; ASSUME `FINITE(fib:(D->bool)->bool)`;
               SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]));
    ALL_TAC] THEN
  ABBREV_TAC
   `k1 = subfield_generated k' (IMAGE (i:A->C) (ring_carrier k) UNION cset)`
  THEN
  ABBREV_TAC
   `l1 = subring_generated l'
          (IMAGE (j:B->D) (ring_carrier l) UNION IMAGE (h':C->D) cset)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `k1:C ring`; `l1:D ring`; `h:A->B`; `h':C->D`; `i:A->C`;
                 `j:B->D`; `cset:C->bool`]
    CURVE_CONSTANT_EXTENSION_LAYER_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`i:A->C`; `k:A ring`; `k':C ring`; `cset:C->bool`]
    FINITE_FINITELY_GENERATED_ALGEBRAIC_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:C` THEN DISCH_TAC THEN
    UNDISCH_TAC `algebraic_extension (k,k') (i:A->C)` THEN
    REWRITE_TAC[algebraic_extension] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SMT_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `subring_generated k' (IMAGE (i:A->C) (ring_carrier k) UNION cset) = k1`
  ASSUME_TAC THENL
   [EXPAND_TAC "k1" THEN MATCH_MP_TAC SUBRING_EQ_SUBFIELD_GENERATED THEN
    ASM_SMT_TAC[finite_extension; field_extension];
    ALL_TAC] THEN
  UNDISCH_TAC
   `finite_extension
     (k,subring_generated k' (IMAGE (i:A->C) (ring_carrier k) UNION cset)) i`
  THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`j:B->D`; `I:D->D`; `l:B ring`; `l1:D ring`; `l':D ring`]
    ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k1:C ring`; `l1:D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`]
    CURVE_CONSTANT_EXTENSION_FIBRE_DEGREE_SUM_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `ring_0 k1 = ring_0 (k':C ring)` ASSUME_TAC THENL
   [FIRST_ASSUM((fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> is_eq(concl th) && rhs(concl th) = `k1:C ring` &&
        fst(dest_const(fst(strip_comb(lhs(concl th))))) =
        "subfield_generated")) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(cset:C->bool) SUBSET ring_carrier k1` ASSUME_TAC THENL
   [FIRST_ASSUM((fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> is_eq(concl th) && rhs(concl th) = `k1:C ring` &&
        fst(dest_const(fst(strip_comb(lhs(concl th))))) =
        "subfield_generated")) THEN
    MP_TAC(ISPECL [`k':C ring`; `IMAGE (i:A->C) (ring_carrier k) UNION cset`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    UNDISCH_TAC `(cset:C->bool) SUBSET ring_carrier k'` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN fib
        ==> curve_place (k1,l1) (h':C->D)
              {x | x IN ring_carrier l1 /\ I x IN w} /\
            {y | y IN ring_carrier l /\
                 (j:B->D) y IN {x | x IN ring_carrier l1 /\ I x IN w}} = v /\
            curve_place_degree (k1,l1) h'
              {x | x IN ring_carrier l1 /\ I x IN w} =
            curve_place_degree (k',l') h' w`
  (LABEL_TAC "ld") THENL
   [X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    USE_THEN "gg" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(w:D->bool) IN fib`))) THEN STRIP_TAC THEN
    USE_THEN "fibm" (fun th -> MP_TAC(EQ_MP (SPEC `w:D->bool` th)
      (ASSUME `(w:D->bool) IN fib`))) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `k1:C ring`; `l1:D ring`; `h:A->B`; `h':C->D`; `i:A->C`;
                   `j:B->D`; `v:B->bool`; `w:D->bool`; `t:B`;
                   `(gg:(D->bool)->(1->num)->C) w`;
                   `IMAGE (i:A->C) (ring_carrier k) UNION cset`;
                   `IMAGE (j:B->D) (ring_carrier l) UNION
                    IMAGE (h':C->D) cset`]
                        CURVE_CONSTANT_EXTENSION_LAYER_DEGREE) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:1->num` THEN
    ASM_CASES_TAC `(gg:(D->bool)->(1->num)->C) w m = ring_0 k'` THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_0 k1 = ring_0 (k':C ring)`)) THEN
      REWRITE_TAC[RING_0];
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(w:D->bool) IN fib`) o
        SPEC `w:D->bool` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `cset:C->bool`)) (concl th) &&
          can (find_term ((=) `gg:(D->bool)->(1->num)->C`)) (concl th))) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `m:1->num`) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(cset:C->bool) SUBSET ring_carrier k1` THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{w | curve_place (k1,l1) (h':C->D) w /\
         {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v} =
    IMAGE (\w. {x | x IN ring_carrier l1 /\ I x IN w}) fib`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `w1:D->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `l1:D ring`; `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                     `j:B->D`; `I:D->D`; `w1:D->bool`]
        CURVE_CONSTANT_EXTENSION_PLACE_OVER) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[I_THM] THEN
        MATCH_MP_TAC(ISPECL [`k:A ring`; `k1:C ring`; `l1:D ring`; `h:A->B`;
                             `h':C->D`; `i:A->C`; `j:B->D`; `w1:D->bool`]
          CURVE_CONSTANT_EXTENSION_PLACE) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `w:D->bool` STRIP_ASSUME_TAC)] THEN
      EXISTS_TAC `w:D->bool` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "fibm" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `l1:D ring`; `j:B->D`; `w:D->bool`]
        CURVE_CONSTANT_EXTENSION_RESTRICT_LAYER) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `w:D->bool`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      USE_THEN "ld" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(w:D->bool) IN fib`))) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\w:D->bool. {x | x IN ring_carrier l1 /\ I x IN w}`;
                 `\w:D->bool. curve_place_degree (k1,l1) (h':C->D) w`;
                 `fib:(D->bool)->bool`] NSUM_IMAGE) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`w1:D->bool`; `w2:D->bool`] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    USE_THEN "cc" (fun th -> MP_TAC(CONJUNCT2(CONJUNCT2
      (SPECL [`w1:D->bool`; `w2:D->bool`] th)))) THEN
    REWRITE_TAC[ASSUME `(w1:D->bool) IN fib`; ASSUME `(w2:D->bool) IN fib`;
                ASSUME `~(w1:D->bool = w2)`] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:D` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(z:D) IN ring_carrier l1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `!s t (z:D). s SUBSET t /\ z IN s ==> z IN t`) THEN
      EXISTS_TAC
       `ring_carrier(subring_generated l'
         (IMAGE (j:B->D) (ring_carrier l) UNION
          IMAGE (h':C->D)
           ((cc:(D->bool)->(D->bool)->C->bool) w1 w2)))` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM((fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) o
        check (fun th -> is_eq(concl th) && rhs(concl th) = `l1:D ring` &&
          can (find_term ((=) `cset:C->bool`)) (lhs(concl th)))) THEN
      MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
      MATCH_MP_TAC(SET_RULE
       `!(a:D->bool) (f:C->D) s t. s SUBSET t
          ==> a UNION IMAGE f s SUBSET a UNION IMAGE f t`) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `{x | x IN ring_carrier l1 /\ I x IN w1} =
      {x:D | x IN ring_carrier l1 /\ I x IN w2}` THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; I_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `z:D`) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  USE_THEN "ld" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(w:D->bool) IN fib`))) THEN
  SIMP_TAC[]);;

let CURVE_CONSTANT_EXTENSION_DEGREE_FORMULA = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        perfect_field k /\ algebraic_extension (k,k') i /\
        algebraic_extension (l,l') j /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        curve_over (k',l') h' /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        (!y. algebraic_over (k,l) h y ==> y IN IMAGE h (ring_carrier k))
        ==> !d. d IN
            group_carrier(free_abelian_group {w | curve_place (k,l) h w})
                ==> curve_divisor_degree (k',l') h'
                     (curve_divisor_pullback (k,l,l') h j d) =
                    curve_divisor_degree (k,l) h d`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
  SUBGOAL_THEN `separable_extension (k,k') (i:A->C)` ASSUME_TAC THENL
   [MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_has_principal_divisors (k',l') (h':C->D)` ASSUME_TAC
  THENL
   [UNDISCH_TAC `curve_over (k',l') (h':C->D)` THEN SIMP_TAC[curve_over];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v. v IN frag_support d ==> curve_place (k,l) (h:A->B) v`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `d IN group_carrier
       (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
    THEN REWRITE_TAC[CONJUNCT1 FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k',l') (h':C->D) w
        ==> dest_frag (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d) w =
            dest_frag d {y | y IN ring_carrier l /\ j y IN w}`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                         `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                         `d:(B->bool)frag`; `w:D->bool`;
                         `{y | y IN ring_carrier l /\ (j:B->D) y IN w}`]
      CURVE_CONSTANT_EXTENSION_PULLBACK_AT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. ~(curve_place (k',l') (h':C->D) w)
        ==> dest_frag (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d) w =
            &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                   `d:(B->bool)frag`] CURVE_CONSTANT_EXTENSION_PULLBACK) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `w:D->bool`]
      CURVE_CONSTANT_EXTENSION_PLACE_IFF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `pd = curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d` THEN
  ABBREV_TAC
   `sw = {w | curve_place (k',l') (h':C->D) w /\
              {y | y IN ring_carrier l /\ (j:B->D) y IN w} IN frag_support d}`
  THEN
  SUBGOAL_THEN `frag_support (pd:(D->bool)frag) SUBSET sw` ASSUME_TAC THENL
   [EXPAND_TAC "sw" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; frag_support] THEN
    X_GEN_TAC `w:D->bool` THEN
    ASM_CASES_TAC `curve_place (k',l') (h':C->D) w` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN frag_support d
        ==> FINITE {w | curve_place (k',l') (h':C->D) w /\
                        {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v}`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`]
      CURVE_CONSTANT_EXTENSION_FIBRE_SET_EQ) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`]
      CURVE_CONSTANT_EXTENSION_FIBRE_FINITE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (sw:(D->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\v. {w | curve_place (k',l') (h':C->D) w /\
                            {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v})
                    (frag_support d))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_FRAG_SUPPORT];
      EXPAND_TAC "sw" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `w:D->bool` THEN STRIP_TAC THEN
      REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN
      EXISTS_TAC `{y | y IN ring_carrier l /\ (j:B->D) y IN w}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `pd:(D->bool)frag`;
                 `sw:(D->bool)->bool`] CURVE_DIVISOR_DEGREE_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`\w:D->bool. {y | y IN ring_carrier l /\ (j:B->D) y IN w}`;
    `\w:D->bool. dest_frag (pd:(D->bool)frag) w *
                 &(curve_place_degree (k',l') (h':C->D) w)`;
    `sw:(D->bool)->bool`; `frag_support (d:(B->bool)frag)`] ISUM_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "sw" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
  REWRITE_TAC[curve_divisor_degree] THEN MATCH_MP_TAC ISUM_EQ THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN
   `{x | x IN sw /\ {y | y IN ring_carrier l /\ (j:B->D) y IN x} = v} =
    {w | curve_place (k',l') (h':C->D) w /\
         {y | y IN ring_carrier l /\ j y IN w} = v}`
  SUBST1_TAC THENL
   [EXPAND_TAC "sw" THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `w:D->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum {w | curve_place (k',l') (h':C->D) w /\
              {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v}
         (\w. dest_frag (pd:(D->bool)frag) w *
              &(curve_place_degree (k',l') h' w)) =
    isum {w | curve_place (k',l') h' w /\
              {y | y IN ring_carrier l /\ j y IN w} = v}
         (\w. dest_frag d v * &(curve_place_degree (k',l') h' w))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `w:D->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ISUM_LMUL] THEN AP_TERM_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\w:D->bool. curve_place_degree (k',l') (h':C->D) w`;
    `{w | curve_place (k',l') (h':C->D) w /\
          {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v}`]
   REAL_OF_NUM_ISUM)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`]
    CURVE_CONSTANT_EXTENSION_FIBRE_DEGREE_SUM) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A transcendental element and the genus without a perfect field            *)
(* ------------------------------------------------------------------------- *)

(* With the constants k, a curve over k has a transcendental element:        *)
(* otherwise l = h(k) would be separable over k                              *)
let CURVE_OVER_TRANSCENDENTAL_EXISTS_CONSTANTS = prove
 (`!k l (h:A->B).
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (!y. algebraic_over (k,l) h y ==> y IN IMAGE h (ring_carrier k))
        ==> ?t. transcendental_over (k,l) h t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "hc"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_NOT_SEPARABLE) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN
  REWRITE_TAC[NOT_EXISTS_THM; transcendental_over; DE_MORGAN_THM] THEN
  DISCH_THEN(LABEL_TAC "alg") THEN
  REWRITE_TAC[separable_extension; algebraic_extension] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!y:B. y IN ring_carrier l ==> algebraic_over (k,l) (h:A->B) y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REMOVE_THEN "alg" (MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN IMAGE (h:A->B) (ring_carrier k)` MP_TAC THENL
   [USE_THEN "hc" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[SEPARABLE_ELEMENT_IMAGE]);;

(* For l finite over k(x), x transcendental, and no separability: a place,   *)
(* finite L-spaces, curve_genus = ell(0) - 1 + g, and deg d - ell(d) = g - 1 *)
(* at every d of large degree                                                *)
let CURVE_GENUS_DATA_TRANSCENDENTAL = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> (?w. curve_place (k,l) h w) /\
            (!d. d IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w})
                 ==> finitely_generated_module k
                      (submodule_generated k (algebra_module (k,l) h)
                        (curve_lspace (k,l) h d))) /\
            ?g c. &(curve_genus (k,l) h) =
                  &(module_dimension k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h frag_0))) - &1 + g /\
                  !d. d IN group_carrier
                           (free_abelian_group {w | curve_place (k,l) h w}) /\
                      c <= curve_divisor_degree (k,l) h d
                      ==> curve_divisor_degree (k,l) h d -
                          &(module_dimension k
                             (submodule_generated k (algebra_module (k,l) h)
                               (curve_lspace (k,l) h d))) = g - &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  SUBGOAL_THEN `?w. curve_place (k,l) (h:A->B) w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      CURVE_PLACE_EXISTS_FUNCTION_FIELD) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h frag_0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      CURVE_LSPACE_ZERO_FINITE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) (h:A->B))
               (curve_lspace (k,l) h d))`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `d:(B->bool)frag`]
      CURVE_OVER_LSPACE_FINITE) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_RIEMANN_BOUNDED_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c0:int`) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c0:int`]
    CURVE_GENUS_REACHED_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int` (X_CHOOSE_THEN `d0:(B->bool)frag`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`g:int`; `curve_divisor_degree (k,l) (h:A->B) d0 + g`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_GENUS_SPECIALITY_REACHED THEN
    EXISTS_TAC `d0:(B->bool)frag` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`; `d:(B->bool)frag`]
    CURVE_GENUS_REACHED_LARGE_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* j t is transcendental over k', and l' is finite over k'(j t) when l is    *)
(* finite over k(t)                                                          *)
let CURVE_CONSTANT_EXTENSION_TRANSCENDENTAL_IMAGE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) t.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        transcendental_over (k,l) h t /\
        finite_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I
        ==> transcendental_over (k',l') h' (j t) /\
            finite_extension
             (subfield_generated l'
               (j t INSERT IMAGE h' (ring_carrier k')),l') I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (k,k') (i:A->C) /\ ring_homomorphism (l,l') (j:B->D) /\
    ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN `(j:B->D) t IN ring_carrier l'` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[transcendental_over] THEN DISCH_TAC THEN
    UNDISCH_TAC `transcendental_over (k,l) (h:A->B) t` THEN
    ASM_REWRITE_TAC[transcendental_over] THEN
    MP_TAC(ISPECL [`h:A->B`; `j:B->D`; `k:A ring`; `l:B ring`; `l':D ring`;
                   `t:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) t`;
                   `(h':C->D) o (i:A->C)`; `(j:B->D) o (h:A->B)`]
      ALGEBRAIC_OVER_EQ_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[o_THM] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC(ISPECL [`i:A->C`; `h':C->D`; `k:A ring`; `k':C ring`;
                         `l':D ring`; `(j:B->D) t`] ALGEBRAIC_OVER_TRANS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`; `j:B->D`;
    `subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `l:B ring`; `l':D ring`;
    `(j:B->D) t INSERT IMAGE (h':C->D) (ring_carrier k')`]
   FINITE_EXTENSION_COMPOSITUM) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`;
                   `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k)`]
      SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; INSERT_SUBSET] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; IMAGE_CLAUSES; IN_INSERT; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    X_GEN_TAC `y:B` THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `(i:A->C) x` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [SYM th]) o check (fun th -> is_eq(concl th) &&
                                   rand(concl th) = `l':D ring`)) THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ring_carrier(subfield_generated l'
       (IMAGE (j:B->D) (ring_carrier l) UNION
        IMAGE (h':C->D) (ring_carrier k')))` THEN
    REWRITE_TAC[SUBRING_SUBSET_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Linear disjointness and L-spaces                                          *)
(* ------------------------------------------------------------------------- *)

(* k-independent elements of l stay k'-independent in l' for k'/k separable  *)
(* and the constants in k (CURVE_BASE_CHANGE_INDEPENDENT, with               *)
(* PRIMITIVE_ELEMENT_GENSET in place of a perfect k)                         *)
let CURVE_CONSTANT_EXTENSION_INDEPENDENT = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (b:X->B).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        separable_extension (k,k') i /\
        (!y. algebraic_over (k,l) h y ==> y IN IMAGE h (ring_carrier k)) /\
        (!x. b x IN ring_carrier l) /\
        (!s c. FINITE s /\ (!x. x IN s ==> c x IN ring_carrier k) /\
               ring_sum l s (\x. ring_mul l (h(c x)) (b x)) = ring_0 l
               ==> !x. x IN s ==> c x = ring_0 k)
        ==> !s c. FINITE s /\ (!x. x IN s ==> c x IN ring_carrier k') /\
                  ring_sum l' s (\x. ring_mul l' (h'(c x)) (j(b x))) =
                  ring_0 l'
                  ==> !x. x IN s ==> c x = ring_0 k'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o ONCE_REWRITE_RULE[GSYM I_THM] o
    check (fun th -> free_in `b:X->B` (concl th) &&
                     length(fst(strip_forall(concl th))) = 2)) THEN
  MAP_EVERY X_GEN_TAC [`s:X->bool`; `c:X->C`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (k,k') (i:A->C) /\ ring_homomorphism (l,l') (j:B->D) /\
    ring_monomorphism (k',l') h'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a. a IN ring_carrier k' /\ algebraic_over (k,k') (i:A->C) a /\
        !x. x IN s
            ==> (c:X->C) x IN
                ring_carrier(subring_generated k'
                              (a INSERT IMAGE i (ring_carrier k)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`i:A->C`; `k:A ring`; `k':C ring`; `IMAGE (c:X->C) s`]
      PRIMITIVE_ELEMENT_GENSET) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:C` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `separable_extension (k,k') (i:A->C)` THEN
      REWRITE_TAC[separable_extension; algebraic_extension] THEN
      ASM_SMT_TAC[];
      X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:A->C`; `k:A ring`; `k':C ring`; `a:C`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. (h':C->D)(ring_pow k' (a:C) n) = ring_pow l' (h' a) n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?bs. FINITE bs /\ bs SUBSET ring_carrier k' /\
         IMAGE (h':C->D) bs =
         {ring_pow l' (h' a) n | n |
          n < poly_deg k (minimal_polynomial (k,k') (i:A->C) a)} /\
         ring_carrier(subring_generated k' (a INSERT IMAGE i (ring_carrier k)))
         = ring_span (k,k') i bs`
  (X_CHOOSE_THEN `bs:C->bool` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `{ring_pow k' (a:C) n | n |
       n < poly_deg k (minimal_polynomial (k,k') (i:A->C) a)}` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`i:A->C`; `k:A ring`; `k':C ring`; `a:C`]
        MINIMAL_POLYNOMIAL_POWERS_HAS_SIZE) THEN
      ASM_SIMP_TAC[HAS_SIZE];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[RING_POW];
      GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      MP_TAC(ISPECL [`i:A->C`; `k:A ring`; `k':C ring`;
                     `minimal_polynomial (k,k') (i:A->C) a`; `a:C`]
        RING_SIMPLE_ALGEBRAIC_EXTENSION_SPAN) THEN
      ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?aa. !x. x IN s
             ==> (!y. y IN bs ==> (aa:X->C->A) x y IN ring_carrier k) /\
                 (c:X->C) x =
                 ring_sum k' bs (\y. ring_mul k' ((i:A->C)(aa x y)) y)`
  (X_CHOOSE_TAC `aa:X->C->A`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:X->C) x IN ring_span (k,k') (i:A->C) bs` MP_TAC THENL
     [FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
        is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(rand(concl th))))) = "ring_span"
         with Failure _ -> false))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`i:A->C`; `k:A ring`; `k':C ring`; `bs:C->bool`]
      RING_SPAN_FINITE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_independent (l,l') (j:B->D) (IMAGE (h':C->D) bs)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`i:A->C`; `h':C->D`; `k:A ring`; `k':C ring`;
                   `l':D ring`; `a:C`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier k
          ==> ((j:B->D) o (h:A->B)) x = ((h':C->D) o (i:A->C)) x`
    ASSUME_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism (k,l') ((h':C->D) o (i:A->C))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(h':C->D) a`;
                   `(h':C->D) o (i:A->C)`; `(j:B->D) o (h:A->B)`]
      ALGEBRAIC_OVER_EQ_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `j:B->D`;
                   `(h':C->D) a`] MINIMAL_POLYNOMIAL_DEG_CONSTANTS_LE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(h':C->D) o (i:A->C)`;
                   `(j:B->D) o (h:A->B)`; `(h':C->D) a`]
      MINIMAL_POLYNOMIAL_BASE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`i:A->C`; `h':C->D`; `k:A ring`; `k':C ring`;
                   `l':D ring`; `a:C`]
      MINIMAL_POLYNOMIAL_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_INDEPENDENT_MONO THEN
    EXISTS_TAC
     `{ring_pow l' ((h':C->D) a) n | n |
       n < poly_deg l (minimal_polynomial (l,l') (j:B->D) (h' a))}` THEN
    ASM_SIMP_TAC[RING_INDEPENDENT_MINIMAL_POLYNOMIAL_POWERS] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[LTE_TRANS];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`; `h':C->D`;
    `i:A->C`; `j:B->D`; `b:X->B`; `bs:C->bool`; `s:X->bool`; `c:X->C`;
    `aa:X->C->A`] CURVE_BASE_CHANGE_INDEPENDENT_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(ACCEPT_TAC o REWRITE_RULE[I_THM] o check (fun th ->
      try rator(concl th) = `I:bool->bool` with Failure _ -> false));
    ALL_TAC] THEN
  CONJ_TAC THEN ASM_SIMP_TAC[]);;

(* ell'(pullback d) = ell(d), with L'(pullback d) finite dimensional         *)
(* (CURVE_BASE_CHANGE_ELL_EQ, with CURVE_CONSTANT_EXTENSION_LSPACE)          *)
let CURVE_CONSTANT_EXTENSION_ELL_EQ = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) d.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        separable_extension (k,k') i /\ algebraic_extension (l,l') j /\
        curve_has_principal_divisors (k',l') h' /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        (!y. algebraic_over (k,l) h y ==> y IN IMAGE h (ring_carrier k)) /\
        ~finite_extension (k,l) h /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d))
        ==> finitely_generated_module k'
             (submodule_generated k' (algebra_module (k',l') h')
               (curve_lspace (k',l') h'
                 (curve_divisor_pullback (k,l,l') h j d))) /\
            module_dimension k'
             (submodule_generated k' (algebra_module (k',l') h')
               (curve_lspace (k',l') h'
                 (curve_divisor_pullback (k,l,l') h j d))) =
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
  SUBGOAL_THEN `algebraic_extension (k,k') (i:A->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SEPARABLE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
    CURVE_LSPACE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                 `curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d`]
    CURVE_LSPACE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `curve_lspace (k,l) (h:A->B) d`]
    SUBMODULE_GENERATED_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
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
    CURVE_CONSTANT_EXTENSION_INDEPENDENT) THEN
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
    curve_lspace (k',l') h' (curve_divisor_pullback (k,l,l') (h:A->B) j d)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                     `IMAGE (j:B->D) b`] MODULE_SPAN_ALGEBRA_MODULE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC
       `submodule k' (algebra_module (k',l') (h':C->D))
         (curve_lspace (k',l') h'
           (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d))` THEN
      REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE `(t:D->bool) SUBSET u ==> g INTER t SUBSET u`) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                           `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                           `d:(B->bool)frag`; `y:B`]
        CURVE_CONSTANT_EXTENSION_IMAGE_LSPACE) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                     `d:(B->bool)frag`] CURVE_CONSTANT_EXTENSION_LSPACE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[MODULE_SPAN_ALGEBRA_MODULE] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM RING_SPAN_SPAN] THEN
      MATCH_MP_TAC RING_SPAN_MONO THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                           `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                           `b:B->bool`; `y:B`] RING_SPAN_LIFT_IMAGE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(IMAGE (j:B->D) b) = N` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_monomorphism (l,l') (j:B->D)` THEN
    REWRITE_TAC[ring_monomorphism] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (j:B->D) b SUBSET
    curve_lspace (k',l') (h':C->D)
     (curve_divisor_pullback (k,l,l') (h:A->B) j d)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC RING_SPAN_SUPERSET THEN
    ASM_SMT_TAC[RING_INDEPENDENT_IMP_SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k':C ring`;
      `FST(submodule_generated k' (algebra_module (k',l') (h':C->D))
            (curve_lspace (k',l') h'
              (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d)))`;
      `SND(submodule_generated k' (algebra_module (k',l') (h':C->D))
            (curve_lspace (k',l') h'
              (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d)))`]
     FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_SUBMODULE_GENERATED; MODULE_ALGEBRA_MODULE];
      DISCH_THEN SUBST1_TAC] THEN
    EXISTS_TAC `IMAGE (j:B->D) b` THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                   `curve_lspace (k',l') (h':C->D)
                     (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d)`;
                   `IMAGE (j:B->D) b`] SUBMODULE_GENERATED_BASIS_EQ) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                   `curve_lspace (k',l') (h':C->D)
                     (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d)`;
                   `IMAGE (j:B->D) b`]
      SUBMODULE_GENERATED_DIMENSION_BASIS) THEN
    ASM_SIMP_TAC[FINITE_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Pullbacks of places and the comparison of the genera                      *)
(* ------------------------------------------------------------------------- *)

(* The pullback lies in the divisor group of l' over k' and commutes with 0  *)
(* and with integer multiples                                                *)
let CURVE_CONSTANT_EXTENSION_PULLBACK_BASICS = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
        algebraic_extension (l,l') j /\
        curve_has_principal_divisors (k',l') h' /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l'
        ==> (!d. curve_divisor_pullback (k,l,l') h j d IN
                 group_carrier
                  (free_abelian_group {w | curve_place (k',l') h' w})) /\
            curve_divisor_pullback (k,l,l') h j frag_0 = frag_0 /\
            (!n d. curve_divisor_pullback (k,l,l') h j (frag_cmul n d) =
                   frag_cmul n (curve_divisor_pullback (k,l,l') h j d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{w | curve_place (k,l') ((j:B->D) o (h:A->B)) w} =
    {w | curve_place (k',l') (h':C->D) w}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `w:D->bool` THEN
    MATCH_MP_TAC CURVE_CONSTANT_EXTENSION_PLACES_SAME THEN
    EXISTS_TAC `i:A->C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d IN
        group_carrier
         (free_abelian_group {w | curve_place (k':C ring,l') (h':C->D) w}) /\
        !w. dest_frag (curve_divisor_pullback (k,l,l') h j d) w =
            if curve_place (k,l') (j o h) w
            then &(ramification_index
                    (subring_generated l
                      {x | x IN ring_carrier l /\ j x IN w},
                     subring_generated l' w) j
                    {y | y IN w /\
                         (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
                 dest_frag d {x | x IN ring_carrier l /\ j x IN w}
            else &0`
  (LABEL_TAC "pb") THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `d:(B->bool)frag`]
      CURVE_CONSTANT_EXTENSION_PULLBACK) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "pb" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN X_GEN_TAC `w:D->bool` THEN
    USE_THEN "pb" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[DEST_FRAG_0; INT_MUL_RZERO; COND_ID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `d:(B->bool)frag`] THEN
  REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN X_GEN_TAC `w:D->bool` THEN
  USE_THEN "pb" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[DEST_FRAG_CMUL] THEN
  USE_THEN "pb" (fun th -> REWRITE_TAC[th]) THEN
  COND_CASES_TAC THEN REWRITE_TAC[INT_MUL_RZERO] THEN INT_ARITH_TAC);;

(* The pullback of a place v has degree at least 1 over k': it is effective, *)
(* with value 1 at a place over v                                            *)
let CURVE_CONSTANT_EXTENSION_PULLBACK_PLACE_DEGREE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) v.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
        algebraic_extension (l,l') j /\ curve_over (k',l') h' /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        (!y. algebraic_over (k,l) h y ==> y IN IMAGE h (ring_carrier k)) /\
        curve_place (k,l) h v
        ==> &1 <= curve_divisor_degree (k',l') h'
                   (curve_divisor_pullback (k,l,l') h j (frag_of v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `l:B ring`; `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                 `I:B->B`; `j:B->D`; `v:B->bool`]
    CURVE_CONSTANT_EXTENSION_PLACE_OVER) THEN
  ASM_REWRITE_TAC[I_THM; I_O_ID] THEN ANTS_TAC THENL
   [REWRITE_TAC[FIELD_EXTENSION_REFL] THEN ASM_SMT_TAC[field_extension];
    DISCH_THEN(X_CHOOSE_THEN `w:D->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
    CURVE_CONSTANT_EXTENSION_PULLBACK_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SPEC `frag_of(v:B->bool)` o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!w'. &0 <= dest_frag (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D)
                           (frag_of v)) w'`
  ASSUME_TAC THENL
   [X_GEN_TAC `w':D->bool` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                   `frag_of(v:B->bool)`]
      CURVE_CONSTANT_EXTENSION_PULLBACK) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    REWRITE_TAC[DEST_FRAG_OF] THEN
    REPEAT COND_CASES_TAC THEN
    REWRITE_TAC[INT_MUL_RID; INT_MUL_RZERO; INT_POS; INT_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dest_frag (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D)
                (frag_of v)) w = &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                   `frag_of(v:B->bool)`; `w:D->bool`; `v:B->bool`]
      CURVE_CONSTANT_EXTENSION_PULLBACK_AT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DEST_FRAG_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= curve_divisor_degree (k',l') (h':C->D)
           (frag_sub (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D)
                       (frag_of v))
                     (frag_of w))`
  MP_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_DEGREE_NONNEG THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                   IN_ELIM_THM];
      X_GEN_TAC `w':D->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN
      COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
        FIRST_X_ASSUM(MP_TAC o SPEC `w':D->bool` o check (fun th ->
          is_forall(concl th) && is_binary "int_le"
            (snd(strip_forall(concl th))))) THEN
        INT_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF] THEN
  SUBGOAL_THEN `~(curve_place_degree (k',l') (h':C->D) w = 0)` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  MP_TAC(SPEC `curve_place_degree (k',l') (h':C->D) w` INT_POS) THEN
  INT_ARITH_TAC);;

(* If n a - e(n) = g - 1 whenever c <= n a, n b - e(n) = g' - 1 whenever c'  *)
(* <= n b, and a, b >= 1, then a = b and g = g' (compare two consecutive n)  *)
let CURVE_GENUS_COMPARE_ARITH = prove
 (`!(e:int->int) a b g g' c c'.
        &1 <= a /\ &1 <= b /\
        (!n. c <= n * a ==> n * a - e n = g - &1) /\
        (!n. c' <= n * b ==> n * b - e n = g' - &1)
        ==> a = b /\ g = g'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ea") (LABEL_TAC "eb")))) THEN
  ABBREV_TAC `m = abs(c:int) + abs(c':int)` THEN
  SUBGOAL_THEN `&0 <= m /\ c <= m /\ (c':int) <= m` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (m:int) * ((a:int) - &1) /\ &0 <= m * ((b:int) - &1) /\
    &0 <= (m + &1) * (a - &1) /\ &0 <= (m + &1) * (b - &1)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN
    ASM_INT_ARITH_TAC;
    REWRITE_TAC[INT_SUB_LDISTRIB; INT_MUL_RID] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `(c:int) <= m * a /\ c <= (m + &1) * a /\ (c':int) <= m * b /\
    c' <= (m + &1) * b`
  STRIP_ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "ea" (fun th ->
    MP_TAC(MATCH_MP th (ASSUME `(c:int) <= (m + &1) * a`)) THEN
    MP_TAC(MATCH_MP th (ASSUME `(c:int) <= m * a`))) THEN
  REMOVE_THEN "eb" (fun th ->
    MP_TAC(MATCH_MP th (ASSUME `(c':int) <= (m + &1) * b`)) THEN
    MP_TAC(MATCH_MP th (ASSUME `(c':int) <= m * b`))) THEN
  REWRITE_TAC[INT_ADD_RDISTRIB; INT_MUL_LID] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `a:int = b` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The genus under algebraic separable constant field extensions             *)
(* ------------------------------------------------------------------------- *)

(* The genus is preserved for k'/k algebraic and separable, of any degree    *)
(* (CURVE_CONSTANT_EXTENSION_GENUS without its finiteness and l'/l           *)
(* algebraicity hypotheses)                                                  *)
let CURVE_CONSTANT_EXTENSION_GENUS_SEPARABLE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        separable_extension (k,k') i /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        curve_over (k',l') h' /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        (!y. algebraic_over (k,l) h y ==> y IN IMAGE h (ring_carrier k))
        ==> curve_genus (k',l') h' = curve_genus (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `algebraic_extension (k,k') (i:A->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SEPARABLE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_extension (l,l') (j:B->D)` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_CONSTANT_EXTENSION_ALGEBRAIC THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `k':C ring`; `h:A->B`; `h':C->D`;
                          `i:A->C`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nz'")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "nz")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS_CONSTANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:B`) THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),l)
     I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_FINITE_TRANSCENDENTAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `t:B`]
    CURVE_CONSTANT_EXTENSION_TRANSCENDENTAL_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~finite_extension (k,l) (h:A->B)` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
    REWRITE_TAC[algebraic_extension] THEN
    UNDISCH_TAC `transcendental_over (k,l) (h:A->B) t` THEN
    REWRITE_TAC[transcendental_over] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
      CURVE_GENUS_DATA_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `P:B->bool`)
   (CONJUNCTS_THEN2 (LABEL_TAC "fin")
    (X_CHOOSE_THEN `g:int` (X_CHOOSE_THEN `c:int`
      (CONJUNCTS_THEN2 (LABEL_TAC "gl") (LABEL_TAC "ll")))))) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `(j:B->D) t`]
    CURVE_GENUS_DATA_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `g':int` (X_CHOOSE_THEN `c':int`
      (CONJUNCTS_THEN2 (LABEL_TAC "gl'") (LABEL_TAC "ll'")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
    CURVE_CONSTANT_EXTENSION_PULLBACK_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pbd")
   (CONJUNCTS_THEN2 (LABEL_TAC "pb0") (LABEL_TAC "pbc"))) THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier
              (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        ==> module_dimension k'
             (submodule_generated k' (algebra_module (k',l') (h':C->D))
               (curve_lspace (k',l') h'
                 (curve_divisor_pullback (k,l,l') h (j:B->D) d))) =
            module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d))`
  (LABEL_TAC "ell") THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `d:(B->bool)frag`]
      CURVE_CONSTANT_EXTENSION_ELL_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "fin" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. frag_cmul n (frag_of P) IN
        group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  (LABEL_TAC "dm") THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `P:B->bool`]
    CURVE_CONSTANT_EXTENSION_PULLBACK_PLACE_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &(curve_place_degree (k,l) (h:A->B) P):int`
  ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LE; ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`] THEN
    USE_THEN "nz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\n:int. &(module_dimension k
               (submodule_generated k (algebra_module (k,l) (h:A->B))
                 (curve_lspace (k,l) h (frag_cmul n (frag_of P))))):int`;
    `&(curve_place_degree (k,l) (h:A->B) P):int`;
    `curve_divisor_degree (k',l') (h':C->D)
      (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) (frag_of P))`;
    `g:int`; `g':int`; `c:int`; `c':int`] CURVE_GENUS_COMPARE_ARITH)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `n:int` THEN DISCH_TAC
    THENL
     [REWRITE_TAC[GSYM CURVE_DIVISOR_DEGREE_SINGLE] THEN
      USE_THEN "ll" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SINGLE];
      USE_THEN "ell" (MP_TAC o C MATCH_MP (SPEC `n:int`
        (ASSUME `!n. frag_cmul n (frag_of P) IN
           group_carrier(free_abelian_group
             {w | curve_place (k,l) (h:A->B) w})`))) THEN
      USE_THEN "pbc" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM CURVE_DIVISOR_DEGREE_CMUL] THEN
      USE_THEN "ll'" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL] THEN
      ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]];
    DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  USE_THEN "gl" SUBST1_TAC THEN USE_THEN "gl'" SUBST1_TAC THEN
  USE_THEN "ell" (MP_TAC o SPEC `frag_0:(B->bool)frag`) THEN
  USE_THEN "pb0" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP_CLOSURE] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `g:int = g'` THEN INT_ARITH_TAC);;
