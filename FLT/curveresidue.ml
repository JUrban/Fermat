(* ========================================================================= *)
(* Residue fields, the degree of a place, and evaluation at a place.         *)
(*                                                                           *)
(* curve_place_degree (k,l) h w is ANT's residue_degree at the maximal       *)
(* ideal of the place w (CURVE_PLACE_DEGREE_RESIDUE gives it at any          *)
(* maximal ideal), the degree of the residue field over k                    *)
(* (CURVE_PLACE_DEGREE_EXTENSION). curve_eval (k,l) h w x is, for x in w,    *)
(* the c in k with h c - x in the maximal ideal, unique when it exists       *)
(* (CURVE_EVAL_UNIQUE), and some element of k otherwise; ring_0 k off w. A   *)
(* rational place is one of degree 1 (CURVE_PLACE_RATIONAL: onto the residue *)
(* field iff degree 1) and a finite residue field is degree nonzero          *)
(* (CURVE_PLACE_FINITE_RESIDUE, with the residue field explicit, since       *)
(* extension_degree is 0 for an infinite extension).                         *)
(*                                                                           *)
(* Main results:                                                             *)
(* - for l finite over k(x) and f transcendental, l is finite over k(f)      *)
(*   (FUNCTION_FIELD_FINITE_TRANSCENDENTAL);                                 *)
(* - residue fields of a function field are finite, of degree at most        *)
(*   [l:k(z)] for z in the maximal ideal (CURVE_PLACE_DEGREE_BOUND,          *)
(*   Stichtenoth 1.1.15), and over an algebraically closed k every place     *)
(*   has degree 1 (CURVE_PLACE_DEGREE_ALGCLOSED,                             *)
(*   CURVE_PLACE_RATIONAL_ALGCLOSED);                                        *)
(* - evaluation: CURVE_EVAL_UNIQUE, _CONST,                                  *)
(*   _1, _RESIDUE, _CONGR, _MUL, _ADD, _NONZERO, _INV, _ZPOW (integer        *)
(*   powers as group_zpow in the unit groups), _EQ_0, _EQ_CONST.             *)
(* - places through a prime: over the algebraically closed residue field k   *)
(*   of a local ring A0, for a domain C finite over A0[j] and a prime p of   *)
(*   C strictly inside a maximal ideal y, a place w of a function field l    *)
(*   over k with a residue map res on w and rho : C -> w of kernel p with    *)
(*   res o rho = theta o psi (CURVE_PLACE_EXISTS_RING_HOM_RESIDUE).          *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 36 theorems of this file are kept.  *)

needs "FLT/curveplace.ml";;

(* ------------------------------------------------------------------------- *)
(* The constants                                                             *)
(* ------------------------------------------------------------------------- *)

(* ANT's residue_degree at the maximal ideal. CURVE_PLACE_DEGREE_RESIDUE     *)
(* gives it at any maximal ideal.                                            *)
let curve_place_degree = new_definition
 `curve_place_degree (k:A ring,l:B ring) (h:A->B) (w:B->bool) =
        residue_degree (k,subring_generated l w) h
          {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`;;

(* For x in w, the c in k whose image has the residue of x, that is h c - x  *)
(* in the maximal ideal of w (the inverse of k -> kappa); some element of k  *)
(* when no such c exists; ring_0 k off w. So the value always lies in k; the *)
(* c is unique (CURVE_EVAL_UNIQUE).                                          *)
let curve_eval = new_definition
 `curve_eval (k:A ring,l:B ring) (h:A->B) (w:B->bool) (x:B) =
        if x IN w
        then @c. c IN ring_carrier k /\
                 ((h c = x \/ ~(ring_inv l (ring_sub l (h c) x) IN w)) \/
                  ~(?d. d IN ring_carrier k /\
                        (h d = x \/
                         ~(ring_inv l (ring_sub l (h d) x) IN w))))
        else ring_0 k`;;

(* ------------------------------------------------------------------------- *)
(* Residue fields and the degree of a place                                  *)
(* ------------------------------------------------------------------------- *)

(* l finite over k(x) and f transcendental give l finite over k(f) *)
let FUNCTION_FIELD_FINITE_TRANSCENDENTAL = prove
 (`!k l (h:A->B) x f.
        field_extension (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        transcendental_over (k,l) h f
        ==> finite_extension
             (subfield_generated l (f INSERT IMAGE h (ring_carrier k)),l) I`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~trivial_ring(l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_span (k,l) (h:A->B) {x} = ring_carrier l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `{x:B}`]
      ALGEBRAICALLY_SPANNING_SPAN) THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_SPANNING; SING_SUBSET] THEN
    MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
    SUBGOAL_THEN
     `IMAGE (h:A->B) (ring_carrier k) UNION {x} =
      x INSERT IMAGE h (ring_carrier k)`
    SUBST1_TAC THENL [SET_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN algebraic_span (k,l) (h:A->B) {f}` MP_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `{}:B->bool`;
                   `f:B`; `x:B`] ALGEBRAIC_SPAN_EXCHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ALGEBRAIC_SPAN_EMPTY; IN_ELIM_THM] THEN
    ASM_MESON_TAC[transcendental_over];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ALGEBRAIC_SPAN; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier k) UNION {f} =
    f INSERT IMAGE h (ring_carrier k)`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `Mf = subfield_generated l (f INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  SUBGOAL_THEN `field_extension(l:B ring,l) I` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_REFL]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM ALGEBRAIC_OVER_SUBFIELD_SUBRING_GENERATED] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `field_extension(Mf:B ring,l) I` ASSUME_TAC THENL
   [EXPAND_TAC "Mf" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `Mf:B ring`; `l:B ring`; `x:B`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN
  ABBREV_TAC `N = subfield_generated l (x INSERT ring_carrier(Mf:B ring))` THEN
  SUBGOAL_THEN `ring_carrier(N:B ring) subfield_of l` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(Mf:B ring) SUBSET ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "Mf" THEN REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B) INSERT ring_carrier(Mf:B ring) SUBSET ring_carrier N`
  ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET
    THEN ASM_REWRITE_TAC[INSERT_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier Mf`
  ASSUME_TAC THENL
   [EXPAND_TAC "Mf" THEN MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET
    THEN ASM_REWRITE_TAC[INSERT_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l
      ((x:B) INSERT IMAGE (h:A->B) (ring_carrier k))) SUBSET ring_carrier N`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`;
    `subfield_generated l ((x:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `l:B ring`; `ring_carrier(N:B ring)`]
   FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  EXPAND_TAC "N" THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:B->B`; `I:B->B`; `Mf:B ring`; `N:B ring`; `l:B ring`]
    FINITE_EXTENSION_TRANS) THEN
  ASM_REWRITE_TAC[I_O_ID]);;

(* curve_place_degree is residue_degree at any maximal ideal *)
let CURVE_PLACE_DEGREE_RESIDUE = prove
 (`!k l (h:A->B) w m.
        curve_place (k,l) h w /\ maximal_ideal (subring_generated l w) m
        ==> curve_place_degree (k,l) h w =
            residue_degree (k,subring_generated l w) h m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_PLACE_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[curve_place_degree]);;

(* the residue field of a place is an extension of k *)
let CURVE_PLACE_RESIDUE_FIELD_EXTENSION = prove
 (`!k l (h:A->B) w m.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        maximal_ideal (subring_generated l w) m
        ==> field_extension (k,quotient_ring (subring_generated l w) m)
                            (ring_coset (subring_generated l w) m o h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `field(quotient_ring (subring_generated l w) (m:B->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,quotient_ring (subring_generated l w) m)
                      (ring_coset (subring_generated l w) m o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated l (w:B->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[field_extension] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `quotient_ring (subring_generated l w) (m:B->bool)`;
                 `ring_coset (subring_generated l w) m o (h:A->B)`]
    FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> (p \/ q ==> q)`) THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
  ASSUM_LIST(fun ths ->
    REWRITE_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_1) ths)) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL]);;

let CURVE_PLACE_DEGREE_EXTENSION = prove
 (`!k l (h:A->B) w m.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        maximal_ideal (subring_generated l w) m
        ==> curve_place_degree (k,l) h w =
            extension_degree (k,quotient_ring (subring_generated l w) m)
                             (ring_coset (subring_generated l w) m o h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_PLACE_DEGREE_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[residue_degree] THEN MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
  REWRITE_TAC[IMAGE_I] THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
  MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `k:A ring` THEN REWRITE_TAC[CARRIER_SUBRING_OF] THEN
  MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
  MATCH_MP_TAC CURVE_PLACE_RESIDUE_FIELD_EXTENSION THEN ASM_REWRITE_TAC[]);;

let CURVE_PLACE_RATIONAL = prove
 (`!k l (h:A->B) w m.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        maximal_ideal (subring_generated l w) m
        ==> ((!y. y IN ring_carrier(quotient_ring (subring_generated l w) m)
                  ==> ?c. c IN ring_carrier k /\
                          ring_coset (subring_generated l w) m (h c) = y) <=>
             curve_place_degree (k,l) h w = 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_1] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET; EXTENSION; IN_IMAGE; o_THM] THEN MESON_TAC[]);;

let CURVE_PLACE_FINITE_RESIDUE = prove
 (`!k l (h:A->B) w m.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        maximal_ideal (subring_generated l w) m
        ==> (finite_extension (k,quotient_ring (subring_generated l w) m)
                              (ring_coset (subring_generated l w) m o h) <=>
             ~(curve_place_degree (k,l) h w = 0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
  ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0]);;

let CURVE_PLACE_DEGREE_ALGCLOSED = prove
 (`!k l (h:A->B) w.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_place (k,l) h w /\ ~(curve_place_degree (k,l) h w = 0)
        ==> curve_place_degree (k,l) h w = 1`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `m = {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l w) (m:B->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `m:B->bool`] CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_PLACE_FINITE_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC EXTENSION_DEGREE_ISOMORPHISM THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_NO_PROPER_ALGEBRAIC_EXTENSION THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]);;

(* for z in an ideal n of w, p(z) is its constant term modulo n *)
let CURVE_PLACE_POLY_EXTEND_RESIDUE = prove
 (`!k l (h:A->B) w n z p.
        ring_homomorphism(k,l) h /\ w subring_of l /\
        ring_ideal (subring_generated l w) n /\
        (!c. c IN ring_carrier k ==> h c IN w) /\ z IN n /\
        p IN ring_carrier(poly_ring k (:1))
        ==> poly_extend(k,l) h (\u. z) p IN w /\
            ring_sub l (poly_extend(k,l) h (\u. z) p) (h(p monomial_1)) IN n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l w) = (w:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `(n:B->bool) SUBSET w` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN w` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,subring_generated l w) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend(k,subring_generated l w) (h:A->B) (\u:1. z) p =
    poly_extend(k,l) h (\u. z) p`
  (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC POLY_EXTEND_INTO_SUBRING_GENERATED THEN
    EXISTS_TAC `(:1)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `subring_generated l (w:B->bool)`; `h:A->B`;
                   `p:(1->num)->A`; `\u:1. (z:B)`] POLY_EXTEND) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B)((p:(1->num)->A) monomial_1) IN w` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC POLY_MONOMIAL_IN_CARRIER THEN
    EXISTS_TAC `(:1)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBST1_TAC(SYM(ISPECL [`l:B ring`; `w:B->bool`]
    RING_SUB_SUBRING_GENERATED)) THEN
  MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `n:B->bool`;
                 `poly_extend(k,subring_generated l w) (h:A->B) (\u:1. z) p`;
                 `(h:A->B)((p:(1->num)->A) monomial_1)`] RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[POLY_EXTEND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `subring_generated l (w:B->bool)`;
                 `quotient_ring (subring_generated l (w:B->bool)) n`;
                 `h:A->B`; `(:1)`; `\u:1. (z:B)`;
                 `ring_coset (subring_generated l (w:B->bool)) n`;
                 `p:(1->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated l w) n o (\u:1. (z:B)) =
    (\u. ring_0(quotient_ring (subring_generated l w) n))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[o_THM] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `quotient_ring (subring_generated l (w:B->bool)) n`;
                 `(:1)`; `ring_coset (subring_generated l w) n o (h:A->B)`;
                 `p:(1->num)->A`] POLY_EXTEND_AT_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated l (w:B->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    SIMP_TAC[o_THM]]);;

(* for z transcendental in the maximal ideal n, each y of w in k(z) is     *)
(* h(c) mod n: w meets k(z) in the localization of k[z] at its centre, so  *)
(* b(z) y = a(z) with b(0) nonzero (DEDEKIND_VALUATION_POS); c = a(0)/b(0) *)
let CURVE_PLACE_TRANSCENDENTAL_RESIDUE = prove
 (`!k l (h:A->B) w n z y.
        field_extension (k,l) h /\ valuation_subring l w /\
        maximal_ideal (subring_generated l w) n /\
        (!c. c IN ring_carrier k ==> h c IN w) /\
        transcendental_over (k,l) h z /\ z IN w /\ ~(ring_inv l z IN w) /\
        y IN ring_carrier
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k))) /\
        y IN w
        ==> ?c. c IN ring_carrier k /\ ring_sub l (h c) y IN n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring l (w:B->bool)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `n:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!u:B. u IN w ==> u IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l /\ ~algebraic_over (k,l) (h:A->B) z`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN n` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `n:B->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `M = subfield_generated l (z INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  SUBGOAL_THEN
   `(z:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier M`
  ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:B) IN ring_carrier M /\
    IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier M`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(M:B ring) subfield_of l /\
    ring_carrier(M:B ring) subring_of l /\
    field(M:B ring) /\ field_extension(k,M) (h:A->B) /\
    field_extension(M,l) (I:B->B) /\
    ring_carrier M SUBSET ring_carrier l /\
    ring_mul M = ring_mul (l:B ring) /\ ring_0 M = ring_0 l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_EXTENSION_SUBFIELD_GENERATED;
                 RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
                 SUBFIELD_SUBFIELD_GENERATED; SUBRING_SUBFIELD_GENERATED;
                 CONJUNCT2 SUBFIELD_GENERATED] THEN
    EXPAND_TAC "M" THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  (* k[X] -> M is a field of fractions *)
  ABBREV_TAC `ev = poly_extend(k,M) (h:A->B) (\u:1. z)` THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring k (:1))
        ==> (ev:((1->num)->A)->B) p = poly_extend(k,l) h (\u:1. z) p`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "ev" THEN
    SUBGOAL_THEN `(M:B ring) = subring_generated l (ring_carrier M)`
    SUBST1_TAC THENL
     [EXPAND_TAC "M" THEN REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    MATCH_MP_TAC POLY_EXTEND_INTO_SUBRING_GENERATED THEN
    EXISTS_TAC `(:1)` THEN ASM_REWRITE_TAC[IN_UNIV] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring k (:1),M) (ev:((1->num)->A)->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_of_fractions(poly_ring k (:1),M) (ev:((1->num)->A)->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_of_fractions; RING_MONOMORPHISM_ALT] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN
      REFUTE_THEN ASSUME_TAC THEN
      UNDISCH_TAC `~algebraic_over (k,l) (h:A->B) z` THEN
      REWRITE_TAC[algebraic_over] THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `q:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(ev:((1->num)->A)->B) q = ring_0 l` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y':B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `z:B`; `y':B`]
      SUBFIELD_GENERATED_INSERT_FRACTIONS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `P0:(1->num)->A` (X_CHOOSE_THEN `Q0:(1->num)->A`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`P0:(1->num)->A`; `Q0:(1->num)->A`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `~(poly_extend(k,l) (h:A->B) (\u:1. z)
           (ring_0(poly_ring k (:1))) = ring_0 l)` THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_REWRITE_TAC[IN_UNIV];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `P0:(1->num)->A`)) (concl th))) THEN
      MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_REWRITE_TAC[POLY_EXTEND] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  (* the contraction vz of w to M *)
  ABBREV_TAC `vz = {u:B | u IN ring_carrier M /\ u IN w}` THEN
  ABBREV_TAC `nz = {u:B | u IN ring_carrier M /\ u IN n}` THEN
  MP_TAC(ISPECL [`I:B->B`; `M:B ring`; `l:B ring`; `w:B->bool`; `n:B->bool`]
    VALUATION_SUBRING_PREIMAGE) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (ev:((1->num)->A)->B) (ring_carrier(poly_ring k (:1))) SUBSET vz`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `q:(1->num)->A` THEN DISCH_TAC THEN EXPAND_TAC "vz" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXPAND_TAC "ev" THEN REWRITE_TAC[POLY_EXTEND]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `n:B->bool`; `z:B`; `q:(1->num)->A`]
      CURVE_PLACE_POLY_EXTEND_RESIDUE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(vz = ring_carrier(M:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_inv l (z:B) IN ring_carrier M` MP_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN EXPAND_TAC "vz" THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN vz` MP_TAC THENL
   [EXPAND_TAC "vz" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `M:B ring`;
                 `ev:((1->num)->A)->B`; `vz:B->bool`; `nz:B->bool`]
    DEDEKIND_VALUATION_SUBRING_LOCALIZATION) THEN
  ASM_SIMP_TAC[PID_IMP_DEDEKIND; PID_POLY_RING] THEN
  ABBREV_TAC
   `P = {a:(1->num)->A | a IN ring_carrier(poly_ring k (:1)) /\
                         (ev:((1->num)->A)->B) a IN nz}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `M:B ring`;
                 `ev:((1->num)->A)->B`; `P:((1->num)->A)->bool`; `y:B`]
    DEDEKIND_VALUATION_POS) THEN
  ASM_SIMP_TAC[PID_IMP_DEDEKIND; PID_POLY_RING] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->A` (X_CHOOSE_THEN `b:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  (* the residue of y is that of a constant *)
  SUBGOAL_THEN `~((ev:((1->num)->A)->B) b IN n)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(ev:((1->num)->A)->B) b IN ring_carrier M` MP_TAC THENL
     [EXPAND_TAC "ev" THEN REWRITE_TAC[POLY_EXTEND]; ALL_TAC] THEN
    UNDISCH_TAC `~((b:(1->num)->A) IN P)` THEN
    EXPAND_TAC "P" THEN EXPAND_TAC "nz" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    UNDISCH_TAC `(b:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (poly_extend(k,l) (h:A->B) (\u:1. z) b) y =
    poly_extend(k,l) h (\u:1. z) a /\
    ~(poly_extend(k,l) (h:A->B) (\u:1. z) b IN n)`
  MP_TAC THENL
   [UNDISCH_TAC `ring_mul l ((ev:((1->num)->A)->B) b) y = ev a` THEN
    UNDISCH_TAC `~((ev:((1->num)->A)->B) b IN n)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `n:B->bool`;
                 `z:B`; `a:(1->num)->A`] CURVE_PLACE_POLY_EXTEND_RESIDUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `n:B->bool`;
                 `z:B`; `b:(1->num)->A`] CURVE_PLACE_POLY_EXTEND_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `((a:(1->num)->A) monomial_1) IN ring_carrier k /\
    ((b:(1->num)->A) monomial_1) IN ring_carrier k`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC POLY_MONOMIAL_IN_CARRIER THEN
    EXISTS_TAC `(:1)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`(a:(1->num)->A) monomial_1`,`a0:A`) THEN
  SPEC_TAC(`(b:(1->num)->A) monomial_1`,`b0:A`) THEN
  SPEC_TAC(`poly_extend(k,l) (h:A->B) (\u:1. z) a`,`az:B`) THEN
  SPEC_TAC(`poly_extend(k,l) (h:A->B) (\u:1. z) b`,`bz:B`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(bz:B) IN ring_carrier l /\ (az:B) IN ring_carrier l /\
    (y:B) IN ring_carrier l /\
    (h:A->B) a0 IN ring_carrier l /\ (h:A->B) b0 IN ring_carrier l /\
    ring_inv k (b0:A) IN ring_carrier k /\
    (h:A->B)(ring_inv k b0) IN w /\
    (h:A->B)(ring_inv k b0) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) b0 IN n)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((bz:B) IN n)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `bz = ring_add l (ring_sub l bz ((h:A->B) b0)) (h b0)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_RULE `ring_add (r:B ring) (ring_sub r x y) y = x`];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(b0:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((h:A->B)(ring_0 k) IN n)` THEN
    ASSUM_LIST(fun ths ->
      REWRITE_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_0) ths)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul k (a0:A) (ring_inv k b0)` THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  SUBGOAL_THEN
   `(h:A->B)(ring_mul k a0 (ring_inv k b0)) =
    ring_mul l (h a0) (h(ring_inv k b0))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL o
      check (fun th -> concl th = `ring_homomorphism(k,l) (h:A->B)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l ((h:A->B)(ring_inv k b0)) (h b0) = ring_1 l`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`ring_inv k (b0:A)`; `b0:A`] o
      MATCH_MP RING_HOMOMORPHISM_MUL o
      check (fun th -> concl th = `ring_homomorphism(k,l) (h:A->B)`)) THEN
    ASM_SIMP_TAC[FIELD_MUL_LINV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a0`; `(h:A->B) b0`; `bz:B`; `az:B`;
                 `y:B`; `(h:A->B)(ring_inv k b0)`]
   (RING_RULE `!(r:B ring) a b bb aa y u.
     ring_mul r bb y = aa /\ ring_mul r u b = ring_1 r
     ==> ring_sub r (ring_mul r a u) y =
         ring_mul r u (ring_sub r (ring_mul r (ring_sub r bb b) y)
                                  (ring_sub r aa a))`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[]);;

(* Stichtenoth 1.1.15: residue fields of a function field are finite, of    *)
(* degree at most [l:k(z)] for z in the maximal ideal                        *)
let CURVE_PLACE_DEGREE_BOUND = prove
 (`!k l (h:A->B) x w z.
        field_extension (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w /\
        z IN w /\ ~(z = ring_0 l) /\ ~(ring_inv l z IN w)
        ==> 1 <= curve_place_degree (k,l) h w /\
            curve_place_degree (k,l) h w <=
            extension_degree
             (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `transcendental_over (k,l) (h:A->B) z` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_ORD_TRANSCENDENTAL THEN EXISTS_TAC `w:B->bool` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `z:B`]
      CURVE_PLACE_UNIT_ORD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `z:B`]
    FUNCTION_FIELD_FINITE_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `n = {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l w) (n:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN EXPAND_TAC "n" THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `(z:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `M = subfield_generated l (z INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  SUBGOAL_THEN
   `(z:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier M`
  ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(M:B ring) /\ field_extension(M,l) (I:B->B) /\
    ring_carrier M SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_EXTENSION_SUBFIELD_GENERATED;
                 RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  (* the contraction vz of w to M and the residue map g0 *)
  ABBREV_TAC `vz = {u:B | u IN ring_carrier M /\ u IN w}` THEN
  ABBREV_TAC `nz = {u:B | u IN ring_carrier M /\ u IN n}` THEN
  MP_TAC(ISPECL [`I:B->B`; `M:B ring`; `l:B ring`; `w:B->bool`; `n:B->bool`]
    VALUATION_SUBRING_PREIMAGE) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated M vz) = (vz:B->bool) /\
    (!u:B. u IN vz <=> u IN ring_carrier M /\ u IN w) /\
    ring_ideal (subring_generated M vz) (nz:B->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
      ASM_SMT_TAC[valuation_subring];
      EXPAND_TAC "vz" THEN REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated M (vz:B->bool)`;
                 `subring_generated l (w:B->bool)`; `I:B->B`;
                 `nz:B->bool`; `n:B->bool`]
    QUOTIENT_RING_HOMOMORPHISM_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
        ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; I_THM] THEN
        ASM_SMT_TAC[]];
      EXPAND_TAC "nz" THEN EXPAND_TAC "n" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; I_THM] THEN
      MESON_TAC[]];
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `g0:(B->bool)->(B->bool)` STRIP_ASSUME_TAC)] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`I:B->B`; `M:B ring`; `l:B ring`; `vz:B->bool`; `nz:B->bool`;
    `{one:1}`; `\i:1. (w:B->bool)`; `\i:1. (n:B->bool)`;
    `\i:1. (g0:(B->bool)->(B->bool))`]
   VALUATION_SUBRINGS_RESIDUE_DEGREE_SUM_LE)) THEN
  REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2; NSUM_SING] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_THM] THEN ASM_SMT_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `n:B->bool`]
    CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `extension_degree (k,quotient_ring (subring_generated l w) n)
      (ring_coset (subring_generated l w) n o (h:A->B)) =
    extension_degree
     (quotient_ring (subring_generated (M:B ring) (vz:B->bool)) nz,
      quotient_ring (subring_generated l w) n) (g0:(B->bool)->(B->bool))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
    SUBGOAL_THEN `ring_carrier(subring_generated l w) = (w:B->bool)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `e:B->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `c:A`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      SUBGOAL_THEN `(h:A->B) c IN ring_carrier M /\ (h:A->B) c IN w`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `ring_coset (subring_generated M vz) nz ((h:A->B) c)` THEN
      ASM_SIMP_TAC[] THEN EXISTS_TAC `(h:A->B) c` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `e':B->bool` (CONJUNCTS_THEN2 SUBST1_TAC
       (X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
         SUBST1_TAC)))) THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `n:B->bool`; `z:B`; `a:B`]
        CURVE_PLACE_TRANSCENDENTAL_RESIDUE) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `c:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `n:B->bool`;
                     `(h:A->B) c`; `a:B`] RING_COSET_EQ) THEN
      ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~((d:num) = 0) ==> 1 <= d`) THEN
    ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0; FINITE_IMP_FIELD_EXTENSION];
    ASM_REWRITE_TAC[]]);;

let CURVE_PLACE_RATIONAL_ALGCLOSED = prove
 (`!k l (h:A->B) x w.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w
        ==> curve_place_degree (k,l) h w = 1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?y:B. y IN ring_carrier l /\ ~(y IN w)` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring l (w:B->bool)`)) THEN
  SUBGOAL_THEN `~(y:B = ring_0 l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (y:B) IN w` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                 `ring_inv l (y:B)`] CURVE_PLACE_DEGREE_BOUND) THEN
  ASM_SIMP_TAC[RING_INV_INV; FIELD_INV_EQ_0; FIELD_UNIT] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Evaluation at a place                                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_EVAL_SELECT_IN = prove
 (`!(P:A->bool) s. (?c. P c) /\ (!c. P c ==> c IN s) ==> (@c. P c) IN s`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[]);;

let CURVE_EVAL_IN_CARRIER = prove
 (`!k l (h:A->B) w x. curve_eval (k,l) h w x IN ring_carrier k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_eval] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
  MATCH_MP_TAC CURVE_EVAL_SELECT_IN THEN SIMP_TAC[] THEN
  ASM_CASES_TAC
   `?d:A. d IN ring_carrier k /\
          ((h:A->B) d = x \/ ~(ring_inv l (ring_sub l (h d) x) IN w))`
  THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `ring_0 k:A` THEN ASM_REWRITE_TAC[RING_0]]);;

let CURVE_PLACE_MAXIMAL_IDEAL_EXISTS = prove
 (`!k l (h:A->B) w.
        curve_place (k,l) h w
        ==> ?m. maximal_ideal (subring_generated l w) m`,
  REWRITE_TAC[curve_place] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `{y | y IN (w:B->bool) /\
                   (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]);;

let CURVE_EVAL_COND = prove
 (`!k l (h:A->B) w m x c.
        curve_place (k,l) h w /\ maximal_ideal (subring_generated l w) m /\
        x IN w /\ c IN ring_carrier k
        ==> ((h c = x \/ ~(ring_inv l (ring_sub l (h c) x) IN w)) <=>
             ring_sub l (h c) x IN m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_place] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(h:A->B) c IN w` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ x IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0; IN_SUBRING_SUB]);;

let CURVE_EVAL_ALT = prove
 (`!k l (h:A->B) w m x.
        curve_place (k,l) h w /\ maximal_ideal (subring_generated l w) m /\
        x IN w
        ==> curve_eval (k,l) h w x =
            @c. c IN ring_carrier k /\
                (ring_sub l (h c) x IN m \/
                 ~(?d. d IN ring_carrier k /\ ring_sub l (h d) x IN m))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[curve_eval] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `m:B->bool`; `x:B`] CURVE_EVAL_COND) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

let CURVE_PLACE_IDEAL_CONST = prove
 (`!k l (h:A->B) w m c.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        maximal_ideal (subring_generated l w) m /\
        c IN ring_carrier k /\ h c IN m
        ==> c = ring_0 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[field_extension; curve_place] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `c:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_mul l ((h:A->B)(ring_inv k c)) (h c) = ring_1 l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1;
                  FIELD_MUL_LINV; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B)(ring_inv k c) IN w` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_INV]; ALL_TAC] THEN
  ASM_MESON_TAC[]);;

(* The uniqueness behind curve_eval's choice *)
let CURVE_EVAL_UNIQUE = prove
 (`!k l (h:A->B) w m x c.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        maximal_ideal (subring_generated l w) m /\ x IN w /\
        c IN ring_carrier k /\ ring_sub l (h c) x IN m
        ==> curve_eval (k,l) h w x = c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `m:B->bool`; `x:B`] CURVE_EVAL_ALT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `d:A` THEN BETA_TAC THEN
  EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]] THEN
  STRIP_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `ring_sub k d c = ring_0 (k:A ring)` MP_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[RING_SUB_EQ_0]] THEN
  MATCH_MP_TAC CURVE_PLACE_IDEAL_CONST THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`] THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) d IN ring_carrier l /\ h c IN ring_carrier l /\
    x IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) d`; `(h:A->B) c`; `x:B`]
   (RING_RULE `!r (a:B) b x. ring_sub r a b =
                ring_sub r (ring_sub r a x) (ring_sub r b x)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

let CURVE_EVAL_EXISTS = prove
 (`!k l (h:A->B) w m x.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        maximal_ideal (subring_generated l w) m /\ x IN w
        ==> ?c. c IN ring_carrier k /\ ring_sub l (h c) x IN m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `m:B->bool`] CURVE_PLACE_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_coset (subring_generated l w) m (x:B)`) THEN
  SUBGOAL_THEN `ring_ideal (subring_generated l w) (m:B->bool)` ASSUME_TAC
  THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `ring_carrier (subring_generated l w) = (w:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `m:B->bool`;
                 `(h:A->B) c`; `x:B`] RING_COSET_EQ) THEN
  ASM_SIMP_TAC[RING_SUB_SUBRING_GENERATED]);;

let CURVE_EVAL_IN_IDEAL = prove
 (`!k l (h:A->B) w m x.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        maximal_ideal (subring_generated l w) m /\ x IN w
        ==> ring_sub l (h(curve_eval (k,l) h w x)) x IN m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL CURVE_EVAL_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `m:B->bool`; `x:B`; `c:A`] CURVE_EVAL_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let CURVE_EVAL_EQ = prove
 (`!k l (h:A->B) w m x c.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        maximal_ideal (subring_generated l w) m /\ x IN w /\
        c IN ring_carrier k
        ==> (curve_eval (k,l) h w x = c <=> ring_sub l (h c) x IN m)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC CURVE_EVAL_IN_IDEAL THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC CURVE_EVAL_UNIQUE THEN
    EXISTS_TAC `m:B->bool` THEN ASM_REWRITE_TAC[]]);;

let CURVE_EVAL_CONST = prove
 (`!k l (h:A->B) w a.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        a IN ring_carrier k
        ==> curve_eval (k,l) h w (h a) = a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `m:B->bool` o
              MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_EXISTS) THEN
  MATCH_MP_TAC CURVE_EVAL_UNIQUE THEN EXISTS_TAC `m:B->bool` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_REFL]);;

let CURVE_EVAL_1 = prove
 (`!k l (h:A->B) w.
        field_extension (k,l) h /\ curve_place (k,l) h w
        ==> curve_eval (k,l) h w (ring_1 l) = ring_1 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_1 l = (h:A->B)(ring_1 k)` SUBST1_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_1; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    MATCH_MP_TAC CURVE_EVAL_CONST THEN ASM_REWRITE_TAC[RING_1]]);;

let CURVE_EVAL_RESIDUE = prove
 (`!k l (h:A->B) w m f.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        maximal_ideal (subring_generated l w) m /\ f IN w
        ==> ring_coset (subring_generated l w) m
             (h(curve_eval (k,l) h w f)) =
            ring_coset (subring_generated l w) m f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `m:B->bool`; `f:B`] CURVE_EVAL_IN_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `m:B->bool`;
                 `(h:A->B)(curve_eval (k,l) h w f)`; `f:B`] RING_COSET_EQ) THEN
  ASM_SIMP_TAC[RING_SUB_SUBRING_GENERATED; MAXIMAL_IMP_RING_IDEAL;
               CARRIER_SUBRING_GENERATED_SUBRING; CURVE_EVAL_IN_CARRIER]);;

let VALUATION_SUBRING_IDEAL_SUB_SHIFT = prove
 (`!(l:B ring) w m x f g.
        valuation_subring l w /\ maximal_ideal (subring_generated l w) m /\
        x IN ring_carrier l /\ f IN ring_carrier l /\ g IN ring_carrier l /\
        ring_sub l f g IN m
        ==> (ring_sub l x f IN m <=> ring_sub l x g IN m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `x:B`; `f:B`; `g:B`] (RING_RULE
     `!r (x:B) f g. ring_sub r x g =
                    ring_add r (ring_sub r x f) (ring_sub r f g)`));
    MP_TAC(ISPECL [`l:B ring`; `x:B`; `f:B`; `g:B`] (RING_RULE
     `!r (x:B) f g. ring_sub r x f =
                    ring_sub r (ring_sub r x g) (ring_sub r f g)`))] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

let VALUATION_SUBRING_IDEAL_SUB_SYM = prove
 (`!(l:B ring) w m x y.
        valuation_subring l w /\ maximal_ideal (subring_generated l w) m /\
        x IN ring_carrier l /\ y IN ring_carrier l
        ==> (ring_sub l x y IN m <=> ring_sub l y x IN m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `x:B`; `y:B`] (RING_RULE
     `!r (x:B) y. ring_sub r y x = ring_sub r (ring_0 r) (ring_sub r x y)`));
    MP_TAC(ISPECL [`l:B ring`; `y:B`; `x:B`] (RING_RULE
     `!r (x:B) y. ring_sub r y x =
                  ring_sub r (ring_0 r) (ring_sub r x y)`))] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

let CURVE_EVAL_CONGR = prove
 (`!k l (h:A->B) w f g.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        f IN w /\ g IN w /\
        (ring_sub l f g = ring_0 l \/ &0 < curve_ord l w (ring_sub l f g))
        ==> curve_eval (k,l) h w f = curve_eval (k,l) h w g`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `m:B->bool` o
              MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_EXISTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `ring_sub l f g IN (m:B->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `m:B->bool`; `ring_sub l f g:B`] CURVE_PLACE_IDEAL_ORD) THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:B) IN ring_carrier l /\ g IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A. c IN ring_carrier k
          ==> (ring_sub l ((h:A->B) c) f IN m <=> ring_sub l (h c) g IN m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC VALUATION_SUBRING_IDEAL_SUB_SHIFT THEN
    EXISTS_TAC `w:B->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `m:B->bool`; `f:B`] CURVE_EVAL_ALT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `m:B->bool`; `g:B`] CURVE_EVAL_ALT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  AP_TERM_TAC THEN ABS_TAC THEN ASM_SMT_TAC[]);;

let CURVE_EVAL_MUL = prove
 (`!k l (h:A->B) w f g.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ f IN w /\ g IN w
        ==> curve_eval (k,l) h w (ring_mul l f g) =
            ring_mul k (curve_eval (k,l) h w f) (curve_eval (k,l) h w g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `m:B->bool` o
              MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_EXISTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `m:B->bool`; `f:B`] CURVE_EVAL_IN_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `m:B->bool`; `g:B`] CURVE_EVAL_IN_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`]
    CURVE_EVAL_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `g:B`]
    CURVE_EVAL_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`curve_eval (k,l) (h:A->B) w f`,`a:A`) THEN
  SPEC_TAC(`curve_eval (k,l) (h:A->B) w g`,`b:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC CURVE_EVAL_UNIQUE THEN EXISTS_TAC `m:B->bool` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN w /\ (h:A->B) b IN w` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:B) IN ring_carrier l /\ g IN ring_carrier l /\
    (h:A->B) a IN ring_carrier l /\ h b IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL; RING_MUL] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a`; `(h:A->B) b`; `f:B`; `g:B`]
   (RING_RULE
     `!r (a:B) b f g.
        ring_sub r (ring_mul r a b) (ring_mul r f g) =
        ring_add r (ring_mul r (ring_sub r a f) b)
                   (ring_mul r f (ring_sub r b g))`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

let CURVE_EVAL_ADD = prove
 (`!k l (h:A->B) w f g.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ f IN w /\ g IN w
        ==> curve_eval (k,l) h w (ring_add l f g) =
            ring_add k (curve_eval (k,l) h w f) (curve_eval (k,l) h w g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `m:B->bool` o
              MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_EXISTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `m:B->bool`; `f:B`] CURVE_EVAL_IN_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `m:B->bool`; `g:B`] CURVE_EVAL_IN_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`]
    CURVE_EVAL_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `g:B`]
    CURVE_EVAL_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`curve_eval (k,l) (h:A->B) w f`,`a:A`) THEN
  SPEC_TAC(`curve_eval (k,l) (h:A->B) w g`,`b:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC CURVE_EVAL_UNIQUE THEN EXISTS_TAC `m:B->bool` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN w /\ (h:A->B) b IN w` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:B) IN ring_carrier l /\ g IN ring_carrier l /\
    (h:A->B) a IN ring_carrier l /\ h b IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_ADD; RING_ADD] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a`; `(h:A->B) b`; `f:B`; `g:B`]
   (RING_RULE
     `!r (a:B) b f g.
        ring_sub r (ring_add r a b) (ring_add r f g) =
        ring_add r (ring_sub r a f) (ring_sub r b g)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

let CURVE_EVAL_POW = prove
 (`!k l (h:A->B) w f n.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ f IN w
        ==> curve_eval (k,l) h w (ring_pow l f n) =
            ring_pow k (curve_eval (k,l) h w f) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. ring_pow l (f:B) n IN w` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC IN_SUBRING_POW THEN
    ASM_SMT_TAC[curve_place; valuation_subring];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow; CURVE_EVAL_1; CURVE_EVAL_MUL]);;

let CURVE_EVAL_EQ_0 = prove
 (`!k l (h:A->B) w f.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ f IN w /\ ~(f = ring_0 l)
        ==> (curve_eval (k,l) h w f = ring_0 k <=> &1 <= curve_ord l w f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `m:B->bool` o
              MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_EXISTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `m:B->bool`; `f:B`; `ring_0 k:A`] CURVE_EVAL_EQ) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
  SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`; `ring_0 l:B`; `f:B`]
    VALUATION_SUBRING_IDEAL_SUB_SYM) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUB_RZERO] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `m:B->bool`; `f:B`] CURVE_PLACE_IDEAL_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

let CURVE_EVAL_NONZERO = prove
 (`!k l (h:A->B) w f.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        f IN ring_carrier l /\ ~(f = ring_0 l) /\ curve_ord l w f = &0
        ==> ~(curve_eval (k,l) h w f = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:B) IN w` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`]
    CURVE_EVAL_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let CURVE_EVAL_INV = prove
 (`!k l (h:A->B) w f.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        f IN ring_carrier l /\ ~(f = ring_0 l) /\ curve_ord l w f = &0
        ==> curve_eval (k,l) h w (ring_inv l f) =
            ring_inv k (curve_eval (k,l) h w f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`]
    CURVE_PLACE_UNIT_ORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`;
                 `ring_inv l f:B`] CURVE_EVAL_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  ASM_SIMP_TAC[FIELD_MUL_RINV; CURVE_EVAL_1] THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
  ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER]);;

(* Integer powers as group_zpow in the unit groups *)
let CURVE_EVAL_ZPOW = prove
 (`!k l (h:A->B) w f (n:int).
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        f IN ring_carrier l /\ ~(f = ring_0 l) /\ curve_ord l w f = &0
        ==> curve_eval (k,l) h w (group_zpow (unit_group l) f n) =
            group_zpow (unit_group k) (curve_eval (k,l) h w f) n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:B) IN w` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[group_zpow; UNIT_GROUP_POW; UNIT_GROUP] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[CURVE_EVAL_POW] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_pow l (f:B) (num_of_int(--(n:int)))`]
    CURVE_EVAL_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`;
                 `num_of_int(--(n:int))`] CURVE_ORD_POW) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; INT_MUL_RZERO; CURVE_EVAL_POW]);;

let CURVE_EVAL_EQ_CONST = prove
 (`!k l (h:A->B) w f a.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\
        f IN ring_carrier l /\ a IN ring_carrier k /\ ~(f = h a)
        ==> (f IN w /\ curve_eval (k,l) h w f = a <=>
             &0 < curve_ord l w (ring_sub l f (h a)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `m:B->bool` o
              MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_EXISTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(h:A->B) a IN w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub l f ((h:A->B) a) = ring_0 l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l f ((h:A->B) a) IN w <=> f IN w` ASSUME_TAC THENL
   [EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `f:B`; `(h:A->B) a`] (RING_RULE
       `!r (f:B) y. f = ring_add r (ring_sub r f y) y`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_ADD];
      ASM_SIMP_TAC[IN_SUBRING_SUB]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(f:B) IN w` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `m:B->bool`; `f:B`; `a:A`] CURVE_EVAL_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`; `(h:A->B) a`;
                   `f:B`] VALUATION_SUBRING_IDEAL_SUB_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `m:B->bool`; `ring_sub l f ((h:A->B) a)`]
      CURVE_PLACE_IDEAL_ORD) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    UNDISCH_TAC `~((f:B) IN w)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_iff o concl)) THEN
    MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_SUB; INT_LT_IMP_LE]]);;
