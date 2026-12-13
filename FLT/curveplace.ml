(* ========================================================================= *)
(* Places of a function field and their valuations, places of Dedekind       *)
(* rings, order maps and approximation.                                      *)
(*                                                                           *)
(* For fields k, l and h : k -> l, a place of l over k is a set w with       *)
(* curve_place (k,l) h w: a valuation subring of l containing h(k), not      *)
(* all of l, and a DVR (for such a subring that is the same as a PID,        *)
(* CURVE_PLACE_PID). Its valuation curve_ord l w x is &0 at ring_0 l and     *)
(* elsewhere dedekind_valuation of the DVR at its maximal ideal              *)
(* (CURVE_ORD_DEDEKIND_VALUATION gives it at any maximal ideal).             *)
(*                                                                           *)
(* Main results:                                                             *)
(* - the ord laws: CURVE_ORD_MUL, _INV, _DIV, _POW, _NEG, _ADD,              *)
(*   _ADD_STRICT; membership, units and the maximal ideal by ord             *)
(*   (CURVE_PLACE_MEM_ORD, CURVE_PLACE_UNIT_ORD, CURVE_PLACE_IDEAL_ORD);     *)
(* - ord is onto int, with uniformizers and the unit times power form        *)
(*   (CURVE_ORD_SURJECTIVE, CURVE_ORD_EQ_1, CURVE_ORD_UNIT_MUL_POW);         *)
(* - constants and elements algebraic over k have ord 0 (CURVE_ORD_CONST;    *)
(*   CURVE_ORD_ALGEBRAIC);                                                   *)
(* - for a set of Z-valued valuations of l, trivial on k, with residue       *)
(*   fields k, finitely many poles of each element and the elements with     *)
(*   no pole the constants: each nonconstant f is transcendental over k      *)
(*   and l is finite over k(f) (CURVE_VALUATIONS_TRANSCENDENTAL_FINITE);     *)
(* - a Z-valued valuation with the same valuation ring and a value 1 is      *)
(*   ord (CURVE_ORD_UNIQUE); distinct places are incomparable                *)
(*   (CURVE_PLACE_SUBSET_EQ);                                                *)
(* - integrality: CURVE_PLACE_INTEGRAL_ADJOIN,                               *)
(*   CURVE_INTEGRAL_ADJOIN_OF_PLACES;                                        *)
(* - for l finite over k(x), the places are the proper valuation subrings    *)
(*   containing h(k) (CURVE_PLACE_FUNCTION_FIELD, from                       *)
(*   VALUATION_SUBRING_FUNCTION_FIELD_DVR), and preimages of valuation       *)
(*   subrings are places (CURVE_PLACE_PREIMAGE);                             *)
(* - the places of a Dedekind ring at its nonzero primes, their ord, and     *)
(*   the centre of a place containing the ring (CURVE_PLACE_DEDEKIND;        *)
(*   CURVE_ORD_DEDEKIND;                                                     *)
(*   CURVE_PLACE_DEDEKIND_CENTRE; CURVE_PLACE_DEDEKIND_EQ);                  *)
(* - the place of an order map (CURVE_PLACE_ORDER_MAP);                      *)
(* - for finitely many pairwise incomparable valuation subrings w i of a     *)
(*   field and a i IN w i, some z in every w i with z - a i a nonunit of     *)
(*   w i (VALUATION_SUBRINGS_INCOMPARABLE_APPROX);                           *)
(* - the approximation theorem for finitely many places                      *)
(*   (CURVE_PLACES_APPROX, _APPROX_EQ, _APPROX_ORD; Stichtenoth 1.3.1).      *)
(* ========================================================================= *)
(* Pruned for this repository: 66 of the 71 theorems of this file are kept.  *)

needs "FLT/valuation_finite.ml";;
needs "FLT/valuationext.ml";;

(* ------------------------------------------------------------------------- *)
(* The constants                                                             *)
(* ------------------------------------------------------------------------- *)

(* A valuation subring of l containing h(k), not all of l, and a DVR (PID,   *)
(* local, not a field), which for such a subring is the same as a PID        *)
(* (CURVE_PLACE_PID).                                                        *)
let curve_place = new_definition
 `curve_place (k:A ring,l:B ring) (h:A->B) (w:B->bool) <=>
        valuation_subring l w /\
        (!c. c IN ring_carrier k ==> h c IN w) /\
        ~(w = ring_carrier l) /\
        DVR(subring_generated l w)`;;

(* curve_ord l w x is &0 at ring_0 l, and elsewhere dedekind_valuation of    *)
(* the DVR at its maximal ideal, written as in ANT's                         *)
(* VALUATION_SUBRING_MAXIMAL_IDEAL. CURVE_ORD_DEDEKIND_VALUATION gives it at *)
(* any maximal ideal.                                                        *)
let curve_ord = new_definition
 `curve_ord (l:B ring) (w:B->bool) (x:B) =
        if x = ring_0 l then &0
        else dedekind_valuation (subring_generated l w,l) I
               {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} x`;;

(* ------------------------------------------------------------------------- *)
(* ord: the laws, membership, units and the maximal ideal                    *)
(* ------------------------------------------------------------------------- *)

(* the parts of a place *)
let CURVE_PLACE_IMP = prove
 (`!k l (h:A->B) w.
        curve_place (k,l) h w
        ==> field l /\ valuation_subring l w /\ w subring_of l /\
            w SUBSET ring_carrier l /\ ring_0 l IN w /\ ring_1 l IN w /\
            (!c. c IN ring_carrier k ==> h c IN w) /\
            ~(w = ring_carrier l) /\ DVR(subring_generated l w) /\
            local_ring(subring_generated l w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_place] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_IMP_LOCAL]);;

(* the maximal ideal of a place (ANT's VALUATION_SUBRING_MAXIMAL_IDEAL) *)
let CURVE_PLACE_MAXIMAL_IDEAL = prove
 (`!k l (h:A->B) w m.
        curve_place (k,l) h w
        ==> (maximal_ideal (subring_generated l w) m <=>
             m = {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))})`,
  SIMP_TAC[curve_place; VALUATION_SUBRING_MAXIMAL_IDEAL]);;

(* curve_ord is dedekind_valuation away from 0 *)
let CURVE_ORD_DEDEKIND_VALUATION = prove
 (`!(l:B ring) w m x.
        valuation_subring l w /\ maximal_ideal (subring_generated l w) m /\
        ~(x = ring_0 l)
        ==> curve_ord l w x =
            dedekind_valuation (subring_generated l w,l) I m x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[curve_ord]);;

let CURVE_ORD_0 = prove
 (`!(l:B ring) w. curve_ord l w (ring_0 l) = &0`,
  REWRITE_TAC[curve_ord]);;

(* the hypotheses of ANT's dedekind_valuation laws for a place *)
let CURVE_PLACE_DEDEKIND_DATA = prove
 (`!k l (h:A->B) w.
        curve_place (k,l) h w
        ==> field l /\ dedekind_domain (subring_generated l w) /\
            field_of_fractions (subring_generated l w,l) I /\
            ring_monomorphism (subring_generated l w,l) I /\
            ring_homomorphism (subring_generated l w,l) I /\
            prime_ideal (subring_generated l w)
             {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} /\
            ~({y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} =
              {ring_0 (subring_generated l w)})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; VALUATION_SUBRING_FIELD_OF_FRACTIONS] THEN
  SUBGOAL_THEN `ring_monomorphism (subring_generated l w,l) (I:B->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `w:B->bool`] RING_MONOMORPHISM_INCLUSION) THEN
    REWRITE_TAC[GSYM I_DEF];
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]] THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated l w)
     {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `maximal_ideal (subring_generated l w)
     {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
  ASM_REWRITE_TAC[MAXIMAL_IDEAL_0] THEN ASM_MESON_TAC[DVR]);;

let CURVE_ORD_1 = prove
 (`!k l (h:A->B) w. curve_place (k,l) h w ==> curve_ord l w (ring_1 l) = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_DEDEKIND_DATA) THEN
  ASM_SIMP_TAC[curve_ord; FIELD_NONTRIVIAL; DEDEKIND_VALUATION_1]);;

let CURVE_ORD_MUL = prove
 (`!k l (h:A->B) w x y.
        curve_place (k,l) h w /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        y IN ring_carrier l /\ ~(y = ring_0 l)
        ==> curve_ord l w (ring_mul l x y) =
            curve_ord l w x + curve_ord l w y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_DEDEKIND_DATA) THEN
  ASM_SIMP_TAC[curve_ord; FIELD_MUL_EQ_0; DEDEKIND_VALUATION_MUL]);;

let CURVE_ORD_INV = prove
 (`!k l (h:A->B) w x.
        curve_place (k,l) h w /\ x IN ring_carrier l
        ==> curve_ord l w (ring_inv l x) = --(curve_ord l w x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:B = ring_0 l` THEN
  ASM_REWRITE_TAC[RING_INV_0; CURVE_ORD_0; INT_NEG_0] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_DEDEKIND_DATA) THEN
  ASM_SIMP_TAC[curve_ord; FIELD_INV_EQ_0; DEDEKIND_VALUATION_INV]);;

let CURVE_ORD_DIV = prove
 (`!k l (h:A->B) w x y.
        curve_place (k,l) h w /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        y IN ring_carrier l /\ ~(y = ring_0 l)
        ==> curve_ord l w (ring_div l x y) =
            curve_ord l w x - curve_ord l w y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_DEDEKIND_DATA) THEN
  ASM_SIMP_TAC[curve_ord; FIELD_DIV_EQ_0; DEDEKIND_VALUATION_DIV]);;

let CURVE_ORD_POW = prove
 (`!k l (h:A->B) w x n.
        curve_place (k,l) h w /\ x IN ring_carrier l
        ==> curve_ord l w (ring_pow l x n) = &n * curve_ord l w x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:B = ring_0 l` THENL
   [ASM_REWRITE_TAC[RING_POW_ZERO; CURVE_ORD_0; INT_MUL_RZERO] THEN
    COND_CASES_TAC THEN REWRITE_TAC[CURVE_ORD_0] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP CURVE_ORD_1);
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_DEDEKIND_DATA) THEN
    ASM_SIMP_TAC[curve_ord; FIELD_POW_EQ_0; DEDEKIND_VALUATION_POW]]);;

let CURVE_ORD_NEG = prove
 (`!k l (h:A->B) w x.
        curve_place (k,l) h w /\ x IN ring_carrier l
        ==> curve_ord l w (ring_neg l x) = curve_ord l w x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:B = ring_0 l` THEN ASM_REWRITE_TAC[RING_NEG_0] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_DEDEKIND_DATA) THEN
  ASM_SIMP_TAC[curve_ord; RING_NEG_EQ_0; DEDEKIND_VALUATION_NEG]);;

let CURVE_ORD_ADD = prove
 (`!k l (h:A->B) w x y.
        curve_place (k,l) h w /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        y IN ring_carrier l /\ ~(y = ring_0 l) /\
        ~(ring_add l x y = ring_0 l)
        ==> min (curve_ord l w x) (curve_ord l w y) <=
            curve_ord l w (ring_add l x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_DEDEKIND_DATA) THEN
  ASM_SIMP_TAC[curve_ord; DEDEKIND_VALUATION_ADD]);;

let CURVE_ORD_ADD_STRICT = prove
 (`!k l (h:A->B) w x y.
        curve_place (k,l) h w /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        y IN ring_carrier l /\ ~(y = ring_0 l) /\
        curve_ord l w x < curve_ord l w y
        ==> curve_ord l w (ring_add l x y) = curve_ord l w x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_add l x y:B = ring_0 l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD_EQ_0] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_ORD_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_MESON_TAC[INT_LT_REFL];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_DEDEKIND_DATA) THEN
  UNDISCH_TAC `curve_ord (l:B ring) w x < curve_ord l w y` THEN
  ASM_REWRITE_TAC[curve_ord] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[DEDEKIND_VALUATION_ADD_STRICT]);;

let CURVE_PLACE_MEM_ORD = prove
 (`!k l (h:A->B) w x.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> (x IN w <=> &0 <= curve_ord l w x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[curve_ord] THEN
  MP_TAC(ISPECL
   [`subring_generated l (w:B->bool)`; `l:B ring`; `I:B->B`;
    `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`]
   DVR_DEDEKIND_VALUATION) THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_FIELD_OF_FRACTIONS;
               VALUATION_SUBRING_MAXIMAL_IDEAL;
               CARRIER_SUBRING_GENERATED_SUBRING; IMAGE_I] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

let CURVE_PLACE_ORD_NONNEG = prove
 (`!k l (h:A->B) w x.
        curve_place (k,l) h w /\ x IN w ==> &0 <= curve_ord l w x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:B = ring_0 l` THEN
  ASM_REWRITE_TAC[CURVE_ORD_0; INT_LE_REFL] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_PLACE_MEM_ORD) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_PLACE_MEM_OF_ORD_NONNEG = prove
 (`!k l (h:A->B) w x.
        curve_place (k,l) h w /\ x IN ring_carrier l /\
        &0 <= curve_ord l w x
        ==> x IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_CASES_TAC `x:B = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_PLACE_MEM_ORD) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_PLACE_IN_IFF_ORD_NONNEG = prove
 (`!k l (h:A->B) w x.
        curve_place (k,l) h w /\ x IN ring_carrier l
        ==> (x IN w <=> &0 <= curve_ord l w x)`,
  MESON_TAC[CURVE_PLACE_ORD_NONNEG; CURVE_PLACE_MEM_OF_ORD_NONNEG]);;

let CURVE_PLACE_PREIMAGE_IN_IFF_ORD_NONNEG = prove
 (`!k l l' (h:A->C) (g:B->C) w x.
        curve_place (k,l') h w /\ ring_homomorphism (l,l') g /\
        x IN ring_carrier l
        ==> (x IN {y | y IN ring_carrier l /\ g y IN w} <=>
             &0 <= curve_ord l' w (g x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CURVE_PLACE_IN_IFF_ORD_NONNEG THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->C`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let CURVE_PLACE_UNIT_ORD = prove
 (`!k l (h:A->B) w x.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> (x IN w /\ ring_inv l x IN w <=> curve_ord l w x = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `ring_inv l x IN ring_carrier l /\ ~(ring_inv l x:B = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_inv l x:B`] CURVE_PLACE_MEM_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_PLACE_MEM_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  INT_ARITH_TAC);;

let CURVE_PLACE_IDEAL_ORD = prove
 (`!k l (h:A->B) w m x.
        curve_place (k,l) h w /\ maximal_ideal (subring_generated l w) m /\
        x IN w
        ==> (x IN m <=> x = ring_0 l \/ &0 < curve_ord l w x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `x:B = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv l x IN ring_carrier l /\ ~(ring_inv l x:B = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_inv l x:B`] CURVE_PLACE_MEM_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN INT_ARITH_TAC);;

(* a place is the set of its elements of nonnegative ord *)
let CURVE_PLACE_ORD_SET = prove
 (`!k l (h:A->B) w.
        curve_place (k,l) h w
        ==> w = {x | x IN ring_carrier l /\ &0 <= curve_ord l w x}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Uniformizers, constants, uniqueness of ord                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_EQ_1 = prove
 (`!k l (h:A->B) w.
        curve_place (k,l) h w
        ==> ?t. t IN ring_carrier l /\ curve_ord l w t = &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ABBREV_TAC
   `m = {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l w) (m:B->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_MAXIMAL_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `l:B ring`; `I:B->B`;
                 `{m:B->bool}`; `\P:B->bool. &1:int`]
    DEDEKIND_VALUATION_WEAK_APPROXIMATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; FINITE_SING; IN_SING] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `w:B->bool`]
        RING_MONOMORPHISM_INCLUSION) THEN
      REWRITE_TAC[GSYM I_DEF];
      ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN
      ASM_MESON_TAC[MAXIMAL_IDEAL_0; DVR]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:B->bool`) THEN REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CURVE_ORD_DEDEKIND_VALUATION THEN ASM_REWRITE_TAC[]);;

(* ord is onto *)
let CURVE_ORD_SURJECTIVE = prove
 (`!k l (h:A->B) w (n:int).
        curve_place (k,l) h w
        ==> ?x. x IN ring_carrier l /\ ~(x = ring_0 l) /\
                curve_ord l w x = n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ORD_EQ_1) THEN
  SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l w (t:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISJ_CASES_TAC(INT_ARITH `&0 <= n \/ &0 <= --n:int`) THENL
   [EXISTS_TAC `ring_pow l (t:B) (num_of_int n)` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                   `num_of_int n`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; INT_OF_NUM_OF_INT; INT_MUL_RID];
    EXISTS_TAC `ring_inv l (ring_pow l (t:B) (num_of_int(--n)))` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                   `num_of_int(--n)`] CURVE_ORD_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_pow l (t:B) (num_of_int(--n))`] CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_POW_EQ_0; FIELD_INV_EQ_0;
                 INT_OF_NUM_OF_INT; INT_MUL_RID] THEN
    INT_ARITH_TAC]);;

let CURVE_ORD_UNIT_MUL_POW = prove
 (`!k l (h:A->B) w t x.
        curve_place (k,l) h w /\ t IN ring_carrier l /\
        curve_ord l w t = &1 /\ x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> ?u. u IN w /\ ring_inv l u IN w /\ ~(u = ring_0 l) /\
                (&0 <= curve_ord l w x
                 ==> x = ring_mul l u
                          (ring_pow l t (num_of_int(curve_ord l w x)))) /\
                (curve_ord l w x < &0
                 ==> ring_mul l x
                      (ring_pow l t (num_of_int(--(curve_ord l w x)))) = u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l w (t:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:B. u IN ring_carrier l /\ ~(u = ring_0 l) /\ curve_ord l w u = &0
          ==> u IN w /\ ring_inv l u IN w /\ ~(u = ring_0 l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u:B`]
      CURVE_PLACE_UNIT_ORD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `n = curve_ord l w (x:B)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
    CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[INT_MUL_RID] THEN DISCH_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(?u:B. (p u /\ q u /\ r u) /\ s1 u /\ s2 u)
    ==> ?u. p u /\ q u /\ r u /\ s1 u /\ s2 u`) THEN
  ASM_CASES_TAC `&0 <= n:int` THEN ASM_REWRITE_TAC[GSYM INT_NOT_LE] THENL
   [EXISTS_TAC
     `ring_mul l (x:B) (ring_inv l (ring_pow l t (num_of_int n)))` THEN
    SUBGOAL_THEN
     `ring_pow l (t:B) (num_of_int n) IN ring_carrier l /\
      ~(ring_pow l t (num_of_int n) = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_INV_EQ_0; RING_POW;
                   INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                     `ring_inv l (ring_pow l (t:B) (num_of_int n))`]
        CURVE_ORD_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `ring_pow l (t:B) (num_of_int n)`] CURVE_ORD_INV) THEN
      ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; INT_OF_NUM_OF_INT] THEN
      INT_ARITH_TAC;
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID]];
    EXISTS_TAC `ring_mul l (x:B) (ring_pow l t (num_of_int(--n)))` THEN
    SUBGOAL_THEN
     `ring_pow l (t:B) (num_of_int(--n)) IN ring_carrier l /\
      ~(ring_pow l t (num_of_int(--n)) = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                   `ring_pow l (t:B) (num_of_int(--n))`]
      CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `~(&0 <= n) ==> &0 <= --n:int`]
    THEN INT_ARITH_TAC]);;

let CURVE_ORD_CONST = prove
 (`!k l (h:A->B) w c.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        c IN ring_carrier k
        ==> curve_ord l w (h c) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_CASES_TAC `c:A = ring_0 k` THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[CURVE_ORD_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ ~(h c = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `(h:A->B) c`] CURVE_PLACE_UNIT_ORD) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `c:A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_INV]);;

let CURVE_ORD_SMUL = prove
 (`!k l (h:A->B) w c x.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\ x IN ring_carrier l
        ==> curve_ord l w (ring_mul l (h c) x) = curve_ord l w x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ ~(h c = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `x:B = ring_0 l` THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `(h:A->B) c`; `x:B`] CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `c:A`]
    CURVE_ORD_CONST) THEN
  ASM_SIMP_TAC[INT_ADD_LID]);;

let CURVE_ORD_NUM = prove
 (`!k l (h:A->B) w n.
        field_extension (k,l) h /\ curve_place (k,l) h w
        ==> curve_ord l w (ring_of_num l n) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o SPEC `n:num` o
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_of_num k n:A`] CURVE_ORD_CONST) THEN
  ASM_REWRITE_TAC[RING_OF_NUM]);;

(* A Z-valued valuation with the same valuation ring and a value 1 is ord   *)
let CURVE_ORD_UNIQUE = prove
 (`!k l (h:A->B) w (nu:B->int).
        curve_place (k,l) h w /\
        (!x y. x IN ring_carrier l /\ ~(x = ring_0 l) /\
               y IN ring_carrier l /\ ~(y = ring_0 l)
               ==> nu (ring_mul l x y) = nu x + nu y) /\
        (?t. t IN ring_carrier l /\ ~(t = ring_0 l) /\ nu t = &1) /\
        (!x. x IN ring_carrier l /\ ~(x = ring_0 l)
             ==> (&0 <= nu x <=> x IN w))
        ==> !x. x IN ring_carrier l /\ ~(x = ring_0 l)
                ==> nu x = curve_ord l w x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC)
                     (LABEL_TAC "nn")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `!y:B. y IN w ==> y IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(nu:B->int)(ring_1 l) = &0` ASSUME_TAC THENL
   [USE_THEN "mul" (MP_TAC o SPECL [`ring_1 l:B`; `ring_1 l:B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
    SIMP_TAC[RING_MUL_LID; RING_1] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:B. u IN w /\ ring_inv l u IN w /\ ~(u = ring_0 l)
          ==> (nu:B->int) u = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "mul" (MP_TAC o SPECL [`u:B`; `ring_inv l u:B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l u (ring_inv l u):B = ring_1 l` SUBST1_TAC
    THENL [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (nu:B->int) u /\ &0 <= nu (ring_inv l u)` MP_TAC
    THENL [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B n. y IN ring_carrier l /\ ~(y = ring_0 l)
            ==> (nu:B->int)(ring_pow l y n) = &n * nu y`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ring_pow; INT_MUL_LZERO] THEN
    USE_THEN "mul" (MP_TAC o SPECL [`y:B`; `ring_pow l y n:B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUC] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `t0:B` STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ORD_EQ_1) THEN
  SUBGOAL_THEN `~(t0:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l w (t0:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier l /\ ~(x = ring_0 l)
          ==> (nu:B->int) x = curve_ord l w x * nu t0`
  (LABEL_TAC "lin") THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t0:B`;
                   `x:B`] CURVE_ORD_UNIT_MUL_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "pos") (LABEL_TAC "neg")))))) THEN
    SUBGOAL_THEN `(u:B) IN ring_carrier l /\ (nu:B->int) u = &0`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `&0 <= curve_ord l w (x:B)` THENL
     [REMOVE_THEN "pos" MP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
      USE_THEN "mul" (MP_TAC o SPECL
        [`u:B`; `ring_pow l t0 (num_of_int(curve_ord l w (x:B)))`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN INT_ARITH_TAC;
      REMOVE_THEN "neg" MP_TAC THEN
      ASM_REWRITE_TAC[INT_ARITH `x:int < &0 <=> ~(&0 <= x)`] THEN
      DISCH_TAC THEN
      USE_THEN "mul" (MP_TAC o SPECL
        [`x:B`; `ring_pow l t0 (num_of_int(--curve_ord l w (x:B)))`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT;
                   INT_ARITH `~(&0 <= x) ==> &0 <= --x:int`] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(nu:B->int) t0 = &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= (nu:B->int) t0` MP_TAC THENL
     [USE_THEN "nn" (MP_TAC o SPEC `t0:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t0:B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "lin" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[INT_MUL_EQ_1] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "lin" (fun th -> ASM_SIMP_TAC[th; INT_MUL_RID]));;

let CURVE_PLACE_SUBSET_EQ = prove
 (`!k l (h:A->B) w w'.
        curve_place (k,l) h w /\ curve_place (k,l) h w' /\ w SUBSET w'
        ==> w = w'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) w'`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) w`)) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN REFUTE_THEN ASSUME_TAC THEN
  SUBGOAL_THEN `?y:B. y IN ring_carrier l /\ ~(y IN w')` STRIP_ASSUME_TAC
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier l /\ ~(x = ring_0 l) /\ ~((y:B) IN w) /\
    ~(y = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l w (x:B) < &0 /\ curve_ord l w (y:B) < &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`]
      CURVE_PLACE_MEM_ORD) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `N = num_of_int(--curve_ord l w (x:B))` THEN
  ABBREV_TAC `M = num_of_int(--curve_ord l w (y:B))` THEN
  SUBGOAL_THEN
   `&N:int = --curve_ord l w (x:B) /\ &M:int = --curve_ord l w (y:B)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["N"; "M"] THEN CONJ_TAC THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (y:B) N IN ring_carrier l /\
    ~(ring_pow l y N = ring_0 l) /\
    ring_pow l (x:B) M IN ring_carrier l /\
    ~(ring_pow l x M = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC
   `z = ring_mul l (ring_pow l (y:B) N) (ring_inv l (ring_pow l x M))` THEN
  SUBGOAL_THEN `(z:B) IN w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `z:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "z" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_pow l (y:B) N`;
                   `ring_inv l (ring_pow l (x:B) M)`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_pow l (x:B) M`] CURVE_ORD_INV) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `y:B`; `N:num`] CURVE_ORD_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `x:B`; `M:num`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_INV_EQ_0] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l (y:B) N IN w'` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_pow l (y:B) N = ring_mul l z (ring_pow l x M)`
    SUBST1_TAC THENL
     [EXPAND_TAC "z" THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW] THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `~((y:B) IN w')` THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `w':B->bool`; `y:B`; `N:num`]
    VALUATION_SUBRING_POW_IN) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Algebraic and integral elements; places of function fields                *)
(* and of Dedekind rings                                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Integral and algebraic elements lie in every valuation subring above.     *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_INTEGRAL_IN = prove
 (`!(l:B ring) w s x.
        valuation_subring l w /\ s SUBSET w /\
        integral_element (subring_generated l s,l) I x
        ==> x IN w`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
  EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subring_generated l (s:B->bool)`; `l:B ring`; `I:B->B`;
                 `w:B->bool`; `x:B`] INTEGRAL_ELEMENT_OVER_SUBRING) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               SUBRING_GENERATED_MINIMAL] THEN
  REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]);;

let VALUATION_SUBRING_ALGEBRAIC_IN = prove
 (`!k l (h:A->B) w x.
        field_extension (k,l) h /\ valuation_subring l w /\
        (!c. c IN ring_carrier k ==> h c IN w) /\
        algebraic_over (k,l) h x
        ==> x IN w`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
  EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_OVER_SUBRING THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC;
               FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Algebraic and integral elements.                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_ALGEBRAIC = prove
 (`!k l (h:A->B) w x.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        algebraic_over (k,l) h x
        ==> curve_ord l w x = &0`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x:B = ring_0 l` THEN ASM_REWRITE_TAC[CURVE_ORD_0] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_OVER_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_PLACE_UNIT_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    VALUATION_SUBRING_ALGEBRAIC_IN) THEN
  ASM_SIMP_TAC[ALGEBRAIC_OVER_INV]);;

let CURVE_ORD_TRANSCENDENTAL = prove
 (`!k l (h:A->B) w t.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        t IN ring_carrier l /\ ~(curve_ord l w t = &0)
        ==> transcendental_over (k,l) h t`,
  REWRITE_TAC[transcendental_over] THEN MESON_TAC[CURVE_ORD_ALGEBRAIC]);;

let CURVE_PLACE_INTEGRAL_ADJOIN = prove
 (`!k l (h:A->B) w j x.
        field_extension (k,l) h /\ curve_place (k,l) h w /\ j IN w /\
        integral_element
         (subring_generated l (j INSERT IMAGE h (ring_carrier k)),l) I x
        ==> x IN w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`;
                 `j INSERT IMAGE (h:A->B) (ring_carrier k)`; `x:B`]
    VALUATION_SUBRING_INTEGRAL_IN) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE]);;

let CURVE_ORD_INTEGRAL_ADJOIN = prove
 (`!k l (h:A->B) w j x.
        field_extension (k,l) h /\ curve_place (k,l) h w /\ j IN w /\
        integral_element
         (subring_generated l (j INSERT IMAGE h (ring_carrier k)),l) I x /\
        integral_element
         (subring_generated l (j INSERT IMAGE h (ring_carrier k)),l) I
         (ring_inv l x)
        ==> curve_ord l w x = &0`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x:B = ring_0 l` THEN ASM_REWRITE_TAC[CURVE_ORD_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_PLACE_UNIT_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                       `j:B`] CURVE_PLACE_INTEGRAL_ADJOIN) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_ORD_NONNEG_INTEGRAL_ADJOIN = prove
 (`!k l (h:A->B) w j u.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        j IN ring_carrier l /\ &0 <= curve_ord l w j /\
        integral_element
         (subring_generated l (j INSERT IMAGE h (ring_carrier k)),l) I u
        ==> &0 <= curve_ord l w u`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                       `j:B`] CURVE_PLACE_INTEGRAL_ADJOIN) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Places of a function field.                                               *)
(* ------------------------------------------------------------------------- *)

(* From VALUATION_SUBRING_FUNCTION_FIELD_DVR                                *)
let CURVE_PLACE_FUNCTION_FIELD = prove
 (`!k l (h:A->B) w x.
        field_extension (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> (curve_place (k,l) h w <=>
             valuation_subring l w /\
             (!c. c IN ring_carrier k ==> h c IN w) /\
             ~(w = ring_carrier l))`,
  REWRITE_TAC[curve_place] THEN
  SMT_TAC[VALUATION_SUBRING_FUNCTION_FIELD_DVR]);;

let CURVE_INTEGRAL_ADJOIN_OF_PLACES = prove
 (`!k l (h:A->B) x t z.
        field_extension (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        t IN ring_carrier l /\ z IN ring_carrier l /\
        (!w. curve_place (k,l) h w /\ t IN w ==> z IN w)
        ==> integral_element
             (subring_generated l (t INSERT IMAGE h (ring_carrier k)),l) I z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC
   `a = ring_carrier(subring_generated l
         (t INSERT IMAGE (h:A->B) (ring_carrier k)))` THEN
  SUBGOAL_THEN
   `(t:B) IN a /\ (!c. c IN ring_carrier k ==> (h:A->B) c IN a)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN CONJ_TAC THENL
     [ALL_TAC; X_GEN_TAC `c:A` THEN DISCH_TAC] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `a:B->bool`]
    INTEGRAL_CLOSURE_EQ_INTERS_VALUATION_SUBRINGS) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "a" THEN ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED];
    ALL_TAC] THEN
  EXPAND_TAC "a" THEN
  REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTERS] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `b:B->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `b = ring_carrier(l:B ring)` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b:B->bool`; `x:B`]
    CURVE_PLACE_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM SET_TAC[]);;

let CURVE_PLACE_PREIMAGE = prove
 (`!k l l' (h:A->B) (g:B->C) x w'.
        field_extension (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        ring_homomorphism (l,l') g /\ valuation_subring l' w' /\
        (!c. c IN ring_carrier k ==> g(h c) IN w') /\
        (?y. y IN ring_carrier l /\ ~(g y IN w'))
        ==> curve_place (k,l) h {y | y IN ring_carrier l /\ g y IN w'}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `{y | y IN ring_carrier l /\ (g:B->C) y IN w'}`; `x:B`]
    CURVE_PLACE_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`g:B->C`; `l:B ring`; `l':C ring`; `w':C->bool`;
       `{y:C | y IN w' /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w'))}`]
      VALUATION_SUBRING_PREIMAGE) THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
      check (fun th -> concl th = `valuation_subring l' (w':C->bool)`)) THEN
    ASM_REWRITE_TAC[field_extension] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `g:B->C`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 l:B`) THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `g:B->C`]
      RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Places of a Dedekind domain.                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_DEDEKIND = prove
 (`!k r l (g:A->B) (i:B->C) P.
        field k /\ ring_homomorphism(k,r) g /\
        dedekind_domain r /\ field_of_fractions(r,l) i /\
        prime_ideal r P /\ ~(P = {ring_0 r})
        ==> curve_place (k,l) (i o g)
              {x | x IN ring_carrier l /\
                   (x = ring_0 l \/ &0 <= dedekind_valuation (r,l) i P x)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_place] THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_DEDEKIND_VALUATION;
               DEDEKIND_VALUATION_RING_DVR] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:A->B) c IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    REWRITE_TAC[o_THM; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_CASES_TAC `(i:B->C) (g(c:A)) = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:B ring`; `l:C ring`; `i:B->C`; `(i:B->C)(g(c:A))`]
      DEDEKIND_VALUATION_INTEGRAL) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE; RING_HOMOMORPHISM_IN_CARRIER] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:B ring`; `l:C ring`; `i:B->C`; `{P:B->bool}`;
                 `(\Q. --(&1)):(B->bool)->int`]
    DEDEKIND_VALUATION_WEAK_APPROXIMATION) THEN
  ASM_REWRITE_TAC[FINITE_SING; IN_SING] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:C` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `P:B->bool`)))) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `\s:C->bool. (x:C) IN s`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN INT_ARITH_TAC);;

(* The place of a nonzero prime P: its ord, dedekind_valuation              *)
let CURVE_ORD_DEDEKIND = prove
 (`!k r l (g:A->B) (i:B->C) P x.
        field k /\ ring_homomorphism(k,r) g /\
        dedekind_domain r /\ field_of_fractions(r,l) i /\
        prime_ideal r P /\ ~(P = {ring_0 r}) /\
        x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> curve_ord l
             {y | y IN ring_carrier l /\
                  (y = ring_0 l \/ &0 <= dedekind_valuation (r,l) i P y)} x =
            dedekind_valuation (r,l) i P x`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:C ring`; `(i:B->C) o (g:A->B)`;
    `{y | y IN ring_carrier l /\
          (y = ring_0 l \/ &0 <= dedekind_valuation (r,l) (i:B->C) P y)}`;
    `dedekind_valuation (r,l) (i:B->C) P`] CURVE_ORD_UNIQUE) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEDEKIND THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC DEDEKIND_VALUATION_MUL THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:B ring`; `l:C ring`; `i:B->C`; `{P:B->bool}`;
                   `(\Q. &1):(B->bool)->int`]
      DEDEKIND_VALUATION_WEAK_APPROXIMATION) THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2];
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;

(* the centre of a place containing a Dedekind ring                         *)
(* (DEDEKIND_VALUATION_SUBRING_LOCALIZATION)                                *)
let CURVE_PLACE_DEDEKIND_CENTRE = prove
 (`!k r l (g:A->B) (i:B->C) w m.
        field k /\ ring_homomorphism(k,r) g /\
        dedekind_domain r /\ field_of_fractions(r,l) i /\
        curve_place (k,l) (i o g) w /\ IMAGE i (ring_carrier r) SUBSET w /\
        maximal_ideal (subring_generated l w) m
        ==> prime_ideal r {a | a IN ring_carrier r /\ i a IN m} /\
            ~({a | a IN ring_carrier r /\ i a IN m} = {ring_0 r}) /\
            w = {y | y IN ring_carrier l /\
                     (y = ring_0 l \/
                      &0 <= dedekind_valuation (r,l) i
                              {a | a IN ring_carrier r /\ i a IN m} y)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC DEDEKIND_VALUATION_SUBRING_LOCALIZATION THEN
  MP_TAC(ISPECL [`k:A ring`; `l:C ring`; `(i:B->C) o (g:A->B)`; `w:C->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The place of an order map                                                 *)
(* ------------------------------------------------------------------------- *)

(* basic laws of an order map: values at 1, inverses, negatives, powers *)
let ORDER_MAP_1 = prove
 (`!(l:B ring) (nu:B->int).
        field l /\
        (!x y. x IN ring_carrier l /\ ~(x = ring_0 l) /\
               y IN ring_carrier l /\ ~(y = ring_0 l)
               ==> nu (ring_mul l x y) = nu x + nu y)
        ==> nu (ring_1 l) = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ring_1 l:B`; `ring_1 l:B`]) THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; RING_MUL_LID] THEN INT_ARITH_TAC);;

let ORDER_MAP_INV = prove
 (`!(l:B ring) (nu:B->int) x.
        field l /\
        (!x y. x IN ring_carrier l /\ ~(x = ring_0 l) /\
               y IN ring_carrier l /\ ~(y = ring_0 l)
               ==> nu (ring_mul l x y) = nu x + nu y) /\
        x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> nu (ring_inv l x) = --(nu x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l:B ring`; `nu:B->int`] ORDER_MAP_1) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `ring_inv l x:B`]) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_RINV] THEN
  INT_ARITH_TAC);;

let ORDER_MAP_NEG = prove
 (`!(l:B ring) (nu:B->int) x.
        field l /\
        (!x y. x IN ring_carrier l /\ ~(x = ring_0 l) /\
               y IN ring_carrier l /\ ~(y = ring_0 l)
               ==> nu (ring_mul l x y) = nu x + nu y) /\
        x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> nu (ring_neg l x) = nu x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l:B ring`; `nu:B->int`] ORDER_MAP_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_neg l (ring_1 l):B = ring_0 l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG_EQ_0; RING_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(nu:B->int) (ring_neg l (ring_1 l)) = &0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`ring_neg l (ring_1 l):B`; `ring_neg l (ring_1 l):B`]) THEN
    ASM_SIMP_TAC[RING_NEG; RING_1; RING_MUL_LNEG; RING_MUL_LID;
                 RING_NEG_NEG] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ring_neg l (ring_1 l):B`; `x:B`]) THEN
  ASM_SIMP_TAC[RING_NEG; RING_1; RING_MUL_LNEG; RING_MUL_LID] THEN
  INT_ARITH_TAC);;

let ORDER_MAP_POW = prove
 (`!(l:B ring) (nu:B->int) x n.
        field l /\
        (!x y. x IN ring_carrier l /\ ~(x = ring_0 l) /\
               y IN ring_carrier l /\ ~(y = ring_0 l)
               ==> nu (ring_mul l x y) = nu x + nu y) /\
        x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> nu (ring_pow l x n) = &n * nu x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:B ring`; `nu:B->int`] ORDER_MAP_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ring_pow; INT_MUL_LZERO] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `ring_pow l x n:B`]) THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; GSYM INT_OF_NUM_SUC] THEN
  INT_ARITH_TAC);;

let ORDER_MAP_CLAUSES = prove
 (`!(l:B ring) (nu:B->int).
        field l /\
        (!x y. x IN ring_carrier l /\ ~(x = ring_0 l) /\
               y IN ring_carrier l /\ ~(y = ring_0 l)
               ==> nu (ring_mul l x y) = nu x + nu y)
        ==> nu (ring_1 l) = &0 /\
            !x. x IN ring_carrier l /\ ~(x = ring_0 l)
                ==> nu (ring_inv l x) = --(nu x) /\
                    nu (ring_neg l x) = nu x /\
                    !n. nu (ring_pow l x n) = &n * nu x`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC ORDER_MAP_1; MATCH_MP_TAC ORDER_MAP_INV;
    MATCH_MP_TAC ORDER_MAP_NEG; MATCH_MP_TAC ORDER_MAP_POW] THEN
  ASM_REWRITE_TAC[]);;

(* the elements of nonnegative order (and 0) form a valuation subring *)
let ORDER_MAP_VALUATION_SUBRING = prove
 (`!(l:B ring) (nu:B->int).
        field l /\
        (!x y. x IN ring_carrier l /\ ~(x = ring_0 l) /\
               y IN ring_carrier l /\ ~(y = ring_0 l)
               ==> nu (ring_mul l x y) = nu x + nu y) /\
        (!x y. x IN ring_carrier l /\ ~(x = ring_0 l) /\
               y IN ring_carrier l /\ ~(y = ring_0 l) /\
               ~(ring_add l x y = ring_0 l)
               ==> min (nu x) (nu y) <= nu (ring_add l x y))
        ==> valuation_subring l
              {x | x IN ring_carrier l /\ (x = ring_0 l \/ &0 <= nu x)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "add"))) THEN
  MP_TAC(SPECL [`l:B ring`; `nu:B->int`] ORDER_MAP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[valuation_subring; subring_of; SUBSET; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[RING_0; RING_1; INT_LE_REFL] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    X_GEN_TAC `x:B` THEN ASM_CASES_TAC `x:B = ring_0 l` THEN
    ASM_SIMP_TAC[RING_NEG_0; RING_NEG; RING_0];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    ASM_CASES_TAC `x:B = ring_0 l` THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD] THEN
    ASM_CASES_TAC `y:B = ring_0 l` THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; RING_ADD] THEN STRIP_TAC THEN
    ASM_CASES_TAC `ring_add l x y:B = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "add" (MP_TAC o SPECL [`x:B`; `y:B`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    ASM_CASES_TAC `x:B = ring_0 l` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL] THEN
    ASM_CASES_TAC `y:B = ring_0 l` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL; INT_LE_ADD];
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN INT_ARITH_TAC]);;

(* the least positive value e = nu t divides every value *)
let ORDER_MAP_LEAST = prove
 (`!(l:B ring) (nu:B->int).
        field l /\
        (!x y. x IN ring_carrier l /\ ~(x = ring_0 l) /\
               y IN ring_carrier l /\ ~(y = ring_0 l)
               ==> nu (ring_mul l x y) = nu x + nu y) /\
        (?x. x IN ring_carrier l /\ ~(x = ring_0 l) /\ &0 < nu x)
        ==> ?e t. 0 < e /\ t IN ring_carrier l /\ ~(t = ring_0 l) /\
                  nu t = &e /\
                  !x. x IN ring_carrier l /\ ~(x = ring_0 l)
                      ==> (&e:int) divides nu x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `x0:B`))) THEN
  MP_TAC(SPECL [`l:B ring`; `nu:B->int`] ORDER_MAP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `\n. 0 < (n:num) /\
                    ?x:B. x IN ring_carrier l /\ ~(x = ring_0 l) /\
                          (nu:B->int) x = &n` num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `num_of_int((nu:B->int) x0)` THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LT_IMP_LE; GSYM INT_OF_NUM_LT] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC))
   (LABEL_TAC "min")) THEN
  EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i:int. ?y:B. y IN ring_carrier l /\ ~(y = ring_0 l) /\
                  (nu:B->int) y = i * &e`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:int` THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC)
     (SPEC `i:int` INT_IMAGE) THENL
     [EXISTS_TAC `ring_pow l (t:B) n` THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
      EXISTS_TAC `ring_inv l (ring_pow l (t:B) n)` THEN
      ASM_SIMP_TAC[RING_INV; RING_POW; FIELD_INV_EQ_0; FIELD_POW_EQ_0] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  MP_TAC(SPECL [`(nu:B->int) x`; `&e:int`] INT_DIVISION) THEN
  ASM_SIMP_TAC[INT_OF_NUM_EQ; INT_ABS_NUM; LE_1] THEN
  ABBREV_TAC `q = (nu:B->int) x div &e` THEN
  ABBREV_TAC `r = (nu:B->int) x rem &e` THEN STRIP_TAC THEN
  ASM_CASES_TAC `r:int = &0` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC o SPEC `--q:int`) THEN
  REMOVE_THEN "min" (MP_TAC o SPEC `num_of_int r`) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
  CONJ_TAC THENL [ASM_INT_ARITH_TAC; EXISTS_TAC `ring_mul l x y:B`] THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN ASM_INT_ARITH_TAC);;

let CURVE_PLACE_ORDER_MAP = prove
 (`!k l (h:A->B) (nu:B->int).
        field_extension (k,l) h /\
        (!x y. x IN ring_carrier l /\ ~(x = ring_0 l) /\
               y IN ring_carrier l /\ ~(y = ring_0 l)
               ==> nu (ring_mul l x y) = nu x + nu y) /\
        (!x y. x IN ring_carrier l /\ ~(x = ring_0 l) /\
               y IN ring_carrier l /\ ~(y = ring_0 l) /\
               ~(ring_add l x y = ring_0 l)
               ==> min (nu x) (nu y) <= nu (ring_add l x y)) /\
        (!c. c IN ring_carrier k /\ ~(c = ring_0 k) ==> nu (h c) = &0) /\
        (?x. x IN ring_carrier l /\ ~(x = ring_0 l) /\ &0 < nu x)
        ==> ?w e. curve_place (k,l) h w /\ 0 < (e:num) /\
                  (!x. x IN ring_carrier l
                       ==> (x IN w <=> x = ring_0 l \/ &0 <= nu x)) /\
                  (!x. x IN ring_carrier l /\ ~(x = ring_0 l)
                       ==> nu x = &e * curve_ord l w x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "const") (X_CHOOSE_TAC `x0:B`))))) THEN
  REWRITE_TAC[field_extension; ring_monomorphism] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:B ring`; `nu:B->int`] ORDER_MAP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:B ring`; `nu:B->int`] ORDER_MAP_LEAST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `x0:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `t:B`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&0 < (&e:int)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_LT]; ALL_TAC] THEN
  MP_TAC(SPECL [`l:B ring`; `nu:B->int`] ORDER_MAP_VALUATION_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `w = {x:B | x IN ring_carrier l /\
               (x = ring_0 l \/ &0 <= (nu:B->int) x)}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:B. x IN w <=>
          x IN ring_carrier l /\ (x = ring_0 l \/ &0 <= (nu:B->int) x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) w` ASSUME_TAC THENL
   [REWRITE_TAC[curve_place] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      ASM_CASES_TAC `c:A = ring_0 k` THEN
      ASM_SIMP_TAC[RING_0; INT_LE_REFL];
      REWRITE_TAC[EXTENSION] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_inv l x0:B`) THEN
      ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `t:B`; `1`]
      VALUATION_SUBRING_POWERS_DVR) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; ARITH_EQ; RING_POW_1;
                 INT_POS] THEN
    CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?q. (nu:B->int) z = &e * q` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM int_divides] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. ring_pow l (t:B) j IN ring_carrier l /\
          ~(ring_pow l t j = ring_0 l) /\
          ring_inv l (ring_pow l t j) IN ring_carrier l /\
          ~(ring_inv l (ring_pow l t j) = ring_0 l) /\
          (nu:B->int) (ring_pow l t j) = &j * &e /\
          nu (ring_inv l (ring_pow l t j)) = --(&j * &e)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; RING_INV; FIELD_INV_EQ_0];
      ALL_TAC] THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)
     (SPEC `q:int` INT_IMAGE) THEN
    EXISTS_TAC `j:num` THENL
     [EXISTS_TAC `ring_mul l z (ring_inv l (ring_pow l t j)):B` THEN
      SUBGOAL_THEN
       `ring_mul l z (ring_inv l (ring_pow l t j)) IN ring_carrier l /\
        ~(ring_mul l z (ring_inv l (ring_pow l (t:B) j)) = ring_0 l) /\
        (nu:B->int) (ring_mul l z (ring_inv l (ring_pow l t j))) = &0`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; INT_LE_REFL; INT_NEG_0] THEN
      DISJ1_TAC THEN
      TRANS_TAC EQ_TRANS
       `ring_mul l z (ring_mul l (ring_pow l t j)
                        (ring_inv l (ring_pow l t j))):B` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_MUL_RID];
        MATCH_MP_TAC(RING_RULE
         `!r z p q:B. ring_mul r z (ring_mul r p q) =
                      ring_mul r p (ring_mul r z q)`) THEN
        ASM_SIMP_TAC[]];
      EXISTS_TAC `ring_mul l z (ring_pow l t j):B` THEN
      SUBGOAL_THEN
       `ring_mul l z (ring_pow l t j) IN ring_carrier l /\
        ~(ring_mul l z (ring_pow l (t:B) j) = ring_0 l) /\
        (nu:B->int) (ring_mul l z (ring_pow l t j)) = &0`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; INT_LE_REFL; INT_NEG_0]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`w:B->bool`; `e:num`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?mu:B->int. !x. x IN ring_carrier l /\ ~(x = ring_0 l)
                    ==> (nu:B->int) x = &e * mu x`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM; GSYM int_divides] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&e:int = &0)` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `mu:B->int`]
    CURVE_ORD_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_mul l x y IN ring_carrier l /\
                    ~(ring_mul l x y:B = ring_0 l)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
      MP_TAC(SPECL [`&e:int`; `(mu:B->int) (ring_mul l x y)`;
                    `(mu:B->int) x`; `(mu:B->int) y`;
                    `(nu:B->int) (ring_mul l x y)`;
                    `(nu:B->int) x`; `(nu:B->int) y`]
        (INT_RING `!e m p q n a b:int.
                     ~(e = &0) /\ n = e * m /\ a = e * p /\ b = e * q /\
                     n = a + b ==> m = p + q`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(INT_RING `!e m:int. ~(e = &0) /\ e * m = e ==> m = &1`) THEN
      EXISTS_TAC `&e:int` THEN ASM_SMT_TAC[];
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[INT_LE_MUL_EQ]];
    DISCH_TAC THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Approximation                                                             *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRINGS_INCOMPARABLE_APPROX =
  let VSIA_NUC = prove
   (`!l (V:B->bool) x y.
       valuation_subring l V /\
       x IN {x | x IN V /\ (x = ring_0 l \/ ~(ring_inv l x IN V))}
       ==> x IN V /\
           ring_neg l x IN
             {x | x IN V /\ (x = ring_0 l \/ ~(ring_inv l x IN V))} /\
           (y IN {x | x IN V /\ (x = ring_0 l \/ ~(ring_inv l x IN V))}
            ==> ring_add l x y IN
                  {x | x IN V /\ (x = ring_0 l \/ ~(ring_inv l x IN V))} /\
                ring_sub l x y IN
                  {x | x IN V /\ (x = ring_0 l \/ ~(ring_inv l x IN V))}) /\
           (y IN V
            ==> ring_mul l x y IN
                  {x | x IN V /\ (x = ring_0 l \/ ~(ring_inv l x IN V))} /\
                ring_mul l y x IN
                  {x | x IN V /\ (x = ring_0 l \/ ~(ring_inv l x IN V))})`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `(M:B->bool) = {x:B | x IN V /\ (x = ring_0 l \/ ~(ring_inv l x IN V))}`
         THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_ideal (subring_generated l V) (M:B->bool) /\
      ring_carrier (subring_generated l (V:B->bool)) = V`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN EXPAND_TAC "M" THEN
        ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
        MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
        ASM_MESON_TAC[valuation_subring]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[ring_ideal; SUBRING_GENERATED] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(V:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN V` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[ring_sub]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul l x y:B = ring_mul l y x` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM SET_TAC[]; ASM_SIMP_TAC[]]) in
  let VSIA_UNITS = prove
   (`!l (V:B->bool) M x y.
       valuation_subring l V /\
       M = {x | x IN V /\ (x = ring_0 l \/ ~(ring_inv l x IN V))}
       ==> ~(ring_1 l IN M) /\
           (x IN ring_carrier l /\ ~(x = ring_0 l) /\ ~(x IN V)
            ==> ring_inv l x IN M) /\
           (x IN M
            ==> ring_add l (ring_1 l) x IN V /\
                ~(ring_add l (ring_1 l) x IN M)) /\
           (x IN V /\ ~(x IN M)
            ==> ~(x = ring_0 l) /\ ring_inv l x IN V /\
                ~(ring_inv l x IN M)) /\
           (x IN V /\ ~(x IN M) /\ y IN V /\ ~(y IN M)
            ==> ~(ring_mul l x y IN M)) /\
           (x IN V /\ y IN V /\ ring_sub l x y IN M /\ ~(y IN M)
            ==> ~(x IN M))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    SUBGOAL_THEN `(V:B->bool) SUBSET ring_carrier l /\ ring_1 l IN V /\
                  (!x y. x IN V /\ y IN V ==> ring_add l x y IN V) /\
                  (!x y. x IN V /\ y IN V ==> ring_mul l x y IN V)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_1 l IN {x:B | x IN V /\ (x = ring_0 l \/ ~(ring_inv l x IN V))})`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_ELIM_THM; RING_INV_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `ring_inv l (ring_inv l x) = x:B` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT];
        ASM_MESON_TAC[]];
      DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
          `(x:B) IN
           {x | x IN V /\ (x = ring_0 l \/ ~(ring_inv l x IN V))}` THEN
        SIMP_TAC[IN_ELIM_THM];
        DISCH_TAC THEN
        MP_TAC(ISPECL [`l:B ring`; `V:B->bool`; `ring_add l (ring_1 l) x:B`;
                       `x:B`] VSIA_NUC) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `ring_sub l (ring_add l (ring_1 l) x) x = ring_1 l:B`
        SUBST1_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
        SUBGOAL_THEN `(x:B) IN ring_carrier l` MP_TAC THENL
         [UNDISCH_TAC
          `(x:B) IN
           {x | x IN V /\ (x = ring_0 l \/ ~(ring_inv l x IN V))}` THEN
          REWRITE_TAC[IN_ELIM_THM] THEN
          ASM SET_TAC[];
          CONV_TAC RING_RULE]];
      REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `(x:B) IN V` THEN ASM_REWRITE_TAC[DE_MORGAN_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[FIELD_INV_EQ_0] THEN
      SUBGOAL_THEN `ring_inv l (ring_inv l x) = x:B` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT];
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `(x:B) IN V` THEN ASM_CASES_TAC `(y:B) IN V` THEN
      ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_INV_MUL];
      STRIP_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `V:B->bool`; `x:B`;
                     `ring_sub l x y:B`] VSIA_NUC) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_sub l x (ring_sub l x y) = y:B`
      SUBST1_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l`
      MP_TAC THENL [ASM SET_TAC[]; CONV_TAC RING_RULE]]) in
  let VSIA_QFRAC = prove
   (`!l (V:B->bool) M u m.
       valuation_subring l V /\
       M = {x | x IN V /\ (x = ring_0 l \/ ~(ring_inv l x IN V))} /\
       u IN ring_carrier l /\ 2 <= m /\
       (u IN V /\ ~(u IN M)
        ==> ~(ring_add l (ring_sub l (ring_1 l) u) (ring_pow l u m) IN M))
       ==> ~(ring_add l (ring_sub l (ring_1 l) u) (ring_pow l u m) =
             ring_0 l) /\
           (u IN V
            ==> ring_inv l (ring_add l (ring_sub l (ring_1 l) u)
                                       (ring_pow l u m)) IN V /\
                ~(ring_inv l (ring_add l (ring_sub l (ring_1 l) u)
                                         (ring_pow l u m)) IN M)) /\
           (u IN M
            ==> ring_sub l
                 (ring_inv l (ring_add l (ring_sub l (ring_1 l) u)
                                         (ring_pow l u m)))
                 (ring_1 l) IN M) /\
           (~(u IN V)
            ==> ring_inv l (ring_add l (ring_sub l (ring_1 l) u)
                                       (ring_pow l u m)) IN M /\
                ring_mul l u
                 (ring_inv l (ring_add l (ring_sub l (ring_1 l) u)
                                         (ring_pow l u m))) IN M)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
    REWRITE_TAC[LE_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    SUBGOAL_THEN
     `!x y:B. x IN M
            ==> x IN V /\ ring_neg l x IN M /\
                (y IN M ==> ring_add l x y IN M /\ ring_sub l x y IN M) /\
                (y IN V ==> ring_mul l x y IN M /\ ring_mul l y x IN M)`
    (LABEL_TAC "CL") THENL
     [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC VSIA_NUC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[RIGHT_FORALL_IMP_THM]
     (ISPECL [`l:B ring`; `V:B->bool`; `M:B->bool`] VSIA_UNITS)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "UN")] THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `M:B->bool`
                            then ALL_TAC else failwith "M") THEN
    SUBGOAL_THEN `(V:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    ABBREV_TAC `U = ring_pow l u (2 + n):B` THEN
    ABBREV_TAC `W = ring_pow l u (1 + n):B` THEN
    ABBREV_TAC `ff = ring_add l (ring_sub l (ring_1 l) u) U:B` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `U = ring_mul l u W:B` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["U"; "W"] THEN
      REWRITE_TAC[ARITH_RULE `2 + n = SUC(1 + n)`; ring_pow];
      ALL_TAC] THEN
    SUBGOAL_THEN `(U:B) IN ring_carrier l /\ (W:B) IN ring_carrier l /\
                  (ff:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["ff"; "U"; "W"] THEN
      SIMP_TAC[RING_POW; RING_ADD; RING_SUB; RING_1;
               ASSUME `(u:B) IN ring_carrier l`];
      ALL_TAC] THEN
    ASM_CASES_TAC `(u:B) IN V` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `(U:B) IN V /\ (W:B) IN V /\ (ff:B) IN V`
      STRIP_ASSUME_TAC THENL
       [MAP_EVERY EXPAND_TAC ["ff"; "U"; "W"] THEN
        SIMP_TAC[IN_SUBRING_POW; IN_SUBRING_ADD; IN_SUBRING_SUB; IN_SUBRING_1;
                 ASSUME `(V:B->bool) subring_of l`; ASSUME `(u:B) IN V`];
        ALL_TAC] THEN
      SUBGOAL_THEN `~((ff:B) IN M)` ASSUME_TAC THENL
       [ASM_CASES_TAC `(u:B) IN M` THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
        SUBGOAL_THEN `ring_sub l U u IN (M:B->bool)` ASSUME_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `ff = ring_add l (ring_1 l) (ring_sub l U u):B`
        SUBST1_TAC THENL
         [EXPAND_TAC "ff" THEN UNDISCH_TAC `(U:B) IN ring_carrier l` THEN
          UNDISCH_TAC `(u:B) IN ring_carrier l` THEN CONV_TAC RING_RULE;
          USE_THEN "UN" (MP_TAC o SPECL [`ring_sub l U u:B`; `u:B`]) THEN
          UNDISCH_TAC `ring_sub l U u IN (M:B->bool)` THEN SMT_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `~(ff = ring_0 l) /\ ring_inv l ff IN V /\ ~(ring_inv l ff IN M:B->bool)`
      STRIP_ASSUME_TAC THENL
       [USE_THEN "UN" (MP_TAC o SPECL [`ff:B`; `ff:B`]) THEN
        UNDISCH_TAC `(ff:B) IN V` THEN UNDISCH_TAC `~((ff:B) IN M)` THEN
        SMT_TAC[];
        ASM_REWRITE_TAC[]] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_sub l (ring_inv l ff) (ring_1 l) =
        ring_mul l (ring_inv l ff) (ring_sub l u U):B`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `ring_inv l ff IN ring_carrier l /\
          ring_mul l ff (ring_inv l ff) = ring_1 l:B`
        MP_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
        UNDISCH_TAC `ring_add l (ring_sub l (ring_1 l) u) U = ff:B` THEN
        UNDISCH_TAC `(U:B) IN ring_carrier l` THEN
        UNDISCH_TAC `(u:B) IN ring_carrier l` THEN
        UNDISCH_TAC `(ff:B) IN ring_carrier l` THEN CONV_TAC RING_RULE;
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub l u U IN (M:B->bool)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      USE_THEN "CL" (MP_TAC o SPECL [`ring_sub l u U:B`; `ring_inv l ff:B`])
          THEN
      UNDISCH_TAC `ring_sub l u U IN (M:B->bool)` THEN
      UNDISCH_TAC `ring_inv l ff IN (V:B->bool)` THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(u = ring_0 l:B)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((u:B) IN V)` THEN
      ASM_SIMP_TAC[IN_SUBRING_0]; ALL_TAC] THEN
    ABBREV_TAC `p = ring_inv l u:B` THEN
    SUBGOAL_THEN `(p:B) IN M /\ p IN ring_carrier l /\ ring_mul l u p = ring_1
        l`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "p" THEN USE_THEN "UN" (MP_TAC o SPECL [`u:B`; `u:B`]) THEN
      SIMP_TAC[RING_INV; FIELD_MUL_RINV; ASSUME `field (l:B ring)`;
               ASSUME `(u:B) IN ring_carrier l`; ASSUME `~(u = ring_0 l:B)`;
               ASSUME `~((u:B) IN V)`];
      ALL_TAC] THEN
    ABBREV_TAC `Q = ring_pow l p (1 + n):B` THEN
    SUBGOAL_THEN `(Q:B) IN ring_carrier l` ASSUME_TAC THENL
     [EXPAND_TAC "Q" THEN SIMP_TAC[RING_POW; ASSUME `(p:B) IN ring_carrier l`];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l W Q = ring_1 l:B` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["Q"; "W"] THEN
      SIMP_TAC[GSYM RING_MUL_POW; ASSUME `(u:B) IN ring_carrier l`;
               ASSUME `(p:B) IN ring_carrier l`; RING_POW_ONE;
               ASSUME `ring_mul l u p = ring_1 l:B`];
      ALL_TAC] THEN
    SUBGOAL_THEN `(Q:B) IN M` ASSUME_TAC THENL
     [EXPAND_TAC "Q" THEN REWRITE_TAC[ARITH_RULE `1 + n = SUC n`; ring_pow] THEN
      USE_THEN "CL" (MP_TAC o SPECL [`p:B`; `ring_pow l p n:B`]) THEN
      USE_THEN "CL" (MP_TAC o SPECL [`p:B`; `p:B`]) THEN
      MP_TAC(ISPECL [`l:B ring`; `V:B->bool`; `p:B`; `n:num`] IN_SUBRING_POW)
          THEN
      UNDISCH_TAC `(p:B) IN M` THEN UNDISCH_TAC `(V:B->bool) subring_of l` THEN
      SMT_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `G = ring_add l (ring_1 l) (ring_sub l (ring_mul l Q p) Q):B`
        THEN
    SUBGOAL_THEN `~(G = ring_0 l) /\ ring_inv l G IN V /\ (G:B) IN ring_carrier
        l`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN
      SUBGOAL_THEN `ring_sub l (ring_mul l Q p) Q IN (M:B->bool)` MP_TAC THENL
       [USE_THEN "CL" (MP_TAC o SPECL [`Q:B`; `p:B`]) THEN
        USE_THEN "CL" (MP_TAC o SPECL [`ring_mul l Q p:B`; `Q:B`]) THEN
        USE_THEN "CL" (MP_TAC o SPECL [`p:B`; `p:B`]) THEN
        UNDISCH_TAC `(Q:B) IN M` THEN UNDISCH_TAC `(p:B) IN M` THEN SMT_TAC[];
        DISCH_TAC THEN
        USE_THEN "UN" (MP_TAC o SPECL
         [`ring_sub l (ring_mul l Q p) Q:B`; `p:B`]) THEN
        USE_THEN "UN" (MP_TAC o SPECL
         [`ring_add l (ring_1 l) (ring_sub l (ring_mul l Q p) Q):B`; `p:B`])
             THEN
        UNDISCH_TAC `ring_sub l (ring_mul l Q p) Q IN (M:B->bool)` THEN
        UNDISCH_TAC `(V:B->bool) SUBSET ring_carrier l` THEN
        REWRITE_TAC[SUBSET] THEN SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l ff (ring_mul l (ring_inv l G) (ring_mul l p Q)) = ring_1 l:B`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_inv l G IN ring_carrier l /\
        ring_mul l G (ring_inv l G) = ring_1 l:B`
      MP_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC
       [`ring_add l (ring_sub l (ring_1 l) u) U = ff:B`;
        `ring_add l (ring_1 l) (ring_sub l (ring_mul l Q p) Q) = G:B`;
        `U = ring_mul l u W:B`; `ring_mul l u p = ring_1 l:B`;
        `ring_mul l W Q = ring_1 l:B`; `(u:B) IN ring_carrier l`;
        `(p:B) IN ring_carrier l`; `(Q:B) IN ring_carrier l`;
        `(W:B) IN ring_carrier l`; `(U:B) IN ring_carrier l`;
        `(ff:B) IN ring_carrier l`; `(G:B) IN ring_carrier l`] THEN
      CONV_TAC RING_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv l ff = ring_mul l (ring_inv l G) (ring_mul l p Q):B`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `ring_mul l (ring_0 l) (ring_mul l (ring_inv l G) (ring_mul l p Q)) =
        ring_1 l:B` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL; RING_INV] THEN
      MP_TAC(ISPEC `l:B ring` FIELD_NONTRIVIAL) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l u (ring_mul l (ring_inv l G) (ring_mul l p Q)) =
      ring_mul l (ring_inv l G) Q:B`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `ring_inv l G IN ring_carrier l:B->bool` MP_TAC THENL
       [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC
       [`ring_mul l u p = ring_1 l:B`; `(u:B) IN ring_carrier l`;
        `(p:B) IN ring_carrier l`; `(Q:B) IN ring_carrier l`] THEN
      CONV_TAC RING_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l p Q IN (M:B->bool)` ASSUME_TAC THENL
     [USE_THEN "CL" (MP_TAC o SPECL [`Q:B`; `p:B`]) THEN
      USE_THEN "CL" (MP_TAC o SPECL [`p:B`; `p:B`]) THEN
      UNDISCH_TAC `(Q:B) IN M` THEN UNDISCH_TAC `(p:B) IN M` THEN SMT_TAC[];
      ALL_TAC] THEN
    USE_THEN "CL" (MP_TAC o SPECL [`u:B`; `u:B`]) THEN
    USE_THEN "CL" (MP_TAC o SPECL [`ring_mul l p Q:B`; `ring_inv l G:B`]) THEN
    USE_THEN "CL" (MP_TAC o SPECL [`Q:B`; `ring_inv l G:B`]) THEN
    MAP_EVERY UNDISCH_TAC
     [`~((u:B) IN V)`; `ring_mul l p Q IN (M:B->bool)`; `(Q:B) IN M`;
      `ring_inv l G IN (V:B->bool)`] THEN
    SMT_TAC[]) in
  let VSIA_POWS = prove
   (`!l (V:B->bool) M u.
       valuation_subring l V /\
       M = {x | x IN V /\ (x = ring_0 l \/ ~(ring_inv l x IN V))} /\
       u IN V
       ==> (!a e. ring_sub l (ring_pow l u a) (ring_1 l) IN M
                  ==> ring_sub l (ring_pow l u (a * e)) (ring_1 l) IN M) /\
           (!n. ring_sub l (ring_pow l u n) (ring_1 l) IN M
                ==> ~(ring_add l (ring_sub l (ring_1 l) u)
                                 (ring_pow l u (n + 1)) IN M)) /\
           (~(u IN M) ==> !n. ~(ring_pow l u n IN M)) /\
           (~(u IN M)
            ==> !m d. ring_add l (ring_sub l (ring_1 l) u)
                                 (ring_pow l u m) IN M /\
                      ring_add l (ring_sub l (ring_1 l) u)
                                 (ring_pow l u (m + d)) IN M
                      ==> ring_sub l (ring_pow l u d) (ring_1 l) IN M)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      ASSUME_TAC)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    SUBGOAL_THEN
     `!x y:B. x IN M
            ==> x IN V /\ ring_neg l x IN M /\
                (y IN M ==> ring_add l x y IN M /\ ring_sub l x y IN M) /\
                (y IN V ==> ring_mul l x y IN M /\ ring_mul l y x IN M)`
    (LABEL_TAC "CL") THENL
     [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC VSIA_NUC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "CL" (fun cl -> LABEL_TAC "CLA" (MESON[cl]
     `!x y:B. x IN M /\ y IN M ==> ring_add l x y IN M`)) THEN
    USE_THEN "CL" (fun cl -> LABEL_TAC "CLS" (MESON[cl]
     `!x y:B. x IN M /\ y IN M ==> ring_sub l x y IN M`)) THEN
    USE_THEN "CL" (fun cl -> LABEL_TAC "CLM" (MESON[cl]
     `!x y:B. x IN M /\ y IN V ==> ring_mul l x y IN M`)) THEN
    USE_THEN "CL" (fun cl -> LABEL_TAC "CLM2" (MESON[cl]
     `!x y:B. x IN M /\ y IN V ==> ring_mul l y x IN M`)) THEN
    MP_TAC(REWRITE_RULE[RIGHT_FORALL_IMP_THM]
     (ISPECL [`l:B ring`; `V:B->bool`; `M:B->bool`] VSIA_UNITS)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "UN")] THEN
    SUBGOAL_THEN `ring_0 l IN (M:B->bool)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC IN_SUBRING_0 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `M:B->bool`
                            then ALL_TAC else failwith "M") THEN
    SUBGOAL_THEN `(V:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `(V:B->bool) subring_of l` THEN SIMP_TAC[subring_of];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:B) IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `(u:B) IN V` THEN
      UNDISCH_TAC `(V:B->bool) SUBSET ring_carrier l` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. ring_pow l u n IN (V:B->bool) /\
                      ring_pow l u n IN ring_carrier l`
    (LABEL_TAC "PV") THENL
     [GEN_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. ring_sub l (ring_pow l u n) (ring_1 l) IN (V:B->bool)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_1 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:B. x IN ring_carrier l ==> y IN ring_carrier l
              ==> ring_sub l (ring_mul l x y) (ring_1 l) =
                  ring_add l (ring_mul l (ring_sub l x (ring_1 l)) y)
                             (ring_sub l y (ring_1 l))`
    (LABEL_TAC "I1") THENL [REPEAT GEN_TAC THEN CONV_TAC RING_RULE; ALL_TAC]
        THEN
    SUBGOAL_THEN
     `!x y:B. x IN ring_carrier l ==> y IN ring_carrier l
              ==> ring_add l (ring_sub l (ring_1 l) x) (ring_mul l x y) =
                  ring_add l (ring_1 l)
                             (ring_mul l x (ring_sub l y (ring_1 l)))`
    (LABEL_TAC "I2") THENL [REPEAT GEN_TAC THEN CONV_TAC RING_RULE; ALL_TAC]
        THEN
    SUBGOAL_THEN
     `!x y z:B. x IN ring_carrier l ==> y IN ring_carrier l ==>
                z IN ring_carrier l
                ==> ring_sub l (ring_add l (ring_sub l (ring_1 l) z)
                                           (ring_mul l x y))
                               (ring_add l (ring_sub l (ring_1 l) z) x) =
                    ring_mul l x (ring_sub l y (ring_1 l))`
    (LABEL_TAC "I3") THENL [REPEAT GEN_TAC THEN CONV_TAC RING_RULE; ALL_TAC]
        THEN
    SUBGOAL_THEN `~((u:B) IN M) ==> !n. ~(ring_pow l u n IN M)`
    (LABEL_TAC "PW") THENL
     [DISCH_TAC THEN INDUCT_TAC THENL
       [REWRITE_TAC[RING_POW_0] THEN
        USE_THEN "UN" (ACCEPT_TAC o CONJUNCT1 o SPECL [`u:B`; `u:B`]);
        REWRITE_TAC[ring_pow] THEN
        USE_THEN "UN" (MATCH_MP_TAC o el 4 o CONJUNCTS o
                       SPECL [`u:B`; `ring_pow l u n:B`]) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`e:num`,`e:num`) THEN
      INDUCT_TAC THENL
       [REWRITE_TAC[MULT_CLAUSES; RING_POW_0] THEN
        SIMP_TAC[RING_SUB_REFL; RING_1; ASSUME `ring_0 l IN (M:B->bool)`];
        REWRITE_TAC[MULT_SUC] THEN
        SIMP_TAC[RING_POW_ADD; ASSUME `(u:B) IN ring_carrier l`] THEN
        USE_THEN "I1" (fun th -> MP_TAC(SPECL
          [`ring_pow l u a:B`; `ring_pow l u (a * e):B`] th)) THEN
        USE_THEN "PV" (fun pv -> REWRITE_TAC[pv]) THEN
        DISCH_THEN SUBST1_TAC THEN
        USE_THEN "CLA" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "CLM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      GEN_TAC THEN DISCH_TAC THEN
      REWRITE_TAC[ARITH_RULE `n + 1 = SUC n`; ring_pow] THEN
      USE_THEN "I2" (fun th -> MP_TAC(SPECL [`u:B`; `ring_pow l u n:B`] th))
          THEN
      USE_THEN "PV" (fun pv ->
        REWRITE_TAC[pv; ASSUME `(u:B) IN ring_carrier l`]) THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "UN" (MP_TAC o el 2 o CONJUNCTS o SPECL
       [`ring_mul l u (ring_sub l (ring_pow l u n) (ring_1 l)):B`;
        `u:B`]) THEN
      ANTS_TAC THENL
       [USE_THEN "CLM2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; MESON_TAC[]];
      USE_THEN "PW" ACCEPT_TAC;
      DISCH_TAC THEN
      SUBGOAL_THEN `!n. ~(ring_pow l u n IN (M:B->bool))` ASSUME_TAC THENL
       [USE_THEN "PW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REPEAT GEN_TAC THEN
      SIMP_TAC[RING_POW_ADD; ASSUME `(u:B) IN ring_carrier l`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_mul l (ring_pow l u m) (ring_sub l (ring_pow l u d) (ring_1 l))
        IN (M:B->bool)`
      MP_TAC THENL
       [USE_THEN "I3" (fun th -> MP_TAC(SPECL
          [`ring_pow l u m:B`; `ring_pow l u d:B`; `u:B`] th)) THEN
        USE_THEN "PV" (fun pv ->
          REWRITE_TAC[pv; ASSUME `(u:B) IN ring_carrier l`]) THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "CLS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
        USE_THEN "UN" (MATCH_MP_TAC o el 4 o CONJUNCTS o SPECL
         [`ring_pow l u m:B`; `ring_sub l (ring_pow l u d) (ring_1 l):B`]) THEN
        ASM_REWRITE_TAC[]]]) in
  let VSIA_EXPONENT = prove
   (`!l (w:I->B->bool) M s u.
       FINITE s /\
       (!i. i IN s ==> valuation_subring l (w i)) /\
       (!i. i IN s
            ==> M i = {x | x IN w i /\ (x = ring_0 l \/ ~(ring_inv l x IN w
                i))})
       ==> ?m. 2 <= m /\
               !i. i IN s /\ u IN w i /\ ~(u IN M i)
                   ==> ~(ring_add l (ring_sub l (ring_1 l) u) (ring_pow l u m)
                         IN M i)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. i IN s /\ u IN (w:I->B->bool) i
          ==> (!a e. ring_sub l (ring_pow l u a) (ring_1 l) IN M i
                     ==> ring_sub l (ring_pow l u (a * e)) (ring_1 l) IN M i) /\
              (!n. ring_sub l (ring_pow l u n) (ring_1 l) IN M i
                   ==> ~(ring_add l (ring_sub l (ring_1 l) u)
                                    (ring_pow l u (n + 1)) IN M i)) /\
              (~(u IN M i)
               ==> !m d. ring_add l (ring_sub l (ring_1 l) u)
                                    (ring_pow l u m) IN M i /\
                         ring_add l (ring_sub l (ring_1 l) u)
                                    (ring_pow l u (m + d)) IN M i
                         ==> ring_sub l (ring_pow l u d) (ring_1 l) IN M i)`
    (LABEL_TAC "PO") THENL
     [GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `(w:I->B->bool) i`; `(M:I->B->bool) i`;
                     `u:B`] VSIA_POWS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. FINITE t
          ==> t SUBSET s
              ==> ?D. 1 <= D /\
                      !i. i IN t /\ u IN (w:I->B->bool) i /\
                          (?d. 1 <= d /\
                               ring_sub l (ring_pow l u d) (ring_1 l) IN M i)
                          ==> ring_sub l (ring_pow l u D) (ring_1 l) IN M i`
    (MP_TAC o SPEC `s:I->bool`) THENL
     [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
       [DISCH_TAC THEN EXISTS_TAC `1:num` THEN REWRITE_TAC[NOT_IN_EMPTY;
           LE_REFL];
        MAP_EVERY X_GEN_TAC [`k:I`; `t:I->bool`] THEN
        REWRITE_TAC[INSERT_SUBSET] THEN
        DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
        DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `D:num`
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "DP"))) THEN
        ASM_CASES_TAC
         `u IN (w:I->B->bool) k /\
          ?d. 1 <= d /\ ring_sub l (ring_pow l u d) (ring_1 l) IN M k`
        THENL
         [FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
            (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)) THEN
          EXISTS_TAC `(D:num) * d` THEN CONJ_TAC THENL
           [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0:num)`; MULT_EQ_0] THEN
            UNDISCH_TAC `1 <= D:num` THEN UNDISCH_TAC `1 <= d:num` THEN
                ARITH_TAC;
            ALL_TAC] THEN
          X_GEN_TAC `i:I` THEN REWRITE_TAC[IN_INSERT] THEN
          DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
            (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
          DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) THENL
           [SUBGOAL_THEN `(D:num) * d = d * D` SUBST1_TAC THENL
             [MESON_TAC[MULT_SYM]; ALL_TAC] THEN
            USE_THEN "PO" (fun po -> MP_TAC(SPECL [`d:num`; `D:num`] (CONJUNCT1
              (MP (SPEC `k:I` po) (CONJ (ASSUME `(k:I) IN s`)
                                        (ASSUME `u IN (w:I->B->bool) k`))))))
                                            THEN
            DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            SUBGOAL_THEN `(i:I) IN s` ASSUME_TAC THENL
             [UNDISCH_TAC `(i:I) IN t` THEN
              UNDISCH_TAC `(t:I->bool) SUBSET s` THEN SET_TAC[];
              ALL_TAC] THEN
            USE_THEN "PO" (fun po -> MP_TAC(SPECL [`D:num`; `d:num`] (CONJUNCT1
              (MP (SPEC `i:I` po) (CONJ (ASSUME `(i:I) IN s`)
                                        (ASSUME `u IN (w:I->B->bool) i`))))))
                                            THEN
            DISCH_THEN MATCH_MP_TAC THEN
            USE_THEN "DP" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
          EXISTS_TAC `D:num` THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `i:I` THEN REWRITE_TAC[IN_INSERT] THEN
          DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
            (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
          DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) THENL
           [FIRST_X_ASSUM(MP_TAC o check (fun th ->
              is_neg(concl th) && is_conj(rand(concl th)))) THEN
            ASM_REWRITE_TAC[];
            USE_THEN "DP" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]];
      ASM_REWRITE_TAC[SUBSET_REFL] THEN
      DISCH_THEN(X_CHOOSE_THEN `D:num`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "RD")))] THEN
    SUBGOAL_THEN
     `!i m d. i IN s /\ u IN (w:I->B->bool) i /\ ~(u IN M i) /\
              ~(?e. 1 <= e /\ ring_sub l (ring_pow l u e) (ring_1 l) IN M i) /\
              ring_add l (ring_sub l (ring_1 l) u) (ring_pow l u m) IN M i /\
              ring_add l (ring_sub l (ring_1 l) u) (ring_pow l u (m + SUC d))
              IN M i
              ==> F`
    (LABEL_TAC "U1") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      UNDISCH_TAC
       `~(?e. 1 <= e /\
              ring_sub l (ring_pow l u e) (ring_1 l) IN (M:I->B->bool) i)` THEN
      REWRITE_TAC[] THEN EXISTS_TAC `SUC d` THEN
      REWRITE_TAC[ARITH_RULE `1 <= SUC d`] THEN
      USE_THEN "PO" (fun po -> MATCH_MP_TAC(SPECL [`m:num`; `SUC d`] (MP
        (CONJUNCT2(CONJUNCT2 (MP (SPEC `i:I` po)
           (CONJ (ASSUME `(i:I) IN s`) (ASSUME `u IN (w:I->B->bool) i`)))))
        (ASSUME `~(u IN (M:I->B->bool) i)`)))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i m n. i IN s /\ u IN (w:I->B->bool) i /\ ~(u IN M i) /\
              ~(?e. 1 <= e /\ ring_sub l (ring_pow l u e) (ring_1 l) IN M i) /\
              ring_add l (ring_sub l (ring_1 l) u) (ring_pow l u m) IN M i /\
              ring_add l (ring_sub l (ring_1 l) u) (ring_pow l u n) IN M i
              ==> m = n`
    (LABEL_TAC "UQ") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPECL [`m:num`; `n:num`] LT_CASES) THEN REWRITE_TAC[LT_EXISTS] THEN
      STRIP_TAC THENL
       [MATCH_MP_TAC(TAUT `F ==> p`) THEN USE_THEN "U1" MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC [`i:I`; `m:num`; `d:num`] THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC(TAUT `F ==> p`) THEN USE_THEN "U1" MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC [`i:I`; `n:num`; `d:num`] THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE {m | ?i. i IN s /\ u IN (w:I->B->bool) i /\ ~(u IN M i) /\
                      ~(?e. 1 <= e /\
                            ring_sub l (ring_pow l u e) (ring_1 l) IN M i) /\
                      ring_add l (ring_sub l (ring_1 l) u) (ring_pow l u m)
                      IN M i}`
    MP_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `IMAGE (\i. @m. ring_add l (ring_sub l (ring_1 l) u) (ring_pow l u m)
                       IN (M:I->B->bool) i) s` THEN
      CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
                      ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN BETA_TAC THEN
      X_GEN_TAC `m:num` THEN DISCH_THEN(X_CHOOSE_THEN `i:I` STRIP_ASSUME_TAC)
          THEN
      EXISTS_TAC `i:I` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "UQ" MATCH_MP_TAC THEN EXISTS_TAC `i:I` THEN ASM_REWRITE_TAC[]
          THEN
      CONV_TAC SELECT_CONV THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[num_FINITE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `kb:num` (LABEL_TAC "KB")) THEN
    SUBGOAL_THEN `(kb:num) + 1 <= D * (kb + 1)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`1:num`; `D:num`; `kb + 1:num`] LE_MULT_RCANCEL) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES];
      ALL_TAC] THEN
    EXISTS_TAC `(D:num) * (kb + 1) + 1` THEN CONJ_TAC THENL
     [MP_TAC(ASSUME `(kb:num) + 1 <= D * (kb + 1)`) THEN ARITH_TAC; ALL_TAC]
         THEN
    X_GEN_TAC `i:I` THEN STRIP_TAC THEN
    ASM_CASES_TAC
     `?e. 1 <= e /\
          ring_sub l (ring_pow l u e) (ring_1 l) IN (M:I->B->bool) i` THENL
     [USE_THEN "PO" (fun po ->
        let th = MP (SPEC `i:I` po)
                    (CONJ (ASSUME `(i:I) IN s`)
                          (ASSUME `u IN (w:I->B->bool) i`)) in
        MATCH_MP_TAC(SPEC `(D:num) * (kb + 1)` (CONJUNCT1(CONJUNCT2 th))) THEN
        MATCH_MP_TAC(SPECL [`D:num`; `kb + 1:num`] (CONJUNCT1 th))) THEN
      USE_THEN "RD" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      USE_THEN "KB" (MP_TAC o SPEC `(D:num) * (kb + 1) + 1`) THEN
      ANTS_TAC THENL [EXISTS_TAC `i:I` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ASSUME `(kb:num) + 1 <= D * (kb + 1)`) THEN ARITH_TAC]) in
  let VSIA_SEP = prove
   (`!l (V:B->bool) W.
       valuation_subring l V /\ valuation_subring l W /\
       ~(V SUBSET W) /\ ~(W SUBSET V)
       ==> ?u. u IN ring_carrier l /\
               u IN {x | x IN V /\ (x = ring_0 l \/ ~(ring_inv l x IN V))} /\
               ~(u IN W)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)
                       (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN `field (l:B ring) /\ (V:B->bool) subring_of l /\
                  (W:B->bool) subring_of l`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `valuation_subring l (V:B->bool)` THEN
      UNDISCH_TAC `valuation_subring l (W:B->bool)` THEN
      SIMP_TAC[valuation_subring];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(V:B->bool) SUBSET ring_carrier l /\ (W:B->bool) SUBSET ring_carrier l /\
      ring_0 l IN V /\ ring_0 l IN W`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_0] THEN ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l /\
      ~(x = ring_0 l) /\ ~(y = ring_0 l)`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `V:B->bool`;
                   `{x | x IN V /\ (x = ring_0 l \/ ~(ring_inv l x IN V))}
                    :B->bool`;
                   `y:B`; `y:B`] VSIA_UNITS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    EXISTS_TAC `ring_mul l x (ring_inv l y):B` THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_UNIT];
      MP_TAC(ISPECL [`l:B ring`; `V:B->bool`; `ring_inv l y:B`; `x:B`]
        VSIA_NUC) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      DISCH_TAC THEN
      SUBGOAL_THEN `ring_mul l (ring_mul l x (ring_inv l y)) y IN (W:B->bool)`
      MP_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul l (ring_mul l x (ring_inv l y)) y = x:B`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_UNIT; FIELD_MUL_LINV;
                     RING_MUL_RID];
        ASM_REWRITE_TAC[]]]) in
  let VSIA_FAMCL = prove
   (`!l (w:I->B->bool) M s.
       (!k. k IN s ==> valuation_subring l (w k)) /\
       (!k. k IN s
            ==> M k = {x | x IN w k /\ (x = ring_0 l \/ ~(ring_inv l x IN w
                k))})
       ==> (!k. k IN s ==> (w k) subring_of l) /\
           (!k. k IN s ==> ring_0 l IN M k) /\
           (!k x. k IN s /\ x IN M k ==> x IN w k) /\
           (!k x y. k IN s /\ x IN M k /\ y IN M k ==> ring_add l x y IN M k) /\
           (!k x y. k IN s /\ x IN M k /\ y IN M k ==> ring_sub l x y IN M k) /\
           (!k x y. k IN s /\ x IN M k /\ y IN w k ==> ring_mul l x y IN M k) /\
           (!k x y. k IN s /\ x IN M k /\ y IN w k ==> ring_mul l y x IN M k)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "VS") (LABEL_TAC "ME")) THEN
    SUBGOAL_THEN
     `!k x y. k IN s
              ==> ((w:I->B->bool) k) subring_of l /\ ring_0 l IN M k /\
                  (x IN M k ==> x IN w k) /\
                  (x IN M k /\ y IN M k
                   ==> ring_add l x y IN M k /\ ring_sub l x y IN M k) /\
                  (x IN M k /\ y IN w k
                   ==> ring_mul l x y IN M k /\ ring_mul l y x IN M k)`
    MP_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `valuation_subring l ((w:I->B->bool) k)` ASSUME_TAC THENL
       [USE_THEN "VS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(M:I->B->bool) k =
        {x | x IN w k /\ (x = ring_0 l \/ ~(ring_inv l x IN w k))}`
      SUBST1_TAC THENL
       [USE_THEN "ME" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `((w:I->B->bool) k) subring_of l` ASSUME_TAC THENL
       [UNDISCH_TAC `valuation_subring l ((w:I->B->bool) k)` THEN
        SIMP_TAC[valuation_subring];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC IN_SUBRING_0 THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `(w:I->B->bool) k`; `x:B`; `y:B`] VSIA_NUC)
          THEN
      ASM_REWRITE_TAC[] THEN SMT_TAC[];
      MESON_TAC[]]) in
  let VSIA_GTWO = prove
   (`!l (w:I->B->bool) M s i j u h.
       (!k. k IN s ==> valuation_subring l (w k)) /\
       (!k. k IN s
            ==> M k =
                {x | x IN w k /\ (x = ring_0 l \/ ~(ring_inv l x IN w k))}) /\
       i IN s /\ j IN s /\ u IN M i /\ ~(u IN w j) /\
       u IN ring_carrier l /\ h IN ring_carrier l /\
       (!k. k IN s
            ==> (u IN w k ==> h IN w k) /\
                (u IN M k ==> ring_sub l h (ring_1 l) IN M k) /\
                (~(u IN w k) ==> h IN M k /\ ring_mul l u h IN M k))
       ==> (!k. k IN s ==> ring_mul l (ring_sub l (ring_1 l) u) h IN w k) /\
           ring_sub l (ring_mul l (ring_sub l (ring_1 l) u) h) (ring_1 l)
           IN M i /\
           ring_mul l (ring_sub l (ring_1 l) u) h IN M j`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "HF"))))))))) THEN
    MP_TAC(ISPECL [`l:B ring`; `w:I->B->bool`; `M:I->B->bool`; `s:I->bool`]
      VSIA_FAMCL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SR") (CONJUNCTS_THEN2 (LABEL_TAC
        "Z0")
      (CONJUNCTS_THEN2 (LABEL_TAC "MW") (CONJUNCTS_THEN2 (LABEL_TAC "MA")
      (CONJUNCTS_THEN2 (LABEL_TAC "MS") (CONJUNCTS_THEN2 (LABEL_TAC "MM")
      (LABEL_TAC "MM2"))))))) THEN
    SUBGOAL_THEN
     `ring_mul l (ring_sub l (ring_1 l) u) h = ring_sub l h (ring_mul l u h):B`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(u:B) IN ring_carrier l` THEN
      UNDISCH_TAC `(h:B) IN ring_carrier l` THEN CONV_TAC RING_RULE;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `k:I` THEN DISCH_TAC THEN
      ASM_CASES_TAC `u IN (w:I->B->bool) k` THENL
       [SUBGOAL_THEN `((w:I->B->bool) k) subring_of l` ASSUME_TAC THENL
         [USE_THEN "SR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `h IN (w:I->B->bool) k` ASSUME_TAC THENL
         [USE_THEN "HF" (fun hf -> MATCH_MP_TAC(CONJUNCT1(MP (SPEC `k:I` hf)
            (ASSUME `(k:I) IN s`)))) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
        USE_THEN "HF" (fun hf -> STRIP_ASSUME_TAC(MP (CONJUNCT2(CONJUNCT2
          (MP (SPEC `k:I` hf) (ASSUME `(k:I) IN s`))))
          (ASSUME `~(u IN (w:I->B->bool) k)`))) THEN
        USE_THEN "MW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "MS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN
       `ring_sub l (ring_sub l h (ring_mul l u h)) (ring_1 l) =
        ring_sub l (ring_sub l h (ring_1 l)) (ring_mul l u h):B`
      SUBST1_TAC THENL
       [UNDISCH_TAC `(u:B) IN ring_carrier l` THEN
        UNDISCH_TAC `(h:B) IN ring_carrier l` THEN CONV_TAC RING_RULE;
        ALL_TAC] THEN
      SUBGOAL_THEN `u IN (w:I->B->bool) i` ASSUME_TAC THENL
       [USE_THEN "MW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "HF" (fun hf ->
        let th = MP (SPEC `i:I` hf) (ASSUME `(i:I) IN s`) in
        ASSUME_TAC(MP (CONJUNCT1 th) (ASSUME `u IN (w:I->B->bool) i`)) THEN
        ASSUME_TAC(MP (CONJUNCT1(CONJUNCT2 th))
                      (ASSUME `u IN (M:I->B->bool) i`))) THEN
      USE_THEN "MS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "MM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "HF" (fun hf -> STRIP_ASSUME_TAC(MP (CONJUNCT2(CONJUNCT2
        (MP (SPEC `j:I` hf) (ASSUME `(j:I) IN s`))))
        (ASSUME `~(u IN (w:I->B->bool) j)`))) THEN
      USE_THEN "MS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let VSIA_GFAC = prove
   (`!l (w:I->B->bool) M s i j.
       FINITE s /\
       (!k. k IN s ==> valuation_subring l (w k)) /\
       (!i j. i IN s /\ j IN s /\ w i SUBSET w j ==> i = j) /\
       (!k. k IN s
            ==> M k =
                {x | x IN w k /\ (x = ring_0 l \/ ~(ring_inv l x IN w k))}) /\
       i IN s /\ j IN s /\ ~(j = i)
       ==> ?g. (!k. k IN s ==> g IN w k) /\
               ring_sub l g (ring_1 l) IN M i /\ g IN M j`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "VS")
      (CONJUNCTS_THEN2 (LABEL_TAC "PI") (CONJUNCTS_THEN2 (LABEL_TAC "ME")
       STRIP_ASSUME_TAC)))) THEN
    MP_TAC(ISPECL [`l:B ring`; `(w:I->B->bool) i`; `(w:I->B->bool) j`]
      VSIA_SEP) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "VS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "VS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN UNDISCH_TAC `~(j:I = i)` THEN REWRITE_TAC[] THEN
        CONV_TAC SYM_CONV THEN USE_THEN "PI" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN UNDISCH_TAC `~(j:I = i)` THEN REWRITE_TAC[] THEN
        USE_THEN "PI" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `u IN (M:I->B->bool) i` ASSUME_TAC THENL
     [USE_THEN "ME" (fun me ->
        REWRITE_TAC[MP (SPEC `i:I` me) (ASSUME `(i:I) IN s`)]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `w:I->B->bool`; `M:I->B->bool`; `s:I->bool`;
                   `u:B`] VSIA_EXPONENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "EX"))) THEN
    EXISTS_TAC
     `ring_mul l (ring_sub l (ring_1 l) u)
        (ring_inv l (ring_add l (ring_sub l (ring_1 l) u) (ring_pow l u m))):B`
    THEN MATCH_MP_TAC VSIA_GTWO THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN
      SIMP_TAC[RING_ADD; RING_SUB; RING_1; RING_POW;
               ASSUME `(u:B) IN ring_carrier l`];
      ALL_TAC] THEN
    X_GEN_TAC `k:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `(w:I->B->bool) k`; `(M:I->B->bool) k`;
                   `u:B`; `m:num`] VSIA_QFRAC) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "VS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "ME" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        STRIP_TAC THEN USE_THEN "EX" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      SMT_TAC[]]) in
  let VSIA_IDEMP = prove
   (`!l (w:I->B->bool) M s i.
       FINITE s /\
       (!k. k IN s ==> valuation_subring l (w k)) /\
       (!i j. i IN s /\ j IN s /\ w i SUBSET w j ==> i = j) /\
       (!k. k IN s
            ==> M k =
                {x | x IN w k /\ (x = ring_0 l \/ ~(ring_inv l x IN w k))}) /\
       i IN s
       ==> ?e. (!k. k IN s ==> e IN w k) /\
               ring_sub l e (ring_1 l) IN M i /\
               (!j. j IN s /\ ~(j = i) ==> e IN M j)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       ASSUME_TAC)))) THEN
    MP_TAC(ISPECL [`l:B ring`; `w:I->B->bool`; `M:I->B->bool`; `s:I->bool`]
      VSIA_FAMCL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SR") (CONJUNCTS_THEN2 (LABEL_TAC
        "Z0")
      (CONJUNCTS_THEN2 (LABEL_TAC "MW") (CONJUNCTS_THEN2 (LABEL_TAC "MA")
      (CONJUNCTS_THEN2 (LABEL_TAC "MS") (CONJUNCTS_THEN2 (LABEL_TAC "MM")
      (LABEL_TAC "MM2"))))))) THEN
    SUBGOAL_THEN
     `!k x. k IN s /\ x IN (w:I->B->bool) k ==> x IN ring_carrier l`
    (LABEL_TAC "WC") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "SR" (fun sr -> MP_TAC(MP (SPEC `k:I` sr)
        (ASSUME `(k:I) IN s`))) THEN
      REWRITE_TAC[subring_of] THEN
      UNDISCH_TAC `(x:B) IN (w:I->B->bool) k` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!J. FINITE J
          ==> J SUBSET (s DELETE i)
              ==> ?e. (!k. k IN s ==> e IN (w:I->B->bool) k) /\
                      ring_sub l e (ring_1 l) IN M i /\
                      (!j. j IN J ==> e IN M j)`
    (MP_TAC o SPEC `s DELETE (i:I)`) THENL
     [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
       [DISCH_TAC THEN EXISTS_TAC `ring_1 l:B` THEN REWRITE_TAC[NOT_IN_EMPTY]
           THEN
        CONJ_TAC THENL
         [X_GEN_TAC `k:I` THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_1 THEN
          USE_THEN "SR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          SIMP_TAC[RING_SUB_REFL; RING_1] THEN USE_THEN "Z0" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        MAP_EVERY X_GEN_TAC [`j:I`; `J:I->bool`] THEN
        REWRITE_TAC[INSERT_SUBSET; IN_DELETE] THEN
        DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
        DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `e:B` (CONJUNCTS_THEN2 (LABEL_TAC "EW")
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "EJ")))) THEN
        MP_TAC(ISPECL [`l:B ring`; `w:I->B->bool`; `M:I->B->bool`; `s:I->bool`;
                       `i:I`; `j:I`] VSIA_GFAC) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `g:B`
          (CONJUNCTS_THEN2 (LABEL_TAC "GW") STRIP_ASSUME_TAC)) THEN
        SUBGOAL_THEN `(e:B) IN ring_carrier l /\ (g:B) IN ring_carrier l`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN USE_THEN "WC" MATCH_MP_TAC THEN EXISTS_TAC `i:I` THEN
          ASM_REWRITE_TAC[] THENL
           [USE_THEN "EW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            USE_THEN "GW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
          ALL_TAC] THEN
        EXISTS_TAC `ring_mul l e g:B` THEN REPEAT CONJ_TAC THENL
         [X_GEN_TAC `k:I` THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
          REPEAT CONJ_TAC THENL
           [USE_THEN "SR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            USE_THEN "EW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            USE_THEN "GW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
          SUBGOAL_THEN
           `ring_sub l (ring_mul l e g) (ring_1 l) =
            ring_add l (ring_mul l e (ring_sub l g (ring_1 l)))
                       (ring_sub l e (ring_1 l)):B`
          SUBST1_TAC THENL
           [UNDISCH_TAC `(e:B) IN ring_carrier l` THEN
            UNDISCH_TAC `(g:B) IN ring_carrier l` THEN CONV_TAC RING_RULE;
            ALL_TAC] THEN
          USE_THEN "MA" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "MM2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "EW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `j':I` THEN
          DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
           [USE_THEN "MM2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
            USE_THEN "EW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            SUBGOAL_THEN `(j':I) IN s` ASSUME_TAC THENL
             [UNDISCH_TAC `(j':I) IN J` THEN
              UNDISCH_TAC `(J:I->bool) SUBSET s DELETE i` THEN SET_TAC[];
              ALL_TAC] THEN
            USE_THEN "MM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
            CONJ_TAC THENL
             [USE_THEN "EJ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
              USE_THEN "GW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]]];
      REWRITE_TAC[SUBSET_REFL] THEN ASM_REWRITE_TAC[FINITE_DELETE] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:B` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ED")))) THEN
      EXISTS_TAC `e:B` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `j:I` THEN STRIP_TAC THEN
      USE_THEN "ED" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_DELETE]]) in
  let VSIA_DID = prove
   (`!l a h y:B.
       field l /\ a IN ring_carrier l /\ h IN ring_carrier l /\
       y IN ring_carrier l /\ ~(y = ring_0 l)
       ==> ring_sub l (ring_mul l (ring_mul l a h) (ring_inv l y)) a =
           ring_mul l (ring_mul l a (ring_inv l y)) (ring_sub l h y)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `y:B`] FIELD_MUL_RINV) THEN
    MP_TAC(ISPECL [`l:B ring`; `y:B`] RING_INV) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_inv l y:B`,`z:B`) THEN GEN_TAC THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul l (ring_mul l a z) (ring_sub l h y) =
      ring_sub l (ring_mul l (ring_mul l a h) z)
                 (ring_mul l a (ring_mul l y z)):B`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(a:B) IN ring_carrier l`; `(h:B) IN ring_carrier l`;
        `(y:B) IN ring_carrier l`; `(z:B) IN ring_carrier l`] THEN
      CONV_TAC RING_RULE;
      ASM_SIMP_TAC[RING_MUL_RID]]) in
  let VSIA_DENSE = prove
   (`!l (w:I->B->bool) M s i a.
       FINITE s /\
       (!k. k IN s ==> valuation_subring l (w k)) /\
       (!i j. i IN s /\ j IN s /\ w i SUBSET w j ==> i = j) /\
       (!k. k IN s
            ==> M k =
                {x | x IN w k /\ (x = ring_0 l \/ ~(ring_inv l x IN w k))}) /\
       i IN s /\ a IN w i
       ==> ?b. (!k. k IN s ==> b IN w k) /\ ring_sub l b a IN M i`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "VS")
      (CONJUNCTS_THEN2 (LABEL_TAC "PI") (CONJUNCTS_THEN2 (LABEL_TAC "ME")
       STRIP_ASSUME_TAC)))) THEN
    MP_TAC(ISPECL [`l:B ring`; `w:I->B->bool`; `M:I->B->bool`; `s:I->bool`]
      VSIA_FAMCL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SR") (CONJUNCTS_THEN2 (LABEL_TAC
        "Z0")
      (CONJUNCTS_THEN2 (LABEL_TAC "MW") (CONJUNCTS_THEN2 (LABEL_TAC "MA")
      (CONJUNCTS_THEN2 (LABEL_TAC "MS") (CONJUNCTS_THEN2 (LABEL_TAC "MM")
      (LABEL_TAC "MM2"))))))) THEN
    SUBGOAL_THEN
     `!k x. k IN s /\ x IN (w:I->B->bool) k ==> x IN ring_carrier l`
    (LABEL_TAC "WC") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "SR" (fun sr -> MP_TAC(MP (SPEC `k:I` sr)
        (ASSUME `(k:I) IN s`))) THEN
      REWRITE_TAC[subring_of] THEN
      UNDISCH_TAC `(x:B) IN (w:I->B->bool) k` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
     [USE_THEN "VS" (fun vs -> MP_TAC(MP (SPEC `i:I` vs)
        (ASSUME `(i:I) IN s`))) THEN
      SIMP_TAC[valuation_subring];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier l` ASSUME_TAC THENL
     [USE_THEN "WC" MATCH_MP_TAC THEN EXISTS_TAC `i:I` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k x y. k IN s
              ==> ~(ring_1 l IN (M:I->B->bool) k) /\
                  (x IN w k /\ ~(x IN M k)
                   ==> ~(x = ring_0 l) /\ ring_inv l x IN w k /\
                       ~(ring_inv l x IN M k)) /\
                  (x IN w k /\ y IN w k /\ ring_sub l x y IN M k /\
                   ~(y IN M k)
                   ==> ~(x IN M k))`
    (LABEL_TAC "UK") THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `(w:I->B->bool) k`; `(M:I->B->bool) k`;
                     `x:B`; `y:B`] VSIA_UNITS) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "VS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "ME" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?h. h IN ring_carrier l /\ ~(h IN (M:I->B->bool) i) /\
          !k. k IN s ==> h IN (w:I->B->bool) k /\ ring_mul l a h IN w k`
    (X_CHOOSE_THEN `h:B` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "HW")))) THENL
     [MP_TAC(ISPECL [`l:B ring`; `w:I->B->bool`; `M:I->B->bool`; `s:I->bool`;
                     `a:B`] VSIA_EXPONENT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:num`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "EX"))) THEN
      SUBGOAL_THEN
       `!k. k IN s
            ==> ~(ring_add l (ring_sub l (ring_1 l) a) (ring_pow l a m) = ring_0
              l) /\
                (a IN (w:I->B->bool) k
                 ==> ring_inv l (ring_add l (ring_sub l (ring_1 l) a) (ring_pow
                     l
                   a m)) IN w k /\
                     ~(ring_inv l (ring_add l (ring_sub l (ring_1 l) a)
                         (ring_pow
                       l a m))
                       IN (M:I->B->bool) k)) /\
                (a IN M k
                 ==> ring_sub l (ring_inv l (ring_add l (ring_sub l (ring_1 l)
                     a)
                   (ring_pow l a m))) (ring_1 l) IN M k) /\
                (~(a IN w k)
                 ==> ring_inv l (ring_add l (ring_sub l (ring_1 l) a) (ring_pow
                     l
                   a m)) IN M k /\
                     ring_mul l a (ring_inv l (ring_add l (ring_sub l (ring_1 l)
                       a) (ring_pow l a m))) IN M k)`
      (LABEL_TAC "QK") THENL
       [X_GEN_TAC `k:I` THEN DISCH_TAC THEN MATCH_MP_TAC VSIA_QFRAC THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "VS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "ME" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[];
          STRIP_TAC THEN USE_THEN "EX" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      EXISTS_TAC `ring_inv l (ring_add l (ring_sub l (ring_1 l) a) (ring_pow l a
        m)):B` THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_INV THEN
        SIMP_TAC[RING_ADD; RING_SUB; RING_1; RING_POW;
                 ASSUME `(a:B) IN ring_carrier l`];
        USE_THEN "QK" (fun qk -> MP_TAC(CONJUNCT1(CONJUNCT2
          (MP (SPEC `i:I` qk) (ASSUME `(i:I) IN s`))))) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        X_GEN_TAC `k:I` THEN DISCH_TAC THEN
        USE_THEN "QK" (fun qk -> MP_TAC(MP (SPEC `k:I` qk)
          (ASSUME `(k:I) IN s`))) THEN
        ASM_CASES_TAC `(a:B) IN (w:I->B->bool) k` THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
         [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "SR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          CONJ_TAC THEN USE_THEN "MW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `w:I->B->bool`; `M:I->B->bool`; `s:I->bool`;
                   `i:I`] VSIA_IDEMP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:B` (CONJUNCTS_THEN2 (LABEL_TAC "EW")
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "EJ")))) THEN
    SUBGOAL_THEN `(e:B) IN ring_carrier l` ASSUME_TAC THENL
     [USE_THEN "WC" MATCH_MP_TAC THEN EXISTS_TAC `i:I` THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "EW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. k IN s
          ==> ring_add l (ring_mul l h e) (ring_sub l (ring_1 l) e) IN
            (w:I->B->bool) k /\ ~(ring_add l (ring_mul l h e) (ring_sub l
                (ring_1
              l) e) IN M k)`
    (LABEL_TAC "YU") THENL
     [X_GEN_TAC `k:I` THEN DISCH_TAC THEN
      SUBGOAL_THEN `((w:I->B->bool) k) subring_of l` ASSUME_TAC THENL
       [USE_THEN "SR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(h:B) IN (w:I->B->bool) k /\ (e:B) IN w k`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "HW" (fun hw -> REWRITE_TAC[MP (SPEC `k:I` hw)
            (ASSUME `(k:I) IN s`)]);
          USE_THEN "EW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_add l (ring_mul l h e) (ring_sub l (ring_1 l) e) IN
        (w:I->B->bool) k` ASSUME_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC IN_SUBRING_1 THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `(k:I) = i` THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
        USE_THEN "UK" (fun uk -> MATCH_MP_TAC(CONJUNCT2(CONJUNCT2
          (MP (SPECL [`i:I`; `ring_add l (ring_mul l h e) (ring_sub l (ring_1 l)
            e):B`; `h:B`] uk) (ASSUME `(i:I) IN s`))))) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `ring_sub l (ring_add l (ring_mul l h e) (ring_sub l (ring_1 l) e)) h =
          ring_mul l (ring_sub l e (ring_1 l)) (ring_sub l h (ring_1 l)):B`
        SUBST1_TAC THENL
         [MAP_EVERY UNDISCH_TAC
           [`(h:B) IN ring_carrier l`; `(e:B) IN ring_carrier l`] THEN
          CONV_TAC RING_RULE;
          ALL_TAC] THEN
        USE_THEN "MM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_SUBRING_1 THEN ASM_REWRITE_TAC[];
        USE_THEN "UK" (fun uk -> MATCH_MP_TAC(CONJUNCT2(CONJUNCT2
          (MP (SPECL [`k:I`; `ring_add l (ring_mul l h e) (ring_sub l (ring_1 l)
            e):B`; `ring_1 l:B`] uk)
              (ASSUME `(k:I) IN s`))))) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `ring_1 l IN (w:I->B->bool) k` ASSUME_TAC THENL
         [MATCH_MP_TAC IN_SUBRING_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        USE_THEN "UK" (fun uk -> ASSUME_TAC(CONJUNCT1
          (MP (SPECL [`k:I`; `ring_add l (ring_mul l h e) (ring_sub l (ring_1 l)
            e):B`; `ring_1 l:B`] uk)
              (ASSUME `(k:I) IN s`)))) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `ring_sub l (ring_add l (ring_mul l h e) (ring_sub l (ring_1 l) e))
           (ring_1 l) =
          ring_mul l e (ring_sub l h (ring_1 l)):B`
        SUBST1_TAC THENL
         [MAP_EVERY UNDISCH_TAC
           [`(h:B) IN ring_carrier l`; `(e:B) IN ring_carrier l`] THEN
          CONV_TAC RING_RULE;
          ALL_TAC] THEN
        USE_THEN "MM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [USE_THEN "EJ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. k IN s
          ==> ~(ring_add l (ring_mul l h e) (ring_sub l (ring_1 l) e) = ring_0
              l)
            /\ ring_inv l (ring_add l (ring_mul l h e) (ring_sub l (ring_1 l)
                e))
              IN (w:I->B->bool) k`
    (LABEL_TAC "YI") THENL
     [X_GEN_TAC `k:I` THEN DISCH_TAC THEN
      USE_THEN "UK" (fun uk -> MP_TAC(CONJUNCT1(CONJUNCT2
        (MP (SPECL [`k:I`; `ring_add l (ring_mul l h e) (ring_sub l (ring_1 l)
          e):B`; `ring_add l (ring_mul l h e) (ring_sub l (ring_1 l) e):B`] uk)
            (ASSUME `(k:I) IN s`))))) THEN
      USE_THEN "YU" (fun yu -> REWRITE_TAC[MP (SPEC `k:I` yu)
        (ASSUME `(k:I) IN s`)]) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_add l (ring_mul l h e) (ring_sub l (ring_1 l) e) = ring_0 l) /\
       ring_add l (ring_mul l h e) (ring_sub l (ring_1 l) e) IN ring_carrier l
           /\
      ring_inv l (ring_add l (ring_mul l h e) (ring_sub l (ring_1 l) e)) IN
        (w:I->B->bool) i /\ h IN w i /\ e IN w i /\
      ring_mul l a h IN w i /\ ((w:I->B->bool) i) subring_of l`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "YI" (fun yi -> REWRITE_TAC[MP (SPEC `i:I` yi)
        (ASSUME `(i:I) IN s`)]) THEN
      USE_THEN "HW" (fun hw -> REWRITE_TAC[MP (SPEC `i:I` hw)
        (ASSUME `(i:I) IN s`)]) THEN
      CONJ_TAC THENL
       [USE_THEN "WC" MATCH_MP_TAC THEN EXISTS_TAC `i:I` THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "YU" (fun yu -> REWRITE_TAC[MP (SPEC `i:I` yu)
          (ASSUME `(i:I) IN s`)]);
        CONJ_TAC THENL
         [USE_THEN "EW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "SR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul l (ring_mul l a h) (ring_inv l (ring_add l (ring_mul l
        h
      e) (ring_sub l (ring_1 l) e))):B` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `k:I` THEN DISCH_TAC THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC THENL
       [USE_THEN "SR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "HW" (fun hw -> REWRITE_TAC[MP (SPEC `k:I` hw)
          (ASSUME `(k:I) IN s`)]);
        USE_THEN "YI" (fun yi -> REWRITE_TAC[MP (SPEC `k:I` yi)
          (ASSUME `(k:I) IN s`)])];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `a:B`; `h:B`; `ring_add l (ring_mul l h e)
      (ring_sub l (ring_1 l) e):B`] VSIA_DID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "MM2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_sub l h (ring_add l (ring_mul l h e) (ring_sub l (ring_1 l) e)) =
        ring_mul l (ring_sub l e (ring_1 l)) (ring_sub l (ring_1 l) h):B`
      SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(h:B) IN ring_carrier l`; `(e:B) IN ring_carrier l`] THEN
        CONV_TAC RING_RULE;
        ALL_TAC] THEN
      USE_THEN "MM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_1 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]]) in
  prove
   (`!l (w:I->B->bool) s a.
        field l /\ FINITE s /\
        (!i. i IN s ==> valuation_subring l (w i)) /\
        (!i j. i IN s /\ j IN s /\ w i SUBSET w j ==> i = j) /\
        (!i. i IN s ==> a i IN w i)
        ==> ?z. z IN ring_carrier l /\
                !i. i IN s
                    ==> z IN w i /\
                        ~(ring_unit (subring_generated l (w i))
                                    (ring_sub l z (a i)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "VS") (CONJUNCTS_THEN2 (LABEL_TAC "PI")
       (LABEL_TAC "AW"))))) THEN
    SUBGOAL_THEN
     `?M:I->B->bool.
        !k. k IN s
            ==> M k =
                {x | x IN w k /\ (x = ring_0 l \/ ~(ring_inv l x IN w k))}`
    (X_CHOOSE_THEN `M:I->B->bool` (LABEL_TAC "ME")) THENL
     [EXISTS_TAC
       `\k. {x | x IN (w:I->B->bool) k /\
                 (x = ring_0 l \/ ~(ring_inv l x IN w k))}` THEN
      BETA_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `w:I->B->bool`; `M:I->B->bool`; `s:I->bool`]
      VSIA_FAMCL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SR") (CONJUNCTS_THEN2 (LABEL_TAC
        "Z0")
      (CONJUNCTS_THEN2 (LABEL_TAC "MW") (CONJUNCTS_THEN2 (LABEL_TAC "MA")
      (CONJUNCTS_THEN2 (LABEL_TAC "MS") (CONJUNCTS_THEN2 (LABEL_TAC "MM")
      (LABEL_TAC "MM2"))))))) THEN
    SUBGOAL_THEN
     `!k x. k IN s /\ x IN (w:I->B->bool) k ==> x IN ring_carrier l`
    (LABEL_TAC "WC") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "SR" (fun sr -> MP_TAC(MP (SPEC `k:I` sr)
        (ASSUME `(k:I) IN s`))) THEN
      REWRITE_TAC[subring_of] THEN
      UNDISCH_TAC `(x:B) IN (w:I->B->bool) k` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i IN s ==> (a:I->B) i IN ring_carrier l`
    (LABEL_TAC "AC") THENL
     [X_GEN_TAC `i:I` THEN DISCH_TAC THEN USE_THEN "WC" MATCH_MP_TAC THEN
      EXISTS_TAC `i:I` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "AW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!J. FINITE J
          ==> J SUBSET s
              ==> ?z. z IN ring_carrier l /\
                      (!k. k IN s ==> z IN (w:I->B->bool) k) /\
                      !i. i IN J ==> ring_sub l z ((a:I->B) i) IN M i`
    (MP_TAC o SPEC `s:I->bool`) THENL
     [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
       [DISCH_TAC THEN EXISTS_TAC `ring_0 l:B` THEN
        REWRITE_TAC[NOT_IN_EMPTY; RING_0] THEN
        X_GEN_TAC `k:I` THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_0 THEN
        USE_THEN "SR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`j:I`; `J:I->bool`] THEN
        REWRITE_TAC[INSERT_SUBSET] THEN
        DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
        DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 (LABEL_TAC "ZW") (LABEL_TAC "ZJ")))) THEN
        MP_TAC(ISPECL [`l:B ring`; `w:I->B->bool`; `M:I->B->bool`; `s:I->bool`;
                       `j:I`; `(a:I->B) j`] VSIA_DENSE) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN USE_THEN "AW" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `b:B`
          (CONJUNCTS_THEN2 (LABEL_TAC "BW") ASSUME_TAC)) THEN
        MP_TAC(ISPECL [`l:B ring`; `w:I->B->bool`; `M:I->B->bool`; `s:I->bool`;
                       `j:I`] VSIA_IDEMP) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `e:B` (CONJUNCTS_THEN2 (LABEL_TAC "EW")
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "EJ")))) THEN
        SUBGOAL_THEN `(b:B) IN ring_carrier l /\ (e:B) IN ring_carrier l`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN USE_THEN "WC" MATCH_MP_TAC THEN EXISTS_TAC `j:I` THEN
          ASM_REWRITE_TAC[] THENL
           [USE_THEN "BW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            USE_THEN "EW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
          ALL_TAC] THEN
        EXISTS_TAC `ring_add l z (ring_mul l e (ring_sub l b z)):B` THEN
        REPEAT CONJ_TAC THENL
         [SIMP_TAC[RING_ADD; RING_MUL; RING_SUB;
                   ASSUME `(z:B) IN ring_carrier l`;
                   ASSUME `(b:B) IN ring_carrier l`;
                   ASSUME `(e:B) IN ring_carrier l`];
          X_GEN_TAC `k:I` THEN DISCH_TAC THEN
          SUBGOAL_THEN `((w:I->B->bool) k) subring_of l` ASSUME_TAC THENL
           [USE_THEN "SR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL
           [USE_THEN "ZW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
            CONJ_TAC THENL
             [USE_THEN "EW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
              MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
              CONJ_TAC THENL
               [USE_THEN "BW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
                USE_THEN "ZW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]];
          REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `i:I` THEN
          DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
           [SUBGOAL_THEN `(a:I->B) j IN ring_carrier l` ASSUME_TAC THENL
             [USE_THEN "AC" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
            SUBGOAL_THEN
             `ring_sub l (ring_add l z (ring_mul l e (ring_sub l b z)))
                         ((a:I->B) j) =
              ring_add l (ring_mul l (ring_sub l e (ring_1 l)) (ring_sub l b z))
                         (ring_sub l b (a j))`
            SUBST1_TAC THENL
             [MAP_EVERY UNDISCH_TAC
               [`(z:B) IN ring_carrier l`; `(b:B) IN ring_carrier l`;
                `(e:B) IN ring_carrier l`; `(a:I->B) j IN ring_carrier l`] THEN
              CONV_TAC RING_RULE;
              ALL_TAC] THEN
            USE_THEN "MA" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
            USE_THEN "MM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `((w:I->B->bool) j) subring_of l` ASSUME_TAC THENL
             [USE_THEN "SR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
            MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
            CONJ_TAC THENL
             [USE_THEN "BW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
              USE_THEN "ZW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
            SUBGOAL_THEN `(i:I) IN s /\ ~(i = j)` STRIP_ASSUME_TAC THENL
             [UNDISCH_TAC `(i:I) IN J` THEN UNDISCH_TAC `~((j:I) IN J)` THEN
              UNDISCH_TAC `(J:I->bool) SUBSET s` THEN SET_TAC[];
              ALL_TAC] THEN
            SUBGOAL_THEN `(a:I->B) i IN ring_carrier l` ASSUME_TAC THENL
             [USE_THEN "AC" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
            SUBGOAL_THEN
             `ring_sub l (ring_add l z (ring_mul l e (ring_sub l b z)))
                         ((a:I->B) i) =
              ring_add l (ring_sub l z (a i)) (ring_mul l e (ring_sub l b z))`
            SUBST1_TAC THENL
             [MAP_EVERY UNDISCH_TAC
               [`(z:B) IN ring_carrier l`; `(b:B) IN ring_carrier l`;
                `(e:B) IN ring_carrier l`; `(a:I->B) i IN ring_carrier l`] THEN
              CONV_TAC RING_RULE;
              ALL_TAC] THEN
            USE_THEN "MA" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
            CONJ_TAC THENL
             [USE_THEN "ZJ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
              ALL_TAC] THEN
            USE_THEN "MM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
            CONJ_TAC THENL
             [USE_THEN "EJ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
              ALL_TAC] THEN
            SUBGOAL_THEN `((w:I->B->bool) i) subring_of l` ASSUME_TAC THENL
             [USE_THEN "SR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
            MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
            CONJ_TAC THENL
             [USE_THEN "BW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
              USE_THEN "ZW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]]];
      ASM_REWRITE_TAC[SUBSET_REFL] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "ZA") (LABEL_TAC "ZS")))) THEN
      EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(z:B) IN (w:I->B->bool) i /\ (a:I->B) i IN w i /\
                    ((w:I->B->bool) i) subring_of l`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "ZA" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "AW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "SR" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `(w:I->B->bool) i`;
                     `ring_sub l z ((a:I->B) i)`] RING_UNIT_SUBRING_OF_FIELD)
                         THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "ZS" (fun zs -> MP_TAC(MP (SPEC `i:I` zs)
        (ASSUME `(i:I) IN s`))) THEN
      USE_THEN "ME" (fun me -> REWRITE_TAC[MP (SPEC `i:I` me)
        (ASSUME `(i:I) IN s`)]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC TAUT]);;

let CURVE_APPROX_INT_BOUND = prove
 (`!(s:A->bool) (f:A->int).
        FINITE s ==> ?N:num. !x. x IN s ==> f x <= &N`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `IMAGE (\x:A. num_of_int(abs(f x:int))) s` num_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN EXISTS_TAC `a:num` THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC);;

let CURVE_APPROX_NEAR_ADD = prove
 (`!k l (h:A->B) w (N:int) x y.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ y IN ring_carrier l /\
        (x = ring_0 l \/ N <= curve_ord l w x) /\
        (y = ring_0 l \/ N <= curve_ord l w y)
        ==> ring_add l x y = ring_0 l \/
            N <= curve_ord l w (ring_add l x y)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `x:B = ring_0 l` THEN ASM_REWRITE_TAC[] THENL
   [SIMP_TAC[RING_ADD_LZERO]; ALL_TAC] THEN
  ASM_CASES_TAC `y:B = ring_0 l` THEN ASM_REWRITE_TAC[] THENL
   [SIMP_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `ring_add l x y:B = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `x:B`; `y:B`] CURVE_ORD_ADD) THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let CURVE_APPROX_NEAR_NEG = prove
 (`!k l (h:A->B) w (N:int) x.
        curve_place (k,l) h w /\ x IN ring_carrier l /\
        (x = ring_0 l \/ N <= curve_ord l w x)
        ==> ring_neg l x = ring_0 l \/
            N <= curve_ord l w (ring_neg l x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_ORD_NEG) THEN
  ASM_SIMP_TAC[]);;

let CURVE_APPROX_NEAR_SUB = prove
 (`!k l (h:A->B) w (N:int) x y.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ y IN ring_carrier l /\
        (x = ring_0 l \/ N <= curve_ord l w x) /\
        (y = ring_0 l \/ N <= curve_ord l w y)
        ==> ring_sub l x y = ring_0 l \/
            N <= curve_ord l w (ring_sub l x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[ring_sub] THEN MATCH_MP_TAC CURVE_APPROX_NEAR_ADD THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[RING_NEG] THEN MATCH_MP_TAC CURVE_APPROX_NEAR_NEG THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]);;

let CURVE_APPROX_NEAR_MUL = prove
 (`!k l (h:A->B) w (M:int) (N:int) x y.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ y IN ring_carrier l /\
        (x = ring_0 l \/ M <= curve_ord l w x) /\
        (y = ring_0 l \/ N <= curve_ord l w y)
        ==> ring_mul l x y = ring_0 l \/
            M + N <= curve_ord l w (ring_mul l x y)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `x:B = ring_0 l` THEN ASM_REWRITE_TAC[] THENL
   [SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
  ASM_CASES_TAC `y:B = ring_0 l` THEN ASM_REWRITE_TAC[] THENL
   [SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
  STRIP_TAC THEN DISJ2_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `x:B`; `y:B`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let CURVE_APPROX_NEAR_POW = prove
 (`!k l (h:A->B) w (N:int) x n.
        curve_place (k,l) h w /\ x IN ring_carrier l /\
        (x = ring_0 l \/ N <= curve_ord l w x)
        ==> ring_pow l x n = ring_0 l \/
            &n * N <= curve_ord l w (ring_pow l x n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow; INT_MUL_LZERO] THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_ORD_1) THEN
    ASM_SIMP_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[ring_pow; GSYM INT_OF_NUM_SUC] THEN
  REWRITE_TAC[INT_ARITH `(&n + &1) * N:int = N + &n * N`] THEN
  MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[RING_POW]);;

let CURVE_APPROX_NEAR_SUB_SYM = prove
 (`!k l (h:A->B) w (N:int) x y.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ y IN ring_carrier l /\
        (ring_sub l x y = ring_0 l \/ N <= curve_ord l w (ring_sub l x y))
        ==> ring_sub l y x = ring_0 l \/
            N <= curve_ord l w (ring_sub l y x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `N:int`;
                 `ring_sub l x y:B`] CURVE_APPROX_NEAR_NEG) THEN
  ASM_SIMP_TAC[RING_SUB; RING_NEG_SUB]);;

let CURVE_APPROX_NEAR_POW_SUB = prove
 (`!k l (h:A->B) w (N:int) x y n.
        curve_place (k,l) h w /\ &0 <= N /\
        x IN ring_carrier l /\ y IN ring_carrier l /\
        (x = ring_0 l \/ &0 <= curve_ord l w x) /\
        (y = ring_0 l \/ &0 <= curve_ord l w y) /\
        (ring_sub l x y = ring_0 l \/ N <= curve_ord l w (ring_sub l x y))
        ==> ring_sub l (ring_pow l x n) (ring_pow l y n) = ring_0 l \/
            N <= curve_ord l w
                  (ring_sub l (ring_pow l x n) (ring_pow l y n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; RING_SUB_REFL; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_pow l x (SUC n)) (ring_pow l y (SUC n)):B =
    ring_add l (ring_mul l x (ring_sub l (ring_pow l x n) (ring_pow l y n)))
               (ring_mul l (ring_sub l x y) (ring_pow l y n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_pow] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub (r:B ring) (ring_mul r x a) (ring_mul r y b) =
      ring_add r (ring_mul r x (ring_sub r a b))
                 (ring_mul r (ring_sub r x y) b)`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_APPROX_NEAR_ADD THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_POW] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `&0:int`;
                   `N:int`; `x:B`;
                   `ring_sub l (ring_pow l x n) (ring_pow l y n):B`]
       CURVE_APPROX_NEAR_MUL) THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW; INT_ADD_LID];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `&0:int`;
                   `y:B`; `n:num`] CURVE_APPROX_NEAR_POW) THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `N:int`;
                   `&0:int`; `ring_sub l x y:B`; `ring_pow l y n:B`]
       CURVE_APPROX_NEAR_MUL) THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW; INT_ADD_RID]]);;

let CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL = prove
 (`!k l (h:A->B) w.
        curve_place (k,l) h w
        ==> maximal_ideal (subring_generated l w)
              {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`,
  MESON_TAC[CURVE_PLACE_MAXIMAL_IDEAL]);;

let CURVE_APPROX_NEAR_IDEAL = prove
 (`!k l (h:A->B) w x.
        curve_place (k,l) h w /\
        x IN {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}
        ==> x = ring_0 l \/ &1 <= curve_ord l w x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM; IMP_CONJ] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`;
                 `x:B`] CURVE_PLACE_IDEAL_ORD) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; INT_ARITH `&0 < x:int <=> &1 <= x`]);;

let CURVE_PLACES_SEPARATE = prove
 (`!k l (h:A->B) s w0 (N:num).
        FINITE s /\ (!w. w IN s ==> curve_place (k,l) h w) /\ w0 IN s
        ==> ?z. z IN ring_carrier l /\
                (ring_sub l (ring_1 l) z = ring_0 l \/
                 &N <= curve_ord l w0 (ring_sub l (ring_1 l) z)) /\
                (!w. w IN s /\ ~(w = w0)
                     ==> z = ring_0 l \/ &N <= curve_ord l w z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `s:(B->bool)->bool`; `\w:B->bool. w`;
    `\w:B->bool. {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`;
    `\w:B->bool. if w = w0 then ring_1 l else ring_0 l:B`]
   VALUATION_SUBRINGS_APPROXIMATION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `curve_place (k,l) (h:A->B) i` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[curve_place];
        ASM_MESON_TAC[CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL]];
      MAP_EVERY X_GEN_TAC [`i:B->bool`; `j:B->bool`] THEN STRIP_TAC THEN
      MATCH_MP_TAC CURVE_PLACE_SUBSET_EQ THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `i:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `curve_place (k,l) (h:A->B) i` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "app"))) THEN
  SUBGOAL_THEN `!w. w IN s ==> (ring_1 l:B = ring_0 l \/
                                &0 <= curve_ord l w (ring_1 l))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CURVE_ORD_1; INT_LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN s ==> (y:B = ring_0 l \/ &0 <= curve_ord l w y)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CURVE_PLACE_ORD_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l y (ring_1 l) = ring_0 l \/
                &1 <= curve_ord l w0 (ring_sub l y (ring_1 l):B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_APPROX_NEAR_IDEAL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    REMOVE_THEN "app" (MP_TAC o SPEC `w0:B->bool`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN s /\ ~(w = w0)
                    ==> (y:B = ring_0 l \/ &1 <= curve_ord l w y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_APPROX_NEAR_IDEAL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    REMOVE_THEN "app" (MP_TAC o SPEC `w:B->bool`) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO];
    ALL_TAC] THEN
  REMOVE_THEN "app" (K ALL_TAC) THEN
  EXISTS_TAC `ring_sub l (ring_1 l)
               (ring_pow l (ring_sub l (ring_1 l) (ring_pow l y N)) N):B` THEN
  SUBGOAL_THEN `ring_pow l (y:B) N IN ring_carrier l /\
                ring_sub l (ring_1 l) (ring_pow l (y:B) N) IN ring_carrier l /\
                ring_pow l (ring_sub l (ring_1 l) (ring_pow l (y:B) N)) N IN
                ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC; ALL_TAC] THENL
   [ASM_SIMP_TAC[RING_RULE
     `ring_sub (r:B ring) (ring_1 r) (ring_sub r (ring_1 r) a) = a`] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w0:B->bool`; `&1:int`;
                   `ring_sub l (ring_1 l) (ring_pow l y N):B`; `N:num`]
       CURVE_APPROX_NEAR_POW) THEN
    REWRITE_TAC[INT_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_SUB_SYM THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_1] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w0:B->bool`; `&1:int`;
                   `y:B`; `ring_1 l:B`; `N:num`]
                  CURVE_APPROX_NEAR_POW_SUB) THEN
    ASM_SIMP_TAC[RING_1; RING_POW_ONE; INT_POS];
    ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_APPROX_NEAR_SUB_SYM THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[RING_1] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `&N:int`;
                 `ring_sub l (ring_1 l) (ring_pow l y N):B`; `ring_1 l:B`;
                 `N:num`] CURVE_APPROX_NEAR_POW_SUB) THEN
  ASM_SIMP_TAC[RING_1; RING_POW_ONE; INT_POS] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_APPROX_NEAR_SUB THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_1] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `&0:int`;
                   `y:B`; `N:num`] CURVE_APPROX_NEAR_POW) THEN
    ASM_SIMP_TAC[INT_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l (ring_sub l (ring_1 l) (ring_pow l y N))
                           (ring_1 l):B = ring_neg l (ring_pow l y N)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub (r:B ring) (ring_sub r (ring_1 r) a) (ring_1 r) =
      ring_neg r a`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_APPROX_NEAR_NEG THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `&1:int`;
                 `y:B`; `N:num`] CURVE_APPROX_NEAR_POW) THEN
  ASM_SIMP_TAC[INT_MUL_RID]);;

let CURVE_APPROX_DISJ_LE = prove
 (`!p (a:int) b c. (p \/ a <= c) /\ b <= a ==> (p \/ b <= c)`,
  MESON_TAC[INT_LE_TRANS]);;

let CURVE_PLACES_APPROX = prove
 (`!k l (h:A->B) s (b:(B->bool)->B) (n:(B->bool)->int).
        field_extension (k,l) h /\ FINITE s /\
        (!w. w IN s ==> curve_place (k,l) h w /\ b w IN ring_carrier l)
        ==> ?x. x IN ring_carrier l /\
                !w. w IN s
                    ==> ring_sub l x (b w) = ring_0 l \/
                        --(n w) <= curve_ord l w (ring_sub l x (b w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`s:(B->bool)->bool`,`s:(B->bool)->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `ring_0 l:B` THEN
    REWRITE_TAC[RING_0; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`w0:B->bool`; `t:(B->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) w0 /\
                (b:(B->bool)->B) w0 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(w0:B->bool) INSERT t`;
                 `\w:B->bool. --((n:(B->bool)->int) w) -
                     curve_ord l w (ring_sub l x0 ((b:(B->bool)->B) w0))`]
         CURVE_APPROX_INT_BOUND) THEN
  ASM_REWRITE_TAC[FINITE_INSERT] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "bd")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(w0:B->bool) INSERT t`;
                 `w0:B->bool`; `N:num`] CURVE_PLACES_SEPARATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; IN_INSERT] THEN ASM_MESON_TAC[IN_INSERT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B`
    (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
  EXISTS_TAC `ring_sub l x0 (ring_mul l (ring_sub l x0
                ((b:(B->bool)->B) w0)) z):B` THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_sub l (ring_sub l x0 (ring_mul l (ring_sub l x0
         ((b:(B->bool)->B) w0)) z)) (b w0) =
      ring_mul l (ring_sub l x0 (b w0)) (ring_sub l (ring_1 l) z)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub (r:B ring) (ring_sub r x (ring_mul r (ring_sub r x c) z)) c =
        ring_mul r (ring_sub r x c) (ring_sub r (ring_1 r) z)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CURVE_APPROX_DISJ_LE THEN
    EXISTS_TAC
     `curve_ord l w0 (ring_sub l x0 ((b:(B->bool)->B) w0)) + &N` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[RING_SUB; RING_1; INT_LE_REFL];
      USE_THEN "bd" (MP_TAC o SPEC `w0:B->bool`) THEN
      REWRITE_TAC[IN_INSERT] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) w /\
                (b:(B->bool)->B) w IN ring_carrier l /\ ~(w = w0)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_sub l x0 (ring_mul l (ring_sub l x0
       ((b:(B->bool)->B) w0)) z)) (b w) =
    ring_sub l (ring_sub l x0 (b w)) (ring_mul l (ring_sub l x0 (b w0)) z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub (r:B ring) (ring_sub r x y) c =
      ring_sub r (ring_sub r x c) y`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_APPROX_NEAR_SUB THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
  MATCH_MP_TAC CURVE_APPROX_DISJ_LE THEN
  EXISTS_TAC `curve_ord l w (ring_sub l x0 ((b:(B->bool)->B) w0)) + &N` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_SUB; INT_LE_REFL; IN_INSERT];
    REMOVE_THEN "bd" (MP_TAC o SPEC `w:B->bool`) THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN INT_ARITH_TAC]);;

let CURVE_PLACES_APPROX_EQ = prove
 (`!k l (h:A->B) s (b:(B->bool)->B) (n:(B->bool)->int).
        field_extension (k,l) h /\ FINITE s /\
        (!w. w IN s ==> curve_place (k,l) h w /\ b w IN ring_carrier l)
        ==> ?x. x IN ring_carrier l /\
                !w. w IN s
                    ==> ~(ring_sub l x (b w) = ring_0 l) /\
                        curve_ord l w (ring_sub l x (b w)) = --(n w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN s ==> ?y. y IN ring_carrier l /\ ~(y = ring_0 l) /\
                       curve_ord l w y = --((n:(B->bool)->int) w)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_ORD_SURJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(B->bool)->B` (LABEL_TAC "t") o
             REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:(B->bool)->bool`;
                 `\w. ring_add l ((b:(B->bool)->B) w) (t w)`;
                 `\w. (n:(B->bool)->int) w - &1`] CURVE_PLACES_APPROX) THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ap"))) THEN
  EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) w /\ (b:(B->bool)->B) w IN ring_carrier l /\
    (t:(B->bool)->B) w IN ring_carrier l /\ ~(t w = ring_0 l) /\
    curve_ord l w (t w) = --((n:(B->bool)->int) w)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "ap" (MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub l x ((b:(B->bool)->B) w) =
    ring_add l ((t:(B->bool)->B) w) (ring_sub l x (ring_add l (b w) (t w)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub (r:B ring) x b =
      ring_add r t (ring_sub r x (ring_add r b t))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `d = ring_sub l x
                   (ring_add l ((b:(B->bool)->B) w) ((t:(B->bool)->B) w))` THEN
  SUBGOAL_THEN `(d:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `d:B = ring_0 l` THEN ASM_SIMP_TAC[RING_ADD_RZERO] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `(t:(B->bool)->B) w`; `d:B`] CURVE_ORD_ADD_STRICT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_EQ_0] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `(t:(B->bool)->B) w`] CURVE_ORD_NEG) THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let CURVE_PLACES_APPROX_ORD = prove
 (`!k l (h:A->B) s (n:(B->bool)->int).
        field_extension (k,l) h /\ FINITE s /\
        (!w. w IN s ==> curve_place (k,l) h w)
        ==> ?x. x IN ring_carrier l /\ ~(x = ring_0 l) /\
                !w. w IN s ==> curve_ord l w x = n w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `s:(B->bool)->bool = {}` THENL
   [EXISTS_TAC `ring_1 l:B` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY; RING_1] THEN
    ASM_MESON_TAC[field_extension; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:(B->bool)->bool`;
                 `\w:B->bool. ring_0 l:B`;
                 `\w:B->bool. --((n:(B->bool)->int) w)`]
         CURVE_PLACES_APPROX_EQ) THEN
  ASM_SIMP_TAC[RING_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[RING_SUB_RZERO; INT_NEG_NEG] THEN DISCH_TAC THEN
  EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `~(s:(B->bool)->bool = {})` THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN ASM_MESON_TAC[]);;
