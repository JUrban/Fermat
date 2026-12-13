(* ========================================================================= *)
(* Degrees along homomorphisms, genus 0, the places of each degree over a    *)
(* finite field and the unramified place over a simple root.                 *)
(*                                                                           *)
(* Degrees: [l:l] = 1, and along g from a to b the base IMAGE g a INTER b =  *)
(* IMAGE g a has the same image (EXTENSION_DEGREE_EQ_IMAGE). Genus 0:        *)
(* Riemann-Roch gives ell(d) >= 1 for deg d = 0, so d is principal; if p - q *)
(* is div f with q of degree 1, f has one simple pole, ell(n q) = n + 1 and  *)
(* Riemann-Roch at n q for n large gives g = 0.                              *)
(*                                                                           *)
(* Over a finite k a place v of degree d has |k|^d residues, so x^(|k|^d) -  *)
(* x vanishes at v for x in O_v (CURVE_RESIDUE_POW_CARD): every place of     *)
(* degree d is a pole of a transcendental x or a zero of x^(|k|^d) - x       *)
(* (CURVE_PLACES_OF_DEGREE_FINITE_PRINCIPAL). At a simple root b of q modulo *)
(* v, x - j b has order e_w ord_v(q(b)) wherever it is positive              *)
(* (CURVE_SIMPLE_ROOT_ORD), and the norm formula leaves room for exactly one *)
(* such place, with e = f = 1 (ISUM_POSITIVE_UNIQUE_TERM).                   *)
(*                                                                           *)
(* Some hypotheses are kept where the proofs do not need them.               *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 12 theorems of this file are kept.   *)

needs "FLT/curvekahler.ml";;
needs "FLT/curveweil.ml";;
needs "FLT/curvelinsys.ml";;
needs "FLT/curvenorm.ml";;

(* ------------------------------------------------------------------------- *)
(* Degrees along homomorphisms; genus 0                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_FINRANK_ALONG_FIELD_RANGE = prove
 (`!k e (h:A->B) a b g.
        field_extension (k,e) h /\
        a subfield_of e /\ IMAGE h (ring_carrier k) SUBSET a /\
        b subfield_of e /\ IMAGE h (ring_carrier k) SUBSET b /\
        ring_homomorphism
         (subfield_generated e a,subfield_generated e b) g /\
        (!c. c IN ring_carrier k ==> g(h c) = h c)
        ==> extension_degree
             (subfield_generated e a,subfield_generated e b) g =
            extension_degree
             (subfield_generated e (IMAGE g a INTER b),
              subfield_generated e b) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated e (a:B->bool)) = a /\
    ring_carrier(subfield_generated e (b:B->bool)) = b`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subfield_generated e (a:B->bool),e) (g:B->B) /\
    IMAGE g a SUBSET b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`g:B->B`; `subfield_generated e (a:B->bool)`; `e:B ring`;
                   `ring_carrier(subfield_generated e (b:B->bool))`]
      RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN) THEN
    REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:B->B`; `subfield_generated e (a:B->bool)`; `e:B ring`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `IMAGE (g:B->B) a INTER b = IMAGE g a` SUBST1_TAC THENL
   [UNDISCH_TAC `IMAGE (g:B->B) a SUBSET b` THEN SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; IMAGE_I]);;

let CURVE_PRINCIPAL_OF_GENUS_ZERO = prove
 (`!k l (h:A->B) d.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        curve_has_canonical_divisor (k,l) h /\
        curve_genus (k,l) h = 0 /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> d IN curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_RR_GENUS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kc:(B->bool)frag`
    (MP_TAC o SPEC `d:(B->bool)frag` o CONJUNCT2) o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_PRINCIPAL_OF_ELL_NONZERO THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Places of a given degree over a finite field                              *)
(* ------------------------------------------------------------------------- *)

(* Over a finite k, x^(|k|^d) - x lies in the maximal ideal of a place v of  *)
(* degree d for every x in v (the residue field has |k|^d elements)          *)
let CURVE_RESIDUE_POW_CARD = prove
 (`!k l (h:A->B) v x.
        field_extension (k,l) h /\ FINITE (ring_carrier k) /\
        curve_place (k,l) h v /\ ~(curve_place_degree (k,l) h v = 0) /\
        x IN v
        ==> ring_sub l
             (ring_pow l x (CARD(ring_carrier k) EXP
                            curve_place_degree (k,l) h v)) x
            IN {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ABBREV_TAC
   `m = {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`]
    CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (subring_generated l v) (m:B->bool)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_coset (subring_generated l v) m o (h:A->B)`;
                   `k:A ring`;
                   `quotient_ring (subring_generated l v) (m:B->bool)`]
      FINITE_FINITE_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `m:B->bool`] CURVE_PLACE_FINITE_RESIDUE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(ring_carrier(quotient_ring (subring_generated l v) (m:B->bool))) =
    CARD(ring_carrier (k:A ring)) EXP curve_place_degree (k,l) (h:A->B) v`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `m:B->bool`] CURVE_PLACE_DEGREE_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CARD_EXTENSION_DEGREE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier(subring_generated l v)` ASSUME_TAC
  THENL [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated l v) (m:B->bool)`;
                 `ring_coset (subring_generated l v) m (x:B)`]
    FINITE_INTEGRAL_DOMAIN_POW_CARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_QUOTIENT_RING] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated l (v:B->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`;
                 `quotient_ring (subring_generated l v) (m:B->bool)`;
                 `ring_coset (subring_generated l v) (m:B->bool)`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  SUBGOAL_THEN
   `ring_pow (subring_generated l v) (x:B)
     (CARD(ring_carrier (k:A ring)) EXP curve_place_degree (k,l) (h:A->B) v)
    IN ring_carrier(subring_generated l v)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_COSET_EQ] THEN
  REWRITE_TAC[RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED]);;

(* Over a finite k with principal divisors, finitely many places of each     *)
(* nonzero degree d: with x transcendental they are among the poles of x     *)
(* and the zeros of x^(|k|^d) - x; with none, there is no place (no finite   *)
(* generation and no Kahler condition needed)                                *)
let CURVE_PLACES_OF_DEGREE_FINITE_PRINCIPAL = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h /\ FINITE (ring_carrier k) /\
        curve_has_principal_divisors (k,l) h /\ ~(d = 0)
        ==> FINITE {v | curve_place (k,l) h v /\
                        curve_place_degree (k,l) h v = d}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `?x. transcendental_over (k,l) (h:A->B) x` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `x:B`);
    MATCH_MP_TAC(MESON[FINITE_EMPTY]
     `(s:(B->bool)->bool) = {} ==> FINITE s`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    X_GEN_TAC `v:B->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    UNDISCH_TAC `~(v = ring_carrier (l:B ring))` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `y:B`]
      VALUATION_SUBRING_ALGEBRAIC_IN) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[transcendental_over]] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(x:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `transcendental_over (k,l) (h:A->B) (ring_0 l)` THEN
    ASM_SIMP_TAC[transcendental_over; ALGEBRAIC_OVER_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(ring_carrier (k:A ring)) = 1)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`{ring_0 k, ring_1 (k:A ring)}`; `ring_carrier (k:A ring)`]
      CARD_SUBSET) THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1] THEN
    SUBGOAL_THEN `~(ring_0 k:A = ring_1 k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELD_NONTRIVIAL; field_extension]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `N = CARD(ring_carrier (k:A ring)) EXP d` THEN
  SUBGOAL_THEN `~(ring_sub l (ring_pow l x N) (x:B) = ring_0 l)` ASSUME_TAC
  THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `0:num`]
      TRANSCENDENTAL_POWERS_INDEPENDENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`N:num`; `1:num`] o CONJUNCT1) THEN
    ASM_SIMP_TAC[RING_POW_1] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "N" THEN ASM_REWRITE_TAC[EXP_EQ_1];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{w | curve_place (k,l) (h:A->B) w /\ ~(curve_ord l w x = &0)} UNION
    {w | curve_place (k,l) (h:A->B) w /\
         ~(curve_ord l w (ring_sub l (ring_pow l x N) x) = &0)}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
    MATCH_MP_TAC CURVE_PRINCIPAL_DIVISOR_FINITE THEN
    FIRST_ASSUM(MATCH_MP_TAC o
      GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
  X_GEN_TAC `v:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(x:B) IN v` THENL
   [DISJ2_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `x:B`]
      CURVE_RESIDUE_POW_CARD) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `ring_sub l (ring_pow l x N) (x:B)`]
      CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW];
    DISJ1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `x:B`]
      CURVE_PLACE_UNIT_ORD) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Roots of monic polynomials; a counting lemma                              *)
(* ------------------------------------------------------------------------- *)

(* A fibre written as a set equals v iff it is given by the iff form         *)
let CURVE_FIBRE_SET_EQ_CONDITION = prove
 (`!(l:B ring) (j:B->C) v w.
        v SUBSET ring_carrier l
        ==> ({y | y IN ring_carrier l /\ j y IN w} = v <=>
             !y. y IN ring_carrier l ==> (j y IN w <=> y IN v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

(* A root of a monic polynomial over a subring v lies in every valuation     *)
(* ring w of l' with j(v) inside w                                           *)
let CURVE_ROOT_IN_PLACE = prove
 (`!(l:B ring) (l':C ring) j v w q x.
        ring_homomorphism (l,l') j /\ v subring_of l /\
        valuation_subring l' w /\ (!y. y IN v ==> j y IN w) /\
        q IN ring_carrier(poly_ring (subring_generated l v) (:1)) /\
        monic (subring_generated l v) q /\ x IN ring_carrier l' /\
        poly_extend (subring_generated l v,l') j (\u. x) q = ring_0 l'
        ==> x IN w`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
  EXISTS_TAC `l':C ring` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `l':C ring`; `j:B->C`;
                 `w:C->bool`; `x:C`] INTEGRAL_ELEMENT_OVER_SUBRING) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
               CARRIER_SUBRING_GENERATED_SUBRING] THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; integral_element] THEN
  EXISTS_TAC `q:(1->num)->B` THEN ASM_REWRITE_TAC[]);;

(* At a place w over v where x - j b has positive order, the simple root     *)
(* condition gives ord_w(x - j b) = ord_w(j q(b))                            *)
let CURVE_SIMPLE_ROOT_ORD = prove
 (`!k l l' (h:A->C) (j:B->C) v w q x b.
        ring_homomorphism (l,l') j /\ v subring_of l /\
        curve_place (k,l') h w /\ (!y. y IN v ==> j y IN w) /\
        q IN ring_carrier(poly_ring (subring_generated l v) (:1)) /\
        x IN w /\
        poly_extend (subring_generated l v,l') j (\u. x) q = ring_0 l' /\
        b IN v /\
        ~(j(poly_extend (subring_generated l v,l) I (\u. b) q) = ring_0 l') /\
        ring_unit (subring_generated l v)
         (poly_extend (subring_generated l v,subring_generated l v) I (\u. b)
           (poly_deriv (subring_generated l v) q)) /\
        &0 < curve_ord l' w (ring_sub l' x (j b))
        ==> curve_ord l' w (ring_sub l' x (j b)) =
            curve_ord l' w
             (j(poly_extend (subring_generated l v,l) I (\u. b) q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(v:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated l (v:B->bool),
                      subring_generated l' (w:C->bool)) (j:B->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN;
                 RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) b IN w /\ ring_sub l' x ((j:B->C) b) IN w`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `l':C ring`; `j:B->C`;
                 `w:C->bool`; `q:(1->num)->B`; `(j:B->C) b`;
                 `ring_sub l' x ((j:B->C) b)`] POLY_EXTEND_TAYLOR_SUBRING) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING];
    DISCH_THEN(X_CHOOSE_THEN `g:C` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) o
               CONJUNCT2)] THEN
  SUBGOAL_THEN `x IN ring_carrier l' /\ (j:B->C) b IN ring_carrier l' /\
                ring_sub l' x ((j:B->C) b) IN ring_carrier l' /\
                (g:C) IN ring_carrier l' /\ (b:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(w:C->bool) SUBSET ring_carrier l'` THEN
    UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier l` THEN
    REWRITE_TAC[SUBSET] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(RING_RULE `ring_add l' ((j:B->C) b) (ring_sub l' x (j b)) = x`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `l:B ring`;
                 `l':C ring`; `I:B->B`; `(:1)`; `(\u:1. (b:B))`;
                 `j:B->C`; `q:(1->num)->B`]
    POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`;
                 `subring_generated l (v:B->bool)`; `l':C ring`;
                 `I:B->B`; `(:1)`; `(\u:1. (b:B))`; `j:B->C`;
                 `poly_deriv (subring_generated l (v:B->bool))
                             (q:(1->num)->B)`]
    POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  REWRITE_TAC[I_O_ID] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED; RING_HOMOMORPHISM_I;
               POLY_DERIV_IN_CARRIER; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; o_DEF] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_unit (subring_generated l' w)
     ((j:B->C)(poly_extend (subring_generated l v,subring_generated l v) I
       (\u. b) (poly_deriv (subring_generated l v) q)))`
  MP_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `subring_generated l (v:B->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC th THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN STRIP_TAC THEN
    MP_TAC th) THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_OF_FIELD] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(j:B->C)(poly_extend (subring_generated l v,l) I (\u:1. b)
       (q:(1->num)->B)) IN ring_carrier l'`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[POLY_EXTEND];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = (j:B->C)(poly_extend (subring_generated l v,l) I (\u:1. b)
          (q:(1->num)->B))` THEN
  ABBREV_TAC
   `d = (j:B->C)(poly_extend (subring_generated l v,subring_generated l v) I
          (\u. b) (poly_deriv (subring_generated l v) q))` THEN
  ABBREV_TAC `t = ring_sub l' x ((j:B->C) b)` THEN
  SUBGOAL_THEN `(d:C) IN ring_carrier l'` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `c = ring_neg l' (ring_mul l' t (ring_add l' d (ring_mul l' t (g:C))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_0 (l':C ring) =
      ring_add l' (ring_add l' c (ring_mul l' d t))
                  (ring_mul l' (ring_mul l' t t) g)
      ==> c = ring_neg l' (ring_mul l' t (ring_add l' d (ring_mul l' t g)))`))
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
     lhs(concl th) = `ring_0 (l':C ring)`)) THEN
  SUBGOAL_THEN `~(t:C = ring_0 l')` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `&0 < curve_ord l' w (t:C)` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l' w (d:C) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h:A->C`; `w:C->bool`; `d:C`]
      CURVE_PLACE_UNIT_ORD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_add l' d (ring_mul l' t (g:C)) = ring_0 l')`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(c:C = ring_0 l')` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_NEG_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l' w (ring_add l' d (ring_mul l' t (g:C))) = &0`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `g:C = ring_0 l'` THENL
     [ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_mul l' t (g:C) = ring_0 l')` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h:A->C`; `w:C->bool`; `d:C`;
                   `ring_mul l' t (g:C)`] CURVE_ORD_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h:A->C`; `w:C->bool`; `t:C`;
                   `g:C`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h:A->C`; `w:C->bool`; `g:C`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < curve_ord l' w (t:C)` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
     lhs(concl th) = `c:C`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h:A->C`; `w:C->bool`;
       `ring_mul l' t (ring_add l' d (ring_mul l' t (g:C)))`]
    CURVE_ORD_NEG) THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h:A->C`; `w:C->bool`; `t:C`;
       `ring_add l' d (ring_mul l' t (g:C))`] CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD] THEN DISCH_THEN SUBST1_TAC THEN
  INT_ARITH_TAC);;

(* A finite sum of f d with f, e positive, d nonnegative, d = e n where      *)
(* d > 0, equal to n > 0, has exactly one index with d > 0, where e = f = 1  *)
let ISUM_POSITIVE_UNIQUE_TERM = prove
 (`!(s:X->bool) (f:X->num) (e:X->num) (d:X->int) n.
        FINITE s /\ &0 < n /\
        (!w. w IN s ==> 0 < f w /\ 0 < e w /\ &0 <= d w) /\
        (!w. w IN s /\ &0 < d w ==> d w = &(e w) * n) /\
        isum s (\w. &(f w) * d w) = n
        ==> ?w0. w0 IN s /\ &0 < d w0 /\ e w0 = 1 /\ f w0 = 1 /\
                 !w. w IN s /\ &0 < d w ==> w = w0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pos0")
   (CONJUNCTS_THEN2 (LABEL_TAC "deq") ASSUME_TAC)))) THEN
  SUBGOAL_THEN `!w:X. w IN s ==> &0 <= &(f w) * (d:X->int) w`
  (LABEL_TAC "pos") THENL
   [X_GEN_TAC `w:X` THEN DISCH_TAC THEN
    USE_THEN "pos0" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(w:X) IN s`))) THEN
    MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[INT_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:X. w IN s /\ &0 < (d:X->int) w
          ==> &(f w) * d w = &(f w * e w) * n`
  (LABEL_TAC "geq") THENL
   [X_GEN_TAC `w:X` THEN DISCH_TAC THEN
    USE_THEN "deq" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(w:X) IN s /\ &0 < (d:X->int) w`))) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_MUL_ASSOC];
    ALL_TAC] THEN
  REMOVE_THEN "deq" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!w:X. w IN s /\ &0 < (d:X->int) w
          ==> 0 < f w * e w /\ n <= &(f w) * d w`
  (LABEL_TAC "big") THENL
   [X_GEN_TAC `w:X` THEN DISCH_TAC THEN
    USE_THEN "pos0" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (CONJUNCT1(ASSUME
        `(w:X) IN s /\ &0 < (d:X->int) w`)))) THEN
    SUBGOAL_THEN `0 < (f:X->num) w * e w` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LT_MULT]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "geq" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(w:X) IN s /\ &0 < (d:X->int) w`))) THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM INT_MUL_LID] THEN
    SIMP_TAC[INT_LE_RMUL_EQ; ASSUME `&0:int < n`; INT_OF_NUM_LE] THEN
    UNDISCH_TAC `0 < (f:X->num) w * e w` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?w0:X. w0 IN s /\ &0 < (d:X->int) w0` MP_TAC THENL
   [REFUTE_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM]) THEN
    SUBGOAL_THEN `isum s (\w:X. &(f w) * (d:X->int) w) = &0` MP_TAC THENL
     [MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `w:X` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "pos0" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(w:X) IN s`))) THEN
      SUBGOAL_THEN `(d:X->int) w = &0`
       (fun th -> REWRITE_TAC[th; INT_MUL_RZERO]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:X` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 <= (d:X->int) w` THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0:int < n` THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:X` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w0:X` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!w:X. w IN s ==> &(f w) * (d:X->int) w <= n`
  (LABEL_TAC "le") THENL
   [MP_TAC(BETA_RULE(ISPECL [`\w:X. &(f w) * (d:X->int) w`; `n:int`;
                             `s:X->bool`] ISUM_POS_BOUND)) THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:X->num) w0 * e w0 = 1` MP_TAC THENL
   [SUBGOAL_THEN `&((f:X->num) w0 * e w0) * (n:int) <= &1 * n` MP_TAC THENL
     [REWRITE_TAC[INT_MUL_LID] THEN
      USE_THEN "geq" (fun th -> SUBST1_TAC(SYM(MATCH_MP th
        (CONJ (ASSUME `(w0:X) IN s`) (ASSUME `&0:int < d (w0:X)`))))) THEN
      USE_THEN "le" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SIMP_TAC[INT_LE_RMUL_EQ; ASSUME `&0:int < n`; INT_OF_NUM_LE] THEN
      USE_THEN "big" (fun th -> MP_TAC(CONJUNCT1(MATCH_MP th
        (CONJ (ASSUME `(w0:X) IN s`) (ASSUME `&0:int < d (w0:X)`))))) THEN
      ARITH_TAC];
    REWRITE_TAC[MULT_EQ_1] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  X_GEN_TAC `w:X` THEN STRIP_TAC THEN
  ASM_CASES_TAC `w:X = w0` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(BETA_RULE(ISPECL [`\w:X. &(f w) * (d:X->int) w`; `s:X->bool`;
                           `w0:X`] ISUM_DELETE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\w:X. &(f w) * (d:X->int) w`;
                 `isum (s DELETE (w0:X)) (\w:X. &(f w) * (d:X->int) w)`;
                 `s DELETE (w0:X)`] ISUM_POS_BOUND)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE; INT_LE_REFL] THEN
    REPEAT STRIP_TAC THEN USE_THEN "pos" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `w:X`) THEN ASM_REWRITE_TAC[IN_DELETE]] THEN
  USE_THEN "big" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th
    (CONJ (ASSUME `(w:X) IN s`) (ASSUME `&0:int < d (w:X)`))))) THEN
  USE_THEN "big" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th
    (CONJ (ASSUME `(w0:X) IN s`) (ASSUME `&0:int < d (w0:X)`))))) THEN
  UNDISCH_TAC `&0:int < n` THEN INT_ARITH_TAC);;
