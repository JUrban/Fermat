(* ========================================================================= *)
(* Transport of places, orders, degrees, divisors, L-spaces, principal       *)
(* divisors and the index of speciality along a ring isomorphism of          *)
(* function fields.                                                          *)
(*                                                                           *)
(* For ring isomorphisms e : k -> k' and u : l -> l' with u o h = h' o e on  *)
(* k, v |-> IMAGE u v is a bijection of the places of l over k with those of *)
(* l' over k', preserving orders (curve_ord l' (IMAGE u v) (u x) =           *)
(* curve_ord l v x) and place degrees (CURVE_PLACE_TRANSPORT; the            *)
(* two-ring forms of curvegalois.ml's lemmas for automorphisms). Over the    *)
(* same k (e the identity), divisors move by frag_extend (\v. frag_of        *)
(* (IMAGE u v)), keeping degrees, the dimensions of the L-spaces and         *)
(* principality (CURVE_DIVISOR_TRANSPORT); the repartitions, A(D) and the    *)
(* constant families correspond, so the index of speciality is transported   *)
(* for every divisor (CURVE_SPECIALITY_INDEX_TRANSPORT_GEN), in particular   *)
(* the index at 0 (CURVE_SPECIALITY_INDEX_TRANSPORT).                        *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 24 theorems of this file are kept.  *)

needs "FLT/curveadeles.ml";;

(* ------------------------------------------------------------------------- *)
(* Two-ring forms of the transport facts of curvegalois.ml                   *)
(* ------------------------------------------------------------------------- *)

(* The basic facts about a pair of mutually inverse ring isomorphisms        *)
let RING_ISOMORPHISMS_IMP = prove
 (`!(l:B ring) (l':C ring) u u'.
        ring_isomorphisms (l,l') (u,u')
        ==> (!x. x IN ring_carrier l ==> u x IN ring_carrier l') /\
            (!y. y IN ring_carrier l' ==> u' y IN ring_carrier l) /\
            (!x. x IN ring_carrier l ==> u'(u x) = x) /\
            (!y. y IN ring_carrier l' ==> u(u' y) = y) /\
            u(ring_0 l) = ring_0 l' /\ u'(ring_0 l') = ring_0 l /\
            IMAGE u (ring_carrier l) = ring_carrier l'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphisms] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* The image of a subset of l is the preimage under the inverse              *)
let RING_ISOMORPHISMS_IMAGE_SUBSET = prove
 (`!(l:B ring) (l':C ring) u u' w.
        ring_isomorphisms (l,l') (u,u') /\ w SUBSET ring_carrier l
        ==> IMAGE u w = {y | y IN ring_carrier l' /\ u' y IN w} /\
            IMAGE u w SUBSET ring_carrier l' /\
            IMAGE u' (IMAGE u w) = w /\
            (!x. x IN ring_carrier l ==> (u x IN IMAGE u w <=> x IN w))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_IMP) ASSUME_TAC) THEN
  REWRITE_TAC[EXTENSION; SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[SUBSET]);;

(* Images of subsets of l along an isomorphism are injective                 *)
let RING_ISOMORPHISMS_IMAGE_SUBSET_INJ = prove
 (`!(l:B ring) (l':C ring) u u' w w'.
        ring_isomorphisms (l,l') (u,u') /\
        w SUBSET ring_carrier l /\ w' SUBSET ring_carrier l
        ==> (IMAGE u w = IMAGE u w' <=> w = w')`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `IMAGE (u':C->B)`) THEN
  ASM_SMT_TAC[RING_ISOMORPHISMS_IMAGE_SUBSET]);;

(* Valuation subrings, DVRs and their maximal ideals go across               *)
let VALUATION_SUBRING_DVR_ISOMORPHIC_IMAGE = prove
 (`!(l:B ring) (l':C ring) u u' w.
        field l' /\ ring_isomorphisms (l,l') (u,u') /\
        valuation_subring l w /\
        ~(w = ring_carrier l) /\ DVR(subring_generated l w)
        ==> valuation_subring l' (IMAGE u w) /\
            ~(IMAGE u w = ring_carrier l') /\
            DVR(subring_generated l' (IMAGE u w)) /\
            !m. maximal_ideal (subring_generated l w) m
                ==> maximal_ideal (subring_generated l' (IMAGE u w))
                                  (IMAGE u m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_IMP) THEN
  SUBGOAL_THEN `field_extension (l':C ring,l:B ring) (u':C->B)` ASSUME_TAC
  THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
    ASM_MESON_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. maximal_ideal (subring_generated l w) m
        ==> valuation_subring l' (IMAGE (u:B->C) w) /\
            maximal_ideal (subring_generated l' (IMAGE u w)) (IMAGE u m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(m:B->bool) SUBSET w` ASSUME_TAC THENL
     [ASM_SMT_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `u:B->C`; `u':C->B`;
                   `m:B->bool`] RING_ISOMORPHISMS_IMAGE_SUBSET) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `u:B->C`; `u':C->B`;
                   `w:B->bool`] RING_ISOMORPHISMS_IMAGE_SUBSET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    MATCH_MP_TAC VALUATION_SUBRING_PREIMAGE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`) THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `u:B->C`; `u':C->B`;
                 `w:B->bool`] RING_ISOMORPHISMS_IMAGE_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(w:B->bool = ring_carrier l)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (w:B->bool)`;
                 `subring_generated l' (IMAGE (u:B->C) w)`]
    ISOMORPHIC_RING_DVR) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC RING_ISOMORPHISM_IMP_ISOMORPHIC THEN
  EXISTS_TAC `u:B->C` THEN
  MATCH_MP_TAC RING_ISOMORPHISM_BETWEEN_SUBRINGS THEN
  ASM_SMT_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM]);;

(* Places go to places when u o h = h' o e and e maps k onto k'              *)
let CURVE_PLACE_ISOMORPHIC_IMAGE = prove
 (`!k k' l l' (h:A->B) (h':C->D) e u u' v.
        field l' /\ ring_isomorphisms (l,l') (u,u') /\
        IMAGE e (ring_carrier k) = ring_carrier k' /\
        (!c. c IN ring_carrier k ==> u(h c) = h'(e c)) /\
        curve_place (k,l) h v
        ==> curve_place (k',l') h' (IMAGE u v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
  MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `u:B->D`; `u':D->B`; `v:B->bool`]
    VALUATION_SUBRING_DVR_ISOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[curve_place] THEN DISCH_THEN(K ALL_TAC) THEN
  X_GEN_TAC `c':C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?c:A. c IN ring_carrier k /\ e c = (c':C)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(h:A->B) c` THEN
  ASM_MESON_TAC[]);;

(* ord at the image place of the image element                               *)
let CURVE_ORD_ISOMORPHIC_IMAGE = prove
 (`!k l l' (h:A->B) (u:B->C) u' v x.
        field l' /\ ring_isomorphisms (l,l') (u,u') /\
        curve_place (k,l) h v /\ x IN ring_carrier l
        ==> curve_ord l' (IMAGE u v) (u x) = curve_ord l v x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_CASES_TAC `x:B = ring_0 l` THENL
   [ASM_REWRITE_TAC[CURVE_ORD_0]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l') (\c:A. ring_0 l':C) (IMAGE (u:B->C) v)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `u:B->C`; `u':C->B`;
                   `v:B->bool`] VALUATION_SUBRING_DVR_ISOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[curve_place] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[IN_IMAGE] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_0 l:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:C. y IN ring_carrier l' /\ ~(y = ring_0 l')
          ==> (u':C->B) y IN ring_carrier l /\ ~(u' y = ring_0 l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:C` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(y:C = ring_0 l')` THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `(u:B->C)((u':C->B) y)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `\c:A. ring_0 l':C`;
                 `IMAGE (u:B->C) v`; `\y:C. curve_ord l v ((u':C->B) y)`]
    CURVE_ORD_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:C`; `b:C`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(u':C->B)(ring_mul l' a b) = ring_mul l (u' a) (u' b)`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; ring_isomorphisms];
        ALL_TAC] THEN
      MATCH_MP_TAC CURVE_ORD_MUL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
        CURVE_ORD_EQ_1) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `t0:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(u:B->C) t0` THEN ASM_SIMP_TAC[] THEN
      DISCH_TAC THEN UNDISCH_TAC `curve_ord l v (t0:B) = &1` THEN
      SUBGOAL_THEN `t0:B = ring_0 l` SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS `(u':C->B)((u:B->C) t0)` THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
        REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC];
      X_GEN_TAC `y:C` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `u:B->C`; `u':C->B`;
                     `v:B->bool`] RING_ISOMORPHISMS_IMAGE_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CURVE_PLACE_MEM_ORD THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `(u:B->C) x`)] THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(x:B = ring_0 l)` THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `(u':C->B)((u:B->C) x)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    SIMP_TAC[]]);;

(* Place degrees are preserved (the residue fields are isomorphic            *)
(* compatibly with e)                                                        *)
let CURVE_PLACE_DEGREE_ISOMORPHIC_IMAGE = prove
 (`!k k' l l' (h:A->B) (h':C->D) e u u' v.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        ring_isomorphisms (l,l') (u,u') /\
        IMAGE e (ring_carrier k) = ring_carrier k' /\
        (!c. c IN ring_carrier k ==> u(h c) = h'(e c)) /\
        curve_place (k,l) h v
        ==> curve_place_degree (k',l') h' (IMAGE u v) =
            curve_place_degree (k,l) h v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(l':D ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k',l') (h':C->D) (IMAGE (u:B->D) v)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_ISOMORPHIC_IMAGE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `e:A->C`; `u':D->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  ABBREV_TAC
   `m = {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l v) (m:B->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_MAXIMAL_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated l' (IMAGE (u:B->D) v)) (IMAGE u m)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `u:B->D`; `u':D->B`;
                   `v:B->bool`] VALUATION_SUBRING_DVR_ISOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`]
    CURVE_PLACE_DEGREE_EXTENSION) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `IMAGE (u:B->D) v`;
                 `IMAGE (u:B->D) m`] CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`;
                 `subring_generated l' (IMAGE (u:B->D) v)`; `u:B->D`;
                 `m:B->bool`] RING_ISOMORPHISM_QUOTIENT_RING_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    MATCH_MP_TAC RING_ISOMORPHISM_BETWEEN_SUBRINGS THEN
    ASM_SMT_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM];
    DISCH_THEN(X_CHOOSE_THEN `g:(B->bool)->(D->bool)` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `field(quotient_ring (subring_generated l v) (m:B->bool)) /\
    field(quotient_ring (subring_generated l' (IMAGE (u:B->D) v))
                        (IMAGE u m))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_coset (subring_generated l v) m o (h:A->B)`;
    `g:(B->bool)->(D->bool)`; `k:A ring`;
    `quotient_ring (subring_generated l v) (m:B->bool)`;
    `quotient_ring (subring_generated l' (IMAGE (u:B->D) v)) (IMAGE u m)`]
   EXTENSION_DEGREE_TOWER_LAW) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESIDUE_FIELD_EXTENSION THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[field_extension; RING_ISOMORPHISM_IMP_MONOMORPHISM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`g:(B->bool)->(D->bool)`;
    `quotient_ring (subring_generated l v) (m:B->bool)`;
    `quotient_ring (subring_generated l' (IMAGE (u:B->D) v)) (IMAGE u m)`]
   EXTENSION_DEGREE_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
  SUBGOAL_THEN `ring_carrier (subring_generated l v) = (v:B->bool)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `IMAGE (e:A->C) (ring_carrier k) = ring_carrier k'`)) THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Places                                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_TRANSPORT = prove
 (`!k k' l l' (h:A->B) (h':C->D) e u.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        ring_isomorphism (k,k') e /\ ring_isomorphism (l,l') u /\
        (!c. c IN ring_carrier k ==> u(h c) = h'(e c))
        ==> (!v. curve_place (k,l) h v ==> curve_place (k',l') h'
            (IMAGE u v)) /\
            (!w. curve_place (k',l') h' w
                 ==> ?v. curve_place (k,l) h v /\ IMAGE u v = w) /\
            (!v v'. curve_place (k,l) h v /\ curve_place (k,l) h v' /\
                    IMAGE u v = IMAGE u v' ==> v = v') /\
            (!v x. curve_place (k,l) h v /\ x IN ring_carrier l
                   ==> curve_ord l' (IMAGE u v) (u x) = curve_ord l v x) /\
            (!v. curve_place (k,l) h v
                 ==> curve_place_degree (k',l') h' (IMAGE u v) =
                     curve_place_degree (k,l) h v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `u':D->B` o REWRITE_RULE[ring_isomorphism] o
    check (fun th -> concl th = `ring_isomorphism (l:B ring,l':D ring) u`))
  THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `e':C->A` o REWRITE_RULE[ring_isomorphism] o
    check (fun th -> concl th = `ring_isomorphism (k:A ring,k':C ring) e`))
  THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_IMP o
    check (fun th ->
      concl th = `ring_isomorphisms (l:B ring,l':D ring) (u,u')`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_IMP o
    check (fun th ->
      concl th = `ring_isomorphisms (k:A ring,k':C ring) (e,e')`)) THEN
  FIRST_ASSUM(ASSUME_TAC o last o CONJUNCTS o
    MATCH_MP RING_ISOMORPHISMS_IMP o
    ONCE_REWRITE_RULE[RING_ISOMORPHISMS_SYM] o check (fun th ->
      concl th = `ring_isomorphisms (k:A ring,k':C ring) (e,e')`)) THEN
  SUBGOAL_THEN `field(l:B ring) /\ field(l':D ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_ISOMORPHIC_IMAGE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `e:A->C`; `u':D->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    EXISTS_TAC `IMAGE (u':D->B) w` THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`k':C ring`; `k:A ring`; `l':D ring`; `l:B ring`; `h':C->D`;
        `h:A->B`; `e':C->A`; `u':D->B`; `u:B->D`] CURVE_PLACE_ISOMORPHIC_IMAGE)
            THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_ISOMORPHISMS_SYM]; ALL_TAC] THEN
      X_GEN_TAC `c:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(e':C->A) c IN ring_carrier k /\ (h:A->B)(e' c) IN ring_carrier l`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]; ALL_TAC] THEN
      SUBGOAL_THEN `(h':C->D) c = (u:B->D)((h:A->B)((e':C->A) c))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
      MP_TAC(ISPECL [`l':D ring`; `l:B ring`; `u':D->B`; `u:B->D`;
                     `w:D->bool`] RING_ISOMORPHISMS_IMAGE_SUBSET) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[RING_ISOMORPHISMS_SYM]; SIMP_TAC[]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:B->bool`; `v':B->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `u:B->D`; `u':D->B`;
                   `v:B->bool`; `v':B->bool`]
      RING_ISOMORPHISMS_IMAGE_SUBSET_INJ) THEN
    ASM_SMT_TAC[CURVE_PLACE_IMP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_ORD_ISOMORPHIC_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `u':D->B`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ISOMORPHIC_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`e:A->C`; `u':D->B`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Divisors, degrees, L-spaces and principal divisors                        *)
(* ------------------------------------------------------------------------- *)

(* Quantifying over the places of l' through a bijection of places           *)
let CURVE_FORALL_PLACE_TRANSPORT = prove
 (`!k k' l l' (h:A->B) (h':C->D) (u:B->D) P.
        (!v. curve_place (k,l) h v ==> curve_place (k',l') h' (IMAGE u v)) /\
        (!w. curve_place (k',l') h' w
             ==> ?v. curve_place (k,l) h v /\ IMAGE u v = w)
        ==> ((!w. curve_place (k',l') h' w ==> P w) <=>
             (!v. curve_place (k,l) h v ==> P(IMAGE u v)))`,
  MESON_TAC[]);;

(* Its multiplicity at the image place                                       *)
let CURVE_DIVISOR_TRANSPORT_APPLY = prove
 (`!k l (h:A->B) (u:B->C) d v.
        (!v v'. curve_place (k,l) h v /\ curve_place (k,l) h v' /\
                IMAGE u v = IMAGE u v' ==> v = v') /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_place (k,l) h v
        ==> dest_frag (frag_extend (\v. frag_of (IMAGE u v)) d) (IMAGE u v) =
            dest_frag d v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`v:B->bool`,`v:B->bool`) THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  SPEC_TAC(`d:(B->bool)frag`,`d:(B->bool)frag`) THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF;
              DEST_FRAG_0; DEST_FRAG_SUB; DEST_FRAG_OF; IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `a:B->bool` THEN DISCH_TAC THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC `v:B->bool = a` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The index of speciality                                                   *)
(* ------------------------------------------------------------------------- *)

(* The repartitions of l map k-linearly to those of l'                       *)
let CURVE_REPARTITION_TRANSPORT_HOMOMORPHISM = prove
 (`!k l l' (h:A->B) (h':A->C) u u'.
        field_extension (k,l) h /\ field_extension (k,l') h' /\
        ring_isomorphisms (l,l') (u,u') /\
        (!c. c IN ring_carrier k ==> u(h c) = h' c) /\
        (!w. curve_place (k,l') h' w ==> curve_place (k,l) h (IMAGE u' w))
        ==> module_homomorphism k
             (curve_adele_space (k,l) h,curve_adele_space (k,l') h')
             (\a. RESTRICTION {w | curve_place (k,l') h' w}
                    (\w. u(a(IMAGE u' w))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_IMP) THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (u:B->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_isomorphisms]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l') (h':A->C) w ==> IMAGE (u:B->C) (IMAGE u' w) = w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l':C ring`; `l:B ring`; `u':C->B`; `u:B->C`;
                   `w:C->bool`] RING_ISOMORPHISMS_IMAGE_SUBSET) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_ISOMORPHISMS_SYM; CURVE_PLACE_IMP]; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; curve_adele_space; ALGEBRA_MODULE;
              GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[RESTRICTED_PRODUCT_RING] THEN
  ASM_SIMP_TAC[CURVE_REPARTITION_CARRIER] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
              RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:(B->bool)->B` THEN STRIP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (IMAGE (u:B->C))
                  {w | curve_place (k,l) (h:A->B) w /\
                       ~((a:(B->bool)->B) w IN w)}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; RESTRICTION] THEN
    X_GEN_TAC `w:C->bool` THEN
    ASM_CASES_TAC `curve_place (k,l') (h':A->C) w` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `IMAGE (u':C->B) w` THEN ASM_SIMP_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~((u:B->C)((a:(B->bool)->B)(IMAGE (u':C->B) w)) IN w)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(u:B->C)((a:(B->bool)->B)(IMAGE (u':C->B) w)) IN IMAGE u (IMAGE u' w)`
    MP_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:(B->bool)->B`; `y:(B->bool)->B`] THEN
    STRIP_TAC THEN X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]);
    MAP_EVERY X_GEN_TAC [`c:A`; `x:(B->bool)->B`] THEN
    STRIP_TAC THEN X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o C MATCH_MP
     (ASSUME `(c:A) IN ring_carrier k`)) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th])]);;

(* The map back is a left inverse                                            *)
let CURVE_REPARTITION_TRANSPORT_INVERSE = prove
 (`!k l l' (h:A->B) (h':A->C) u u' a.
        field_extension (k,l) h /\ ring_isomorphisms (l,l') (u,u') /\
        (!v. curve_place (k,l) h v ==> curve_place (k,l') h' (IMAGE u v)) /\
        a IN group_carrier(FST(curve_adele_space (k,l) h))
        ==> RESTRICTION {v | curve_place (k,l) h v}
              (\v. u'(RESTRICTION {w | curve_place (k,l') h' w}
                        (\w. u(a(IMAGE u' w))) (IMAGE u v))) = a`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `field_extension (k,l) (h:A->B)` THEN
  ASM_SIMP_TAC[CURVE_ADELE_SPACE_CARRIER; IN_ELIM_THM;
               IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN
  X_GEN_TAC `v:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_IMP) THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `u:B->C`; `u':C->B`;
                 `v:B->bool`] RING_ISOMORPHISMS_IMAGE_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)] THEN
  ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM]);;

(* Constant families go to constant families                                 *)
let CURVE_REPARTITION_TRANSPORT_CONSTANT = prove
 (`!k l l' (h:A->B) (h':A->C) (u:B->C) u' x.
        (!w. curve_place (k,l') h' w ==> curve_place (k,l) h (IMAGE u' w))
        ==> RESTRICTION {w | curve_place (k,l') h' w}
              (\w. u(RESTRICTION {v | curve_place (k,l) h v} (\v. x)
                       (IMAGE u' w))) =
            RESTRICTION {w | curve_place (k,l') h' w} (\w. u x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM]);;

(* The carrier of the repartitions as a ring carrier                         *)
let CURVE_ADELE_SPACE_CARRIER_RING = prove
 (`!k l (h:A->B).
        group_carrier(FST(curve_adele_space (k,l) h)) =
        ring_carrier(restricted_product_ring {w | curve_place (k,l) h w}
                       (\w. l) (\w. w))`,
  REWRITE_TAC[curve_adele_space; ALGEBRA_MODULE; RING_ADDITIVE_GROUP]);;

(* The A(D) condition along the bijection of places                          *)
let CURVE_ADELE_BDD_TRANSPORT_IFF = prove
 (`!k l l' (h:A->B) (h':A->C) (u:B->C) d d' a b.
        (!v. curve_place (k,l) h v ==> curve_place (k,l') h' (IMAGE u v)) /\
        (!w. curve_place (k,l') h' w
             ==> ?v. curve_place (k,l) h v /\ IMAGE u v = w) /\
        (!v. curve_place (k,l) h v ==> b(IMAGE u v) = u(a v)) /\
        (!v. curve_place (k,l) h v
             ==> (u(a v) = ring_0 l' <=> a v = ring_0 l)) /\
        (!v. curve_place (k,l) h v
             ==> curve_ord l' (IMAGE u v) (u(a v)) = curve_ord l v (a v)) /\
        (!v. curve_place (k,l) h v
             ==> dest_frag d' (IMAGE u v) = dest_frag d v)
        ==> ((!w. curve_place (k,l') h' w
                  ==> b w = ring_0 l' \/
                      &0 <= curve_ord l' w (b w) + dest_frag d' w) <=>
             (!v. curve_place (k,l) h v
                  ==> a v = ring_0 l \/
                      &0 <= curve_ord l v (a v) + dest_frag d v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `l:B ring`; `l':C ring`;
                 `h:A->B`; `h':A->C`; `u:B->C`;
                 `\w. (b:(C->bool)->C) w = ring_0 l' \/
                      &0 <= curve_ord l' w (b w) +
                            dest_frag (d':(C->bool)frag) w`]
    CURVE_FORALL_PLACE_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[]);;

(* MODULE_SPAN_RESTRICT for a module given as one variable                   *)
let MODULE_SPAN_RESTRICT_GEN = prove
 (`!r (M:B group#(A->B->B)) s.
        module_span r M s = module_span r M (group_carrier(FST M) INTER s)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MATCH_ACCEPT_TAC MODULE_SPAN_RESTRICT);;

(* Images of intersections along a bijection with an inverse                 *)
let IMAGE_INTER_BIJECTION = prove
 (`!(f:A->B) g s t s' t'.
        (!x. x IN s ==> f x IN t) /\ (!y. y IN t ==> g y IN s) /\
        (!y. y IN t ==> f(g y) = y) /\
        (!x. x IN s ==> (f x IN t' <=> x IN s'))
        ==> IMAGE f (s INTER s') = t INTER t'`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_INTER] THEN MESON_TAC[]);;

(* A module isomorphism matching the generators gives the same               *)
(* quotient dimension (with the finrank convention)                          *)
let QUOTIENT_SPAN_DIMENSION_TRANSPORT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f s t.
        module r M /\ module r N /\ module_isomorphism r (M,N) f /\
        IMAGE f (group_carrier(FST M) INTER s) = group_carrier(FST N) INTER t
        ==> (if finitely_generated_module r
                 (quotient_module N (module_span r N t))
             then module_dimension r (quotient_module N (module_span r N t))
             else 0) =
            (if finitely_generated_module r
                 (quotient_module M (module_span r M s))
             then module_dimension r (quotient_module M (module_span r M s))
             else 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (f:B->C) (module_span r (M:B group#(A->B->B)) s) =
    module_span r (N:C group#(A->C->C)) t`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[MODULE_SPAN_RESTRICT_GEN] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM; INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (M:B group#(A->B->B)) (module_span r M s) /\
    submodule r (N:C group#(A->C->C)) (module_span r N t)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `f:B->C`; `module_span r (M:B group#(A->B->B)) s`]
    ISOMORPHIC_QUOTIENT_MODULE_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `quotient_module (M:B group#(A->B->B)) (module_span r M s)`;
                 `quotient_module (N:C group#(A->C->C)) (module_span r N t)`]
    FINITELY_GENERATED_MODULE_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN DISCH_THEN(K ALL_TAC) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `g:(B->bool)->(C->bool)` o
    GEN_REWRITE_RULE I [ISOMORPHIC_MODULE_GEN]) THEN
  MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHISM THEN
  EXISTS_TAC `g:(B->bool)->(C->bool)` THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE]);;

(* The index of speciality of every transported divisor                      *)
let CURVE_SPECIALITY_INDEX_TRANSPORT_GEN = prove
 (`!k l l' (h:A->B) (h':A->C) u d.
        field_extension (k,l) h /\ field_extension (k,l') h' /\
        ring_isomorphism (l,l') u /\
        (!c. c IN ring_carrier k ==> u(h c) = h' c) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> curve_speciality_index (k,l') h'
              (frag_extend (\v. frag_of (IMAGE u v)) d) =
            curve_speciality_index (k,l) h d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `l:B ring`; `l':C ring`;
                 `h:A->B`; `h':A->C`; `I:A->A`; `u:B->C`]
    CURVE_PLACE_TRANSPORT) THEN
  ASM_REWRITE_TAC[RING_ISOMORPHISM_I; I_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `u':C->B` o REWRITE_RULE[ring_isomorphism] o
    check (fun th -> concl th = `ring_isomorphism (l:B ring,l':C ring) u`))
  THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_IMP) THEN
  SUBGOAL_THEN `ring_isomorphisms (l':C ring,l:B ring) (u',u)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_ISOMORPHISMS_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. curve_place (k,l) (h:A->B) v
        ==> IMAGE (u':C->B) (IMAGE (u:B->C) v) = v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `u:B->C`; `u':C->B`;
                   `v:B->bool`] RING_ISOMORPHISMS_IMAGE_SUBSET) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_IMP]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l') (h':A->C) w
        ==> curve_place (k,l) (h:A->B) (IMAGE (u':C->B) w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `v:B->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) o
      C MATCH_MP (ASSUME `curve_place (k,l') (h':A->C) w`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k ==> (u':C->B)((h':A->C) c) = (h:A->B) c`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o C MATCH_MP
     (ASSUME `(c:A) IN ring_carrier k`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier l ==> ((u:B->C) x = ring_0 l' <=> x = ring_0 l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. curve_place (k,l) (h:A->B) v
        ==> dest_frag (frag_extend (\v. frag_of (IMAGE (u:B->C) v)) d)
                      (IMAGE u v) =
            dest_frag d v`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:B->C`;
                   `d:(B->bool)frag`; `v:B->bool`]
      CURVE_DIVISOR_TRANSPORT_APPLY) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module k (curve_adele_space (k,l) (h:A->B)) /\
    module k (curve_adele_space (k,l') (h':A->C))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CURVE_ADELE_SPACE_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `h':A->C`;
                 `u:B->C`; `u':C->B`] CURVE_REPARTITION_TRANSPORT_HOMOMORPHISM)
                     THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(BETA_RULE(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `l:B ring`; `h':A->C`; `h:A->B`;
                 `u':C->B`; `u:B->C`] CURVE_REPARTITION_TRANSPORT_HOMOMORPHISM)
                     THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(BETA_RULE(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th))) THEN
  SUBGOAL_THEN
   `module_isomorphism k
     (curve_adele_space (k,l) (h:A->B),curve_adele_space (k,l') (h':A->C))
     (\a. RESTRICTION {w | curve_place (k,l') h' w}
            (\w. (u:B->C)(a(IMAGE (u':C->B) w))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`;
      `curve_adele_space (k,l') (h':A->C)`;
      `\a. RESTRICTION {w | curve_place (k,l') (h':A->C) w}
             (\w. (u:B->C)(a(IMAGE (u':C->B) w)))`;
      `\b. RESTRICTION {w | curve_place (k,l) (h:A->B) w}
             (\w. (u':C->B)(b(IMAGE (u:B->C) w)))`]
     MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CURVE_REPARTITION_TRANSPORT_INVERSE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CURVE_SPECIALITY_INDEX_ALT] THEN
  MATCH_MP_TAC QUOTIENT_SPAN_DIMENSION_TRANSPORT THEN
  EXISTS_TAC
   `\a. RESTRICTION {w | curve_place (k,l') (h':A->C) w}
          (\w. (u:B->C)(a(IMAGE (u':C->B) w)))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IMAGE_INTER_BIJECTION THEN
  EXISTS_TAC
   `\b. RESTRICTION {w | curve_place (k,l) (h:A->B) w}
          (\w. (u':C->B)(b(IMAGE (u:B->C) w)))` THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_REPARTITION_TRANSPORT_INVERSE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `a:(B->bool)->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!v. curve_place (k,l) (h:A->B) v ==> (a:(B->bool)->B) v IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(a:(B->bool)->B) IN group_carrier(FST(curve_adele_space (k,l) (h:A->B)))`
    THEN ASM_SIMP_TAC[CURVE_ADELE_SPACE_CARRIER; IN_ELIM_THM;
                      IN_CARTESIAN_PRODUCT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; curve_adele_bdd; IN_ELIM_THM;
              GSYM CURVE_ADELE_SPACE_CARRIER_RING] THEN
  ASM_SIMP_TAC[] THEN BINOP_TAC THENL
   [MATCH_MP_TAC CURVE_ADELE_BDD_TRANSPORT_IFF THEN EXISTS_TAC `u:B->C` THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(u':C->B) y` THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                   `h':A->C`; `u:B->C`; `u':C->B`; `a:(B->bool)->B`]
      CURVE_REPARTITION_TRANSPORT_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CURVE_REPARTITION_TRANSPORT_CONSTANT THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(u:B->C) x` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC CURVE_REPARTITION_TRANSPORT_CONSTANT THEN
        ASM_REWRITE_TAC[]]);;

let CURVE_SPECIALITY_INDEX_TRANSPORT = prove
 (`!k l l' (h:A->B) (h':A->C) u.
        field_extension (k,l) h /\ field_extension (k,l') h' /\
        ring_isomorphism (l,l') u /\
        (!c. c IN ring_carrier k ==> u(h c) = h' c)
        ==> curve_speciality_index (k,l') h' frag_0 = curve_speciality_index
            (k,l) h frag_0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `h':A->C`;
                 `u:B->C`; `frag_0:(B->bool)frag`]
    CURVE_SPECIALITY_INDEX_TRANSPORT_GEN) THEN
  ASM_REWRITE_TAC[FRAG_EXTEND_0; FREE_ABELIAN_GROUP; IN_ELIM_THM;
                  FRAG_SUPPORT_0; EMPTY_SUBSET]);;
