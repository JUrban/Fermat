(* ========================================================================= *)
(* Automorphisms of a function field acting on places, divisors and Pic0.    *)
(*                                                                           *)
(* A semilinear pair (s,t) is a ring automorphism s of l and t of k with s(h *)
(* c) = h(t c); an automorphism of l over k is the pair (s,I). The pair acts *)
(* on places by IMAGE s (CURVE_PLACE_IMAGE), preserving ord, degree and      *)
(* evaluation (CURVE_ORD_IMAGE, CURVE_PLACE_DEGREE_IMAGE, CURVE_EVAL_IMAGE); *)
(* on divisors by frag_extend (frag_of o IMAGE s), a group automorphism      *)
(* preserving degree and principal divisors; and on Pic0 by the image of     *)
(* cosets (CURVE_PIC0_IMAGE, CURVE_PIC0_IMAGE_COSET). curve_semilinear_group *)
(* (k,l) h is a subgroup of the product of the symmetric groups              *)
(* (CURVE_SEMILINEAR_GROUP); it acts on places, divisors and each Pic0[n]    *)
(* (CURVE_PIC0_TORSION_REPRESENTATION) and contains the Galois group of l    *)
(* over k as the pairs (s,I) (CURVE_SEMILINEAR_GROUP_GALOIS). Restriction    *)
(* along a map j is the comap {x | x IN ring_carrier l /\ j x IN w}          *)
(* (CURVE_PLACE_RESTRICT_IMAGE, CURVE_PLACE_RESTRICT_GALOIS).                *)
(* ========================================================================= *)
(* Pruned for this repository: 39 of the 44 theorems of this file are kept.  *)

needs "FLT/curvedivisor.ml";;
needs "Library/galois.ml";;

(* ------------------------------------------------------------------------- *)
(* The constant                                                              *)
(* ------------------------------------------------------------------------- *)

(* The pairs (s,t) of ring automorphisms of l and k with s(h c) = h(t c), as *)
(* a subgroup of the product of the symmetric groups (the form of            *)
(* Library/galois.ml's galois_group).                                        *)
let curve_semilinear_group = new_definition
 `curve_semilinear_group (k:A ring,l:B ring) (h:A->B) =
        subgroup_generated
         (prod_group (symmetric_group (ring_carrier l))
                     (symmetric_group (ring_carrier k)))
         {(s,t) | ring_automorphism l s /\ ring_automorphism k t /\
                  !c. c IN ring_carrier k ==> s(h c) = h(t c)}`;;

(* ------------------------------------------------------------------------- *)
(* Automorphism pairs acting on places, divisors and Pic0                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Transport of places along a ring automorphism of l                        *)
(* ------------------------------------------------------------------------- *)

let RING_ISOMORPHISMS_SELF_IMP = prove
 (`!(l:B ring) s s'.
        ring_isomorphisms (l,l) (s,s')
        ==> (!x. x IN ring_carrier l ==> s x IN ring_carrier l) /\
            (!x. x IN ring_carrier l ==> s' x IN ring_carrier l) /\
            (!x. x IN ring_carrier l ==> s'(s x) = x) /\
            (!x. x IN ring_carrier l ==> s(s' x) = x) /\
            s(ring_0 l) = ring_0 l /\ s'(ring_0 l) = ring_0 l`,
  REWRITE_TAC[ring_isomorphisms] THEN
  SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0]);;

let RING_ISOMORPHISMS_IMAGE_PREIMAGE = prove
 (`!(l:B ring) s s' w.
        ring_isomorphisms (l,l) (s,s') /\ w SUBSET ring_carrier l
        ==> IMAGE s w = {x | x IN ring_carrier l /\ s' x IN w}`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP) ASSUME_TAC) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  ASM_MESON_TAC[SUBSET]);;

let RING_ISOMORPHISMS_IMAGE_INVERSE = prove
 (`!(l:B ring) s s' w.
        ring_isomorphisms (l,l) (s,s') /\ w SUBSET ring_carrier l
        ==> IMAGE s' (IMAGE s w) = w /\ IMAGE s (IMAGE s' w) = w`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP) ASSUME_TAC) THEN
  REWRITE_TAC[GSYM IMAGE_o; EXTENSION; IN_IMAGE; o_THM] THEN
  ASM_MESON_TAC[SUBSET]);;

let RING_ISOMORPHISMS_IMAGE_INJ = prove
 (`!(l:B ring) s s' w w'.
        ring_isomorphisms (l,l) (s,s') /\
        w SUBSET ring_carrier l /\ w' SUBSET ring_carrier l
        ==> (IMAGE s w = IMAGE s w' <=> w = w')`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `IMAGE (s':B->B)`) THEN
  ASM_MESON_TAC[RING_ISOMORPHISMS_IMAGE_INVERSE]);;

let RING_ISOMORPHISMS_IN_IMAGE = prove
 (`!(l:B ring) s s' w x.
        ring_isomorphisms (l,l) (s,s') /\ w SUBSET ring_carrier l /\
        x IN ring_carrier l
        ==> (s x IN IMAGE s w <=> x IN w)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP)
    STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `x:B = y` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[];
    DISCH_TAC THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]]);;

let VALUATION_SUBRING_ISOMORPHISM_IMAGE = prove
 (`!(l:B ring) s s' w.
        ring_isomorphisms (l,l) (s,s') /\ valuation_subring l w
        ==> valuation_subring l (IMAGE s w) /\
            !m. maximal_ideal (subring_generated l w) m
                ==> maximal_ideal (subring_generated l (IMAGE s w))
                                  (IMAGE s m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `field_extension (l:B ring,l) s'` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
    ASM_MESON_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. maximal_ideal (subring_generated l w) m
        ==> valuation_subring l (IMAGE (s:B->B) w) /\
            maximal_ideal (subring_generated l (IMAGE s w)) (IMAGE s m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s':B->B`; `l:B ring`; `l:B ring`; `w:B->bool`;
                   `m:B->bool`] VALUATION_SUBRING_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(m:B->bool) SUBSET w` ASSUME_TAC THENL
     [ASM_MESON_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `w:B->bool`]
      RING_ISOMORPHISMS_IMAGE_PREIMAGE) THEN
    MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `m:B->bool`]
      RING_ISOMORPHISMS_IMAGE_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`) THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]);;

let VALUATION_SUBRING_DVR_ISOMORPHISM_IMAGE = prove
 (`!(l:B ring) s s' w.
        ring_isomorphisms (l,l) (s,s') /\ valuation_subring l w /\
        ~(w = ring_carrier l) /\ DVR(subring_generated l w)
        ==> valuation_subring l (IMAGE s w) /\
            ~(IMAGE s w = ring_carrier l) /\
            DVR(subring_generated l (IMAGE s w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `w:B->bool`]
    VALUATION_SUBRING_ISOMORPHISM_IMAGE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP) THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(w:B->bool = ring_carrier l)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:B->B) x IN IMAGE s w` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `x:B = y` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (w:B->bool)`;
                 `subring_generated l (IMAGE (s:B->B) w)`]
    ISOMORPHIC_RING_DVR) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC RING_ISOMORPHISM_IMP_ISOMORPHIC THEN
  EXISTS_TAC `s:B->B` THEN
  MATCH_MP_TAC RING_ISOMORPHISM_BETWEEN_SUBRINGS THEN
  ASM_MESON_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM]);;

let CURVE_PLACE_IMAGE = prove
 (`!k l (h:A->B) s t w.
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        curve_place (k,l) h w
        ==> curve_place (k,l) h (IMAGE s w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `s':B->B`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `t':A->A`) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `w:B->bool`]
    VALUATION_SUBRING_DVR_ISOMORPHISM_IMAGE) THEN
  ASM_SIMP_TAC[curve_place] THEN DISCH_THEN(K ALL_TAC) THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `(h:A->B)((t':A->A) c)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP o
    check (fun th -> concl th = `ring_isomorphisms (k,k) (t:A->A,t')`)) THEN
  ASM_SIMP_TAC[]);;

let CURVE_SEMILINEAR_PAIR_INVERSE = prove
 (`!k l (h:A->B) s s' t t'.
        ring_isomorphisms (l,l) (s,s') /\ ring_isomorphisms (k,k) (t,t') /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        (!c. c IN ring_carrier k ==> h c IN ring_carrier l)
        ==> ring_automorphism l s' /\ ring_automorphism k t' /\
            (!c. c IN ring_carrier k ==> s'(h c) = h(t' c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `s:B->B` THEN ASM_MESON_TAC[RING_ISOMORPHISMS_SYM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `t:A->A` THEN ASM_MESON_TAC[RING_ISOMORPHISMS_SYM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP o
    check (fun th -> concl th = `ring_isomorphisms (l,l) (s:B->B,s')`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP o
    check (fun th -> concl th = `ring_isomorphisms (k,k) (t:A->A,t')`)) THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(t':A->A) c IN ring_carrier k /\ t(t' c) = c`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c = s(h((t':A->A) c))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]);;

let CURVE_PLACE_IMAGE_INVERSE = prove
 (`!k l (h:A->B) s s' t w.
        ring_isomorphisms (l,l) (s,s') /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        curve_place (k,l) h w
        ==> curve_place (k,l) h (IMAGE s' w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `t':A->A` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism k (t:A->A)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `s':B->B`;
                 `t:A->A`; `t':A->A`] CURVE_SEMILINEAR_PAIR_INVERSE) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s':B->B`; `t':A->A`;
                 `w:B->bool`] CURVE_PLACE_IMAGE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ord, degree and evaluation at the image place                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_IMAGE = prove
 (`!k l (h:A->B) s w x.
        ring_automorphism l s /\ curve_place (k,l) h w /\ x IN ring_carrier l
        ==> curve_ord l (IMAGE s w) (s x) = curve_ord l w x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `s':B->B` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_CASES_TAC `x:B = ring_0 l` THENL
   [ASM_REWRITE_TAC[CURVE_ORD_0]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l) (\c:A. ring_0 l) (IMAGE (s:B->B) w)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `w:B->bool`]
      VALUATION_SUBRING_DVR_ISOMORPHISM_IMAGE) THEN
    ASM_SIMP_TAC[curve_place] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[IN_IMAGE] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_0 l:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN ring_carrier l /\ ~(y = ring_0 l)
          ==> s' y IN ring_carrier l /\ ~(s' y = ring_0 l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(y:B = ring_0 l)` THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `(s:B->B)((s':B->B) y)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `\c:A. ring_0 l:B`;
                 `IMAGE (s:B->B) w`; `\y:B. curve_ord l w ((s':B->B) y)`]
    CURVE_ORD_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(s':B->B)(ring_mul l a b) = ring_mul l (s' a) (s' b)`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; ring_isomorphisms];
        ALL_TAC] THEN
      MATCH_MP_TAC CURVE_ORD_MUL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
        CURVE_ORD_EQ_1) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `t0:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(s:B->B) t0` THEN ASM_SIMP_TAC[] THEN
      DISCH_TAC THEN UNDISCH_TAC `curve_ord l w (t0:B) = &1` THEN
      SUBGOAL_THEN `t0:B = ring_0 l` SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS `(s':B->B)((s:B->B) t0)` THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
        REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC];
      X_GEN_TAC `y:B` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `w:B->bool`]
        RING_ISOMORPHISMS_IMAGE_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CURVE_PLACE_MEM_ORD THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `(s:B->B) x`)] THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(x:B = ring_0 l)` THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `(s':B->B)((s:B->B) x)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    SIMP_TAC[]]);;

let CURVE_PLACE_DEGREE_IMAGE = prove
 (`!k l (h:A->B) s t w.
        field_extension (k,l) h /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        curve_place (k,l) h w
        ==> curve_place_degree (k,l) h (IMAGE s w) =
            curve_place_degree (k,l) h w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) (IMAGE (s:B->B) w)` ASSUME_TAC
  THENL [ASM_SMT_TAC[CURVE_PLACE_IMAGE]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `s':B->B` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism l (s:B->B)`)) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `t':A->A` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism k (t:A->A)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP o
    check (fun th -> concl th = `ring_isomorphisms (l,l) (s:B->B,s')`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP o
    check (fun th -> concl th = `ring_isomorphisms (k,k) (t:A->A,t')`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) w`)) THEN
  ABBREV_TAC
   `m = {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l w) (m:B->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_MAXIMAL_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated l (IMAGE (s:B->B) w)) (IMAGE s m)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `w:B->bool`]
      VALUATION_SUBRING_ISOMORPHISM_IMAGE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_PLACE_DEGREE_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `IMAGE (s:B->B) w`;
                 `IMAGE (s:B->B) m`] CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`subring_generated l (w:B->bool)`;
                 `subring_generated l (IMAGE (s:B->B) w)`; `s:B->B`;
                 `m:B->bool`] RING_ISOMORPHISM_QUOTIENT_RING_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    MATCH_MP_TAC RING_ISOMORPHISM_BETWEEN_SUBRINGS THEN
    ASM_SMT_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM];
    DISCH_THEN(X_CHOOSE_THEN `g:(B->bool)->(B->bool)` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `field(quotient_ring (subring_generated l w) (m:B->bool)) /\
    field(quotient_ring (subring_generated l (IMAGE (s:B->B) w))
                        (IMAGE s m))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_coset (subring_generated l w) m o (h:A->B)`;
    `g:(B->bool)->(B->bool)`; `k:A ring`;
    `quotient_ring (subring_generated l w) (m:B->bool)`;
    `quotient_ring (subring_generated l (IMAGE (s:B->B) w)) (IMAGE s m)`]
   EXTENSION_DEGREE_TOWER_LAW) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESIDUE_FIELD_EXTENSION THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[field_extension; RING_ISOMORPHISM_IMP_MONOMORPHISM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`g:(B->bool)->(B->bool)`;
    `quotient_ring (subring_generated l w) (m:B->bool)`;
    `quotient_ring (subring_generated l (IMAGE (s:B->B) w)) (IMAGE s m)`]
   EXTENSION_DEGREE_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
  SUBGOAL_THEN `ring_carrier (subring_generated l w) = (w:B->bool)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN X_GEN_TAC `y:B->bool` THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `(t':A->A) c` THEN ASM_SIMP_TAC[];
    EXISTS_TAC `(t:A->A) c` THEN ASM_SIMP_TAC[]]);;

let CURVE_EVAL_IMAGE = prove
 (`!k l (h:A->B) s t w x.
        field_extension (k,l) h /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        curve_place (k,l) h w /\ curve_place_degree (k,l) h w = 1 /\
        x IN ring_carrier l
        ==> curve_eval (k,l) h (IMAGE s w) (s x) = t(curve_eval (k,l) h w x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) (IMAGE (s:B->B) w)` ASSUME_TAC
  THENL [ASM_SMT_TAC[CURVE_PLACE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,k) (t:A->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,l) (s:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->A)(ring_0 k) = ring_0 k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `s':B->B` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism l (s:B->B)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) w`)) THEN
  ASM_CASES_TAC `(x:B) IN w` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `w:B->bool`; `x:B`]
      RING_ISOMORPHISMS_IN_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[curve_eval]] THEN
  ABBREV_TAC
   `m = {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l w) (m:B->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_MAXIMAL_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated l (IMAGE (s:B->B) w)) (IMAGE s m)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `w:B->bool`]
      VALUATION_SUBRING_ISOMORPHISM_IMAGE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_EVAL_UNIQUE THEN EXISTS_TAC `IMAGE (s:B->B) m` THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) w x` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l ((h:A->B) c) x IN m` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC CURVE_EVAL_IN_IDEAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    SUBGOAL_THEN `(h:A->B)((t:A->A) c) = s(h c)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `s:B->B`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Restriction along a ring homomorphism j                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_RESTRICT_IMAGE = prove
 (`!l l' (j:B->C) s s' w.
        ring_homomorphism(l,l') j /\
        ring_automorphism l s /\ ring_automorphism l' s' /\
        (!x. x IN ring_carrier l ==> s'(j x) = j(s x)) /\
        w SUBSET ring_carrier l'
        ==> {x | x IN ring_carrier l /\ j x IN IMAGE s' w} =
            IMAGE s {x | x IN ring_carrier l /\ j x IN w}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_TAC `u:B->B`) (CONJUNCTS_THEN2 (X_CHOOSE_TAC `u':C->C`)
    STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP o
    check (fun th -> concl th = `ring_isomorphisms (l,l) (s:B->B,u)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP o
    check (fun th -> concl th = `ring_isomorphisms (l',l') (s':C->C,u')`)) THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier l ==> (j:B->C) x IN ring_carrier l'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier l'` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `(u:B->B) x` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(s':C->C)((j:B->C)((u:B->B) x)) = s' y` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(j:B->C)((u:B->B) x) = y`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    TRANS_TAC EQ_TRANS `(u':C->C)((s':C->C)((j:B->C)((u:B->B) x)))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `(j:B->C) y` THEN ASM_SIMP_TAC[]]);;

let CURVE_PLACE_RESTRICT_GALOIS = prove
 (`!l l' (j:B->C) s w.
        ring_homomorphism(l,l') j /\ ring_automorphism l' s /\
        (!x. x IN ring_carrier l ==> s(j x) = j x) /\ w SUBSET ring_carrier l'
        ==> {x | x IN ring_carrier l /\ j x IN IMAGE s w} =
            {x | x IN ring_carrier l /\ j x IN w}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `I:B->B`; `s:C->C`;
                 `w:C->bool`] CURVE_PLACE_RESTRICT_IMAGE) THEN
  ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM; IMAGE_I]);;

(* At g . f (the form with the inverse of g is CURVE_ORD_SEMILINEAR_ALONG)  *)
let CURVE_ORD_IMAGE_ALONG = prove
 (`!k l l' (h':A->C) (j:B->C) s s' w x.
        ring_homomorphism(l,l') j /\
        ring_automorphism l s /\ ring_automorphism l' s' /\
        (!y. y IN ring_carrier l ==> s'(j y) = j(s y)) /\
        curve_place (k,l') h' w /\ x IN ring_carrier l
        ==> curve_ord l' (IMAGE s' w) (j(s x)) = curve_ord l' w (j x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(j:B->C)((s:B->B) x) = s'(j x)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CURVE_ORD_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h':A->C`] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Divisors and principal divisors                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_IMAGE_GEN = prove
 (`!k l (h:A->B) u d.
        (!w. curve_place (k,l) h w ==> curve_place (k,l) h (IMAGE u w)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> frag_extend (frag_of o IMAGE u) d IN
            group_carrier(free_abelian_group {w | curve_place (k,l) h w})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  W(MP_TAC o PART_MATCH lhand FRAG_SUPPORT_FRAG_EXTEND o lhand o snd) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] SUBSET_TRANS) THEN
  REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; o_THM; FRAG_SUPPORT_OF;
              SING_SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `a:B->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]);;

let CURVE_DIVISOR_IMAGE = prove
 (`!k l (h:A->B) s t d.
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> frag_extend (frag_of o IMAGE s) d IN
            group_carrier(free_abelian_group {w | curve_place (k,l) h w})`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_DIVISOR_IMAGE_GEN THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `t:A->A` THEN
  ASM_REWRITE_TAC[]);;

let CURVE_DIVISOR_IMAGE_APPLY = prove
 (`!k l (h:A->B) s d w.
        ring_automorphism l s /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_place (k,l) h w
        ==> dest_frag (frag_extend (frag_of o IMAGE s) d) (IMAGE s w) =
            dest_frag d w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `s':B->B`) MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`w:B->bool`,`w:B->bool`) THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  SPEC_TAC(`d:(B->bool)frag`,`d:(B->bool)frag`) THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF; o_THM;
              DEST_FRAG_0; DEST_FRAG_SUB; DEST_FRAG_OF; IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `a:B->bool` THEN DISCH_TAC THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `v:B->bool`;
                 `a:B->bool`] RING_ISOMORPHISMS_IMAGE_INJ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[]);;

let CURVE_DIVISOR_IMAGE_SINGLE = prove
 (`!(s:B->B) w n.
        frag_extend (frag_of o IMAGE s) (frag_cmul n (frag_of w)) =
        frag_cmul n (frag_of (IMAGE s w))`,
  REWRITE_TAC[FRAG_EXTEND_CMUL; FRAG_EXTEND_OF; o_THM]);;

let CURVE_DIVISOR_DEGREE_IMAGE = prove
 (`!k l (h:A->B) s t d.
        field_extension (k,l) h /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> curve_divisor_degree (k,l) h (frag_extend (frag_of o IMAGE s) d) =
            curve_divisor_degree (k,l) h d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e ==> f <=>
                    a /\ b /\ c /\ d ==> e ==> f`] THEN
  STRIP_TAC THEN SPEC_TAC(`d:(B->bool)frag`,`d:(B->bool)frag`) THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF; o_THM;
              CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF;
              IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC CURVE_PLACE_DEGREE_IMAGE THEN EXISTS_TAC `t:A->A` THEN
  ASM_REWRITE_TAC[]);;

let CURVE_PRINCIPAL_DIVISORS_IMAGE = prove
 (`!k l (h:A->B) s t d.
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        d IN curve_principal_divisors (k,l) h
        ==> frag_extend (frag_of o IMAGE s) d IN
            curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC))))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `t:A->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `s':B->B` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism l (s:B->B)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_SELF_IMP) THEN
  EXISTS_TAC `(s:B->B) x` THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(x:B = ring_0 l)` THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `(s':B->B)((s:B->B) x)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) (IMAGE (s':B->B) w)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE_INVERSE THEN
    MAP_EVERY EXISTS_TAC [`s:B->B`; `t:A->A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `w = IMAGE (s:B->B) (IMAGE s' w)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `w:B->bool`]
      RING_ISOMORPHISMS_IMAGE_INVERSE) THEN
    ASM_SMT_TAC[CURVE_PLACE_IMP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                 `d:(B->bool)frag`; `IMAGE (s':B->B) w`]
    CURVE_DIVISOR_IMAGE_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                 `IMAGE (s':B->B) w`; `x:B`] CURVE_ORD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let FRAG_EXTEND_IMAGE_INVERSE = prove
 (`!(l:B ring) s s' d.
        ring_isomorphisms (l,l) (s,s') /\
        (!w. w IN frag_support d ==> w SUBSET ring_carrier l)
        ==> frag_extend (frag_of o IMAGE s')
              (frag_extend (frag_of o IMAGE s) d) = d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FRAG_EXTEND_COMPOSE] THEN
  GEN_REWRITE_TAC RAND_CONV [FRAG_EXPANSION] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  AP_TERM_TAC THEN ASM_MESON_TAC[RING_ISOMORPHISMS_IMAGE_INVERSE]);;

let CURVE_DIVISOR_IMAGE_INVERSE = prove
 (`!k l (h:A->B) s s' d.
        ring_isomorphisms (l,l) (s,s') /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> frag_extend (frag_of o IMAGE s')
              (frag_extend (frag_of o IMAGE s) d) = d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
  STRIP_TAC THEN MATCH_MP_TAC FRAG_EXTEND_IMAGE_INVERSE THEN
  EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[CURVE_PLACE_IMP]);;

(* ------------------------------------------------------------------------- *)
(* Pic0                                                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_SUBGROUP_IMAGE = prove
 (`!k l (h:A->B) s t d.
        field_extension (k,l) h /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        d IN curve_principal_divisors (k,l) h INTER
             {e | curve_divisor_degree (k,l) h e = &0}
        ==> frag_extend (frag_of o IMAGE s) d IN
            curve_principal_divisors (k,l) h INTER
            {e | curve_divisor_degree (k,l) h e = &0}`,
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC CURVE_PRINCIPAL_DIVISORS_IMAGE THEN EXISTS_TAC `t:A->A` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
                   `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(d:(B->bool)frag) IN curve_principal_divisors (k,l) (h:A->B)`
    THEN
    SIMP_TAC[curve_principal_divisors; IN_ELIM_THM]]);;

let CURVE_PIC0_SUBGROUP_IMAGE_EQ = prove
 (`!k l (h:A->B) s t.
        field_extension (k,l) h /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c))
        ==> IMAGE (frag_extend (frag_of o IMAGE s))
              (curve_principal_divisors (k,l) h INTER
               {e | curve_divisor_degree (k,l) h e = &0}) =
            curve_principal_divisors (k,l) h INTER
            {e | curve_divisor_degree (k,l) h e = &0}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `s':B->B` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism l (s:B->B)`)) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `t':A->A` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism k (t:A->A)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `s':B->B`;
                 `t:A->A`; `t':A->A`] CURVE_SEMILINEAR_PAIR_INVERSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    STRIP_TAC] THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THEN X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THENL
   [MATCH_MP_TAC CURVE_PIC0_SUBGROUP_IMAGE THEN EXISTS_TAC `t:A->A` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `frag_extend (frag_of o IMAGE (s':B->B)) d` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_DIVISOR_IMAGE_INVERSE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_ISOMORPHISMS_SYM]; ALL_TAC] THEN
      UNDISCH_TAC
       `(d:(B->bool)frag) IN curve_principal_divisors (k,l) (h:A->B) INTER
        {e | curve_divisor_degree (k,l) h e = &0}` THEN
      SIMP_TAC[curve_principal_divisors; IN_ELIM_THM; IN_INTER];
      MATCH_MP_TAC CURVE_PIC0_SUBGROUP_IMAGE THEN EXISTS_TAC `t':A->A` THEN
      ASM_REWRITE_TAC[]]]);;

let FRAG_EXTEND_IMAGE_RIGHT_COSET = prove
 (`!(f:A->A frag) (s:A->bool) n d.
        IMAGE (frag_extend f) n = n
        ==> IMAGE (frag_extend f) (right_coset (free_abelian_group s) n d) =
            right_coset (free_abelian_group s) n (frag_extend f d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE] THEN DISCH_TAC THEN
  REWRITE_TAC[right_coset; group_setmul; FREE_ABELIAN_GROUP; IN_ELIM_THM;
              IN_SING] THEN
  ASM_MESON_TAC[FRAG_EXTEND_ADD]);;

let CURVE_PIC0_IMAGE_COSET = prove
 (`!k l (h:A->B) s t d.
        field_extension (k,l) h /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> IMAGE (frag_extend (frag_of o IMAGE s))
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {e | curve_divisor_degree (k,l) h e = &0}) d) =
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {e | curve_divisor_degree (k,l) h e = &0})
               (frag_extend (frag_of o IMAGE s) d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FRAG_EXTEND_IMAGE_RIGHT_COSET THEN
  MATCH_MP_TAC CURVE_PIC0_SUBGROUP_IMAGE_EQ THEN EXISTS_TAC `t:A->A` THEN
  ASM_REWRITE_TAC[]);;

let CURVE_PIC0_IMAGE_HOMOMORPHISM = prove
 (`!k l (h:A->B) s t.
        field_extension (k,l) h /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c))
        ==> group_homomorphism (curve_pic0 (k,l) h,curve_pic0 (k,l) h)
                               (IMAGE (frag_extend (frag_of o IMAGE s)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier
              (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> frag_extend (frag_of o IMAGE (s:B->B)) d IN
            group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
            curve_divisor_degree (k,l) h
              (frag_extend (frag_of o IMAGE s) d) = &0 /\
            IMAGE (frag_extend (frag_of o IMAGE s))
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {e | curve_divisor_degree (k,l) h e = &0}) d) =
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {e | curve_divisor_degree (k,l) h e = &0})
               (frag_extend (frag_of o IMAGE s) d)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
                   `d:(B->bool)frag`] CURVE_PIC0_IMAGE_COSET) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
                   `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_IMAGE) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
                   `d:(B->bool)frag`] CURVE_DIVISOR_IMAGE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d e. d IN group_carrier
                (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
          curve_divisor_degree (k,l) h d = &0 /\
          e IN group_carrier
                (free_abelian_group {w | curve_place (k,l) h w}) /\
          curve_divisor_degree (k,l) h e = &0
          ==> frag_add d e IN
              group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
              curve_divisor_degree (k,l) h (frag_add d e) = &0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID] THEN
    ASM_MESON_TAC[GROUP_MUL; FREE_ABELIAN_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[CURVE_PIC0] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN REPEAT DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `frag_extend (frag_of o IMAGE (s:B->B)) d` THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `d:(B->bool)frag` THEN REPEAT DISCH_TAC THEN
    X_GEN_TAC `e:(B->bool)frag` THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[CURVE_PIC0_MUL; FRAG_EXTEND_ADD]]);;

let CURVE_PIC0_IMAGE = prove
 (`!k l (h:A->B) s t.
        field_extension (k,l) h /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c))
        ==> group_automorphism (curve_pic0 (k,l) h)
                               (IMAGE (frag_extend (frag_of o IMAGE s)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `s':B->B` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism l (s:B->B)`)) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `t':A->A` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism k (t:A->A)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `s':B->B`;
                 `t:A->A`; `t':A->A`] CURVE_SEMILINEAR_PAIR_INVERSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    STRIP_TAC] THEN
  REWRITE_TAC[group_automorphism; group_isomorphism; group_isomorphisms] THEN
  EXISTS_TAC `IMAGE (frag_extend (frag_of o IMAGE (s':B->B)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN EXISTS_TAC `t:A->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN EXISTS_TAC `t':A->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_PIC0] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  CONJ_TAC THEN X_GEN_TAC `d:(B->bool)frag` THEN REPEAT DISCH_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
                   `d:(B->bool)frag`] CURVE_PIC0_IMAGE_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s':B->B`; `t':A->A`;
                   `frag_extend (frag_of o IMAGE (s:B->B)) d`]
      CURVE_PIC0_IMAGE_COSET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `t:A->A` THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
                       `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_IMAGE) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC CURVE_DIVISOR_IMAGE_INVERSE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s':B->B`; `t':A->A`;
                   `d:(B->bool)frag`] CURVE_PIC0_IMAGE_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
                   `frag_extend (frag_of o IMAGE (s':B->B)) d`]
      CURVE_PIC0_IMAGE_COSET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `t':A->A` THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s':B->B`;
                       `t':A->A`; `d:(B->bool)frag`]
          CURVE_DIVISOR_DEGREE_IMAGE) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC CURVE_DIVISOR_IMAGE_INVERSE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_ISOMORPHISMS_SYM]]);;

let CURVE_PIC0_TORSION_IMAGE = prove
 (`!k l (h:A->B) s t n x.
        field_extension (k,l) h /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h)
        ==> group_pow (curve_pic0 (k,l) h)
             (IMAGE (frag_extend (frag_of o IMAGE s)) x) n =
            group_id(curve_pic0 (k,l) h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`]
    CURVE_PIC0_IMAGE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:(B->bool)frag->bool`; `n:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SMT_TAC[group_homomorphism]);;

(* ------------------------------------------------------------------------- *)
(* The group of semilinear automorphisms                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_SEMILINEAR_SUBGROUP = prove
 (`!k l (h:A->B).
        {(s,t) | s permutes ring_carrier l /\ t permutes ring_carrier k /\
                 ring_automorphism l s /\ ring_automorphism k t /\
                 !c. c IN ring_carrier k ==> s(h c) = h(t c)}
        subgroup_of
        prod_group (symmetric_group (ring_carrier l))
                   (symmetric_group (ring_carrier k))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[subgroup_of; PROD_GROUP; SYMMETRIC_GROUP; SUBSET;
              FORALL_PAIR_THM] THEN
  REWRITE_TAC[IN_ELIM_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  SIMP_TAC[PERMUTES_I; RING_AUTOMORPHISM_I; I_THM] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:B->B`; `t:A->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s:B->B`; `ring_carrier(l:B ring)`] PERMUTES_INVERSES) THEN
    MP_TAC(ISPECL [`t:A->A`; `ring_carrier(k:A ring)`] PERMUTES_INVERSES) THEN
    ASM_SIMP_TAC[PERMUTES_INVERSE] THEN REPEAT STRIP_TAC THENL
     [REWRITE_TAC[ring_automorphism] THEN
      MATCH_MP_TAC RING_ISOMORPHISM_INVERSE THEN
      EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[GSYM ring_automorphism];
      REWRITE_TAC[ring_automorphism] THEN
      MATCH_MP_TAC RING_ISOMORPHISM_INVERSE THEN
      EXISTS_TAC `t:A->A` THEN ASM_REWRITE_TAC[GSYM ring_automorphism];
      UNDISCH_TAC
       `!c. c IN ring_carrier k ==> (s:B->B)((h:A->B) c) = h((t:A->A) c)` THEN
      DISCH_THEN(MP_TAC o SPEC `inverse (t:A->A) c`) THEN
      ASM_SIMP_TAC[PERMUTES_IN_IMAGE; PERMUTES_INVERSE] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`s:B->B`; `t:A->A`; `s':B->B`; `t':A->A`] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[PERMUTES_COMPOSE; RING_AUTOMORPHISM_COMPOSE; o_THM] THEN
    ASM_MESON_TAC[PERMUTES_IN_IMAGE]]);;

let CARRIER_SUBGROUP_GENERATED_INTER = prove
 (`!G (s:A->bool) u.
        u subgroup_of G /\ group_carrier G INTER s = u
        ==> group_carrier(subgroup_generated G s) = u`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[SUBGROUP_GENERATED_RESTRICT] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let CURVE_SEMILINEAR_GROUP = prove
 (`!k l (h:A->B).
        group_carrier(curve_semilinear_group (k,l) h) =
          {(s,t) | s permutes ring_carrier l /\ t permutes ring_carrier k /\
                   ring_automorphism l s /\ ring_automorphism k t /\
                   !c. c IN ring_carrier k ==> s(h c) = h(t c)} /\
        group_id(curve_semilinear_group (k,l) h) = (I,I) /\
        (!s t s' t'. group_mul(curve_semilinear_group (k,l) h) (s,t) (s',t') =
                     (s o s',t o t')) /\
        (!s t. group_inv(curve_semilinear_group (k,l) h) (s,t) =
               (inverse s,inverse t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_semilinear_group] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_INTER THEN
    REWRITE_TAC[CURVE_SEMILINEAR_SUBGROUP] THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_INTER; PROD_GROUP;
                SYMMETRIC_GROUP; IN_CROSS] THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM; IN_ELIM_THM] THEN CONV_TAC TAUT;
    REWRITE_TAC[SUBGROUP_GENERATED; PROD_GROUP; SYMMETRIC_GROUP]]);;

let IN_CURVE_SEMILINEAR_GROUP = prove
 (`!k l (h:A->B) g.
        g IN group_carrier(curve_semilinear_group (k,l) h) <=>
        FST g permutes ring_carrier l /\ SND g permutes ring_carrier k /\
        ring_automorphism l (FST g) /\ ring_automorphism k (SND g) /\
        !c. c IN ring_carrier k ==> FST g (h c) = h(SND g c)`,
  REWRITE_TAC[FORALL_PAIR_THM; CURVE_SEMILINEAR_GROUP; IN_ELIM_PAIR_THM]);;

let FRAG_EXTEND_IMAGE_I = prove
 (`frag_extend (frag_of o IMAGE (I:A->A)) = I`,
  REWRITE_TAC[FUN_EQ_THM; I_THM] THEN X_GEN_TAC `d:(A->bool)frag` THEN
  GEN_REWRITE_TAC RAND_CONV [FRAG_EXPANSION] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM; IMAGE_I]);;

let FRAG_EXTEND_IMAGE_COMPOSE = prove
 (`!(s:A->A) (s':A->A).
        frag_extend (frag_of o IMAGE (s o s')) =
        frag_extend (frag_of o IMAGE s) o frag_extend (frag_of o IMAGE s')`,
  REWRITE_TAC[FUN_EQ_THM; o_THM; FRAG_EXTEND_COMPOSE] THEN
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; IMAGE_o]);;

let CURVE_PLACE_SEMILINEAR_ACTION = prove
 (`!k l (h:A->B).
        group_action (curve_semilinear_group (k,l) h)
                     {w | curve_place (k,l) h w} (\g w. IMAGE (FST g) w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_action; FORALL_PAIR_THM] THEN
  REWRITE_TAC[CURVE_SEMILINEAR_GROUP; FST] THEN
  REWRITE_TAC[IN_ELIM_PAIR_THM; IN_ELIM_THM; IMAGE_I; IMAGE_o] THEN
  SMT_TAC[CURVE_PLACE_IMAGE]);;

let CURVE_DIVISOR_SEMILINEAR_ACTION = prove
 (`!k l (h:A->B).
        group_action (curve_semilinear_group (k,l) h)
         (group_carrier(free_abelian_group {w | curve_place (k,l) h w}))
         (\g. frag_extend (frag_of o IMAGE (FST g)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_action; FORALL_PAIR_THM] THEN
  REWRITE_TAC[CURVE_SEMILINEAR_GROUP; FST] THEN
  REWRITE_TAC[IN_ELIM_PAIR_THM; FRAG_EXTEND_IMAGE_I;
              FRAG_EXTEND_IMAGE_COMPOSE; I_THM; o_THM] THEN
  SMT_TAC[CURVE_DIVISOR_IMAGE]);;
