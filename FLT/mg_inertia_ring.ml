(* ========================================================================= *)
(* The ring of inertia of a valuation ring: the valuation ring is integral   *)
(* over it, and the decomposition group maps it onto itself.                 *)
(*                                                                           *)
(* Setting: h : k -> l an algebraic extension of fields, v a valuation       *)
(* subring of l with maximal ideal m. The decomposition group of m is the    *)
(* stabilizer of v in the Galois group, the inertia group is its subgroup of *)
(* the elements that act trivially on v modulo m (VALUATION_SUBRING_         *)
(* DECOMPOSITION_GROUP, VALUATION_SUBRING_INERTIA_GROUP). The ring of        *)
(* inertia is                                                                *)
(*   v INTER fixed_field l (group_carrier (inertia_group (k,l) h             *)
(*                                          (subring_generated l v) m)),     *)
(* the valuation ring of the fixed field of the inertia group. For an        *)
(* algebraic closure of the rationals and a place over p it is the discrete  *)
(* valuation ring with prime element p of QBAR_INERTIA_DVR_DATUM_FIXED.      *)
(*                                                                           *)
(*  - VALUATION_SUBRING_INERTIA_GROUP_CONJUGATE: the inertia group is stable *)
(*    under conjugation by the decomposition group, for every base field     *)
(*    (inverse sg o ta o sg lies in it for ta in it, sg in the               *)
(*    decomposition group).                                                  *)
(*  - VALUATION_SUBRING_INERTIA_RING_STABLE: every element of the            *)
(*    decomposition group maps the ring of inertia onto itself.              *)
(*  - INTEGRAL_ELEMENT_GALOIS_STABLE_SUBRING: for a subgroup G of the        *)
(*    Galois group of an algebraic extension whose elements map a subring v  *)
(*    onto itself, v is integral over v INTER fixed_field l G (the orbit of  *)
(*    an element of v is finite and lies in v; INTEGRAL_ELEMENT_FROM_        *)
(*    INVARIANT_ORBIT).                                                      *)
(*  - VALUATION_SUBRING_INERTIA_RING_INTEGRAL: the valuation ring is         *)
(*    integral over its ring of inertia.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

let mg_inertia_ring_saved_tie = !type_invention_error;;
(* The second needs line is read under the order of the numeral priorities  *)
(* of its own fresh load (real, num, int): the three files of its closure    *)
(* that the first line does not bring are then read as there.                *)
type_invention_error := false;;
needs "FLT/mg_loc_groups.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/muadamssubalg.ml";;
type_invention_error := mg_inertia_ring_saved_tie;;

let mg_inertia_ring_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A subring v of an algebraic extension l of k that a subgroup G of the     *)
(* Galois group maps onto itself is integral over                            *)
(* v INTER fixed_field l G. The orbit of an element of v under G is finite   *)
(* and lies in v, and the elements of v fixed by G lie in the smaller ring.  *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_GALOIS_STABLE_SUBRING = prove
 (`!(h:A->B) k l v G z.
        algebraic_extension (k,l) h /\ v subring_of l /\
        G subgroup_of galois_group(k,l) h /\
        (!f. f IN G ==> IMAGE f v = v) /\
        z IN v
        ==> integral_element
             (subring_generated l (v INTER fixed_field l G),l) (\x. x) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[subgroup_of; CONJUNCT2 GALOIS_GROUP; SUBSET] o
    check (fun th -> can (find_term (fun t ->
       is_const t && fst(dest_const t) = "subgroup_of")) (concl th))) THEN
  SUBGOAL_THEN `(v INTER fixed_field l (G:(B->B)->bool)) subring_of l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBFIELD_IMP_SUBRING_OF THEN
    MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
    MATCH_MP_TAC(ISPECL [`h:A->B`; `f:B->B`; `k:A ring`; `l:B ring`]
      GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN v ==> y IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:B->bool) subring_of l` THEN
    REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_INVARIANT_ORBIT THEN
  MAP_EVERY EXISTS_TAC
   [`v:B->bool`; `G:(B->B)->bool`; `{(f:B->B) z | f IN G}`] THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{(f:B->B) z | f IN group_carrier(galois_group(k,l) (h:A->B))}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_ORBIT_FINITE THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `f:B->B` THEN
      DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `f:B->B` THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `I:B->B` THEN
    ASM_REWRITE_TAC[I_THM];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `f:B->B` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`f:B->B`; `v:B->bool`; `z:B`] FUN_IN_IMAGE) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `ta:B->B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`h:A->B`; `ta:B->B`; `k:A ring`; `l:B ring`]
        GALOIS_GROUP_RING_HOMOMORPHISM) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `(ta:B->B) o (f:B->B)` THEN ASM_SIMP_TAC[o_THM];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `f:B->B` THEN
      DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(inverse (ta:B->B) o (f:B->B)) z` THEN CONJ_TAC THENL
       [REWRITE_TAC[o_THM] THEN
        MP_TAC(ISPECL [`h:A->B`; `ta:B->B`; `k:A ring`; `l:B ring`]
          GALOIS_GROUP_PERMUTES) THEN
        ASM_SIMP_TAC[] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INVERSES th]);
        REWRITE_TAC[IN_ELIM_THM] THEN
        EXISTS_TAC `inverse (ta:B->B) o (f:B->B)` THEN ASM_SIMP_TAC[]]];
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subring_generated l (v INTER fixed_field l (G:(B->B)->bool))`;
      `l:B ring`; `\x:B. x`; `y:B`] INTEGRAL_ELEMENT_IMAGE) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_INTER;
                 IN_FIXED_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The valuation ring is integral over its ring of inertia.                  *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_INERTIA_RING_INTEGRAL = prove
 (`!(h:A->B) k l v m z.
        algebraic_extension (k,l) h /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        z IN v
        ==> integral_element
             (subring_generated l
               (v INTER
                fixed_field l
                 (group_carrier
                   (inertia_group(k,l) h (subring_generated l v) m))),l)
             (\x. x) z`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `l:B ring`; `v:B->bool`;
    `group_carrier
      (inertia_group(k:A ring,l:B ring) h (subring_generated l v) m)`;
    `z:B`] INTEGRAL_ELEMENT_GALOIS_STABLE_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[valuation_subring];
    REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED];
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:B->bool`;
                   `m:B->bool`] VALUATION_SUBRING_INERTIA_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_inertia_ring_saved_interface;;
type_invention_error := mg_inertia_ring_saved_tie;;
