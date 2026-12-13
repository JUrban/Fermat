(* ========================================================================= *)
(* THE DECOMPOSITION GROUP OF A PLACE OF AN ALGEBRAIC CLOSURE OF THE         *)
(* RATIONALS ACTING ON THE TWO CHARTS OF X_0(N q).                           *)
(*                                                                           *)
(* k0 is a field algebraic over the rationals (through hq), (v,m) a          *)
(* valuation ring of k0 with its maximal ideal over the prime q, and red a   *)
(* residue map of v into a field k (a ring homomorphism with kernel m).      *)
(* The elements sg of the decomposition group of m act on the Laurent        *)
(* series over k0 through their coefficients (laurent_coeffmap (k0,k0) sg),  *)
(* and so on the function field of X_0(N q) over k0.                         *)
(*                                                                           *)
(* General facts on a valuation subring v of a field with its maximal ideal  *)
(* m and a group of automorphisms:                                           *)
(*  - an element of the decomposition group of m maps v onto v and m onto m  *)
(*    (DECOMPOSITION_GROUP_VALUATION_SUBRING_STABLE);                        *)
(*  - an absolute value with unit ball v is kept by every element of the     *)
(*    decomposition group that fixes one nonzero element of m: the two       *)
(*    absolute values abv and abv o sg have the same unit ball, so one is a  *)
(*    power of the other (ABSOLUTE_VALUE_EQUIVALENT_LE), and the exponent    *)
(*    is 1 at the fixed element                                              *)
(*    (ABSOLUTE_VALUE_DECOMPOSITION_GROUP_INVARIANT);                        *)
(*  - two elements of v have the same residue exactly when their difference  *)
(*    lies in m (VALUATION_SUBRING_RESIDUE_MAP_EQ); so an element of the     *)
(*    inertia group keeps the residues and a Frobenius element raises them   *)
(*    to the power q (INERTIA_GROUP_RESIDUE_MAP_FIXED,                       *)
(*    FROBENIUS_ELEMENT_RESIDUE_MAP_POW);                                    *)
(*  - a ring endomorphism that maps the generators of a subring into the     *)
(*    subring maps the subring into itself                                   *)
(*    (RING_HOMOMORPHISM_SUBRING_GENERATED_STABLE).                          *)
(*                                                                           *)
(* The modular curve:                                                        *)
(*  - X0NQ_ABV_DECOMPOSITION: an absolute value of k0 with unit ball v is    *)
(*    invariant under the decomposition group (the fixed element is q).      *)
(*  - MODULAR_LOCALIZED_COEFFMAP_SEMILINEAR: let sg be an automorphism of    *)
(*    k0 that maps v into v, and ph a ring endomorphism of k with            *)
(*    red (sg a) = ph (red a) on v. Then the coefficient map of sg maps the  *)
(*    localized modular ring into itself, and the reduction map              *)
(*    modular_red_loc_hom carries it to the coefficient map of ph.           *)
(*  - ATKIN_LEHNER_BAR_COEFFMAP: the Atkin-Lehner map of level N q commutes  *)
(*    with the coefficient map of every automorphism of k0 over the          *)
(*    rationals (both are ring automorphisms of the function field, and      *)
(*    they commute on the constants and on the functions over the            *)
(*    rationals, which generate it).                                         *)
(*  - X0NQ_CHART_SEMILINEAR: for a prolongation tuple, both charts (w1,r1)   *)
(*    and (w2,r2) are stable under such a coefficient map, which acts on     *)
(*    the residues through ph. X0NQ_CHART_INERTIA is the case of an element  *)
(*    of the inertia group (ph the identity) and X0NQ_CHART_FROBENIUS the    *)
(*    case of a Frobenius element (ph the q-th power map of k).              *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_charts_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/modcurve_prolongtuple.ml";;
type_invention_error := false;;
needs "FLT/modcurve_coeffaut.ml";;
type_invention_error := false;;
needs "FLT/modcurve_basechangegal.ml";;
type_invention_error := false;;
needs "FLT/galrep.ml";;
type_invention_error := false;;
needs "Elliptic/ecgalq.ml";;
type_invention_error := false;;
needs "ANT/valuation_residue.ml";;
type_invention_error := false;;
needs "ANT/absolute_values.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "FLT/localfield_topology.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/localfield_absval.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/localfield_qbarp.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "FLT/localfield_cyclo.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/localfield_l2g.ml";;
type_invention_error := false;;
needs "FLT/mg_loc_groups.ml";;
type_invention_error := true;;

let mg_x0inst_charts_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* An element of the decomposition group of the maximal ideal of a           *)
(* valuation subring maps the valuation subring and its maximal ideal onto   *)
(* themselves.                                                               *)
(* ------------------------------------------------------------------------- *)

let DECOMPOSITION_GROUP_VALUATION_SUBRING_STABLE = prove
 (`!(h:A->B) k l v m sg.
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        sg IN group_carrier(decomposition_group(k,l) h m)
        ==> ring_automorphism l sg /\ ring_homomorphism(l,l) sg /\
            (!x. x IN ring_carrier k ==> sg(h x) = h x) /\
            (!x. x IN ring_carrier l ==> sg x IN ring_carrier l) /\
            (!x y. sg x = sg y <=> x = y) /\
            (!x. sg x IN v <=> x IN v) /\
            (!x. sg x IN m <=> x IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `sg:B->B`) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `sg IN group_carrier(decomposition_group(k,l) (h:A->B) m)` THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PERMUTES_INJECTIVE) THEN
  SUBGOAL_THEN `ring_homomorphism(l,l) (sg:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    SET_TAC[];
    MAP_EVERY UNDISCH_TAC
     [`IMAGE (sg:B->B) v = v`; `IMAGE (sg:B->B) m = m`;
      `!x y. (sg:B->B) x = sg y <=> x = y`] THEN
    SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A ring endomorphism that maps the generators of a subring into the        *)
(* subring maps the subring into itself.                                     *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_SUBRING_GENERATED_STABLE = prove
 (`!(r:A ring) f s.
        ring_homomorphism(r,r) f /\
        (!x. x IN ring_carrier r /\ x IN s
             ==> f x IN ring_carrier(subring_generated r s))
        ==> !x. x IN ring_carrier(subring_generated r s)
                ==> f x IN ring_carrier(subring_generated r s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier(subring_generated r s)
          ==> x IN ring_carrier r /\
              f x IN ring_carrier(subring_generated r s)`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`] SUBRING_SUBRING_GENERATED) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
  ASM_SMT_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_NEG; IN_SUBRING_ADD;
                IN_SUBRING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* An absolute value whose unit ball is the valuation subring v is invariant *)
(* under every element of the decomposition group that fixes a nonzero       *)
(* element of the maximal ideal.                                             *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_DECOMPOSITION_GROUP_INVARIANT = prove
 (`!(h:A->B) k l v m abv sg p.
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        absolute_value l abv /\
        (!a. a IN ring_carrier l ==> (a IN v <=> abv a <= &1)) /\
        sg IN group_carrier(decomposition_group(k,l) h m) /\
        p IN m /\ ~(p = ring_0 l) /\ sg p = p
        ==> !c. c IN ring_carrier l ==> abv(sg c) = abv c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:B->bool`; `m:B->bool`;
                 `sg:B->B`] DECOMPOSITION_GROUP_VALUATION_SUBRING_STABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `absolute_value l (\x:B. (abv:B->real)(sg x))` ASSUME_TAC THENL
   [UNDISCH_TAC `absolute_value l (abv:B->real)` THEN
    REWRITE_TAC[absolute_value] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p IN ring_carrier l /\ &0 < (abv:B->real) p /\ abv p < &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(p:B) IN v /\ p IN ring_carrier l` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (abv:B->real) p` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      UNDISCH_TAC `(p:B) IN m` THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [th]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_INV; ABSOLUTE_VALUE_INV] THEN
    MP_TAC(SPEC `(abv:B->real) p` REAL_INV_LE_1) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `abv:B->real`; `\x:B. (abv:B->real)(sg x)`]
    ABSOLUTE_VALUE_EQUIVALENT_LE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `s = &1` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `p:B`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`(abv:B->real) p`; `s:real`; `&1`] RPOW_INJ) THEN
    ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `c:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[RPOW_POW; REAL_POW_1]);;

(* ------------------------------------------------------------------------- *)
(* An absolute value of an algebraic extension of the rationals whose unit   *)
(* ball is a valuation ring over the prime q is invariant under the          *)
(* decomposition group: the element q of the maximal ideal is fixed.         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ABV_DECOMPOSITION = prove
 (`!(k0:B ring) (hq:real->B) q v m abv sg c.
        field k0 /\ algebraic_extension(rational_field,k0) hq /\ prime q /\
        valuation_lies_over k0 (v,m) q /\ absolute_value k0 abv /\
        (!a. a IN ring_carrier k0 ==> (a IN v <=> abv a <= &1)) /\
        sg IN group_carrier(decomposition_group (rational_field,k0) hq m) /\
        c IN ring_carrier k0
        ==> abv(sg c) = abv c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valuation_lies_over] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[field_extension; ring_monomorphism] o
    CONJUNCT1 o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  MP_TAC(ISPECL [`hq:real->B`; `rational_field`; `k0:B ring`; `v:B->bool`;
                 `m:B->bool`; `abv:B->real`; `sg:B->B`;
                 `ring_of_num (k0:B ring) q`]
    ABSOLUTE_VALUE_DECOMPOSITION_GROUP_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[RING_OF_INT_OF_NUM];
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`]
      RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    MP_TAC(ISPECL [`hq:real->B`; `rational_field`; `k0:B ring`; `v:B->bool`;
                   `m:B->bool`; `sg:B->B`]
      DECOMPOSITION_GROUP_VALUATION_SUBRING_STABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* A residue map of a valuation subring v (a ring homomorphism red on v      *)
(* whose kernel is the set of nonunits) identifies two elements of v exactly *)
(* when their difference lies in the maximal ideal. Hence an element of the  *)
(* inertia group keeps residues, and a Frobenius element raises them to the  *)
(* power q.                                                                  *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_RESIDUE_MAP_EQ = prove
 (`!(l:B ring) (k:A ring) v m red.
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        ring_homomorphism(subring_generated l v,k) red /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 l \/ ~(ring_inv l a IN v)))
        ==> !x y. x IN v /\ y IN v
                  ==> (red x = red y <=> ring_sub l x y IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_sub l (x:B) y IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(red:B->A)(ring_sub l x y) = ring_sub k (red x) (red y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `k:A ring`; `red:B->A`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:B`; `y:B`]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(red:B->A) x IN ring_carrier k /\ red y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(subring_generated l v,k) (red:B->A)` THEN
    ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_sub k ((red:B->A) x) (red y) = ring_0 k` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  UNDISCH_THEN
   `(red:B->A)(ring_sub l x y) = ring_sub k (red x) (red y)`
   (SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

let INERTIA_GROUP_RESIDUE_MAP_FIXED = prove
 (`!(h:C->B) b (l:B ring) (k:A ring) v m red sg.
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        ring_homomorphism(subring_generated l v,k) red /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 l \/ ~(ring_inv l a IN v))) /\
        sg IN group_carrier(inertia_group(b,l) h (subring_generated l v) m)
        ==> sg IN group_carrier(decomposition_group(b,l) h m) /\
            (!a. a IN v ==> sg a IN v) /\
            (!a. a IN v ==> red(sg a) = red a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:C->B`; `b:C ring`; `l:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [th])) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:C->B`; `b:C ring`; `l:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  REWRITE_TAC[AND_FORALL_THM;
              TAUT `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(sg:B->B) a IN v` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `k:A ring`; `v:B->bool`; `m:B->bool`; `red:B->A`]
    VALUATION_SUBRING_RESIDUE_MAP_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;

let FROBENIUS_ELEMENT_RESIDUE_MAP_POW = prove
 (`!(h:C->B) b (l:B ring) (k:A ring) v m red q sg.
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        ring_homomorphism(subring_generated l v,k) red /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 l \/ ~(ring_inv l a IN v))) /\
        is_frobenius_at (b,l) h (v,m) q sg
        ==> sg IN group_carrier(decomposition_group(b,l) h m) /\
            (!a. a IN v ==> sg a IN v) /\
            (!a. a IN v ==> red(sg a) = ring_pow k (red a) q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_frobenius_at] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:C->B`; `b:C ring`; `l:B ring`; `v:B->bool`; `m:B->bool`;
                 `sg:B->B`] DECOMPOSITION_GROUP_VALUATION_SUBRING_STABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_pow l (a:B) q IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `k:A ring`; `red:B->A`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:B`; `q:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:A ring`; `v:B->bool`; `m:B->bool`; `red:B->A`]
    VALUATION_SUBRING_RESIDUE_MAP_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;

(* The residue field of a valuation ring over the prime q has                *)
(* characteristic q.                                                         *)

let VALUATION_LIES_OVER_RESIDUE_MAP_CHAR = prove
 (`!(l:B ring) (k:A ring) v m red q.
        valuation_lies_over l (v,m) q /\ prime q /\ field k /\
        ring_homomorphism(subring_generated l v,k) red /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 l \/ ~(ring_inv l a IN v)))
        ==> ring_char k = q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valuation_lies_over] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_of_num k q:A = ring_0 k` MP_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
    UNDISCH_TAC `ring_of_int l (&q):B IN m` THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    REWRITE_TAC[IN_ELIM_THM; RING_OF_INT_OF_NUM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
  UNDISCH_TAC `prime q` THEN REWRITE_TAC[prime] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_char (k:A ring)` o CONJUNCT2) THEN
  ASM_SMT_TAC[RING_CHAR_EQ_1; FIELD_IMP_NONTRIVIAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* The localized modular ring under a semilinear pair: sg a ring             *)
(* endomorphism of l that maps v into v, ph a ring endomorphism of k with    *)
(* red (sg a) = ph (red a) on v. The coefficient map of sg maps the          *)
(* localized modular ring into itself and the reduction map carries it to    *)
(* the coefficient map of ph.                                                *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LOCALIZED_COEFFMAP_SEMILINEAR = prove
 (`!(l:B ring) (k:A ring) v (red:B->A) N sg ph f.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\ ~(N = 0) /\
        ring_homomorphism(l,l) sg /\ (!a. a IN v ==> sg a IN v) /\
        ring_homomorphism(k,k) ph /\
        (!a. a IN v ==> red(sg a) = ph(red a)) /\
        f IN modular_localized (l,k) v red N
        ==> laurent_coeffmap (l,l) sg f IN modular_localized (l,k) v red N /\
            modular_red_loc_hom (l,k) v red N (laurent_coeffmap (l,l) sg f) =
            laurent_coeffmap (k,k) ph (modular_red_loc_hom (l,k) v red N f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(laurent_field (l:B ring)) /\ field(laurent_field (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `ph:A->A`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier(laurent_field l)
         ==> laurent_coeffmap (l:B ring,l) sg x IN
             ring_carrier(laurent_field l)) /\
    (!y. y IN ring_carrier(laurent_field k)
         ==> laurent_coeffmap (k:A ring,k) ph y IN
             ring_carrier(laurent_field k))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[LAURENT_COEFFMAP]; ALL_TAC] THEN
  (* Integral series: the coefficient map of sg keeps them, and the        *)
  (* coefficientwise reduction carries it to the coefficient map of ph.    *)
  SUBGOAL_THEN
   `!x. x IN laurent_integral_coeffs (l:B ring) v
        ==> x IN ring_carrier(laurent_field l) /\
            laurent_coeffmap (l,k) (red:B->A) x IN
            ring_carrier(laurent_field k) /\
            laurent_coeffmap (l,l) sg x IN laurent_integral_coeffs l v /\
            laurent_coeffmap (l,k) red (laurent_coeffmap (l,l) sg x) =
            laurent_coeffmap (k,k) ph (laurent_coeffmap (l,k) red x)`
  (LABEL_TAC "int") THENL
   [X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM]) THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`;
                   `x:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                   `x:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_COEFFMAP_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `ph:A->A`;
                   `laurent_coeffmap (l:B ring,k:A ring) red x`]
      LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_UNIQUE THEN
      EXISTS_TAC `v:B->bool` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* The modular ring is mapped into itself.                               *)
  SUBGOAL_THEN
   `!x. x IN modular_ring (l:B ring) v N
        ==> laurent_coeffmap (l,l) sg x IN modular_ring l v N`
  (LABEL_TAC "mr") THENL
   [REWRITE_TAC[MODULAR_RING] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_STABLE THEN
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER]
      SUBRING_GENERATED_SUBSET_CARRIER) THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)
     (DISJ_CASES_THEN SUBST_ALL_TAC)) THENL
     [DISJ1_TAC THEN EXISTS_TAC `(sg:B->B) a` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC LAURENT_COEFFMAP_CONST THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[subring_of; SUBSET];
      DISJ2_TAC THEN DISJ1_TAC THEN MATCH_MP_TAC MODULAR_JQ_COEFFMAP THEN
      ASM_REWRITE_TAC[];
      DISJ2_TAC THEN DISJ2_TAC THEN
      MP_TAC(ISPEC `l:B ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND; MODULAR_JQ_COEFFMAP]];
    ALL_TAC] THEN
  (* A fraction f = r / s with r, s in the modular ring.                   *)
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [MODULAR_LOCALIZED]) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `N:num`]
    MODULAR_RING_SUBSET_INTEGRAL_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `modular_ring (l:B ring) v N subring_of laurent_field l`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `r IN laurent_integral_coeffs (l:B ring) v /\
    s IN laurent_integral_coeffs l v`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  USE_THEN "int" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `r IN laurent_integral_coeffs (l:B ring) v`)) THEN
    STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `s IN laurent_integral_coeffs (l:B ring) v`))) THEN
  USE_THEN "mr" (fun th ->
    ASSUME_TAC(MATCH_MP th (ASSUME `r IN modular_ring (l:B ring) v N`)) THEN
    ASSUME_TAC(MATCH_MP th (ASSUME `s IN modular_ring (l:B ring) v N`))) THEN
  SUBGOAL_THEN
   `~(laurent_coeffmap (k:A ring,k) ph
        (laurent_coeffmap (l:B ring,k) red s) =
      ring_0(laurent_field k))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `ph:A->A`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`laurent_coeffmap (l:B ring,k:A ring) red s`;
      `ring_0(laurent_field (k:A ring))`]) THEN
    ASM_REWRITE_TAC[RING_0] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field l) (laurent_coeffmap (l:B ring,l) sg f)
                               (laurent_coeffmap (l,l) sg s) =
    laurent_coeffmap (l,l) sg r`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (l:B ring)`; `laurent_field (l:B ring)`;
                   `laurent_coeffmap (l:B ring,l) sg`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`f:((1->num)->B)#((1->num)->B)->bool`;
      `s:((1->num)->B)#((1->num)->B)->bool`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[MODULAR_LOCALIZED; LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`laurent_coeffmap (l:B ring,l) sg r`;
      `laurent_coeffmap (l:B ring,l) sg s`] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  REWRITE_TAC[MODULAR_RED_LOC_HOM] THEN
  MP_TAC(ISPECL [`l:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                 `modular_ring (l:B ring) v N`;
                 `f:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_RED_LOC_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                 `modular_ring (l:B ring) v N`;
                 `f:((1->num)->B)#((1->num)->B)->bool`;
                 `r:((1->num)->B)#((1->num)->B)->bool`;
                 `s:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_RED_LOC_SPEC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                 `modular_ring (l:B ring) v N`;
                 `laurent_coeffmap (l:B ring,l) sg f`]
    LAURENT_RED_LOC_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM MODULAR_LOCALIZED]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_coeffmap (l:B ring,l) sg r`;
    `laurent_coeffmap (l:B ring,l) sg s`] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                 `laurent_coeffmap (k:A ring,k) ph`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`laurent_red_loc (l:B ring,k:A ring) red (modular_ring l v N) f`;
    `laurent_coeffmap (l:B ring,k:A ring) red s`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner map of level N q over k0 commutes with the coefficient   *)
(* map of every automorphism of k0 that fixes the rationals: both are ring   *)
(* automorphisms of the function field, and they commute on its generators   *)
(* (the constants, and the functions with rational coefficients).            *)
(* ------------------------------------------------------------------------- *)

let ATKIN_LEHNER_BAR_COEFFMAP = prove
 (`!(k0:B ring) (hq:real->B) N q sg f.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ring_automorphism k0 sg /\
        (!c. c IN ring_carrier rational_field ==> sg(hq c) = hq c) /\
        f IN ring_carrier(modular_function_field_bar k0 hq (N * q))
        ==> atkin_lehner_bar k0 hq N q (laurent_coeffmap (k0,k0) sg f) =
            laurent_coeffmap (k0,k0) sg (atkin_lehner_bar k0 hq N q f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k0,k0) (sg:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:B. c IN ring_carrier k0 ==> sg c IN ring_carrier k0`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field_full rational_field (N * q)) subfield_of
    laurent_field rational_field`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
    SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_automorphism
     (subring_generated (laurent_field rational_field)
        (ring_carrier(x0_function_field_full rational_field (N * q))))
     (atkin_lehner_involution_full N q)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field_full;
                SUBRING_GENERATED_BY_SUBFIELD_GENERATED;
                ATKIN_LEHNER_INVOLUTION_FULL] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
      SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
      REWRITE_TAC[RING_AUTOMORPHISM_I]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`;
    `x0_function_field_full rational_field (N * q)`;
    `atkin_lehner_involution_full N q`] BASE_CHANGE_AUT_IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[GSYM ATKIN_LEHNER_BAR; GSYM modular_function_field_bar] THEN
  REWRITE_TAC[IN_GALOIS_GROUP; is_base_change_aut_of] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(x0_function_field_full rational_field (N * q))
        ==> y IN ring_carrier(laurent_field rational_field) /\
            atkin_lehner_involution_full N q y IN
            ring_carrier(x0_function_field_full rational_field (N * q))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_carrier(subring_generated (laurent_field rational_field)
        (ring_carrier(x0_function_field_full rational_field (N * q)))) =
      ring_carrier(x0_function_field_full rational_field (N * q))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
      ASM_MESON_TAC[subfield_of];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_automorphism
       (subring_generated (laurent_field rational_field)
          (ring_carrier(x0_function_field_full rational_field (N * q))))
       (atkin_lehner_involution_full N q)` THEN
    REWRITE_TAC[ring_automorphism] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `ring_carrier(x0_function_field_full rational_field (N * q)) subfield_of
      laurent_field rational_field` THEN
    REWRITE_TAC[subfield_of; subring_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* The coefficient map of sg fixes the series with rational coefficients. *)
  SUBGOAL_THEN
   `!y. y IN ring_carrier(laurent_field rational_field)
        ==> laurent_coeffmap (k0:B ring,k0) sg
              (laurent_coeffmap (rational_field,k0) hq y) =
            laurent_coeffmap (rational_field,k0) hq y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`rational_field`; `k0:B ring`; `hq:real->B`;
      `y:((1->num)->real)#((1->num)->real)->bool`] LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `k0:B ring`; `sg:B->B`;
      `laurent_coeffmap (rational_field,k0:B ring) hq y`]
     LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `k0:B ring` THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[LAURENT_COEFF_IN_CARRIER; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`; `sg:B->B`]
    LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(modular_function_field_bar (k0:B ring) hq (N * q))`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(atkin_lehner_bar (k0:B ring) hq N q) o (laurent_coeffmap (k0,k0) sg)`;
    `(laurent_coeffmap (k0:B ring,k0) sg) o (atkin_lehner_bar k0 hq N q)`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `IMAGE (laurent_const (k0:B ring)) (ring_carrier k0) UNION
     IMAGE (laurent_coeffmap (rational_field,k0) hq)
           (ring_carrier(x0_function_field_full rational_field (N * q)))`]
   RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
   `subfield_generated (modular_function_field_bar (k0:B ring) hq (N * q))
     (IMAGE (laurent_const (k0:B ring)) (ring_carrier k0) UNION
      IMAGE (laurent_coeffmap (rational_field,k0) hq)
            (ring_carrier(x0_function_field_full rational_field (N * q)))) =
    modular_function_field_bar k0 hq (N * q)`
  SUBST1_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                SUBFIELD_GENERATED_IDEMPOT];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(MP_TAC o SPEC
     `f:((1->num)->B)#((1->num)->B)->bool`) THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_AUTOMORPHISM_COMPOSE; ring_automorphism;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SMT_TAC[RING_AUTOMORPHISM_COMPOSE; ring_automorphism;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2
   (X_CHOOSE_THEN `c:B` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
   (X_CHOOSE_THEN `y:((1->num)->real)#((1->num)->real)->bool`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST]);;

(* ------------------------------------------------------------------------- *)
(* The identity coefficient map.                                             *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_ID = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k,k) (\a. a) z = z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
  EXISTS_TAC `k:A ring` THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\a:A. a`;
                 `z:((1->num)->A)#((1->num)->A)->bool`] LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two charts of a prolongation tuple under a semilinear pair (sg,ph):   *)
(* sg an automorphism of k0 over the rationals that maps v into v, ph a ring *)
(* endomorphism of k with red (sg a) = ph (red a) on v. The first chart is   *)
(* the localized modular ring with its reduction map; the second is its      *)
(* image under the Atkin-Lehner map, which commutes with the coefficient     *)
(* map of sg.                                                                *)
(* ------------------------------------------------------------------------- *)

let X0NQ_CHART_SEMILINEAR = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 sg ph f.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ field k /\
        v subring_of k0 /\ ring_homomorphism(subring_generated k0 v,k) red /\
        ~(N = 0) /\ ~(q = 0) /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        ring_automorphism k0 sg /\
        (!c. c IN ring_carrier rational_field ==> sg(hq c) = hq c) /\
        (!a. a IN v ==> sg a IN v) /\
        ring_homomorphism(k,k) ph /\
        (!a. a IN v ==> red(sg a) = ph(red a))
        ==> (f IN w1
             ==> laurent_coeffmap (k0,k0) sg f IN w1 /\
                 iota(r1 f) IN ring_carrier(laurent_field k) /\
                 iota(r1(laurent_coeffmap (k0,k0) sg f)) =
                 laurent_coeffmap (k,k) ph (iota(r1 f))) /\
            (f IN w2
             ==> laurent_coeffmap (k0,k0) sg f IN w2 /\
                 iota(r2 f) IN ring_carrier(laurent_field k) /\
                 iota(r2(laurent_coeffmap (k0,k0) sg f)) =
                 laurent_coeffmap (k,k) ph (iota(r2 f)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PROLONGATION_TUPLE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k0,k0) (sg:B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN w1
         ==> x IN ring_carrier(modular_function_field_bar (k0:B ring) hq
                                 (N * q))) /\
    (!x. x IN w2
         ==> x IN ring_carrier(modular_function_field_bar (k0:B ring) hq
                                 (N * q)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [regular_prolongation])) THEN
    REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))
        ==> laurent_coeffmap (k0,k0) sg x IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            atkin_lehner_bar k0 hq N q x IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            atkin_lehner_bar k0 hq N q (laurent_coeffmap (k0,k0) sg x) =
            laurent_coeffmap (k0,k0) sg (atkin_lehner_bar k0 hq N q x)`
  (LABEL_TAC "xf") THENL
   [X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`; `sg:B->B`]
        LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM) THEN
      ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN
      REWRITE_TAC[ring_automorphism] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `x:((1->num)->B)#((1->num)->B)->bool` o
        CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `x IN ring_carrier(modular_function_field_bar (k0:B ring) hq
                            (N * q))` THEN
      REWRITE_TAC[ATKIN_LEHNER_BAR; modular_function_field_bar] THEN
      MATCH_ACCEPT_TAC BASE_CHANGE_AUT_IN_CARRIER;
      MATCH_MP_TAC ATKIN_LEHNER_BAR_COEFFMAP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `f IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q)) /\
      f IN modular_localized (k0,k:A ring) v red (N * q)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N * q`; `sg:B->B`;
      `ph:A->A`; `f:((1->num)->B)#((1->num)->B)->bool`]
     MODULAR_LOCALIZED_COEFFMAP_SEMILINEAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_coeffmap (k0:B ring,k0) sg f IN
      ring_carrier(modular_function_field_bar k0 hq (N * q))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N * q`;
      `f:((1->num)->B)#((1->num)->B)->bool`] MODULAR_RED_LOC_HOM_MEM) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[x0_function_field] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "xf" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
   `f IN ring_carrier(modular_function_field_bar (k0:B ring) hq
                        (N * q))`))) THEN
  USE_THEN "xf" (fun th -> ASSUME_TAC(CONJUNCT1(MATCH_MP th (ASSUME
   `atkin_lehner_bar (k0:B ring) hq N q f IN
    ring_carrier(modular_function_field_bar k0 hq (N * q))`)))) THEN
  SUBGOAL_THEN
   `atkin_lehner_bar (k0:B ring) hq N q f IN
    modular_localized (k0,k:A ring) v red (N * q)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N * q`; `sg:B->B`;
    `ph:A->A`; `atkin_lehner_bar (k0:B ring) hq N q f`]
   MODULAR_LOCALIZED_COEFFMAP_SEMILINEAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `laurent_coeffmap (k0:B ring,k0) sg f IN w2` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N * q`;
    `atkin_lehner_bar (k0:B ring) hq N q f`] MODULAR_RED_LOC_HOM_MEM) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[x0_function_field] THEN
  MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The charts under the inertia group: both charts are stable and the        *)
(* residues are kept.                                                        *)
(* ------------------------------------------------------------------------- *)

let X0NQ_CHART_INERTIA = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 sg f.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        sg IN group_carrier(inertia_group (rational_field,k0) hq
                              (subring_generated k0 v) m)
        ==> (f IN w1
             ==> laurent_coeffmap (k0,k0) sg f IN w1 /\
                 iota(r1(laurent_coeffmap (k0,k0) sg f)) = iota(r1 f)) /\
            (f IN w2
             ==> laurent_coeffmap (k0,k0) sg f IN w2 /\
                 iota(r2(laurent_coeffmap (k0,k0) sg f)) = iota(r2 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[field_extension; ring_monomorphism] o
    CONJUNCT1 o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  MP_TAC(ISPECL [`hq:real->B`; `rational_field`; `k0:B ring`; `k:A ring`;
                 `v:B->bool`; `m:B->bool`; `red:B->A`; `sg:B->B`]
    INERTIA_GROUP_RESIDUE_MAP_FIXED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`hq:real->B`; `rational_field`; `k0:B ring`; `v:B->bool`;
                 `m:B->bool`; `sg:B->B`]
    DECOMPOSITION_GROUP_VALUATION_SUBRING_STABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(INST [`\a:A. a`,`ph:A->A`] (SPEC_ALL X0NQ_CHART_SEMILINEAR)) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[valuation_subring; PRIME_IMP_NZ]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    CONJ_TAC THEN DISCH_TAC THEN MP_TAC th THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_COEFFMAP_ID]));;

(* ------------------------------------------------------------------------- *)
(* The charts under a Frobenius element: both charts are stable and the      *)
(* residues are moved by the q-th power map on the coefficients.             *)
(* ------------------------------------------------------------------------- *)

let X0NQ_CHART_FROBENIUS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 sg f.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        is_frobenius_at (rational_field,k0) hq (v,m) q sg
        ==> (f IN w1
             ==> laurent_coeffmap (k0,k0) sg f IN w1 /\
                 iota(r1(laurent_coeffmap (k0,k0) sg f)) =
                 laurent_coeffmap (k,k) (\a. ring_pow k a q) (iota(r1 f))) /\
            (f IN w2
             ==> laurent_coeffmap (k0,k0) sg f IN w2 /\
                 iota(r2(laurent_coeffmap (k0,k0) sg f)) =
                 laurent_coeffmap (k,k) (\a. ring_pow k a q) (iota(r2 f)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[field_extension; ring_monomorphism] o
    CONJUNCT1 o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  MP_TAC(ISPECL [`hq:real->B`; `rational_field`; `k0:B ring`; `k:A ring`;
                 `v:B->bool`; `m:B->bool`; `red:B->A`; `q:num`; `sg:B->B`]
    FROBENIUS_ELEMENT_RESIDUE_MAP_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`hq:real->B`; `rational_field`; `k0:B ring`; `v:B->bool`;
                 `m:B->bool`; `sg:B->B`]
    DECOMPOSITION_GROUP_VALUATION_SUBRING_STABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `m:B->bool`;
                 `red:B->A`; `q:num`]
    VALUATION_LIES_OVER_RESIDUE_MAP_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\a:A. ring_pow k a q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(INST [`\a:A. ring_pow k a q`,`ph:A->A`]
    (SPEC_ALL X0NQ_CHART_SEMILINEAR)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[valuation_subring; PRIME_IMP_NZ]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    CONJ_TAC THEN DISCH_TAC THEN MP_TAC th THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]));;

the_interface := mg_x0inst_charts_saved_interface;;
type_invention_error := mg_x0inst_charts_saved_tie;;
