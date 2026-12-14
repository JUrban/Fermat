(* ========================================================================= *)
(* The places of X_0(M) in characteristic prime to M through a model of the  *)
(* function field inside the torsion field of the curve of invariant t.      *)
(*                                                                           *)
(* The setting: k and l algebraically closed, h : k -> l, t in l             *)
(* transcendental over k, l algebraic over K0 = k(t), E = ec_ofj l t. A      *)
(* MODEL of X_0(M) is a homomorphism ps of x0_function_field k M into l      *)
(* over k with ps j = t, and a subgroup C of order M of E, such that an      *)
(* automorphism of l over K0 fixes the image of ps pointwise exactly when    *)
(* it keeps C. Nothing is said here on the existence of a model: it is an    *)
(* antecedent of every theorem of this file.                                 *)
(*                                                                           *)
(* The main theorem (X0_MODEL_PLACE_RAMIFICATION_J_MUL_STABILIZER): at a     *)
(* place w of X_0(M) at which j is finite, and for a curve E0 over k of      *)
(* the invariant j(w), there is a cyclic subgroup H of order M of E0 with    *)
(*                                                                           *)
(*   place_ramification_j k M w * (automorphisms of E0 that keep H)          *)
(*     = (automorphisms of E0),                                              *)
(*                                                                           *)
(* and H is the reduction of C at a place of the torsion field over w        *)
(* (X0_MODEL_PLACE_REDUCED_SUBGROUP). How the proof goes: the reduction      *)
(* theorem for the torsion of ec_ofj gives a finite Galois subfield L of l   *)
(* with the M-torsion and, at every place W of L, a reduction theta of       *)
(* E(L) onto E0 that is one to one on the M-torsion and carries the          *)
(* decomposition group D of W into the automorphisms of E0, onto up to       *)
(* sign. The image of ps lies in L (it is separable over K0 and fixed by     *)
(* the group of l over L, which fixes C pointwise). The order of j - j(w)    *)
(* at w is the number of the embeddings sg o ps, sg in D, that is the size   *)
(* of the orbit of C under D; theta carries that orbit one to one onto the   *)
(* orbit of H = theta C under the automorphisms of E0 (a subgroup            *)
(* is its own negative, so "onto up to sign" is enough); orbit times         *)
(* stabilizer is the order of the group.                                     *)
(*                                                                           *)
(* General lemmas, in the first part of the file: two maps with the same     *)
(* fibres on a finite set have images of one size; the image of the inverse  *)
(* on a subgroup; the preimage and the image of a cyclic subgroup under a    *)
(* homomorphism that is one to one on it; CARD (ec_aut E0) = 2 *             *)
(* ec_jwidth_char (every characteristic); the stabilizer of a subgroup in    *)
(* ec_aut E0 has even order, so an index e with e * stabilizer = CARD        *)
(* (ec_aut E0) divides the width; the map of points of a field map           *)
(* (identity, composites, maps that fix the curve); X_0(M) is separable      *)
(* over the j-line over a perfect field. The second part: the setting        *)
(* (X0_MODULI_SETTING) and the lemmas on a model, in the order of the proof  *)
(* above; the third: the two forms of the main theorem.                      *)
(*                                                                           *)
(* Numeral priorities: num, real, int from the top, pinned after the needs   *)
(* lines; the interface is restored at the end.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 33 theorems of this file are kept.  *)

let mg_x0moduli_base_saved_tie = !type_invention_error;;
(* The needs lines. The lines between FLT/mg_mod_galois.ml and               *)
(* FLT/ecofjplacered.ml, and the two before FLT/modcurve_ffbar.ml,           *)
(* name files that these two need; the calls before the lines put the files  *)
(* of the tree into numeral priorities under which they have been read       *)
(* before.                                                                   *)
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_mod_galois.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "Elliptic/ecthreefive.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "Elliptic/ecdensity.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "Elliptic/ecgalcond.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "Elliptic/ecaddring.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "Library/dickson.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "Elliptic/ecflatgood.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_ofj.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/ecdivcomp.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ectorsgal.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ectorsred.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ecinertiared.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/curveplacealgclosed.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/curvegaloiscover.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "Library/agm.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ecofjplacered.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_laurentsep.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0degree.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/curveabelthm.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvepic0finite.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := false;;
needs "FLT/modcurve_mazurff.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ssuniformiser.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/curvegluing.ml";;
type_invention_error := false;;
needs "Elliptic/veluquot.ml";;

let mg_x0moduli_base_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two maps with the same fibres on a finite set have images of the same     *)
(* size.                                                                     *)
(* ------------------------------------------------------------------------- *)

let CARD_IMAGE_EQ_OF_SAME_FIBRES = prove
 (`!(f:A->B) (g:A->C) s.
        FINITE s /\
        (!x y. x IN s /\ y IN s ==> (f x = f y <=> g x = g y))
        ==> CARD(IMAGE f s) = CARD(IMAGE g s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (g:A->C) s =
    IMAGE (\y. g(@x. x IN s /\ (f:A->B) x = y)) (IMAGE f s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPEC `\x:A. x IN s /\ (f:A->B) x = f a` SELECT_AX) THEN
    REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `a:A`) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN REWRITE_TAC[IN_IMAGE] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `\x:A. x IN s /\ (f:A->B) x = f a` SELECT_AX) THEN
  MP_TAC(ISPEC `\x:A. x IN s /\ (f:A->B) x = f b` SELECT_AX) THEN
  REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `b:A`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A subgroup is the image of itself under the inverse.                      *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_OF_IMAGE_INV = prove
 (`!G h:A->bool. h subgroup_of G ==> IMAGE (group_inv G) h = h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[IN_SUBGROUP_INV]; ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `group_inv G (x:A)` THEN
  ASM_MESON_TAC[IN_SUBGROUP_INV; GROUP_INV_INV; SUBGROUP_OF_IMP_SUBSET;
                SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The preimage of a cyclic subgroup under a monomorphism whose image holds  *)
(* it is a cyclic subgroup.                                                  *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_SUBGROUP_MONOMORPHIC_PREIMAGE = prove
 (`!(G:A group) (G':B group) f c.
        group_monomorphism (G,G') f /\ c subgroup_of G' /\
        c SUBSET IMAGE f (group_carrier G) /\
        cyclic_group (subgroup_generated G' c)
        ==> {x | x IN group_carrier G /\ f x IN c} subgroup_of G /\
            cyclic_group
             (subgroup_generated G {x | x IN group_carrier G /\ f x IN c})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_monomorphism]) THEN
  ABBREV_TAC `c1 = {x | x IN group_carrier G /\ (f:A->B) x IN c}` THEN
  SUBGOAL_THEN `(c1:A->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "c1" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated G c1,subgroup_generated G' c) (f:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    EXPAND_TAC "c1" THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(subgroup_generated G (c1:A->bool)) isomorphic_group
    (subgroup_generated G' (c:B->bool))`
  MP_TAC THENL
   [REWRITE_TAC[isomorphic_group] THEN EXISTS_TAC `f:A->B` THEN
    REWRITE_TAC[GSYM GROUP_MONOMORPHISM_EPIMORPHISM] THEN
    ASM_REWRITE_TAC[group_monomorphism; group_epimorphism] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_SMT_TAC[SUBSET];
      EXPAND_TAC "c1" THEN ASM SET_TAC[]];
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_GROUP_CYCLICITY) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism that is one to one on a finite cyclic subgroup carries     *)
(* it to a cyclic subgroup of the same size.                                 *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_SUBGROUP_INJECTIVE_IMAGE = prove
 (`!(G:A group) (G':B group) f c.
        group_homomorphism (G,G') f /\ c subgroup_of G /\
        cyclic_group (subgroup_generated G c) /\ FINITE c /\
        (!x. x IN c /\ f x = group_id G' ==> x = group_id G)
        ==> IMAGE f c subgroup_of G' /\
            cyclic_group (subgroup_generated G' (IMAGE f c)) /\
            (!x y. x IN c /\ y IN c /\ f x = f y ==> x = y) /\
            CARD(IMAGE f c) = CARD c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (f:A->B) c subgroup_of G'` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated G c,subgroup_generated G' (IMAGE f c)) (f:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN c /\ y IN c /\ (f:A->B) x = f y ==> x = y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (c:A->bool)`; `G':B group`;
                   `f:A->B`] GROUP_MONOMORPHISM_ALT) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    SIMP_TAC[group_monomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CYCLIC_GROUP_EPIMORPHIC_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`subgroup_generated G (c:A->bool)`; `f:A->B`] THEN
    ASM_REWRITE_TAC[group_epimorphism] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism with trivial kernel on a subgroup is one to one on it.     *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_INJECTIVE_ON_SUBGROUP = prove
 (`!(G:A group) (G':B group) f h.
        group_homomorphism (G,G') f /\ h subgroup_of G /\
        (!x. x IN h /\ f x = group_id G' ==> x = group_id G)
        ==> !x y. x IN h /\ y IN h /\ f x = f y ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (h:A->bool)`; `G':B group`;
                 `f:A->B`] GROUP_MONOMORPHISM_ALT) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  SIMP_TAC[group_monomorphism] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

(* ------------------------------------------------------------------------- *)
(* The number of automorphisms of an elliptic curve over an algebraically    *)
(* closed field is twice the width of its invariant in the characteristic    *)
(* of the field (24 and 12 at j = 0 in characteristic 2 and 3, else 6, 4     *)
(* or 2).                                                                    *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_CARD_JWIDTH_CHAR = prove
 (`!(k:A ring) a1 a2 a3 a4 a6.
        algebraically_closed_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> FINITE(ec_aut(k,a1,a2,a3,a4,a6)) /\
            CARD(ec_aut(k,a1,a2,a3,a4,a6)) =
            2 * ec_jwidth_char k (ring_char k) (ec_jinv(k,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[EC_JWIDTH_CHAR] THEN
  ASM_CASES_TAC `ring_char(k:A ring) = 2` THENL
   [ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THENL
     [MATCH_MP_TAC EC_AUT_CHAR2_0_CARD THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_AUT_CHAR23_CARD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char(k:A ring) = 3` THENL
   [ASM_REWRITE_TAC[ARITH_EQ] THEN COND_CASES_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THENL
     [MATCH_MP_TAC EC_AUT_CHAR3_0_CARD THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_AUT_CHAR23_CARD THEN ASM_REWRITE_TAC[ARITH_EQ]];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_AUT_CARD_JWIDTH THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Small lemmas on homomorphisms into a generated subfield, on the elements  *)
(* of a Galois group, on images under a map that is one to one on a set and  *)
(* on the map of points induced by a map of fields.                          *)
(* ------------------------------------------------------------------------- *)

(* A copy of EC_GROUP_CARRIER_POINTS (FLT/ecffield.ml), which keeps         *)
(* the needs closure small.                                                  *)

let X0M_EC_GROUP_CARRIER_POINTS = prove
 (`!f a1 a2 a3 a4 a6 p:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> (p IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) <=>
             ec_points(f,a1,a2,a3,a4,a6) p)`,
  SIMP_TAC[EC_GROUP] THEN REWRITE_TAC[IN]);;

let RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED = prove
 (`!(f:A->B) r l s.
        ring_homomorphism (r,l) f /\
        IMAGE f (ring_carrier r) SUBSET ring_carrier(subfield_generated l s)
        ==> ring_homomorphism (r,subfield_generated l s) f`,
  REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED] THEN
  SIMP_TAC[]);;

let GALOIS_GROUP_ELEMENT_PROPERTIES = prove
 (`!(h:A->B) k l f.
        f IN group_carrier(galois_group (k,l) h)
        ==> f permutes ring_carrier l /\ ring_automorphism l f /\
            (!x. x IN ring_carrier k ==> f(h x) = h x) /\
            inverse f IN group_carrier(galois_group (k,l) h) /\
            ring_homomorphism (l,l) f /\ ring_monomorphism (l,l) f /\
            (!x y. f x = f y <=> x = y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_INV) THEN
  REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[CONJUNCT1 GALOIS_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ASM_MESON_TAC[PERMUTES_INJECTIVE]]);;

let IMAGE_EQ_IMP_EQ_OF_INJECTIVE_ON = prove
 (`!(f:A->B) t x y.
        (!a b. a IN t /\ b IN t /\ f a = f b ==> a = b) /\
        x SUBSET t /\ y SUBSET t /\ IMAGE f x = IMAGE f y
        ==> x = y`,
  SET_TAC[]);;

let EC_MAP_ID = prove
 (`!p:(A#A)option. ec_map I p = p`,
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; ec_map; I_THM]);;

let IMAGE_EC_MAP_COMPOSE = prove
 (`!(g:B->C) (h:A->B) s.
        IMAGE (ec_map g) (IMAGE (ec_map h) s) = IMAGE (ec_map (g o h)) s`,
  REWRITE_TAC[GSYM IMAGE_o] THEN REPEAT GEN_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; EC_MAP_COMPOSE]);;

let EC_MAP_FIXED_ON_CURVE = prove
 (`!(f:A->A) r a1 a2 a3 a4 a6.
        (!x. x IN ring_carrier r ==> f x = x)
        ==> !p. ec_curve(r,a1,a2,a3,a4,a6) p ==> ec_map f p = p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; ec_map; ec_curve; option_INJ; PAIR_EQ] THEN
  ASM_SIMP_TAC[]);;

(* A field monomorphism of L into itself that fixes the coefficients of a    *)
(* curve carries the n-torsion points into the n-torsion points.             *)

let EC_MAP_FIXING_COEFFS_TORS = prove
 (`!(L:A ring) c1 c2 c3 c4 c6 sg n.
        field L /\
        c1 IN ring_carrier L /\ c2 IN ring_carrier L /\ c3 IN ring_carrier L /\
        c4 IN ring_carrier L /\ c6 IN ring_carrier L /\
        ~(ec_disc(L,c1,c2,c3,c4,c6) = ring_0 L) /\
        ring_monomorphism (L,L) sg /\
        sg c1 = c1 /\ sg c2 = c2 /\ sg c3 = c3 /\ sg c4 = c4 /\ sg c6 = c6
        ==> !p. p IN ec_tors(L,c1,c2,c3,c4,c6) n
                ==> ec_map sg p IN ec_tors(L,c1,c2,c3,c4,c6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A ring`; `L:A ring`; `sg:A->A`; `c1:A`; `c2:A`; `c3:A`;
                 `c4:A`; `c6:A`] EC_MAP_GROUP_HOMOMORPHISM_ALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN X_GEN_TAC `p:(A#A)option` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(p:(A#A)option) IN group_carrier(ec_group(L,c1,c2,c3,c4,c6))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0M_EC_GROUP_CARRIER_POINTS; EC_POINTS_NONSINGULAR;
                 ec_nonsingular];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `p:(A#A)option`) THEN
    ASM_SIMP_TAC[X0M_EC_GROUP_CARRIER_POINTS];
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
    REWRITE_TAC[ec_map]]);;

(* ------------------------------------------------------------------------- *)
(* More on the map of points induced by a map of fields.                     *)
(* ------------------------------------------------------------------------- *)

let EC_MAP_EQ_ON_CURVE = prove
 (`!(f:A->B) g r a1 a2 a3 a4 a6.
        (!x. x IN ring_carrier r ==> f x = g x)
        ==> !p. ec_curve(r,a1,a2,a3,a4,a6) p ==> ec_map f p = ec_map g p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; ec_map; ec_curve; option_INJ; PAIR_EQ] THEN
  ASM_SIMP_TAC[]);;

let EC_MAP_ID_IMAGE = prove
 (`!s:(A#A)option->bool. IMAGE (ec_map I) s = s`,
  GEN_TAC THEN
  MATCH_MP_TAC(SET_RULE `(!x:A. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
  REWRITE_TAC[EC_MAP_ID]);;

let IMAGE_EC_MAP_INVERSE_COMPOSE_EQ = prove
 (`!(f:A->A) g u c.
        f permutes u
        ==> (IMAGE (ec_map (inverse f o g)) c = c <=>
             IMAGE (ec_map g) c = IMAGE (ec_map f) c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES_o) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[IMAGE_EC_MAP_COMPOSE; o_ASSOC] THEN
    ASM_REWRITE_TAC[I_O_ID];
    REWRITE_TAC[GSYM IMAGE_EC_MAP_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IMAGE_EC_MAP_COMPOSE] THEN
    ASM_REWRITE_TAC[EC_MAP_ID_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Over a perfect field the function field of X_0(n) is separable over       *)
(* the j-line.                                                               *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_SEPARABLE_OVER_JQ = prove
 (`!(k:A ring) n.
        perfect_field k /\ ~(n = 0)
        ==> separable_extension
             (subfield_generated (x0_function_field k n)
               (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
              x0_function_field k n) I`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x0_function_field] THEN
  MATCH_MP_TAC LAURENT_SUBFIELD_SEPARABLE_OVER_JQ THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SET_TAC[];
    SET_TAC[];
    REWRITE_TAC[GSYM x0_function_field] THEN
    MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
    MATCH_MP_TAC X0_FUNCTION_FIELD_FINITE_OVER_JQ THEN
    ASM_SIMP_TAC[PERFECT_FIELD_IMP_FIELD]]);;

(* The two generators lie in the function field of X_0(n).                   *)

let X0_FUNCTION_FIELD_GENERATORS_IN_CARRIER = prove
 (`!(k:A ring) n.
        field k /\ ~(n = 0)
        ==> modular_jq k IN ring_carrier(x0_function_field k n) /\
            laurent_qexpand k n (modular_jq k) IN
            ring_carrier(x0_function_field k n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x0_function_field] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
  REWRITE_TAC[IN_UNION; IN_INSERT] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_INSERT; FORALL_IN_IMAGE;
              NOT_IN_EMPTY] THEN
  ASM_SIMP_TAC[LAURENT_CONST; LAURENT_QEXPAND; MODULAR_JQ]);;

(* ------------------------------------------------------------------------- *)
(* The setting: a finite Galois subfield s of l over K0 = k(t). The facts    *)
(* that every proof below starts from, and the curve ec_ofj l t with its     *)
(* coefficients c1, .., c6 in K0 (the same over every subfield).             *)
(* ------------------------------------------------------------------------- *)

let RING_MONOMORPHISM_INTO_SUBFIELD_GENERATED = prove
 (`!(f:A->B) r l s.
        ring_monomorphism (r,l) f /\
        IMAGE f (ring_carrier r) SUBSET ring_carrier(subfield_generated l s)
        ==> ring_monomorphism (r,subfield_generated l s) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED THEN
  ASM_REWRITE_TAC[]);;

let X0_MODULI_SETTING = prove
 (`!(k:A ring) (l:B ring) h t s.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        s IN finite_galois_subfields
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I
        ==> field k /\ field l /\ field(subfield_generated l s) /\
            s subfield_of l /\ s SUBSET ring_carrier l /\
            ring_carrier(subfield_generated l s) = s /\
            t IN s /\ IMAGE h (ring_carrier k) SUBSET s /\
            ring_carrier
             (subfield_generated l (t INSERT IMAGE h (ring_carrier k)))
            SUBSET s /\
            t IN ring_carrier
                  (subfield_generated l (t INSERT IMAGE h (ring_carrier k))) /\
            IMAGE h (ring_carrier k) SUBSET
            ring_carrier
             (subfield_generated l (t INSERT IMAGE h (ring_carrier k))) /\
            ring_char l = ring_char k /\
            field_extension (k,subfield_generated l s) h /\
            field_extension
             (k,subfield_generated l (t INSERT IMAGE h (ring_carrier k))) h /\
            transcendental_over (k,subfield_generated l s) h t /\
            subfield_generated (subfield_generated l s)
             (t INSERT IMAGE h (ring_carrier k)) =
            subfield_generated l (t INSERT IMAGE h (ring_carrier k)) /\
            finite_extension
             (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),
              subfield_generated l s) I /\
            galois_extension
             (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),
              subfield_generated l s) I /\
            algebraic_extension (subfield_generated l s,l) I /\
            ?c1 c2 c3 c4 c6.
                (c1 IN ring_carrier
                   (subfield_generated l
                     (t INSERT IMAGE h (ring_carrier k))) /\
                 c2 IN ring_carrier
                   (subfield_generated l
                     (t INSERT IMAGE h (ring_carrier k))) /\
                 c3 IN ring_carrier
                   (subfield_generated l
                     (t INSERT IMAGE h (ring_carrier k))) /\
                 c4 IN ring_carrier
                   (subfield_generated l
                     (t INSERT IMAGE h (ring_carrier k))) /\
                 c6 IN ring_carrier
                   (subfield_generated l
                     (t INSERT IMAGE h (ring_carrier k)))) /\
                (c1 IN s /\ c2 IN s /\ c3 IN s /\ c4 IN s /\ c6 IN s) /\
                (c1 IN ring_carrier l /\ c2 IN ring_carrier l /\
                 c3 IN ring_carrier l /\ c4 IN ring_carrier l /\
                 c6 IN ring_carrier l) /\
                ec_ofj l t = (l,c1,c2,c3,c4,c6) /\
                (!X. ec_ofj (subfield_generated l X) t =
                     (subfield_generated l X,c1,c2,c3,c4,c6)) /\
                ~(ec_disc(l,c1,c2,c3,c4,c6) = ring_0 l) /\
                (!X. ~(ec_disc(subfield_generated l X,c1,c2,c3,c4,c6) =
                       ring_0 l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [transcendental_over]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~(t:B = ring_0 l) /\ ~(t = ring_of_num l 1728)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[ALGEBRAIC_OVER_0];
      UNDISCH_TAC `~algebraic_over (k,l) (h:A->B) (ring_of_num l 1728)` THEN
      REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
      MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE THEN ASM_REWRITE_TAC[RING_OF_NUM]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IMAGE_I]) THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (k,l) (h:A->B)` THEN
    SIMP_TAC[ring_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET
    ring_carrier(subfield_generated l (t INSERT IMAGE h (ring_carrier k)))`
  MP_TAC THENL
   [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_REWRITE_TAC[INSERT_SUBSET];
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated l s) = (s:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) subring_of l /\ s SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF; SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN s /\ IMAGE (h:A->B) (ring_carrier k) SUBSET s`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier
     (subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)))
    subring_of l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_IMP_SUBRING_OF THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(l:B ring) = ring_char(k:A ring)` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:A->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k,subfield_generated l s) (h:A->B) /\
    field_extension
     (k,subfield_generated l (t INSERT IMAGE h (ring_carrier k))) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[field_extension; FIELD_SUBFIELD_GENERATED] THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated l s)
     ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)) =
    subfield_generated l (t INSERT IMAGE h (ring_carrier k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_REWRITE_TAC[INSERT_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_extension (subfield_generated l s,l) (I:B->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:B->B`; `I:B->B`;
      `subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `subfield_generated (l:B ring) s`; `l:B ring`]
     ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN
      ASM_SIMP_TAC[field_extension; FIELD_SUBFIELD_GENERATED;
                   RING_MONOMORPHISM_SUBFIELD_INCLUSION];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TRANSCENDENTAL_OVER_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X subring_of l /\ (t:B) IN X
        ==> ring_mul l (ring_neg l (ring_of_num l 36))
                     (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3) IN
            X /\
            ring_neg l (ring_pow l (ring_sub l t (ring_of_num l 1728)) 5) IN
            X`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MESON_TAC[IN_SUBRING_SUB; IN_SUBRING_NUM; IN_SUBRING_MUL;
              IN_SUBRING_NEG; IN_SUBRING_POW];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sub l (t:B) (ring_of_num l 1728)`; `ring_0 l:B`; `ring_0 l:B`;
    `ring_mul l (ring_neg l (ring_of_num l 36))
                (ring_pow l (ring_sub l (t:B) (ring_of_num l 1728)) 3)`;
    `ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num l 1728)) 5)`] THEN
  ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_NUM; IN_SUBRING_0; IN_SUBRING_MUL;
               IN_SUBRING_NEG; IN_SUBRING_POW; RING_SUB; RING_OF_NUM; RING_0;
               RING_MUL; RING_NEG; RING_POW] THEN
  SUBGOAL_THEN
   `ec_ofj l (t:B) =
    (l,ring_sub l t (ring_of_num l 1728),ring_0 l,ring_0 l,
     ring_mul l (ring_neg l (ring_of_num l 36))
                (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3),
     ring_neg l (ring_pow l (ring_sub l t (ring_of_num l 1728)) 5))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_OFJ_GENERIC] THEN REWRITE_TAC[ec_ofj_generic];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[ec_ofj; ec_ofj0; ec_ofj1728; ec_ofj_generic;
                SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
                RING_POW_SUBFIELD_GENERATED;
                RING_OF_NUM_SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`l:B ring`; `t:B`] EC_OFJ_DISC_UNIT) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    DISCH_TAC THEN GEN_TAC THEN
    REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8;
                CONJUNCT2 SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
                RING_POW_SUBFIELD_GENERATED;
                RING_OF_NUM_SUBFIELD_GENERATED] THEN
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8]]);;

(* The equations for ec_ofj among the hypotheses of a goal rewrite the other *)
(* hypotheses and the conclusion (after X0_MODULI_SETTING).                  *)

let EC_OFJ_NORM_TAC : tactic =
  fun ((asl,w) as gl) ->
    let is_ofj_eq th =
      let c = snd(strip_forall(concl th)) in
      is_eq c &&
      (let hd = fst(strip_comb(lhs c)) in
       is_const hd && fst(dest_const hd) = "ec_ofj") in
    let eqs = filter is_ofj_eq (map snd asl) in
    (RULE_ASSUM_TAC
      (fun th -> if is_ofj_eq th then th else REWRITE_RULE eqs th) THEN
     REWRITE_TAC eqs) gl;;

(* ------------------------------------------------------------------------- *)
(* A subgroup of order M of the curve over l lies in the M-torsion over a    *)
(* subfield that has all M^2 points of order dividing M.                     *)
(* ------------------------------------------------------------------------- *)

let EC_SUBGROUP_SUBSET_TORS_SUBFIELD = prove
 (`!(l:B ring) s c1 c2 c3 c4 c6 C M.
        algebraically_closed_field l /\ s subfield_of l /\
        c1 IN s /\ c2 IN s /\ c3 IN s /\ c4 IN s /\ c6 IN s /\
        ~(ec_disc(l,c1,c2,c3,c4,c6) = ring_0 l) /\
        ~(ring_char l divides M) /\
        CARD(ec_tors(subfield_generated l s,c1,c2,c3,c4,c6) M) = M EXP 2 /\
        C subgroup_of ec_group(l,c1,c2,c3,c4,c6) /\ C HAS_SIZE M
        ==> C SUBSET ec_tors(subfield_generated l s,c1,c2,c3,c4,c6) M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE]) THEN
  SUBGOAL_THEN
   `(c1:B) IN ring_carrier l /\ c2 IN ring_carrier l /\
    c3 IN ring_carrier l /\ c4 IN ring_carrier l /\ c6 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->bool`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
                 `c6:B`; `M:num`] EC_TORS_SUBFIELD_GENERATED_EQ_OF_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ec_tors; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `p:(B#B)option` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `p:(B#B)option`) THEN
    ASM_SIMP_TAC[X0M_EC_GROUP_CARRIER_POINTS];
    MP_TAC(ISPECL
     [`subgroup_generated (ec_group(l:B ring,c1,c2,c3,c4,c6)) C`;
      `p:(B#B)option`] GROUP_POW_GROUP_ORDER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED;
                 EC_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* The image of a model lies in every finite Galois subfield of l that has   *)
(* the M-torsion: it is separable over K0 and fixed by the group of l over   *)
(* that subfield, whose elements fix C pointwise.                            *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_IMAGE_IN_TORSION_FIELD = prove
 (`!(k:A ring) (l:B ring) h t M ps C s.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        ~(M = 0) /\ ~(ring_char k divides M) /\
        ring_homomorphism (x0_function_field k M,l) ps /\
        (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
        ps (modular_jq k) = t /\
        C subgroup_of ec_group (ec_ofj l t) /\ C HAS_SIZE M /\
        (!sg. sg IN group_carrier
                     (galois_group
                       (subfield_generated l
                         (t INSERT IMAGE h (ring_carrier k)),l) I) /\
              IMAGE (ec_map sg) C = C
              ==> !x. x IN ring_carrier (x0_function_field k M)
                      ==> sg (ps x) = ps x) /\
        s IN finite_galois_subfields
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        CARD {P | ec_curve (ec_ofj (subfield_generated l s) t) P /\
                  group_pow (ec_group (ec_ofj (subfield_generated l s) t))
                            P M = NONE} = M EXP 2
        ==> C SUBSET ec_tors (ec_ofj (subfield_generated l s) t) M /\
            IMAGE ps (ring_carrier (x0_function_field k M)) SUBSET s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `s:B->bool`]
        X0_MODULI_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EC_OFJ_NORM_TAC THEN
  SUBGOAL_THEN
   `CARD(ec_tors(subfield_generated l s,c1,c2,c3,c4,c6:B) M) = M EXP 2`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[ec_tors]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(C:(B#B)option->bool) SUBSET
    ec_tors(subfield_generated l s,c1,c2,c3,c4,c6) M`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_SUBGROUP_SUBSET_TORS_SUBFIELD THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `field(x0_function_field (k:A ring) M) /\
    (!c. c IN ring_carrier k
         ==> laurent_const k c IN ring_carrier(x0_function_field k M)) /\
    modular_jq k IN ring_carrier(x0_function_field k M)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `M:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
    MP_TAC(ISPECL [`k:A ring`; `M:num`]
          X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[field_extension; transcendental_over; ring_monomorphism;
                    ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (x0_function_field (k:A ring) M,l)
     (ps:(((1->num)->A)#((1->num)->A)->bool)->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `I:B->B`;
    `subfield_generated (x0_function_field (k:A ring) M)
      (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k))`;
    `x0_function_field (k:A ring) M`; `subfield_generated (l:B ring) s`;
    `l:B ring`] SEPARABLE_HOMOMORPHISM_FIXED_IMAGE_IN_BASE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC X0_FUNCTION_FIELD_SEPARABLE_OVER_JQ THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    MP_TAC(ISPECL
     [`ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `I:B->B`;
      `x0_function_field (k:A ring) M`; `subfield_generated (l:B ring) s`;
      `l:B ring`;
      `modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier (k:A ring))`]
     SUBFIELD_GENERATED_IMAGE_SUBSET) THEN
    ASM_REWRITE_TAC[IMAGE_I; RING_MONOMORPHISM_SUBFIELD_INCLUSION] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IMAGE_CLAUSES; INSERT_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    ASM SET_TAC[];
    MAP_EVERY X_GEN_TAC
     [`f:B->B`; `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[I_THM] o
      MATCH_MP GALOIS_GROUP_ELEMENT_PROPERTIES) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:B->B`) THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
        MATCH_MP_TAC(SET_RULE
         `(!x:A. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
        X_GEN_TAC `p:(B#B)option` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`f:B->B`; `subfield_generated (l:B ring) s`; `c1:B`; `c2:B`;
          `c3:B`; `c4:B`; `c6:B`] EC_MAP_FIXED_ON_CURVE) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        UNDISCH_TAC
         `(C:(B#B)option->bool) SUBSET
          ec_tors(subfield_generated l s,c1,c2,c3,c4,c6) M` THEN
        REWRITE_TAC[ec_tors; SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A place of the torsion field over a given place of X_0(M) at which j is   *)
(* finite: a place over the value of j exists, some embedding restricts it   *)
(* to the given place, and the embeddings are conjugate to the model.        *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_PLACE_ABOVE = prove
 (`!(k:A ring) (l:B ring) h t M ps s w.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        ~(M = 0) /\
        ring_homomorphism (x0_function_field k M,l) ps /\
        (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
        ps (modular_jq k) = t /\
        s IN finite_galois_subfields
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        IMAGE ps (ring_carrier (x0_function_field k M)) SUBSET s /\
        curve_place (k,x0_function_field k M) (laurent_const k) w /\
        modular_jq k IN w
        ==> ?W. curve_place (k,subfield_generated l s) h W /\
                &0 < curve_ord (subfield_generated l s) W
                      (ring_sub (subfield_generated l s) t
                        (h (curve_eval (k,x0_function_field k M)
                              (laurent_const k) w (modular_jq k)))) /\
                {y | y IN ring_carrier (x0_function_field k M) /\
                     ps y IN W} = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `s:B->bool`]
        X0_MODULI_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `j0 = curve_eval (k,x0_function_field k M) (laurent_const k) w
                    (modular_jq (k:A ring))` THEN
  SUBGOAL_THEN `(j0:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "j0" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`]
        X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[transcendental_over] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (x0_function_field (k:A ring) M,subfield_generated l s)
     (ps:(((1->num)->A)#((1->num)->A)->bool)->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),
      subfield_generated l s) (I:B->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < curve_ord (x0_function_field k M) w
          (ring_sub (x0_function_field k M) (modular_jq k)
                    (laurent_const (k:A ring) j0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) M`;
      `laurent_const (k:A ring)`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `modular_jq (k:A ring)`; `j0:A`] CURVE_HAS_VALUE_EVAL_DEGREE_ONE) THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED] THEN
    MATCH_MP_TAC(TAUT `~p ==> (p \/ q ==> q)`) THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~algebraic_over (k,x0_function_field k M) (laurent_const k)
                      (modular_jq (k:A ring))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subfield_generated (l:B ring) s`; `h:A->B`;
                 `t:B`; `j0:A`] CURVE_PLACE_EXISTS_ORD_POS_SUB_CONST) THEN
  ASM_SIMP_TAC[GALOIS_IMP_SEPARABLE_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `W0:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) M`;
    `subfield_generated (l:B ring) s`; `laurent_const (k:A ring)`;
    `h:A->B`; `modular_jq (k:A ring)`; `t:B`; `j0:A`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `W0:B->bool`]
   CURVE_GALOIS_COVER_PLACES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `g:(((1->num)->A)#((1->num)->A)->bool)->B` THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
    MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) M`;
      `subfield_generated (l:B ring) s`; `laurent_const (k:A ring)`;
      `h:A->B`; `modular_jq (k:A ring)`; `t:B`;
      `g:(((1->num)->A)#((1->num)->A)->bool)->B`]
     CURVE_GALOIS_EMBEDDING_FACTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o
    SPEC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` o
    el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(((1->num)->A)#((1->num)->A)->bool)->B`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) M`;
    `subfield_generated (l:B ring) s`; `laurent_const (k:A ring)`;
    `h:A->B`; `modular_jq (k:A ring)`; `t:B`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`]
   CURVE_GALOIS_EMBEDDING_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:B->B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GALOIS_GROUP_ELEMENT_PROPERTIES) THEN
  EXISTS_TAC `IMAGE (r:B->B) W0` THEN
  SUBGOAL_THEN
   `curve_place (k,subfield_generated l s) (h:A->B) (IMAGE (r:B->B) W0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `subfield_generated (l:B ring) s`; `h:A->B`; `I:B->B`; `r:B->B`;
      `W0:B->bool`] CURVE_GALOIS_PLACE_IMAGE_EQ) THEN
    ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier (x0_function_field (k:A ring) M) /\
         (ps:(((1->num)->A)#((1->num)->A)->bool)->B) y IN
         IMAGE (r:B->B) W0} = w`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_CASES_TAC
     `(y:((1->num)->A)#((1->num)->A)->bool) IN
      ring_carrier (x0_function_field k M)` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) M`;
    `subfield_generated (l:B ring) s`; `laurent_const (k:A ring)`;
    `h:A->B`; `modular_jq (k:A ring)`; `t:B`; `j0:A`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `IMAGE (r:B->B) W0`]
   CURVE_GALOIS_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INT_LT_MUL THEN ASM_REWRITE_TAC[INT_OF_NUM_LT]);;

(* ------------------------------------------------------------------------- *)
(* The order of j - j0 at the place of X_0(M) under a place W of the         *)
(* torsion field is the number of the embeddings sg o ps, sg in the          *)
(* decomposition group of W.                                                 *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_EMBEDDINGS_SAME_PLACE = prove
 (`!(k:A ring) (l:B ring) h t M ps s W j0.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        ~(M = 0) /\
        ring_homomorphism (x0_function_field k M,l) ps /\
        (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
        ps (modular_jq k) = t /\
        s IN finite_galois_subfields
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        IMAGE ps (ring_carrier (x0_function_field k M)) SUBSET s /\
        j0 IN ring_carrier k /\
        curve_place (k,subfield_generated l s) h W /\
        &0 < curve_ord (subfield_generated l s) W
              (ring_sub (subfield_generated l s) t (h j0))
        ==> curve_ord (x0_function_field k M)
             {y | y IN ring_carrier (x0_function_field k M) /\ ps y IN W}
             (ring_sub (x0_function_field k M) (modular_jq k)
                       (laurent_const k j0)) =
            &(CARD
               (IMAGE
                 (\sg. RESTRICTION (ring_carrier (x0_function_field k M))
                                   (sg o ps))
                 {sg | sg IN group_carrier
                         (galois_group
                           (subfield_generated l
                             (t INSERT IMAGE h (ring_carrier k)),
                            subfield_generated l s) I) /\
                       IMAGE sg W = W}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `s:B->bool`]
        X0_MODULI_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,x0_function_field (k:A ring) M) (laurent_const k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`]
        X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[transcendental_over] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (x0_function_field (k:A ring) M,subfield_generated l s)
     (ps:(((1->num)->A)#((1->num)->A)->bool)->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) M`;
    `subfield_generated (l:B ring) s`; `laurent_const (k:A ring)`;
    `h:A->B`; `modular_jq (k:A ring)`; `t:B`; `j0:A`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `W:B->bool`]
   CURVE_GALOIS_COVER_PLACES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `g:(((1->num)->A)#((1->num)->A)->bool)->B` THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
    MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) M`;
      `subfield_generated (l:B ring) s`; `laurent_const (k:A ring)`;
      `h:A->B`; `modular_jq (k:A ring)`; `t:B`;
      `g:(((1->num)->A)#((1->num)->A)->bool)->B`]
     CURVE_GALOIS_EMBEDDING_FACTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
    MP_TAC(SPEC `ps:(((1->num)->A)#((1->num)->A)->bool)->B`
            (el 4 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; ring_homomorphism_extensions] THEN
  X_GEN_TAC `g':(((1->num)->A)#((1->num)->A)->bool)->B` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`ps:(((1->num)->A)#((1->num)->A)->bool)->B`;
      `g':(((1->num)->A)#((1->num)->A)->bool)->B`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:B->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `sg:B->B` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SMT_TAC[IN_EXTENSIONAL_UNDEFINED]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:B->B`
   (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[I_THM] o
    MATCH_MP GALOIS_GROUP_ELEMENT_PROPERTIES) THEN
  SUBGOAL_THEN
   `(sg:B->B) t = t /\ (!c. c IN ring_carrier k ==> sg((h:A->B) c) = h c)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_const (k:A ring)`; `h:A->B`;
    `(sg:B->B) o (ps:(((1->num)->A)#((1->num)->A)->bool)->B)`;
    `k:A ring`; `x0_function_field (k:A ring) M`;
    `subfield_generated (l:B ring) s`]
   RESTRICTION_IN_RING_HOMOMORPHISM_EXTENSIONS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[o_THM] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subfield_generated (l:B ring) s` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION; o_THM];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_CASES_TAC
     `(y:((1->num)->A)#((1->num)->A)->bool) IN
      ring_carrier (x0_function_field k M)` THEN
    ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two elements sg, sg' of the group of the torsion field give the same      *)
(* embedding sg o ps exactly when they carry C to the same subgroup: the     *)
(* quotient inverse sg' o sg extends to l, and there the model decides.      *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_EMBEDDING_FIBRES = prove
 (`!(k:A ring) (l:B ring) h t M ps C s sg sg'.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        (!sg. sg IN group_carrier
                     (galois_group
                       (subfield_generated l
                         (t INSERT IMAGE h (ring_carrier k)),l) I)
              ==> ((!x. x IN ring_carrier (x0_function_field k M)
                        ==> sg (ps x) = ps x) <=>
                   IMAGE (ec_map sg) C = C)) /\
        s IN finite_galois_subfields
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        C SUBSET ec_tors (ec_ofj (subfield_generated l s) t) M /\
        IMAGE ps (ring_carrier (x0_function_field k M)) SUBSET s /\
        sg IN group_carrier
               (galois_group
                 (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),
                  subfield_generated l s) I) /\
        sg' IN group_carrier
                (galois_group
                  (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),
                   subfield_generated l s) I)
        ==> (RESTRICTION (ring_carrier (x0_function_field k M)) (sg o ps) =
             RESTRICTION (ring_carrier (x0_function_field k M)) (sg' o ps) <=>
             IMAGE (ec_map sg) C = IMAGE (ec_map sg') C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `s:B->bool`]
        X0_MODULI_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EC_OFJ_NORM_TAC THEN
  SUBGOAL_THEN
   `!p. p IN C ==> ec_curve(subfield_generated l s,c1,c2,c3,c4,c6:B) p`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(C:(B#B)option->bool) SUBSET
      ec_tors(subfield_generated l s,c1,c2,c3,c4,c6) M` THEN
    SIMP_TAC[ec_tors; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`;
    `subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `subfield_generated (l:B ring) s`; `sg':B->B`]
   GALOIS_GROUP_ELEMENT_PROPERTIES) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`galois_group
      (subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),
       subfield_generated l s) (I:B->B)`;
    `inverse (sg':B->B)`; `sg:B->B`] GROUP_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),
      subfield_generated l s) (I:B->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`; `I:B->B`;
    `subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `subfield_generated (l:B ring) s`; `l:B ring`;
    `inverse (sg':B->B) o (sg:B->B)`]
   GALOIS_GROUP_EXTEND_ALGEBRAIC_CLOSURE) THEN
  ASM_REWRITE_TAC[I_O_ID; I_THM; o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `ut:B->B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ut:B->B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN
  TRANS_TAC EQ_TRANS
   `!y. y IN ring_carrier (x0_function_field (k:A ring) M)
        ==> (ut:B->B)
              ((ps:(((1->num)->A)#((1->num)->A)->bool)->B) y) = ps y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[]
     `(!y:A. P y ==> (Q y <=> R y))
      ==> ((!y. P y ==> Q y) <=> (!y. P y ==> R y))`) THEN
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(ps:(((1->num)->A)#((1->num)->A)->bool)->B) y IN s`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP PERMUTES_INVERSE_EQ th]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE (ec_map (ut:B->B)) C =
    IMAGE (ec_map (inverse (sg':B->B) o (sg:B->B)))
          (C:(B#B)option->bool)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `p:(B#B)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`ut:B->B`; `inverse (sg':B->B) o (sg:B->B)`;
      `subfield_generated (l:B ring) s`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
      `c6:B`] EC_MAP_EQ_ON_CURVE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[o_THM]; DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC IMAGE_EC_MAP_INVERSE_COMPOSE_EQ THEN
    EXISTS_TAC `s:B->bool` THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The ramification of j at the place w of X_0(M) cut out by a place W of    *)
(* the torsion field is the size of the orbit of C under the decomposition   *)
(* group of W.                                                               *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_RAMIFICATION_EQ_ORBIT = prove
 (`!(k:A ring) (l:B ring) h t M ps C s W w.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        ~(M = 0) /\
        ring_homomorphism (x0_function_field k M,l) ps /\
        (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
        ps (modular_jq k) = t /\
        (!sg. sg IN group_carrier
                     (galois_group
                       (subfield_generated l
                         (t INSERT IMAGE h (ring_carrier k)),l) I)
              ==> ((!x. x IN ring_carrier (x0_function_field k M)
                        ==> sg (ps x) = ps x) <=>
                   IMAGE (ec_map sg) C = C)) /\
        s IN finite_galois_subfields
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        C SUBSET ec_tors (ec_ofj (subfield_generated l s) t) M /\
        IMAGE ps (ring_carrier (x0_function_field k M)) SUBSET s /\
        curve_place (k,subfield_generated l s) h W /\
        &0 < curve_ord (subfield_generated l s) W
              (ring_sub (subfield_generated l s) t
                (h (curve_eval (k,x0_function_field k M)
                      (laurent_const k) w (modular_jq k)))) /\
        {y | y IN ring_carrier (x0_function_field k M) /\ ps y IN W} = w
        ==> place_ramification_j k M w =
            CARD {IMAGE (ec_map sg) C | sg |
                  sg IN group_carrier
                         (galois_group
                           (subfield_generated l
                             (t INSERT IMAGE h (ring_carrier k)),
                            subfield_generated l s) I) /\
                  IMAGE sg W = W}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[place_ramification_j] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `s:B->bool`; `W:B->bool`;
    `curve_eval (k,x0_function_field k M) (laurent_const k) w
                (modular_jq (k:A ring))`]
   X0_MODEL_EMBEDDINGS_SAME_PLACE) THEN
  ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_MAX; INT_POS; NUM_OF_INT_OF_NUM] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SIMPLE_IMAGE_GEN] THEN
  MATCH_MP_TAC CARD_IMAGE_EQ_OF_SAME_FIBRES THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
     [IN_FINITE_GALOIS_SUBFIELDS]) THEN
    SIMP_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`sg:B->B`; `sg':B->B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC X0_MODEL_EMBEDDING_FIBRES THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`; `t:B`; `s:B->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An equivariant reduction theta carries the orbit of a subgroup C under a  *)
(* set D of field maps onto the orbit of theta C under the automorphisms of  *)
(* the reduced curve, as soon as every automorphism is induced by an         *)
(* element of D up to sign: a subgroup is its own negative.                  *)
(* ------------------------------------------------------------------------- *)

let EC_REDUCTION_ORBIT_EQ = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 (L:B ring) c1 c2 c3 c4 c6
    (D:(B->B)->bool) (theta:(B#B)option->(A#A)option) C.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        field L /\
        c1 IN ring_carrier L /\ c2 IN ring_carrier L /\ c3 IN ring_carrier L /\
        c4 IN ring_carrier L /\ c6 IN ring_carrier L /\
        group_homomorphism
         (ec_group(L,c1,c2,c3,c4,c6),ec_group(k,a1,a2,a3,a4,a6)) theta /\
        C subgroup_of ec_group(L,c1,c2,c3,c4,c6) /\
        (!g. g IN D
             ==> ?c. c IN ec_aut(k,a1,a2,a3,a4,a6) /\
                     !P. P IN ec_points(L,c1,c2,c3,c4,c6)
                         ==> ec_cov_point k c (theta P) =
                             theta(ec_map g P)) /\
        (!c. c IN ec_aut(k,a1,a2,a3,a4,a6)
             ==> ?g. g IN D /\
                     ((!P. P IN ec_points(L,c1,c2,c3,c4,c6)
                           ==> ec_cov_point k c (theta P) =
                               theta(ec_map g P)) \/
                      (!P. P IN ec_points(L,c1,c2,c3,c4,c6)
                           ==> ec_cov_point k c (theta P) =
                               group_inv(ec_group(k,a1,a2,a3,a4,a6))
                                (theta(ec_map g P)))))
        ==> {IMAGE theta (IMAGE (ec_map g) C) | g | g IN D} =
            {IMAGE (ec_cov_point k c) (IMAGE theta C) | c |
             c IN ec_aut(k,a1,a2,a3,a4,a6)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!P. P IN C ==> P IN ec_points(L:B ring,c1,c2,c3,c4,c6)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[EC_GROUP; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (theta:(B#B)option->(A#A)option) C subgroup_of
    ec_group(k:A ring,a1,a2,a3,a4,a6)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN D
        ==> ?c. c IN ec_aut(k:A ring,a1,a2,a3,a4,a6) /\
                IMAGE theta (IMAGE (ec_map (g:B->B)) C) =
                IMAGE (ec_cov_point k c)
                      (IMAGE (theta:(B#B)option->(A#A)option) C)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:B->B`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A#A#A#A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC IMAGE_EQ THEN
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `X:(A#A)option->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `g:B->B`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:B->B`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A#A#A#A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:A#A#A#A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC IMAGE_EQ THEN
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `IMAGE (group_inv(ec_group(k:A ring,a1,a2,a3,a4,a6)))
          (IMAGE (theta:(B#B)option->(A#A)option)
                 (IMAGE (ec_map (g:B->B)) C))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC IMAGE_EQ THEN
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBGROUP_OF_IMAGE_INV THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:B->B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':A#A#A#A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `ec_group(k:A ring,a1,a2,a3,a4,a6)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
  REWRITE_TAC[GSYM group_automorphism] THEN
  MATCH_MP_TAC EC_AUT_POINTS THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A subgroup C of order M of the curve over l with its points in a          *)
(* subfield L, and a homomorphism theta of the points over L with no         *)
(* kernel on the M-torsion: C is a cyclic subgroup of the curve over L,      *)
(* theta C a cyclic subgroup of order M, theta one to one on the torsion.    *)
(* ------------------------------------------------------------------------- *)

let EC_REDUCTION_CYCLIC_SUBGROUP = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 (L:B ring) (l:B ring) c1 c2 c3 c4 c6
    (theta:(B#B)option->(A#A)option) C M.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        field L /\ field l /\ ring_monomorphism (L,l) (I:B->B) /\
        c1 IN ring_carrier L /\ c2 IN ring_carrier L /\ c3 IN ring_carrier L /\
        c4 IN ring_carrier L /\ c6 IN ring_carrier L /\
        ~(ec_disc(L,c1,c2,c3,c4,c6) = ring_0 L) /\
        group_homomorphism
         (ec_group(L,c1,c2,c3,c4,c6),ec_group(k,a1,a2,a3,a4,a6)) theta /\
        C subgroup_of ec_group(l,c1,c2,c3,c4,c6) /\
        cyclic_group (subgroup_generated (ec_group(l,c1,c2,c3,c4,c6)) C) /\
        C HAS_SIZE M /\
        C SUBSET ec_tors(L,c1,c2,c3,c4,c6) M /\
        (!P. P IN ec_tors(L,c1,c2,c3,c4,c6) M /\ theta P = NONE
             ==> P = NONE)
        ==> C subgroup_of ec_group(L,c1,c2,c3,c4,c6) /\
            IMAGE theta C subgroup_of ec_group(k,a1,a2,a3,a4,a6) /\
            cyclic_group
             (subgroup_generated (ec_group(k,a1,a2,a3,a4,a6))
                                 (IMAGE theta C)) /\
            IMAGE theta C HAS_SIZE M /\
            (!x y. x IN ec_tors(L,c1,c2,c3,c4,c6) M /\
                   y IN ec_tors(L,c1,c2,c3,c4,c6) M /\
                   theta x = theta y
                   ==> x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE]) THEN
  SUBGOAL_THEN
   `!p. ec_curve(L:B ring,c1,c2,c3,c4,c6) p
        ==> p IN group_carrier(ec_group(L,c1,c2,c3,c4,c6))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0M_EC_GROUP_CARRIER_POINTS; EC_POINTS_NONSINGULAR;
                 ec_nonsingular];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN C ==> p IN group_carrier(ec_group(L:B ring,c1,c2,c3,c4,c6))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(C:(B#B)option->bool) SUBSET ec_tors(L,c1,c2,c3,c4,c6) M` THEN
    REWRITE_TAC[ec_tors; SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `l:B ring`; `I:B->B`; `c1:B`; `c2:B`; `c3:B`;
                 `c4:B`; `c6:B`] EC_MAP_GROUP_HOMOMORPHISM_ALL) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ec_group(L:B ring,c1,c2,c3,c4,c6)`; `ec_group(l:B ring,c1,c2,c3,c4,c6)`;
    `ec_map (I:B->B)`; `C:(B#B)option->bool`]
   CYCLIC_SUBGROUP_MONOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[group_monomorphism; EC_MAP_ID] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(ec_group(L:B ring,c1,c2,c3,c4,c6)) /\ x IN C} =
    C`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL
   [SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    X_GEN_TAC `p:(B#B)option` THEN DISCH_TAC THEN
    EXISTS_TAC `p:(B#B)option` THEN ASM_SIMP_TAC[EC_MAP_ID];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`]
        EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`ec_group(L:B ring,c1,c2,c3,c4,c6)`; `ec_group(k:A ring,a1,a2,a3,a4,a6)`;
    `theta:(B#B)option->(A#A)option`; `C:(B#B)option->bool`]
   CYCLIC_SUBGROUP_INJECTIVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `p:(B#B)option` THEN STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    STRIP_TAC THEN ASM_SIMP_TAC[HAS_SIZE; FINITE_IMAGE]] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_INJECTIVE_ON_SUBGROUP THEN
  MAP_EVERY EXISTS_TAC
   [`ec_group(L:B ring,c1,c2,c3,c4,c6)`;
    `ec_group(k:A ring,a1,a2,a3,a4,a6)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_TORS_SUBGROUP THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem with its construction: a finite Galois subfield s with   *)
(* the M-torsion and the image of the model, a place W of it over w, a good  *)
(* model of ec_ofj at W reducing to E0 (b1, .., b6, kappa, e, gma), and H =  *)
(* the reduction of C: a cyclic subgroup of order M of E0 whose stabilizer   *)
(* in the automorphisms of E0 has the ramification of j at w as its index.   *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_PLACE_REDUCED_SUBGROUP = prove
 (`!(k:A ring) (l:B ring) h t M ps C w a1 a2 a3 a4 a6.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        ~(M = 0) /\ ~(ring_char k divides M) /\
        ring_homomorphism (x0_function_field k M,l) ps /\
        (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
        ps (modular_jq k) = t /\
        C subgroup_of ec_group (ec_ofj l t) /\
        cyclic_group (subgroup_generated (ec_group (ec_ofj l t)) C) /\
        C HAS_SIZE M /\
        (!sg. sg IN group_carrier
                     (galois_group
                       (subfield_generated l
                         (t INSERT IMAGE h (ring_carrier k)),l) I)
              ==> ((!x. x IN ring_carrier (x0_function_field k M)
                        ==> sg (ps x) = ps x) <=>
                   IMAGE (ec_map sg) C = C)) /\
        curve_place (k,x0_function_field k M) (laurent_const k) w /\
        modular_jq k IN w /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_jinv(k,a1,a2,a3,a4,a6) =
        curve_eval (k,x0_function_field k M) (laurent_const k) w
                   (modular_jq k)
        ==> ?s W m b1 b2 b3 b4 b6 kappa e gma H.
              s IN finite_galois_subfields
                    (subfield_generated l
                      (t INSERT IMAGE h (ring_carrier k)),l) I /\
              IMAGE ps (ring_carrier (x0_function_field k M)) SUBSET s /\
              C SUBSET ec_tors (ec_ofj (subfield_generated l s) t) M /\
              curve_place (k,subfield_generated l s) h W /\
              maximal_ideal
               (subring_generated (subfield_generated l s) W) m /\
              {y | y IN ring_carrier (x0_function_field k M) /\
                   ps y IN W} = w /\
              b1 IN W /\ b2 IN W /\ b3 IN W /\ b4 IN W /\ b6 IN W /\
              kappa IN ec_covs (subfield_generated l s) /\
              ec_cov (ec_ofj (subfield_generated l s) t) kappa =
              (subfield_generated l s,b1,b2,b3,b4,b6) /\
              ring_unit (subring_generated (subfield_generated l s) W)
               (ec_disc(subfield_generated l s,b1,b2,b3,b4,b6)) /\
              ring_isomorphism
               (quotient_ring
                 (subring_generated (subfield_generated l s) W) m,k) e /\
              (!c. c IN ring_carrier k
                   ==> e(ring_coset
                          (subring_generated (subfield_generated l s) W) m
                          (h c)) = c) /\
              gma IN ec_covs k /\
              ec_cov(k,
               e(ring_coset (subring_generated (subfield_generated l s) W)
                  m b1),
               e(ring_coset (subring_generated (subfield_generated l s) W)
                  m b2),
               e(ring_coset (subring_generated (subfield_generated l s) W)
                  m b3),
               e(ring_coset (subring_generated (subfield_generated l s) W)
                  m b4),
               e(ring_coset (subring_generated (subfield_generated l s) W)
                  m b6)) gma = (k,a1,a2,a3,a4,a6) /\
              H = IMAGE
                   (\P. ec_cov_point k gma
                         (ec_map e
                           (ec_vreduce (subfield_generated l s) W m
                             (ec_cov_point (subfield_generated l s) kappa
                               P)))) C /\
              H subgroup_of ec_group(k,a1,a2,a3,a4,a6) /\
              cyclic_group
               (subgroup_generated (ec_group(k,a1,a2,a3,a4,a6)) H) /\
              H HAS_SIZE M /\
              place_ramification_j k M w *
              CARD {c | c IN ec_aut(k,a1,a2,a3,a4,a6) /\
                        IMAGE (ec_cov_point k c) H = H} =
              CARD(ec_aut(k,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`]
    EXISTS_EQUIVARIANT_TORSION_REDUCTION_OFJ_FORALL_PLACE_REDUCEHOM) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "R"))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `C:(B#B)option->bool`;
    `s:B->bool`] X0_MODEL_IMAGE_IN_TORSION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `sg:B->B`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `s:B->bool`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`] X0_MODEL_PLACE_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `subfield_generated (l:B ring) s`; `h:A->B`;
                 `W:B->bool`] CURVE_PLACE_MAXIMAL_IDEAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:B->bool`) THEN
  REMOVE_THEN "R" (MP_TAC o SPECL
   [`curve_eval (k,x0_function_field k M) (laurent_const k) w
                (modular_jq (k:A ring))`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `W:B->bool`; `m:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `s:B->bool`]
        X0_MODULI_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EC_OFJ_NORM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `subfield_generated (l:B ring) s`; `l:B ring`; `c1:B`; `c2:B`; `c3:B`;
    `c4:B`; `c6:B`; `theta:(B#B)option->(A#A)option`;
    `C:(B#B)option->bool`; `M:num`] EC_REDUCTION_CYCLIC_SUBGROUP) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_SUBFIELD_INCLUSION;
                  CONJUNCT2 SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `P:(B#B)option` THEN STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN C ==> P IN ec_points(subfield_generated l s,c1,c2,c3,c4,c6:B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(C:(B#B)option->bool) subgroup_of
      ec_group(subfield_generated l s,c1,c2,c3,c4,c6)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[EC_GROUP; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group
                (subfield_generated l
                  ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),
                 subfield_generated l s) I)
        ==> IMAGE (ec_map g) C SUBSET
            ec_tors(subfield_generated l s,c1,c2,c3,c4,c6) M`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:B->B` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[I_THM] o
      MATCH_MP GALOIS_GROUP_ELEMENT_PROPERTIES) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p:(B#B)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated (l:B ring) s`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
      `c6:B`; `g:B->B`; `M:num`] EC_MAP_FIXING_COEFFS_TORS) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `(C:(B#B)option->bool) SUBSET
      ec_tors(subfield_generated l s,c1,c2,c3,c4,c6) M` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`s:B->bool`; `W:B->bool`; `m:B->bool`; `b1:B`; `b2:B`; `b3:B`; `b4:B`;
    `b6:B`; `kappa:B#B#B#B`; `e:(B->bool)->A`; `gma:A#A#A#A`;
    `IMAGE
      (\P. ec_cov_point k (gma:A#A#A#A)
            (ec_map (e:(B->bool)->A)
              (ec_vreduce (subfield_generated l s) W m
                (ec_cov_point (subfield_generated l s) (kappa:B#B#B#B)
                  P)))) (C:(B#B)option->bool)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE
     (\P. ec_cov_point k (gma:A#A#A#A)
           (ec_map (e:(B->bool)->A)
             (ec_vreduce (subfield_generated l s) W m
               (ec_cov_point (subfield_generated l s) (kappa:B#B#B#B)
                 P)))) (C:(B#B)option->bool) =
    IMAGE (theta:(B#B)option->(A#A)option) C`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `C:(B#B)option->bool`;
    `s:B->bool`; `W:B->bool`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   X0_MODEL_RAMIFICATION_EQ_ORBIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!g. g IN {g | g IN group_carrier
                        (galois_group
                          (subfield_generated l
                            ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),
                           subfield_generated l s) I) /\
                   IMAGE g W = W}
        ==> ?c. c IN ec_aut(k:A ring,a1,a2,a3,a4,a6) /\
                !P. P IN ec_points(subfield_generated l s,c1,c2,c3,c4,c6)
                    ==> ec_cov_point k c
                         ((theta:(B#B)option->(A#A)option) P) =
                        theta(ec_map g P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    EXISTS_TAC `(rho:(B->B)->A#A#A#A) g` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `subfield_generated (l:B ring) s`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
    `c6:B`;
    `{g | g IN group_carrier
              (galois_group
                (subfield_generated l
                  ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),
                 subfield_generated l s) I) /\
          IMAGE g W = W}`;
    `theta:(B#B)option->(A#A)option`; `C:(B#B)option->bool`]
   EC_REDUCTION_ORBIT_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `IMAGE (theta:(B#B)option->(A#A)option) C`]
   EC_AUT_POINTSET_ORBIT_CARD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC
     `IMAGE (theta:(B#B)option->(A#A)option) C subgroup_of
      ec_group(k:A ring,a1,a2,a3,a4,a6)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  GEN_REWRITE_TAC (BINOP_CONV o RAND_CONV) [SIMPLE_IMAGE_GEN] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC CARD_IMAGE_EQ_OF_SAME_FIBRES THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`g1:B->B`; `g2:B->B`] THEN STRIP_TAC THEN
  EQ_TAC THENL [DISCH_THEN SUBST1_TAC THEN REFL_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC(ISPEC `theta:(B#B)option->(A#A)option`
    IMAGE_EQ_IMP_EQ_OF_INJECTIVE_ON) THEN
  EXISTS_TAC `ec_tors(subfield_generated l s,c1,c2,c3,c4,c6:B) M` THEN
  ASM_SIMP_TAC[] THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0moduli_base_saved_interface;;
type_invention_error := mg_x0moduli_base_saved_tie;;
