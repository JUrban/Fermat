(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE GOOD TORSION AT RESIDUE *)
(* GENUS 0 AND THE WEIL PAIRING, FIRST PART: THE COUNT, THE FIXED CLASSES,   *)
(* THE INERTIAL MAPS ON THE ROOTS OF UNITY.                                  *)
(*                                                                           *)
(* The setting of FLT/mg_cover_defs.ml: l the function field of a curve      *)
(* over an algebraically closed field k with a covering by two charts with   *)
(* one residue curve fb and m annuli (curve_two_component_covering), J =     *)
(* curve_pic0 (k,l) h, the good classes of J (curve_cover_good_class). Here  *)
(* k has characteristic 0, the residue curve fb has genus 0 and n is a       *)
(* number that is not 0 in fb. Write J[n] for the classes killed by n and    *)
(* G[n] for the good classes killed by n. Nothing is special to modular      *)
(* curves. The file has:                                                     *)
(*  - general lemmas: DIVIDES_EXP_OF_BOUND (a divisor d <= b of a power of   *)
(*    n divides n^b), GROUP_POW_CARD_INDEX_IN_NORMAL_SUBGROUP and            *)
(*    ABELIAN_SUBGROUP_INDEX_BOUND_POW (the power of an element by the index *)
(*    of a subgroup lies in the subgroup; Lagrange in the quotient group);   *)
(*  - CURVE_COVER_WEIL_SETTING: over a base of characteristic 0 a covering   *)
(*    is in the setting of the theorems on the Weil pairing of FLT/          *)
(*    mg_weil_orth.ml;                                                       *)
(*  - CURVE_COVER_GENUS_ZERO_TORSION_SQUARE, THE COUNT: the curve has genus  *)
(*    m - 1, CARD G[n] = n^(m - 1), CARD J[n] = n^(2 (m - 1)), so CARD       *)
(*    G[n]^2 = CARD J[n] (from the theorems of FLT/mg_cover_k0.ml and        *)
(*    FLT/mg_cover_lift.ml);                                                 *)
(*  - CURVE_COVER_CLAUSES_FIXED_POW_GOOD, CURVE_COVER_GROUP_FIXED_POW_GOOD:  *)
(*    for a set ig of maps with the clauses on descent and on orbits, in     *)
(*    particular for the inertia subgroup of a group of automorphisms of the *)
(*    covering, a fixed power of every class of order prime to the residue   *)
(*    characteristic that ig fixes is good (the antecedent on ig of the      *)
(*    theorems on isotropy);                                                 *)
(*  - CURVE_COVER_INERT_ROOT_OF_UNITY: an inertial map fixes the roots of    *)
(*    unity of k of order prime to the residue characteristic.               *)
(* The file pins the numeral priorities after its needs lines (num on top,   *)
(* then real, then int) and restores the interface and type_invention_error  *)
(* at its end.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 8 theorems of this file are kept.    *)

let mg_cover_isotropy_base_saved_tie = !type_invention_error;;
(* The needs lines. The first is read as in its own fresh load, and so are   *)
(* the files that the second still reads. The four priority calls put the    *)
(* files that the third line still reads (FLT/curvetaterank.ml and the       *)
(* eight files under it) into the state of the fresh load of FLT/            *)
(* mg_weil_card.ml (real, complex, num, int from the top).                   *)
type_invention_error := false;;
needs "FLT/mg_cover_inertia.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_lift_comp.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_weil_card.ml";;
type_invention_error := true;;

let mg_cover_isotropy_base_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A divisor d <= b of a power of n divides n^b.                             *)
(* ------------------------------------------------------------------------- *)

let DIVIDES_EXP_OF_BOUND = prove
 (`!n b d. ~(n = 0) /\ d <= b /\ (?j. d divides n EXP j)
           ==> d divides n EXP b`,
  GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
  INDUCT_TAC THEN X_GEN_TAC `d:num` THENL
   [REWRITE_TAC[LE] THEN STRIP_TAC THEN
    UNDISCH_TAC `d divides n EXP j` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `j:num` ASSUME_TAC)) THEN
  ASM_CASES_TAC `d = 1` THENL [ASM_REWRITE_TAC[DIVIDES_1]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  UNDISCH_TAC `p divides d` THEN GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d':num` SUBST_ALL_TAC) THEN
  REWRITE_TAC[EXP] THEN MATCH_MP_TAC DIVIDES_MUL2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRIME_DIVEXP THEN EXISTS_TAC `j:num` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(p * d') divides n EXP j` THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP DIVIDES_RMUL2);
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `~(d' = 0) /\ 2 * d' <= p * d'` MP_TAC THENL
     [CONJ_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `(p * d') divides n EXP j` THEN
        ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_ZERO; EXP_EQ_0];
        REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
        MATCH_MP_TAC PRIME_GE_2 THEN ASM_REWRITE_TAC[]];
      UNDISCH_TAC `p * d' <= SUC b` THEN
      SPEC_TAC(`p * d':num`,`t:num`) THEN ARITH_TAC];
    EXISTS_TAC `j:num` THEN
    UNDISCH_TAC `(p * d') divides n EXP j` THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP DIVIDES_LMUL2)]);;

(* ------------------------------------------------------------------------- *)
(* The power of an element of a finite group by the index of a normal        *)
(* subgroup lies in that subgroup.                                           *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_CARD_INDEX_IN_NORMAL_SUBGROUP = prove
 (`!G h d (x:A).
        FINITE(group_carrier G) /\ h normal_subgroup_of G /\
        CARD(group_carrier G) = d * CARD h /\ x IN group_carrier G
        ==> group_pow G x d IN h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `FINITE(h:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(h:A->bool) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN
    ASM_MESON_TAC[IN_SUBGROUP_ID; NOT_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset G h (x:A) IN group_carrier(quotient_group G h)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`] LAGRANGE_THEOREM_RIGHT) THEN
  ASM_REWRITE_TAC[EQ_MULT_RCANCEL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`quotient_group G (h:A->bool)`; `right_coset G h (x:A)`]
    GROUP_POW_GROUP_ORDER) THEN
  ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_POW_EQ_ID] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Subgroups t SUBSET s of an abelian group, s finite with at most b times   *)
(* as many elements as t: for some d <= b that divides CARD s the d-th power *)
(* of every element of s lies in t.                                          *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_SUBGROUP_INDEX_BOUND_POW = prove
 (`!G s t b.
        abelian_group (G:A group) /\ s subgroup_of G /\ FINITE s /\
        t subgroup_of G /\ t SUBSET s /\ CARD s <= b * CARD t
        ==> ?d. ~(d = 0) /\ d <= b /\ d divides CARD s /\
                !x. x IN s ==> group_pow G x d IN t`,
  let lemma = prove
   (`!a b c d. ~(a = 0) /\ a <= b * c /\ d * c = a
               ==> ~(d = 0) /\ d <= b /\ d divides a`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM))) THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM; LE_MULT_RCANCEL;
                NUMBER_RULE `(d:num) divides d * c`] THEN
    CONV_TAC TAUT) in
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `H = subgroup_generated G (s:A->bool)` THEN
  SUBGOAL_THEN `group_carrier(H:A group) = s` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->bool) normal_subgroup_of H` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
                 SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `~(CARD(s:A->bool) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN
    ASM_MESON_TAC[IN_SUBGROUP_ID; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H:A group`; `t:A->bool`] LAGRANGE_THEOREM_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d = CARD {right_coset H t (x:A) |x| x IN s}` THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`CARD(s:A->bool)`; `b:num`; `CARD(t:A->bool)`; `d:num`]
    lemma) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`H:A group`; `t:A->bool`; `d:num`; `x:A`]
    GROUP_POW_CARD_INDEX_IN_NORMAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "H" THEN
  REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED]);;

(* ========================================================================= *)
(* 1. THE SETTING OF THE WEIL PAIRING, AND THE COUNT.                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A covering over a base of characteristic 0 is in the setting of the       *)
(* theorems on the Weil pairing of FLT/mg_weil_orth.ml.                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_WEIL_SETTING = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0
     ==> algebraically_closed_field k /\ ring_char k = 0 /\
         field_extension (k,l) h /\
         (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
              finite_extension
               (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
               I) /\
         curve_over (k,l) h /\
         curve_has_principal_divisors (k,l) h /\ field k /\ field l`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ch" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  USE_THEN "cov" (fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 0 c; el 1 c; el 3 c]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_CHAR0_PERFECT THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  EXISTS_TAC `x0:B` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE COUNT AT RESIDUE GENUS 0: the curve has genus m - 1, G[n] has         *)
(* n^(m - 1) elements and J[n] has n^(2 (m - 1)): CARD G[n]^2 = CARD J[n].   *)
(* (CURVE_COVER_GENUS_ZERO_GENUS of FLT/mg_cover_k0.ml, CURVE_COVER_         *)
(* TORSION_GENUS_ZERO and CURVE_COVER_PIC0_TORSION_CARD of FLT/              *)
(* mg_cover_lift.ml; added here: 0 < m, n is not 0, and the arithmetic.)     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GENUS_ZERO_TORSION_SQUARE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     ~(ring_of_num fb n = ring_0 fb)
     ==> curve_genus (k,l) h = m - 1 /\
         {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                (dom2,pm2) x /\
              group_pow (curve_pic0 (k,l) h) x n =
              group_id (curve_pic0 (k,l) h)} HAS_SIZE n EXP (m - 1) /\
         {x | x IN group_carrier (curve_pic0 (k,l) h) /\
              group_pow (curve_pic0 (k,l) h) x n =
              group_id (curve_pic0 (k,l) h)}
         HAS_SIZE n EXP (2 * (m - 1)) /\
         CARD {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) x /\
                   group_pow (curve_pic0 (k,l) h) x n =
                   group_id (curve_pic0 (k,l) h)} EXP 2 =
         CARD {x | x IN group_carrier (curve_pic0 (k,l) h) /\
                   group_pow (curve_pic0 (k,l) h) x n =
                   group_id (curve_pic0 (k,l) h)}`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ch g0 nn" THEN
  SUBGOAL_THEN `~(n = 0)` (LABEL_TAC "n0") THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "nn" MP_TAC THEN
    REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  USE_THEN "cov" (ASSUME_TAC o CONJUNCT1 o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  SUBGOAL_THEN `curve_genus (k:A ring,l:B ring) h = m - 1`
  (LABEL_TAC "gen") THENL
   [MP_TAC(INST [`m - 1`,`t:num`]
     (SPEC_ALL CURVE_COVER_GENUS_ZERO_GENUS)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [UNDISCH_TAC `0 < m` THEN ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL CURVE_COVER_PIC0_TORSION_CARD) THEN
  MP_TAC(SPEC_ALL CURVE_COVER_TORSION_GENUS_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o el 1 o CONJUNCTS) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM EXP_MULT] THEN AP_TERM_TAC THEN ARITH_TAC);;

(* ========================================================================= *)
(* 2. AN INERTIAL MAP FIXES THE ROOTS OF UNITY OF ORDER PRIME TO THE RESIDUE *)
(* CHARACTERISTIC.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For an inertial map (sg,tg) of the covering and n not 0 in the residue    *)
(* field: tg z = z for every z of k with z^n = 1. (z and tg z lie in the     *)
(* valuation ring and have the same residue; two n-th roots of unity that    *)
(* are congruent modulo an ideal without n are equal: ROOTS_OF_UNITY_EQ_MOD_ *)
(* IDEAL of Library/ringtheory.ml. The inner lemma, the residue map of v as  *)
(* a ring homomorphism, is the inner lemma of REGULAR_PROLONGATION_RESIDUE_  *)
(* FROBENIUS_FIXED of FLT/mg_cover_one_count.ml with its proof.)             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_INERT_ROOT_OF_UNITY =
  let lemma = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (fb:C ring) (s:A->C)
      (w:B->bool) (r:B->C).
       field_extension (k,l) h /\ valuation_subring k v /\
       regular_prolongation (k,l) h v (fb,s) (w,r)
       ==> ring_homomorphism(subring_generated k v,fb) s`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      MP_TAC(MATCH_MP REGULAR_PROLONGATION_RESIDUE_FACTS th) THEN
      STRIP_ASSUME_TAC th) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
     [MP_TAC(CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [valuation_subring]
        (ASSUME `valuation_subring (k:A ring) v`)))) THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_0 k IN (v:A->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_0]; ALL_TAC] THEN
    REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_neg k (a:A) = ring_sub k (ring_0 k) a` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUB_LZERO THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(s:A->C) (ring_0 k) = ring_0 fb` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; MATCH_MP_TAC RING_SUB_LZERO THEN ASM_SIMP_TAC[]]) in
  prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt sg tg n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (I,I,I) (sg,tg) /\
     ~(ring_of_num fb n = ring_0 fb)
     ==> !z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k ==> tg z = z`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov aut nn" THEN
  X_GEN_TAC `z:A` THEN INTRO_TAC "zc zn" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  USE_THEN "cov" (fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 0 c; el 5 c]) THEN
  USE_THEN "aut" (fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_COVER_AUTOMORPHISM_PAIR th) in
    LABEL_TAC "tgh" (MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM
      (REWRITE_RULE[ring_automorphism] (el 1 c))) THEN
    ASSUME_TAC(el 3 c) THEN
    LABEL_TAC "res" (GSYM(REWRITE_RULE[I_THM] (el 6 c)))) THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated k v,fb) (s:A->C)`
  (LABEL_TAC "hs") THENL
   [MATCH_MP_TAC lemma THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`; `w1:B->bool`; `r1:B->C`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "nn" MP_TAC THEN
    REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(tg:A->A) z IN ring_carrier k /\ ring_pow k (tg z) n = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      USE_THEN "tgh" (fun th ->
        MP_TAC(SPECL [`z:A`; `n:num`] (MATCH_MP RING_HOMOMORPHISM_POW th)) THEN
        ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abv:A->real) z = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `z:A`; `n:num`]
      ABSOLUTE_VALUE_POW) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; ABSOLUTE_VALUE_1] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    MP_TAC(ISPECL [`(abv:A->real) z`; `n:num`] REAL_POW_EQ_1_IMP) THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `z:A`] ABSOLUTE_VALUE_POS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN v /\ (tg:A->A) z IN v` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->C) (ring_sub k (tg z) z) = ring_0 fb` ASSUME_TAC THENL
   [USE_THEN "hs" (fun th -> MP_TAC(SPECL [`(tg:A->A) z`; `z:A`]
      (MATCH_MP RING_HOMOMORPHISM_SUB th))) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_SUB_SUBRING_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUB_REFL THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated k (v:A->bool)` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated k (v:A->bool)`;
    `ring_kernel (subring_generated k v,fb) (s:A->C)`;
    `n:num`; `(tg:A->A) z`; `z:A`] ROOTS_OF_UNITY_EQ_MOD_IDEAL) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "hs" (fun th ->
    REWRITE_TAC[MATCH_MP RING_IDEAL_RING_KERNEL th]) THEN
  REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
  USE_THEN "hs" (fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED; FIELD_IMP_INTEGRAL_DOMAIN;
               CARRIER_SUBRING_GENERATED_SUBRING; RING_POW_SUBRING_GENERATED;
               RING_SUB_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED;
               IN_SUBRING_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_isotropy_base_saved_interface;;
type_invention_error := mg_cover_isotropy_base_saved_tie;;
