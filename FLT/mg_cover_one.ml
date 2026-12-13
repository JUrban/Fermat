(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH ONE COMPONENT (GOOD REDUCTION).             *)
(*                                                                           *)
(* A function field l of one variable over an algebraically closed field k   *)
(* with a valuation ring v of rank one (v = the unit ball of an absolute     *)
(* value abv), and a covering of ALL the places of l by ONE component chart  *)
(* without nodes: a valuation ring w of l over v with residue map r onto a   *)
(* function field fb of one variable over the residue field of v (the        *)
(* residue curve), and a place map pm from the places of l to the places of  *)
(* fb. This is the case of the covering with two components of FLT/          *)
(* mg_cover_defs.ml with one chart and no annulus; the predicate is a second *)
(* one, with the same clause names. Nothing is special to modular curves.    *)
(*                                                                           *)
(* THE COVERING. curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r)   *)
(*   (dom,pm), with the clauses                                              *)
(*  _BASE   h: k -> l is a field extension, k algebraically closed, l a      *)
(*     curve over k (curve_over) and finitely generated; v a valuation       *)
(*     subring of k, abv an absolute value with v = {abv <= 1}. (No element  *)
(*     pv: there are no widths. The trivial valuation v = k is allowed.)     *)
(*  _CHARTS  (w,r) (dom,{},pm) is a component chart of l with the residue    *)
(*     curve (fb,s) and the empty set of nodes.                              *)
(*  _RESIDUE_CURVE  fb is a curve over its constants s(v), finitely          *)
(*     generated.                                                            *)
(*  _DISCS  component_chart_discs: every place y of fb has a coordinate z    *)
(*     in w whose residue has order 1 at y and which maps the fibre of y     *)
(*     one to one onto the maximal ideal of v.                               *)
(*  _PLACES  every place of l lies in dom.                                   *)
(*  _GENUS  genus l = genus fb.                                              *)
(*                                                                           *)
(* THE SPECIALIZATION. curve_chart_sp (dom,pm) x is the image of the set x   *)
(* of divisors under the reduction curve_chart_reduction (dom,pm) (the push  *)
(* forward of divisors by pm). No representative is chosen. For a covering   *)
(* with one component:                                                       *)
(*  CURVE_CHART_SP  the specialization of the class of a divisor d is the    *)
(*     class of the reduction of d, for every d (the reductions of the       *)
(*     principal divisors of l are exactly the principal divisors of fb:     *)
(*     CURVE_CHART_REDUCTION_PRINCIPAL, _PRINCIPAL_LIFT; the reduction       *)
(*     keeps the degree: CURVE_CHART_REDUCTION_DIVISOR); it is trivial       *)
(*     exactly when the reduction of d is principal (CURVE_CHART_SP_EQ_ID);  *)
(*  CURVE_CHART_SP_HOMOMORPHISM, _EPIMORPHISM  it is a group homomorphism    *)
(*     of Pic0 of l ONTO Pic0 of fb (every divisor of fb is the reduction    *)
(*     of a divisor of l of the same degree: CURVE_CHART_REDUCTION_LIFT);    *)
(*  CURVE_CHART_TORSION_PRINCIPAL (divisors), CURVE_CHART_SP_TORSION         *)
(*     (classes)  a class x with x^n = 1, n not 0 in the residue field, and  *)
(*     with trivial specialization is trivial: the specialization is         *)
(*     injective on the torsion prime to the residue characteristic          *)
(*     (CURVE_CHART_SP_TORSION_MONOMORPHISM, _INJECTIVE);                    *)
(*  CURVE_CHART_SP_TORSION_ISOMORPHISM  if moreover the n-torsion of Pic0    *)
(*     of fb is finite with at most as many elements as the n-torsion of     *)
(*     Pic0 of l (both have n^(2 genus) elements when the counts are         *)
(*     known), the specialization is an isomorphism of the n-torsion         *)
(*     subgroups.                                                            *)
(*  CURVE_CHART_TORSION_FIXED  a semilinear automorphism of l that commutes  *)
(*     with the place map fixes every class killed by n, n not 0 in the      *)
(*     residue field (CURVE_CHART_REDUCTION_IMAGE, CURVE_CHART_SP_IMAGE and  *)
(*     the injectivity): with good reduction the torsion prime to the        *)
(*     residue characteristic is unramified.                                 *)
(*                                                                           *)
(* THE PROOF OF THE INJECTIVITY is that of CURVE_COVER_TORSION_PRINCIPAL of  *)
(* FLT/mg_cover_sp.ml with one chart: general position of g = genus          *)
(* places u of fb (a function with at most simple poles on u is constant),   *)
(* their lifts with divisor ez, a section f of d + ez whose scaled residue   *)
(* times a function of the reduction of d is a nonzero constant              *)
(* (CURVE_CHART_SECTION), so that de = div f + d + ez is effective with the  *)
(* reduction sum u; a function gf with divisor n (de - ez), normalized to    *)
(* gf(R) = 1 at a place R over a place of fb outside u by the pointwise law  *)
(* of the chart (COMPONENT_CHART_EVAL_RESIDUE, CURVE_CHART_NORMALIZED_       *)
(* FUNCTION); the simple pole step COMPONENT_CHART_SIMPLE_POLE_DIVISOR,      *)
(* which makes the residue of a scaling of gf - 1 a constant; that constant  *)
(* vanishes at the place under R (CURVE_CHART_FUNCTION_ONE): gf = 1.         *)
(*                                                                           *)
(* SECTIONS: GENERAL LEMMAS (six, none of which uses a definition of this    *)
(* file or of FLT/mg_cover_defs.ml); 1 the covering and its clauses;         *)
(* 2 the reduction of divisors; 3 the specialization; 4 torsion; 5           *)
(* automorphisms that commute with the place map.                            *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface at its end.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 36 theorems of this file are kept.  *)

let mg_cover_one_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_sp.ml";;
type_invention_error := true;;

let mg_cover_one_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A curve over an algebraically closed field has a place.                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_EXISTS_ALGCLOSED = prove
 (`!k l (h:A->B).
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h
        ==> ?w. curve_place (k,l) h w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC CURVE_PLACE_EXISTS_FUNCTION_FIELD THEN
  EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General position on a curve of genus g over an algebraically closed       *)
(* field: g places off a given finite set such that a function with at most  *)
(* simple poles at them and no other pole is constant (the second half of    *)
(* CURVE_GENERAL_POSITION_PAIR_ORD, without a set of nodes).                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_GENERAL_POSITION_ORD = prove
 (`!k l (h:A->B) b.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        FINITE b
        ==> ?u. FINITE u /\
                (!y. y IN u ==> curve_place (k,l) h y /\ ~(y IN b)) /\
                CARD u = curve_genus (k,l) h /\
                (!x. x IN ring_carrier l /\
                     (!w. curve_place (k,l) h w /\ ~(w IN u)
                          ==> &0 <= curve_ord l w x) /\
                     (!w. w IN u ==> -- &1 <= curve_ord l w x)
                     ==> ?c. c IN ring_carrier k /\ x = h c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_PLACE_EXISTS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `y0:B->bool`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `{y0:B->bool}`; `{y0:B->bool}`;
    `b:(B->bool)->bool`] CURVE_GENERAL_POSITION_PAIR_ORD) THEN
  ASM_REWRITE_TAC[FINITE_SING; NOT_INSERT_EMPTY; SUBSET_REFL] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_SING] THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:(B->bool)->bool`
   (X_CHOOSE_THEN `u:(B->bool)->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `u:(B->bool)->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pointwise law of a component chart in terms of values: a function f   *)
(* of the integers w that is regular at every place of the fibre of pm P     *)
(* has a residue regular at pm P, an integral value at P, and the value of   *)
(* the residue at pm P is the residue of the value at P.                     *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_EVAL_RESIDUE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm P f.
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
        P IN dom /\ curve_place_degree (k,l) h P = 1 /\
        f IN w /\ (!P'. P' IN dom /\ pm P' = pm P ==> f IN P')
        ==> r f IN pm P /\ curve_eval (k,l) h P f IN v /\
            curve_eval (subfield_generated fb (IMAGE s v),fb) I (pm P) (r f) =
            s(curve_eval (k,l) h P f)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ch feb cb pd deg fw fib" THEN
  USE_THEN "ch" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [component_chart] th) in
    LABEL_TAC "pl" (el 1 ths) THEN LABEL_TAC "pmp" (el 4 ths) THEN
    MP_TAC(SPEC `P:B->bool` (el 6 ths))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `f:B`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "near"))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CURVE_EVAL_OF_NEAR THEN ASM_REWRITE_TAC[I_THM] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "pmp" MATCH_MP_TAC THEN USE_THEN "pl" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    USE_THEN "near" (DISJ_CASES_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Law (A) on one fibre: a function without zero or pole on the fibre of y   *)
(* has a residue of order 0 at y.                                            *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_ORD_RESIDUE_FIBRE_ZERO = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm f y.
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        f IN w /\ ~(r f = ring_0 fb) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        ~(y IN nodes) /\
        (!P. P IN dom /\ pm P = y ==> curve_ord l P f = &0)
        ==> curve_ord fb y (r f) = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
                 `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `f:B`;
                 `y:C->bool`] COMPONENT_CHART_ORD_RESIDUE_FIBRE_SUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC ISUM_EQ_0 THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two elements of a free abelian group with the same coefficients on the    *)
(* generators are equal.                                                     *)
(* ------------------------------------------------------------------------- *)

let FREE_ABELIAN_GROUP_EQ = prove
 (`!(t:K->bool) d e.
        d IN group_carrier (free_abelian_group t) /\
        e IN group_carrier (free_abelian_group t) /\
        (!a. a IN t ==> dest_frag d a = dest_frag e a)
        ==> d = e`,
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support;
              FRAG_EQ; FUN_EQ_THM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An injective map of a set into a finite set with at most as many          *)
(* elements is onto.                                                         *)
(* ------------------------------------------------------------------------- *)

let SURJECTIVE_IMAGE_OF_INJECTIVE_CARD_LE = prove
 (`!(f:K->L) t u.
        FINITE u /\ IMAGE f t SUBSET u /\ CARD u <= CARD t /\
        (!x y. x IN t /\ y IN t /\ f x = f y ==> x = y)
        ==> IMAGE f t = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(IMAGE (f:K->L) t)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(t:K->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:K->L`; `t:K->bool`] FINITE_IMAGE_INJ_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET_LE THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:K->L`; `t:K->bool`] CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 1. THE COVERING WITH ONE COMPONENT AND ITS CLAUSES.                       *)
(* ========================================================================= *)

let curve_one_component_covering = new_definition
 `curve_one_component_covering (k:A ring,l:B ring) (h:A->B)
        (v:A->bool,abv:A->real) (fb:C ring,s:A->C)
        (w:B->bool,r:B->C)
        (dom:(B->bool)->bool,pm:(B->bool)->(C->bool)) <=>
   field_extension (k,l) h /\ algebraically_closed_field k /\
   curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
   valuation_subring k v /\ absolute_value k abv /\
   (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
   component_chart (k,l) h v (fb,s) (w,r) (dom,{},pm) /\
   curve_over (subfield_generated fb (IMAGE s v),fb) I /\
   finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
   component_chart_discs (k,l) h v (fb,s) (w,r) (dom,{},pm) /\
   (!P. curve_place (k,l) h P ==> P IN dom) /\
   curve_genus (k,l) h =
   curve_genus (subfield_generated fb (IMAGE s v),fb) I`;;

let CURVE_ONE_COMPONENT_COVERING_BASE = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm)
     ==> field_extension (k,l) h /\ algebraically_closed_field k /\
         curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
         valuation_subring k v /\ absolute_value k abv /\
         (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1))`,
  REWRITE_TAC[curve_one_component_covering] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CURVE_ONE_COMPONENT_COVERING_CHARTS = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm)
     ==> component_chart (k,l) h v (fb,s) (w,r) (dom,{},pm)`,
  REWRITE_TAC[curve_one_component_covering] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CURVE_ONE_COMPONENT_COVERING_RESIDUE_CURVE = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm)
     ==> curve_over (subfield_generated fb (IMAGE s v),fb) I /\
         finitely_generated_extension
          (subfield_generated fb (IMAGE s v),fb) I`,
  REWRITE_TAC[curve_one_component_covering] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CURVE_ONE_COMPONENT_COVERING_DISCS = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm)
     ==> component_chart_discs (k,l) h v (fb,s) (w,r) (dom,{},pm)`,
  REWRITE_TAC[curve_one_component_covering] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CURVE_ONE_COMPONENT_COVERING_PLACES = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm)
     ==> !P. P IN dom <=> curve_place (k,l) h P`,
  REWRITE_TAC[curve_one_component_covering] THEN REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co fg vs av ub ch rc rf di pl ge" THEN
  X_GEN_TAC `P:B->bool` THEN EQ_TAC THENL
   [USE_THEN "ch" (fun th -> REWRITE_TAC
     [el 1 (CONJUNCTS(GEN_REWRITE_RULE I [component_chart] th))]);
    USE_THEN "pl" (fun th -> REWRITE_TAC[th])]);;

let CURVE_ONE_COMPONENT_COVERING_GENUS = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm)
     ==> curve_genus (k,l) h =
         curve_genus (subfield_generated fb (IMAGE s v),fb) I`,
  REWRITE_TAC[curve_one_component_covering] THEN REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co fg vs av ub ch rc rf di pl ge" THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The facts that are not clauses, in the order of CURVE_TWO_COMPONENT_      *)
(* COVERING_FACTS: 0 field k, 1 field l, 2 h a homomorphism, 3 principal     *)
(* divisors on l, 4 places of l of degree 1, 5 the regular prolongation, 6   *)
(* field fb, 7 fb over its constants, 8 the constants algebraically closed,  *)
(* 9 the constants are s(v), 10 principal divisors on fb, 11 places of fb    *)
(* of degree 1, 12 v inside k.                                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_ONE_COMPONENT_COVERING_FACTS = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm)
     ==> field k /\ field l /\ ring_homomorphism (k,l) h /\
         curve_has_principal_divisors (k,l) h /\
         (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
         regular_prolongation (k,l) h v (fb,s) (w,r) /\
         field fb /\
         field_extension (subfield_generated fb (IMAGE s v),fb) I /\
         algebraically_closed_field (subfield_generated fb (IMAGE s v)) /\
         ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
         curve_has_principal_divisors
          (subfield_generated fb (IMAGE s v),fb) I /\
         (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
              ==> curve_place_degree
                   (subfield_generated fb (IMAGE s v),fb) I y = 1) /\
         (!a. a IN v ==> a IN ring_carrier k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_ONE_COMPONENT_COVERING_BASE) THEN
  SUBGOAL_THEN `!a:A. a IN v ==> a IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CURVE_ONE_COMPONENT_COVERING_RESIDUE_CURVE) THEN
  UNDISCH_TAC `field_extension (k,l) (h:A->B)` THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [field_extension] th) THEN
    ASSUME_TAC(MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `I:C->C`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r)
                   (dom,{},pm)` THEN
    REWRITE_TAC[component_chart] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FIELD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* 2. THE REDUCTION OF DIVISORS.                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* On divisors with support in the domain the reduction is the push forward  *)
(* of divisors by the place map.                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REDUCTION_ON_DOM = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) d.
        frag_support d SUBSET dom
        ==> curve_chart_reduction (dom,pm) d = frag_extend (frag_of o pm) d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_chart_reduction] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `frag_extend frag_of (d:(B->bool)frag)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `P:B->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(P:B->bool) IN dom` (fun th -> REWRITE_TAC[th]) THEN
    ASM SET_TAC[];
    REWRITE_TAC[GSYM FRAG_EXPANSION]]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of a divisor of l is a divisor of the residue curve of the  *)
(* same degree.                                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REDUCTION_DIVISOR = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm d.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P})
     ==> curve_chart_reduction (dom,pm) d IN
         group_carrier
          (free_abelian_group
            {y | curve_place (subfield_generated fb (IMAGE s v),fb) I y}) /\
         curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
           (curve_chart_reduction (dom,pm) d) =
         curve_divisor_degree (k,l) h d`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dc" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 4 ths; el 11 ths] THEN
    ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS th)) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `{}:(C->bool)->bool`;
      `pm:(B->bool)->(C->bool)`; `d:(B->bool)frag`]
     COMPONENT_CHART_REDUCTION_IN_DIVISORS) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `{}:(C->bool)->bool`;
      `pm:(B->bool)->(C->bool)`; `d:(B->bool)frag`]
     COMPONENT_CHART_REDUCTION_DEGREE_ON_DOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "dc" MP_TAC THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
    USE_THEN "cov" (fun th -> REWRITE_TAC
     [MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th])]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of a principal divisor is principal: the reduction of the   *)
(* divisor of f is the divisor of the residue of a scaling of f (the degree  *)
(* law of the chart at every place of the residue curve).                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REDUCTION_PRINCIPAL = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm d.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     d IN curve_principal_divisors (k,l) h
     ==> curve_chart_reduction (dom,pm) d IN
         curve_principal_divisors (subfield_generated fb (IMAGE s v),fb) I`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dp" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 3 ths; el 5 ths] THEN
    ASSUME_TAC(el 0 (CONJUNCTS
     (MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th))) THEN
    ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS th)) THEN
  USE_THEN "dp" (MP_TAC o REWRITE_RULE[IN_CURVE_PRINCIPAL_DIVISORS]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dc")
   (X_CHOOSE_THEN `x:B` MP_TAC)) THEN
  INTRO_TAC "xc x0 dx" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `x:B`] REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A` MP_TAC) THEN
  INTRO_TAC "cc c0 fw fn" THEN
  ABBREV_TAC `fz = ring_mul l ((h:A->B) c) x` THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> dest_frag d P = curve_ord l P (fz:B)`
  (LABEL_TAC "dfz") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "dx" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
    EXPAND_TAC "fz" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CURVE_ORD_SMUL THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN CONJ_TAC THENL
   [USE_THEN "cov" (fun th -> USE_THEN "dc" (fun dc -> REWRITE_TAC
     [MATCH_MP CURVE_CHART_REDUCTION_DIVISOR (CONJ th dc)]));
    ALL_TAC] THEN
  EXISTS_TAC `(r:B->C) fz` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPEC `fz:B` (el 3 (CONJUNCTS(MATCH_MP
      REGULAR_PROLONGATION_HOM_FACTS (ASSUME
       `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)`))))) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "cov" (fun th ->
      let pl = MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th in
      MP_TAC(REWRITE_RULE[pl] (ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
        `{}:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`;
        `d:(B->bool)frag`; `fz:B`; `y:C->bool`]
       COMPONENT_CHART_REDUCTION_ORD_RESIDUE))) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY]]);;

(* ------------------------------------------------------------------------- *)
(* Every principal divisor of the residue curve is the reduction of a        *)
(* principal divisor: the divisor of g is the reduction of the divisor of a  *)
(* lift of g to the integers of the chart.                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REDUCTION_PRINCIPAL_LIFT = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm e.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     e IN curve_principal_divisors (subfield_generated fb (IMAGE s v),fb) I
     ==> ?d. d IN curve_principal_divisors (k,l) h /\
             curve_chart_reduction (dom,pm) d = e`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ep" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "pd" (el 3 ths) THEN LABEL_TAC "rp" (el 5 ths) THEN
    (let hs = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS
                         (el 5 ths)) in
     ASSUME_TAC(el 0 hs) THEN ASSUME_TAC(el 4 hs)) THEN
    ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS th)) THEN
  USE_THEN "ep" (MP_TAC o REWRITE_RULE[IN_CURVE_PRINCIPAL_DIVISORS]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ec")
   (X_CHOOSE_THEN `gb:C` MP_TAC)) THEN
  INTRO_TAC "gc g0 eg" THEN
  SUBGOAL_THEN `?gl:B. gl IN w /\ (r:B->C) gl = gb`
  (X_CHOOSE_THEN `gl:B` STRIP_ASSUME_TAC) THENL
   [USE_THEN "rp" (MP_TAC o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [regular_prolongation]) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `gb:C`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(gl:B) IN ring_carrier l` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(gl = ring_0 (l:B ring))` ASSUME_TAC THENL
   [USE_THEN "g0" MP_TAC THEN
    UNDISCH_TAC `(r:B->C) gl = gb` THEN
    UNDISCH_TAC `(r:B->C) (ring_0 l) = ring_0 fb` THEN MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "pd" (MP_TAC o SPEC `gl:B` o
    REWRITE_RULE[curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:(B->bool)frag` THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `gl:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_EQ THEN
  EXISTS_TAC
   `{y | curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "cov" (fun th -> REWRITE_TAC
     [MATCH_MP CURVE_CHART_REDUCTION_DIVISOR (CONJ th (ASSUME
       `(d:(B->bool)frag) IN
        group_carrier
         (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`))]);
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "eg" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    (y:C->bool)`)]) THEN
    USE_THEN "cov" (fun th ->
      let pl = MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th in
      MP_TAC(REWRITE_RULE[pl] (ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
        `{}:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`;
        `d:(B->bool)frag`; `gl:B`; `y:C->bool`]
       COMPONENT_CHART_REDUCTION_ORD_RESIDUE))) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY]]);;

(* ------------------------------------------------------------------------- *)
(* Every divisor of the residue curve is the reduction of a divisor of l of  *)
(* the same degree: lift it place by place (every place of the residue       *)
(* curve has a place of l over it, by the discs).                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REDUCTION_LIFT = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm e.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     e IN group_carrier
           (free_abelian_group
             {y | curve_place (subfield_generated fb (IMAGE s v),fb) I y})
     ==> ?d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P}) /\
             curve_chart_reduction (dom,pm) d = e /\
             curve_divisor_degree (k,l) h d =
             curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I e`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ec" THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 4 (CONJUNCTS
     (MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th))) THEN
    ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_DISCS th)) THEN
  SUBGOAL_THEN
   `?lf:(C->bool)->(B->bool).
        !y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y
            ==> lf y IN dom /\ pm (lf y) = y`
  (X_CHOOSE_THEN `lf:(C->bool)->(B->bool)` (LABEL_TAC "lf")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `{}:(C->bool)->bool`;
      `pm:(B->bool)->(C->bool)`; `y:C->bool`] COMPONENT_CHART_DISCS_LIFT) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN frag_support (e:(C->bool)frag)
        ==> (lf:(C->bool)->(B->bool)) y IN dom /\ pm (lf y) = y`
  (LABEL_TAC "lfs") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "lf" MATCH_MP_TAC THEN USE_THEN "ec" MP_TAC THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `d = frag_extend (frag_of o (lf:(C->bool)->(B->bool))) e` THEN
  SUBGOAL_THEN `frag_support (d:(B->bool)frag) SUBSET dom`
  (LABEL_TAC "sd") THENL
   [EXPAND_TAC "d" THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `IMAGE (lf:(C->bool)->(B->bool)) (frag_support e)` THEN
    REWRITE_TAC[FRAG_SUPPORT_EXTEND_OF_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:C->bool` THEN
    DISCH_TAC THEN USE_THEN "lfs" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `(y:C->bool) IN frag_support e`)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(d:(B->bool)frag) IN
    group_carrier (free_abelian_group {P | curve_place (k,l) (h:A->B) P})`
  (LABEL_TAC "dc") THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `dom:(B->bool)->bool` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    USE_THEN "cov" (fun th -> REWRITE_TAC
     [MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_chart_reduction (dom,pm) (d:(B->bool)frag) = (e:(C->bool)frag)`
  (LABEL_TAC "rd") THENL
   [USE_THEN "sd" (fun th -> REWRITE_TAC
     [MATCH_MP CURVE_CHART_REDUCTION_ON_DOM th]) THEN
    EXPAND_TAC "d" THEN REWRITE_TAC[FRAG_EXTEND_COMPOSE] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `frag_extend frag_of (e:(C->bool)frag)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `y:C->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
      USE_THEN "lfs" (fun th -> REWRITE_TAC
       [MATCH_MP th (ASSUME `(y:C->bool) IN frag_support e`)]);
      REWRITE_TAC[GSYM FRAG_EXPANSION]];
    ALL_TAC] THEN
  EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "cov" (fun th -> USE_THEN "dc" (fun dc ->
    MP_TAC(CONJUNCT2(MATCH_MP CURVE_CHART_REDUCTION_DIVISOR
     (CONJ th dc))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ========================================================================= *)
(* 3. THE SPECIALIZATION.                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The specialization of a set of divisors (a class of Pic0) is its image    *)
(* under the reduction of divisors. No representative is chosen.             *)
(* ------------------------------------------------------------------------- *)

let curve_chart_sp = new_definition
 `curve_chart_sp (dom:(B->bool)->bool,pm:(B->bool)->(C->bool))
                 (x:(B->bool)frag->bool) =
        IMAGE (curve_chart_reduction (dom,pm)) x`;;

(* ------------------------------------------------------------------------- *)
(* THE SPECIALIZATION OF THE CLASS OF d IS THE CLASS OF THE REDUCTION OF d   *)
(* (for every divisor d): the reductions of the principal divisors of l are  *)
(* exactly the principal divisors of the residue curve.                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_SP = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm)
     ==> !d. curve_chart_sp (dom,pm)
              (right_coset (free_abelian_group {P | curve_place (k,l) h P})
                (curve_principal_divisors (k,l) h INTER
                 {c | curve_divisor_degree (k,l) h c = &0}) d) =
             right_coset
              (free_abelian_group
                {y | curve_place (subfield_generated fb (IMAGE s v),fb) I y})
              (curve_principal_divisors
                (subfield_generated fb (IMAGE s v),fb) I INTER
               {c | curve_divisor_degree
                     (subfield_generated fb (IMAGE s v),fb) I c = &0})
              (curve_chart_reduction (dom,pm) d)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  X_GEN_TAC `d:(B->bool)frag` THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "pd" (el 3 ths) THEN LABEL_TAC "pdb" (el 10 ths)) THEN
  REWRITE_TAC[curve_chart_sp; RIGHT_COSET_AS_IMAGE; FREE_ABELIAN_GROUP] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `p:(B->bool)frag` THEN STRIP_TAC THEN
    REWRITE_TAC[IN_IMAGE; CURVE_CHART_REDUCTION_ADD] THEN
    EXISTS_TAC
     `curve_chart_reduction (dom,pm) (p:(B->bool)frag):(C->bool)frag` THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `curve_chart_reduction (dom,pm) (p:(B->bool)frag) IN
      curve_principal_divisors
       (subfield_generated fb (IMAGE (s:A->C) v),fb) I`
    ASSUME_TAC THENL
     [USE_THEN "cov" (fun th -> MATCH_MP_TAC(MATCH_MP
       (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_CHART_REDUCTION_PRINCIPAL) th)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_PRINCIPAL_DIVISOR_DEGREE THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `q:(C->bool)frag` THEN STRIP_TAC THEN
    USE_THEN "cov" (fun th -> MP_TAC(SPEC `q:(C->bool)frag` (MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_CHART_REDUCTION_PRINCIPAL_LIFT)
     th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(B->bool)frag`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `frag_add p (d:(B->bool)frag)` THEN
    REWRITE_TAC[CURVE_CHART_REDUCTION_ADD] THEN
    EXISTS_TAC `p:(B->bool)frag` THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_PRINCIPAL_DIVISOR_DEGREE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel: the class of a divisor d of degree 0 has trivial              *)
(* specialization exactly when the reduction of d is principal.              *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_SP_EQ_ID = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm d.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (k,l) h d = &0
     ==> (curve_chart_sp (dom,pm)
           (right_coset (free_abelian_group {P | curve_place (k,l) h P})
             (curve_principal_divisors (k,l) h INTER
              {c | curve_divisor_degree (k,l) h c = &0}) d) =
          group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) <=>
          curve_chart_reduction (dom,pm) d IN
          curve_principal_divisors (subfield_generated fb (IMAGE s v),fb) I)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dc dd" THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 6 (CONJUNCTS
     (MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th))) THEN
    REWRITE_TAC[MATCH_MP CURVE_CHART_SP th] THEN
    USE_THEN "dc" (fun dc -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_CHART_REDUCTION_DIVISOR (CONJ th dc)))) THEN
  MATCH_MP_TAC CURVE_PIC0_EQ_ID THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE SPECIALIZATION IS A GROUP HOMOMORPHISM from Pic0 of l to Pic0 of the  *)
(* residue curve.                                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_SP_HOMOMORPHISM = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm)
     ==> group_homomorphism
          (curve_pic0 (k,l) h,
           curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
          (curve_chart_sp (dom,pm))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    ASSUME_TAC(el 1 ths) THEN ASSUME_TAC(el 6 ths) THEN
    LABEL_TAC "sp" (MATCH_MP CURVE_CHART_SP th)) THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier
              (free_abelian_group {P | curve_place (k,l) (h:A->B) P}) /\
        curve_divisor_degree (k,l) h c = &0
        ==> curve_chart_reduction (dom,pm) c IN
            group_carrier
             (free_abelian_group
               {y | curve_place
                     (subfield_generated fb (IMAGE (s:A->C) v),fb) I y}) /\
            curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
              (curve_chart_reduction (dom,pm) c) = &0`
  (LABEL_TAC "rd") THENL
   [X_GEN_TAC `c:(B->bool)frag` THEN STRIP_TAC THEN
    USE_THEN "cov" (fun th -> MP_TAC(MATCH_MP CURVE_CHART_REDUCTION_DIVISOR
     (CONJ th (ASSUME
       `(c:(B->bool)frag) IN
        group_carrier
         (free_abelian_group {P | curve_place (k,l) (h:A->B) P})`)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM] THEN ASM_SIMP_TAC[CURVE_PIC0] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
    USE_THEN "sp" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC
     `curve_chart_reduction (dom,pm) (d:(B->bool)frag):(C->bool)frag` THEN
    REWRITE_TAC[] THEN USE_THEN "rd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d:(B->bool)frag`
     (CONJUNCTS_THEN2 (LABEL_TAC "dd") SUBST1_TAC))
   (X_CHOOSE_THEN `e:(B->bool)frag`
     (CONJUNCTS_THEN2 (LABEL_TAC "ee") SUBST1_TAC))) THEN
  USE_THEN "rd" (fun th ->
    USE_THEN "dd" (STRIP_ASSUME_TAC o MATCH_MP th) THEN
    USE_THEN "ee" (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  USE_THEN "dd" STRIP_ASSUME_TAC THEN USE_THEN "ee" STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`; `e:(B->bool)frag`]
   CURVE_PIC0_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "sp" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[CURVE_CHART_REDUCTION_ADD] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_PIC0_MUL THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE SPECIALIZATION IS ONTO Pic0 of the residue curve.                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_SP_SURJECTIVE = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm)
     ==> !z. z IN group_carrier
                   (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
             ==> ?x. x IN group_carrier (curve_pic0 (k,l) h) /\
                     curve_chart_sp (dom,pm) x = z`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    ASSUME_TAC(el 1 ths) THEN ASSUME_TAC(el 6 ths) THEN
    LABEL_TAC "sp" (MATCH_MP CURVE_CHART_SP th)) THEN
  X_GEN_TAC `z:(C->bool)frag->bool` THEN ASM_SIMP_TAC[CURVE_PIC0] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(C->bool)frag`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  USE_THEN "cov" (fun th -> MP_TAC(SPEC `e:(C->bool)frag` (MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_CHART_REDUCTION_LIFT) th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `right_coset (free_abelian_group {P | curve_place (k,l) (h:A->B) P})
      (curve_principal_divisors (k,l) h INTER
       {c | curve_divisor_degree (k,l) h c = &0}) d` THEN
  USE_THEN "sp" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[]);;

let CURVE_CHART_SP_EPIMORPHISM = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm)
     ==> group_epimorphism
          (curve_pic0 (k,l) h,
           curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
          (curve_chart_sp (dom,pm))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (ASSUME_TAC o MATCH_MP CURVE_CHART_SP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]);
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    X_GEN_TAC `z:(C->bool)frag->bool` THEN DISCH_TAC THEN
    USE_THEN "cov" (MP_TAC o SPEC `z:(C->bool)frag->bool` o
      MATCH_MP CURVE_CHART_SP_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ========================================================================= *)
(* 4. TORSION PRIME TO THE RESIDUE CHARACTERISTIC.                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* General position on the residue curve: a finite set u of places such      *)
(* that a function with at most simple poles on u and no other pole is a     *)
(* constant.                                                                 *)
(* ------------------------------------------------------------------------- *)

let curve_chart_general_position = new_definition
 `curve_chart_general_position (fb:C ring,s:A->C) (v:A->bool)
     (u:(C->bool)->bool) <=>
   FINITE u /\
   (!y. y IN u ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y) /\
   (!x. x IN ring_carrier fb /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
             ~(y IN u) ==> &0 <= curve_ord fb y x) /\
        (!y. y IN u ==> -- &1 <= curve_ord fb y x)
        ==> x IN IMAGE s v)`;;

(* ------------------------------------------------------------------------- *)
(* The data of the proof in one statement: g = genus places u of the         *)
(* residue curve in general position, a place y0 outside u, a place lf y of  *)
(* l over every y of u, and the divisor ez of these lifts (of degree g,      *)
(* with the reduction sum u).                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_GENERAL_POSITION_DIVISOR = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm)
     ==> ?u lf ez y0.
           curve_chart_general_position (fb,s) v u /\
           curve_place (subfield_generated fb (IMAGE s v),fb) I y0 /\
           ~(y0 IN u) /\
           (!y. y IN u ==> curve_place (k,l) h (lf y) /\ pm (lf y) = y) /\
           ez IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
           (!P. dest_frag ez P = if P IN IMAGE lf u then &1 else &0) /\
           curve_chart_reduction (dom,pm) ez = iterate frag_add u frag_of /\
           curve_divisor_degree (k,l) h ez = &(curve_genus (k,l) h)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (fun th ->
    let bs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th)
    and fs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 4 bs; el 4 fs; el 7 fs; el 8 fs; el 9 fs] THEN
    STRIP_ASSUME_TAC
     (MATCH_MP CURVE_ONE_COMPONENT_COVERING_RESIDUE_CURVE th) THEN
    ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS th) THEN
    ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_DISCS th) THEN
    ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_GENUS th)) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`]
   CURVE_PLACE_EXISTS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y0:C->bool`) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `{y0:C->bool}`] CURVE_GENERAL_POSITION_ORD) THEN
  ASM_REWRITE_TAC[FINITE_SING; IN_SING; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(C->bool)->bool` MP_TAC) THEN
  INTRO_TAC "fu pu cu gu" THEN
  SUBGOAL_THEN
   `?lf:(C->bool)->(B->bool). !y. y IN u ==> lf y IN dom /\ pm (lf y) = y`
  (X_CHOOSE_THEN `lf:(C->bool)->(B->bool)` (LABEL_TAC "lf")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `{}:(C->bool)->bool`;
      `pm:(B->bool)->(C->bool)`; `y:C->bool`] COMPONENT_CHART_DISCS_LIFT) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "pu" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `(y:C->bool) IN u`)]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `{}:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `lf:(C->bool)->(B->bool)`] COMPONENT_CHART_LIFT_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ez:(B->bool)frag =
    iterate frag_add (IMAGE (lf:(C->bool)->(B->bool)) u) frag_of` THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`u:(C->bool)->bool`; `lf:(C->bool)->(B->bool)`; `ez:(B->bool)frag`;
    `y0:C->bool`] THEN
  ASM_REWRITE_TAC[curve_chart_general_position] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "pu" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `(y:C->bool) IN u`)]);
    X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    REMOVE_THEN "gu" (MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    DISCH_TAC THEN REMOVE_THEN "pu" (MP_TAC o SPEC `y0:C->bool`) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "lf" (STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(y:C->bool) IN u`)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
      MATCH_MP COMPONENT_CHART_IMP) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE SECTION. Let u be in general position with the divisor ez of lifts    *)
(* (of degree the genus, with the reduction sum u), and let d be a divisor   *)
(* of degree 0 whose reduction is principal. Then there is a nonzero f such  *)
(* that de = div f + d + ez is effective with the reduction sum u: by        *)
(* Riemann's inequality f exists with de effective; the residue of a         *)
(* scaling of f times a function with the divisor red d has at most simple   *)
(* poles on u and no other pole, so it is a nonzero constant.                *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_SECTION = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm u d ez.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     curve_chart_general_position (fb,s) v u /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (k,l) h d = &0 /\
     curve_chart_reduction (dom,pm) d IN
     curve_principal_divisors (subfield_generated fb (IMAGE s v),fb) I /\
     ez IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_chart_reduction (dom,pm) ez = iterate frag_add u frag_of /\
     curve_divisor_degree (k,l) h ez = &(curve_genus (k,l) h)
     ==> ?f de.
           f IN ring_carrier l /\ ~(f = ring_0 l) /\
           (!P. curve_place (k,l) h P
                ==> dest_frag de P =
                    curve_ord l P f + dest_frag d P + dest_frag ez P) /\
           (!P. curve_place (k,l) h P ==> &0 <= dest_frag de P) /\
           (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
                ==> dest_frag (curve_chart_reduction (dom,pm) de) y =
                    if y IN u then &1 else &0)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov gpos dc dd rp zc zr dz" THEN
  USE_THEN "cov" (fun th ->
    let bs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th)
    and fs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 0 bs; el 1 bs; el 2 bs; el 3 bs] THEN
    MAP_EVERY ASSUME_TAC [el 5 fs; el 6 fs; el 7 fs; el 9 fs] THEN
    LABEL_TAC "pd" (el 3 fs) THEN
    ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS th)) THEN
  MP_TAC(MATCH_MP FREE_ABELIAN_SUBGROUP_FRAG_CLOSED
   (ISPEC `free_abelian_group {P | curve_place (k,l) (h:A->B) P}`
          CARRIER_SUBGROUP_OF)) THEN
  DISCH_THEN(MP_TAC o SPECL [`d:(B->bool)frag`; `ez:(B->bool)frag`] o
    CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `frag_add d (ez:(B->bool)frag)`]
   CURVE_RIEMANN_NONZERO_SECTION) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID; INT_LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[DEST_FRAG_ADD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eff")) THEN
  USE_THEN "pd" (MP_TAC o SPEC `f:B` o
    REWRITE_RULE[curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `df:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "dfc")
     (CONJUNCTS_THEN2 (LABEL_TAC "dfp") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `f:B`] REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A` MP_TAC) THEN
  INTRO_TAC "cc c0 fw fn" THEN
  ABBREV_TAC `fz = ring_mul l ((h:A->B) c) f` THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> curve_ord l P fz = curve_ord l P f`
  (LABEL_TAC "ofz") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN EXPAND_TAC "fz" THEN
    MATCH_MP_TAC CURVE_ORD_SMUL THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `de = frag_add df (frag_add d (ez:(B->bool)frag))` THEN
  SUBGOAL_THEN
   `(!P. curve_place (k,l) (h:A->B) P
         ==> dest_frag de P =
             curve_ord l P fz + dest_frag d P + dest_frag ez P) /\
    (!P. curve_place (k,l) (h:A->B) P
         ==> dest_frag de P =
             curve_ord l P f + dest_frag d P + dest_frag ez P) /\
    (!P. curve_place (k,l) (h:A->B) P ==> &0 <= dest_frag de P)`
  (CONJUNCTS_THEN2 (LABEL_TAC "dez")
    (CONJUNCTS_THEN2 (LABEL_TAC "dep") (LABEL_TAC "de0"))) THENL
   [EXPAND_TAC "de" THEN REWRITE_TAC[DEST_FRAG_ADD] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "rp" (MP_TAC o CONJUNCT2 o
    REWRITE_RULE[IN_CURVE_PRINCIPAL_DIVISORS]) THEN
  DISCH_THEN(X_CHOOSE_THEN `gg:C` MP_TAC) THEN INTRO_TAC "ggc gg0 gdv" THEN
  USE_THEN "gpos" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_chart_general_position] th) in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "pu" (el 1 ths) THEN
    LABEL_TAC "gu" (el 2 ths)) THEN
  SUBGOAL_THEN `(r:B->C) fz IN ring_carrier fb` ASSUME_TAC THENL
   [MP_TAC(SPEC `fz:B` (el 3 (CONJUNCTS(MATCH_MP
      REGULAR_PROLONGATION_HOM_FACTS (ASSUME
       `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)`))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y
        ==> dest_frag (curve_chart_reduction (dom,pm) (de:(B->bool)frag)) y =
            curve_ord fb y ((r:B->C) fz) + curve_ord fb y gg +
            (if y IN u then &1 else &0)`
  (LABEL_TAC "rde") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "cov" (fun th ->
      let pl = MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th in
      MP_TAC(REWRITE_RULE[pl] (ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
        `{}:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`;
        `de:(B->bool)frag`; `d:(B->bool)frag`; `ez:(B->bool)frag`;
        `fz:B`; `y:C->bool`] COMPONENT_CHART_REDUCTION_ORD_RESIDUE_SUM))) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "gdv" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    (y:C->bool)`)]) THEN
    ASM_SIMP_TAC[DEST_FRAG_ITERATE_FRAG_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:C->bool.
        &0 <= dest_frag (curve_chart_reduction (dom,pm) (de:(B->bool)frag)) y`
  (LABEL_TAC "rd0") THENL
   [MATCH_MP_TAC CURVE_CHART_REDUCTION_NONNEG THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "de0" MATCH_MP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
      MATCH_MP COMPONENT_CHART_IMP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y
        ==> &0 <= curve_ord fb y ((r:B->C) fz) + curve_ord fb y gg +
                  (if y IN u then &1 else &0)`
  (LABEL_TAC "bd") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "rd0" (MP_TAC o SPEC `y:C->bool`) THEN
    USE_THEN "rde" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    (y:C->bool)`)]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `{}:(C->bool)->bool`; `u:(C->bool)->bool`; `(r:B->C) fz`; `gg:C`]
   CURVE_ORD_MUL_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b0") (LABEL_TAC "b1"))] THEN
  REMOVE_THEN "gu" (MP_TAC o SPEC `ring_mul fb ((r:B->C) fz) gg`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "cst")] THEN
  SUBGOAL_THEN
   `!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y
        ==> curve_ord fb y ((r:B->C) fz) + curve_ord fb y gg = &0`
  (LABEL_TAC "zz") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `(r:B->C) fz`; `gg:C`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `ring_mul fb ((r:B->C) fz) gg`] CURVE_ORD_CONST) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`f:B`; `de:(B->bool)frag`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
  USE_THEN "rde" (fun th -> REWRITE_TAC
   [MATCH_MP th (ASSUME
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  (y:C->bool)`)]) THEN
  USE_THEN "zz" (MP_TAC o C MATCH_MP (ASSUME
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                (y:C->bool)`)) THEN
  COND_CASES_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE NORMALIZED FUNCTION. A nonzero function g0 with divisor dg, and a     *)
(* place R whose fibre has no place of dg: a constant multiple gf of g0 is   *)
(* integral with gf(R) = 1 (the pointwise law of the chart at R: the scaled  *)
(* function has a residue of order 0 at the place under R, whose value       *)
(* there is the residue of the value at R, so that value is a unit).         *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_NORMALIZED_FUNCTION = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm dg g0 R.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     g0 IN ring_carrier l /\ ~(g0 = ring_0 l) /\
     (!P. curve_place (k,l) h P ==> dest_frag dg P = curve_ord l P g0) /\
     curve_place (k,l) h R /\
     (!P. curve_place (k,l) h P /\ pm P = pm R ==> dest_frag dg P = &0)
     ==> ?gf. gf IN w /\ ~(gf = ring_0 l) /\
              (!P. curve_place (k,l) h P
                   ==> curve_ord l P gf = dest_frag dg P) /\
              gf IN R /\ curve_eval (k,l) h R gf = ring_1 k`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov gc g00 dgp rp fib" THEN
  USE_THEN "cov" (fun th ->
    let bs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th)
    and fs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 0 bs; el 4 bs] THEN
    MAP_EVERY ASSUME_TAC
     [el 0 fs; el 5 fs; el 6 fs; el 7 fs; el 9 fs] THEN
    LABEL_TAC "pd" (el 3 fs) THEN LABEL_TAC "deg" (el 4 fs) THEN
    LABEL_TAC "degb" (el 11 fs) THEN
    (let hs = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS
                         (el 5 fs)) in
     MAP_EVERY ASSUME_TAC [el 0 hs; el 3 hs; el 4 hs]) THEN
    ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS th)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `g0:B`] REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A` MP_TAC) THEN
  INTRO_TAC "cc c0 gw gn" THEN
  ABBREV_TAC `g1 = ring_mul l ((h:A->B) c) g0` THEN
  SUBGOAL_THEN `(g1:B) IN ring_carrier l` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> curve_ord l P g1 = dest_frag dg P`
  (LABEL_TAC "og1") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN EXPAND_TAC "g1" THEN
    USE_THEN "dgp" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
    MATCH_MP_TAC CURVE_ORD_SMUL THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P /\ pm P = (pm:(B->bool)->(C->bool)) R
        ==> curve_ord l P (g1:B) = &0 /\ g1 IN P`
  (LABEL_TAC "fg") THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_ord l (P:B->bool) (g1:B) = &0` ASSUME_TAC THENL
     [USE_THEN "og1" (fun th -> REWRITE_TAC
       [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
      USE_THEN "fib" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `g1:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  USE_THEN "fg" (fun th -> STRIP_ASSUME_TAC(REWRITE_RULE
   [ASSUME `curve_place (k,l) (h:A->B) R`] (SPEC `R:B->bool` th))) THEN
  SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) R = 1` ASSUME_TAC THENL
   [USE_THEN "deg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((pm:(B->bool)->(C->bool)) R)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
      MATCH_MP COMPONENT_CHART_IMP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord fb ((pm:(B->bool)->(C->bool)) R) ((r:B->C) g1) = &0`
  ASSUME_TAC THENL
   [USE_THEN "cov" (fun th ->
      let pl = MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th in
      MP_TAC(REWRITE_RULE[pl] (ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
        `{}:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `g1:B`;
        `(pm:(B->bool)->(C->bool)) R`]
       COMPONENT_CHART_ORD_RESIDUE_FIBRE_ZERO))) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "fg" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME
       `curve_place (k,l) (h:A->B) P /\
        pm P = (pm:(B->bool)->(C->bool)) R`)]);
    ALL_TAC] THEN
  USE_THEN "cov" (fun th ->
    let pl = MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th in
    MP_TAC(REWRITE_RULE[pl] (ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
      `{}:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `R:B->bool`;
      `g1:B`] COMPONENT_CHART_EVAL_RESIDUE))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "fg" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME
       `curve_place (k,l) (h:A->B) P /\
        pm P = (pm:(B->bool)->(C->bool)) R`)]);
    ALL_TAC] THEN
  ABBREV_TAC `bv = curve_eval (k,l) (h:A->B) R g1` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sb"))) THEN
  SUBGOAL_THEN `(r:B->C) g1 IN ring_carrier fb` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                       ((pm:(B->bool)->(C->bool)) R) = 1`
  ASSUME_TAC THENL
   [USE_THEN "degb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((s:A->C) bv = ring_0 fb)` ASSUME_TAC THENL
   [REMOVE_THEN "sb" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(pm:(B->bool)->(C->bool)) R`; `(r:B->C) g1`] CURVE_EVAL_NONZERO) THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `bv:A` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(bv:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "bv" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `bv:A`] FIELD_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_inv k (bv:A) IN ring_carrier k /\ ~(ring_inv k bv = ring_0 k) /\
    ring_inv k (ring_inv k bv) IN v /\
    ring_mul k (ring_inv k bv) bv = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; RING_INV_INV; FIELD_MUL_LINV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `g1:B`; `ring_inv k (bv:A)`]
   REGULAR_PROLONGATION_UNIT_SCALING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `gf = ring_mul l ((h:A->B) (ring_inv k bv)) g1` THEN
  STRIP_TAC THEN
  EXISTS_TAC `gf:B` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((r:B->C) (ring_0 l) = ring_0 fb)` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN EXPAND_TAC "gf" THEN
    USE_THEN "og1" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`))]) THEN
    MATCH_MP_TAC CURVE_ORD_SMUL THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (SUBGOAL_THEN `(h:A->B) (ring_inv k bv) IN R` ASSUME_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THENL
   [EXPAND_TAC "gf" THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`;
      `(h:A->B) (ring_inv k bv)`; `g1:B`] CURVE_EVAL_MUL) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `ring_inv k (bv:A)`]
     CURVE_EVAL_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Off the general position set: if de is effective with the reduction sum   *)
(* u, ez is the divisor of the lifts of u, and R lies over a place outside   *)
(* u, then de and ez have no place on the fibre of R.                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_FIBRE_OFF_GENERAL_POSITION = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm u
    (lf:(C->bool)->(B->bool)) (ez:(B->bool)frag) de R.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     (!y. y IN u ==> curve_place (k,l) h (lf y) /\ pm (lf y) = y) /\
     (!P. curve_place (k,l) h P
          ==> dest_frag ez P = if P IN IMAGE lf u then &1 else &0) /\
     (!P. curve_place (k,l) h P ==> &0 <= dest_frag de P) /\
     (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
          ==> dest_frag (curve_chart_reduction (dom,pm) de) y =
              if y IN u then &1 else &0) /\
     curve_place (k,l) h R /\ ~(pm R IN u)
     ==> !P. curve_place (k,l) h P /\ pm P = pm R
             ==> dest_frag de P = &0 /\ dest_frag ez P = &0`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov lf ez1 de0 fb1 rp ru" THEN
  USE_THEN "cov" (ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS) THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((pm:(B->bool)->(C->bool)) R)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
      MATCH_MP COMPONENT_CHART_IMP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [USE_THEN "cov" (fun th ->
      let pl = MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th in
      MP_TAC(REWRITE_RULE[pl] (ISPECL
       [`dom:(B->bool)->bool`; `pm:(B->bool)->(C->bool)`;
        `de:(B->bool)frag`; `(pm:(B->bool)->(C->bool)) R`]
       CURVE_CHART_REDUCTION_FIBRE_ZERO))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "fb1" (fun th -> REWRITE_TAC
       [MATCH_MP th (ASSUME
         `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                      ((pm:(B->bool)->(C->bool)) R)`)]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    USE_THEN "ez1" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `y:C->bool` STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_IMAGE]) THEN
    USE_THEN "lf" (MP_TAC o CONJUNCT2 o C MATCH_MP
     (ASSUME `(y:C->bool) IN u`)) THEN
    UNDISCH_TAC `~((pm:(B->bool)->(C->bool)) R IN u)` THEN
    UNDISCH_TAC `(pm:(B->bool)->(C->bool)) P = pm R` THEN
    UNDISCH_TAC `(y:C->bool) IN u` THEN
    UNDISCH_TAC `(P:B->bool) = (lf:(C->bool)->(B->bool)) y` THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE FUNCTION IS 1. Let u be in general position with lifts lf and their   *)
(* divisor ez, de effective with the reduction sum u, and gf integral with   *)
(* divisor n (de - ez), n not 0 in the residue field, and gf(R) = 1 at a     *)
(* place R over a place outside u. Then gf = 1: otherwise a scaling eps of   *)
(* gf - 1 has a residue with at most simple poles on u (the simple pole      *)
(* step), hence a nonzero constant; but eps is regular on the fibre of R     *)
(* and vanishes at R, so that constant is 0 (the pointwise law).             *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_FUNCTION_ONE = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm u
    (lf:(C->bool)->(B->bool)) ez de n gf R.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     curve_chart_general_position (fb,s) v u /\
     (!y. y IN u ==> curve_place (k,l) h (lf y) /\ pm (lf y) = y) /\
     (!P. curve_place (k,l) h P
          ==> dest_frag ez P = if P IN IMAGE lf u then &1 else &0) /\
     (!P. curve_place (k,l) h P ==> &0 <= dest_frag de P) /\
     (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
          ==> dest_frag (curve_chart_reduction (dom,pm) de) y =
              if y IN u then &1 else &0) /\
     ~(ring_of_num fb n = ring_0 fb) /\
     gf IN w /\ ~(gf = ring_0 l) /\
     (!P. curve_place (k,l) h P
          ==> curve_ord l P gf = &n * (dest_frag de P - dest_frag ez P)) /\
     curve_place (k,l) h R /\ ~(pm R IN u) /\
     gf IN R /\ curve_eval (k,l) h R gf = ring_1 k
     ==> gf = ring_1 l`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov gpos lf ez1 de0 fb1 nn gw g0 og rp ru gr ev" THEN
  ASM_CASES_TAC `gf = ring_1 (l:B ring)` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "cov" (fun th ->
    let bs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th)
    and fs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 0 bs; el 4 bs; el 5 bs; el 6 bs] THEN
    MAP_EVERY ASSUME_TAC
     [el 0 fs; el 2 fs; el 3 fs; el 4 fs; el 5 fs; el 6 fs; el 7 fs;
      el 9 fs] THEN
    (let hs = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS
                         (el 5 fs)) in
     LABEL_TAC "wl" (el 0 hs) THEN ASSUME_TAC(el 3 hs)) THEN
    ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS th) THEN
    ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_DISCS th)) THEN
  USE_THEN "gpos" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_chart_general_position] th) in
    LABEL_TAC "pu" (el 1 ths) THEN LABEL_TAC "gu" (el 2 ths)) THEN
  SUBGOAL_THEN `(gf:B) IN ring_carrier l` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `gm1 = ring_sub l (gf:B) (ring_1 l)` THEN
  SUBGOAL_THEN `(gm1:B) IN ring_carrier l /\ ~(gm1 = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "gm1" THEN ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `gm1:B`] REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ce:A` MP_TAC) THEN
  INTRO_TAC "cek ce0 ew nz" THEN
  ABBREV_TAC `eps = ring_mul l ((h:A->B) ce) gm1` THEN
  SUBGOAL_THEN
   `!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y
        ==> &0 <= curve_ord fb y ((r:B->C) eps) +
                  (if y IN u then &1 else &0)`
  (LABEL_TAC "o1") THENL
   [USE_THEN "cov" (fun th ->
      let pl = MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th in
      MP_TAC(REWRITE_RULE[pl] (ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
        `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`;
        `dom:(B->bool)->bool`; `{}:(C->bool)->bool`;
        `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
        `lf:(C->bool)->(B->bool)`; `de:(B->bool)frag`;
        `ez:(B->bool)frag`; `n:num`; `gf:B`; `ce:A`]
       COMPONENT_CHART_SIMPLE_POLE_DIVISOR))) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) eps IN ring_carrier fb` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "gu" (MP_TAC o SPEC `(r:B->C) eps`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `y:C->bool` THEN
    STRIP_TAC THENL
     [USE_THEN "o1" (MP_TAC o C MATCH_MP (ASSUME
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    (y:C->bool)`)) THEN
      ASM_REWRITE_TAC[INT_ADD_RID];
      SUBGOAL_THEN
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    (y:C->bool)`
      ASSUME_TAC THENL
       [USE_THEN "pu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "o1" (MP_TAC o C MATCH_MP (ASSUME
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    (y:C->bool)`)) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    DISCH_THEN(LABEL_TAC "cst")] THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((pm:(B->bool)->(C->bool)) R)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
      MATCH_MP COMPONENT_CHART_IMP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P /\ pm P = (pm:(B->bool)->(C->bool)) R
        ==> (eps:B) IN P`
  (LABEL_TAC "fe") THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
      `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
      `lf:(C->bool)->(B->bool)`; `ez:(B->bool)frag`; `de:(B->bool)frag`;
      `R:B->bool`] CURVE_CHART_FIBRE_OFF_GENERAL_POSITION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `curve_ord l (P:B->bool) (gf:B) = &0` ASSUME_TAC THENL
     [USE_THEN "og" (fun th -> REWRITE_TAC
       [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
      ASM_REWRITE_TAC[INT_SUB_REFL; INT_MUL_RZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gf:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[INT_LE_REFL] THEN DISCH_TAC THEN
    EXPAND_TAC "eps" THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "gm1" THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) R = 1` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_eval (k,l) (h:A->B) R eps = ring_0 k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `gf:B`;
      `ring_1 k:A`] CURVE_EVAL_EQ_CONST) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `ce:A`; `gm1:B`]
     CURVE_ORD_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(eps:B) IN ring_carrier l` ASSUME_TAC THENL
     [USE_THEN "wl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(eps = ring_0 (l:B ring))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `curve_ord l R (ring_0 l) = curve_ord l R (gm1:B)` THEN
      REWRITE_TAC[CURVE_ORD_0] THEN
      UNDISCH_TAC `&0 < curve_ord l R (gm1:B)` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `eps:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [UNDISCH_TAC `&0 < curve_ord l R (gm1:B)` THEN INT_ARITH_TAC;
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `eps:B`]
      CURVE_EVAL_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `&0 < curve_ord l R (gm1:B)` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
               ((pm:(B->bool)->(C->bool)) R) ((r:B->C) eps) = r eps`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(pm:(B->bool)->(C->bool)) R`; `(r:B->C) eps`] CURVE_EVAL_CONST) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  USE_THEN "cov" (fun th ->
    let pl = MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th in
    MP_TAC(REWRITE_RULE[pl] (ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
      `{}:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `R:B->bool`;
      `eps:B`] COMPONENT_CHART_EVAL_RESIDUE))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "ev1") (LABEL_TAC "ev2"))) THEN
  REMOVE_THEN "ev1" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_0 k:A` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "ev2" MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE INJECTIVITY ON TORSION, divisor form: a divisor d whose reduction is  *)
(* principal and with n d principal, n not 0 in the residue field, is        *)
(* principal.                                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_TORSION_PRINCIPAL = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm d n.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_chart_reduction (dom,pm) d IN
     curve_principal_divisors (subfield_generated fb (IMAGE s v),fb) I /\
     ~(ring_of_num fb n = ring_0 fb) /\
     frag_cmul (&n) d IN curve_principal_divisors (k,l) h
     ==> d IN curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dc rp nn np" THEN
  USE_THEN "cov" (fun th ->
    let bs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th)
    and fs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 0 bs; el 4 bs; el 1 fs; el 3 fs] THEN
    ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_DISCS th)) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_of_num fb 0 = ring_0 (fb:C ring))` THEN
    REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_divisor_degree (k,l) (h:A->B) d = &0`
  (LABEL_TAC "dd") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `frag_cmul (&n) (d:(B->bool)frag)`]
     CURVE_PRINCIPAL_DIVISOR_DEGREE) THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; INT_ENTIRE; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o
    MATCH_MP CURVE_CHART_GENERAL_POSITION_DIVISOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(C->bool)->bool`
   (X_CHOOSE_THEN `lf:(C->bool)->(B->bool)`
     (X_CHOOSE_THEN `ez:(B->bool)frag`
       (X_CHOOSE_THEN `y0:C->bool` MP_TAC)))) THEN
  INTRO_TAC "gpos y0p y0u lf ezc ez0 zr dz" THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> dest_frag (ez:(B->bool)frag) P =
            if P IN IMAGE (lf:(C->bool)->(B->bool)) u then &1 else &0`
  (LABEL_TAC "ez1") THENL
   [USE_THEN "ez0" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
  REMOVE_THEN "ez0" (K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`; `d:(B->bool)frag`;
    `ez:(B->bool)frag`] CURVE_CHART_SECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B`
   (X_CHOOSE_THEN `de:(B->bool)frag` MP_TAC)) THEN
  INTRO_TAC "fc f0 dep de0 fb1" THEN
  USE_THEN "np" (MP_TAC o CONJUNCT2 o REWRITE_RULE
   [curve_principal_divisors; IN_ELIM_THM; DEST_FRAG_CMUL]) THEN
  DISCH_THEN(X_CHOOSE_THEN `hh:B` MP_TAC) THEN INTRO_TAC "hc h0 hd" THEN
  SUBGOAL_THEN
   `ring_pow l (f:B) n IN ring_carrier l /\ ~(ring_pow l f n = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `g0 = ring_mul l hh (ring_pow l (f:B) n)` THEN
  SUBGOAL_THEN `(g0:B) IN ring_carrier l /\ ~(g0 = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g0" THEN ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> dest_frag (frag_cmul (&n) (frag_sub de ez)) P =
            curve_ord l P (g0:B)`
  (LABEL_TAC "dgp") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[DEST_FRAG_CMUL; DEST_FRAG_SUB] THEN
    USE_THEN "dep" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `hh:B`;
      `ring_pow l (f:B) n`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`; `n:num`]
     CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "hd" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`))]) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  USE_THEN "cov" (fun th ->
    let pl = MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th in
    MP_TAC(REWRITE_RULE[pl] (ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
      `{}:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `y0:C->bool`]
     COMPONENT_CHART_DISCS_LIFT))) THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:B->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "rp") (LABEL_TAC "ry"))) THEN
  SUBGOAL_THEN `~((pm:(B->bool)->(C->bool)) R IN u)` (LABEL_TAC "ru") THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "ry" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P /\ pm P = (pm:(B->bool)->(C->bool)) R
        ==> dest_frag (frag_cmul (&n) (frag_sub de (ez:(B->bool)frag))) P =
            &0`
  (LABEL_TAC "fib") THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
      `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
      `lf:(C->bool)->(B->bool)`; `ez:(B->bool)frag`; `de:(B->bool)frag`;
      `R:B->bool`] CURVE_CHART_FIBRE_OFF_GENERAL_POSITION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[DEST_FRAG_CMUL; DEST_FRAG_SUB; INT_SUB_REFL;
                    INT_MUL_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`;
    `frag_cmul (&n) (frag_sub de (ez:(B->bool)frag))`; `g0:B`;
    `R:B->bool`] CURVE_CHART_NORMALIZED_FUNCTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gf:B` MP_TAC) THEN
  REWRITE_TAC[DEST_FRAG_CMUL; DEST_FRAG_SUB] THEN
  INTRO_TAC "gw g0n og gr ev" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `lf:(C->bool)->(B->bool)`; `ez:(B->bool)frag`; `de:(B->bool)frag`;
    `n:num`; `gf:B`; `R:B->bool`] CURVE_CHART_FUNCTION_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> dest_frag d P = curve_ord l P (ring_inv l (f:B))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "og" (MP_TAC o C MATCH_MP
     (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
      CURVE_ORD_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "dep" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
      CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    REWRITE_TAC[INT_ARITH `(a + b + c) - c:int = a + b`; INT_ENTIRE;
                INT_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    EXISTS_TAC `ring_inv l (f:B)` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* THE INJECTIVITY ON TORSION, class form: a class x of Pic0 with x^n = 1,   *)
(* n not 0 in the residue field, and with trivial specialization in Pic0 of  *)
(* the residue curve, is trivial.                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_SP_TORSION = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm x n.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     x IN group_carrier (curve_pic0 (k,l) h) /\
     ~(ring_of_num fb n = ring_0 fb) /\
     group_pow (curve_pic0 (k,l) h) x n = group_id (curve_pic0 (k,l) h) /\
     curve_chart_sp (dom,pm) x =
     group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
     ==> x = group_id (curve_pic0 (k,l) h)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov xc nn pw sp" THEN
  USE_THEN "cov" (fun th ->
    let fs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 1 fs; el 6 fs]) THEN
  REMOVE_THEN "xc" MP_TAC THEN ASM_SIMP_TAC[CURVE_PIC0] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)) THEN
  USE_THEN "cov" (fun th -> STRIP_ASSUME_TAC(MATCH_MP
    CURVE_CHART_REDUCTION_DIVISOR (CONJ th (ASSUME
     `(d:(B->bool)frag) IN
      group_carrier
       (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`)))) THEN
  SUBGOAL_THEN
   `frag_cmul (&n) (d:(B->bool)frag) IN
    curve_principal_divisors (k,l) (h:A->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`; `n:num`]
     CURVE_PIC0_POW_EQ_ID_ORD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM; DEST_FRAG_CMUL] THEN
    CONJ_TAC THENL
     [MP_TAC(MATCH_MP FREE_ABELIAN_SUBGROUP_FRAG_CLOSED
       (ISPEC `free_abelian_group {w | curve_place (k,l) (h:A->B) w}`
              CARRIER_SUBGROUP_OF)) THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `f:B` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_chart_reduction (dom,pm) (d:(B->bool)frag) IN
    curve_principal_divisors (subfield_generated fb (IMAGE (s:A->C) v),fb) I`
  ASSUME_TAC THENL
   [REMOVE_THEN "sp" MP_TAC THEN
    USE_THEN "cov" (fun th -> REWRITE_TAC[MATCH_MP CURVE_CHART_SP th]) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `curve_chart_reduction (dom,pm) (d:(B->bool)frag):(C->bool)frag`]
     CURVE_PIC0_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `d:(B->bool)frag`; `n:num`]
   CURVE_CHART_TORSION_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
    CURVE_PIC0_EQ_ID) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* On the n-torsion subgroups the specialization is a monomorphism, when n   *)
(* is not 0 in the residue field.                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_SP_TORSION_MONOMORPHISM = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm n.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     ~(ring_of_num fb n = ring_0 fb)
     ==> group_monomorphism
          (subgroup_generated (curve_pic0 (k,l) h)
            {x | x IN group_carrier (curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id (curve_pic0 (k,l) h)},
           subgroup_generated
            (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
            {x | x IN group_carrier
                       (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
                 group_pow
                  (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) x n =
                 group_id
                  (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)})
          (curve_chart_sp (dom,pm))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cov") (LABEL_TAC "nn")) THEN
  USE_THEN "cov" (fun th ->
    let fs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    ASSUME_TAC(el 1 fs) THEN ASSUME_TAC(el 6 fs) THEN
    LABEL_TAC "hom" (MATCH_MP CURVE_CHART_SP_HOMOMORPHISM th)) THEN
  REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
    USE_THEN "hom" (fun th ->
      MP_TAC(SPECL [`x:(B->bool)frag->bool`; `n:num`]
       (MATCH_MP GROUP_HOMOMORPHISM_POW th)) THEN
      MP_TAC(GEN_REWRITE_RULE I [group_homomorphism] th)) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`]
      CURVE_PIC0_TORSION_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
    USE_THEN "cov" (fun th -> MATCH_MP_TAC(MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_CHART_SP_TORSION) th)) THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]]);;

let CURVE_CHART_SP_TORSION_INJECTIVE = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm n.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     ~(ring_of_num fb n = ring_0 fb)
     ==> !x y. x IN group_carrier (curve_pic0 (k,l) h) /\
               y IN group_carrier (curve_pic0 (k,l) h) /\
               group_pow (curve_pic0 (k,l) h) x n =
               group_id (curve_pic0 (k,l) h) /\
               group_pow (curve_pic0 (k,l) h) y n =
               group_id (curve_pic0 (k,l) h) /\
               curve_chart_sp (dom,pm) x = curve_chart_sp (dom,pm) y
               ==> x = y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(CONJUNCT2(REWRITE_RULE[group_monomorphism]
     (MATCH_MP CURVE_CHART_SP_TORSION_MONOMORPHISM th))) THEN
    ASSUME_TAC(el 1 (CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS
     (CONJUNCT1 th))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`]
    CURVE_PIC0_TORSION_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC
   [MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    REPEAT STRIP_TAC THEN MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* THE BIJECTION ON TORSION. If the n-torsion of Pic0 of the residue curve   *)
(* is finite with at most as many elements as the n-torsion of Pic0 of l     *)
(* (both have n^(2 genus) elements when the counts are known, the genera     *)
(* being equal), the specialization is an isomorphism of the n-torsion       *)
(* subgroups.                                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_SP_TORSION_ISOMORPHISM = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm n.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     ~(ring_of_num fb n = ring_0 fb) /\
     FINITE
      {x | x IN group_carrier
                 (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
           group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                     x n =
           group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} /\
     CARD
      {x | x IN group_carrier
                 (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
           group_pow (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                     x n =
           group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)} <=
     CARD
      {x | x IN group_carrier (curve_pic0 (k,l) h) /\
           group_pow (curve_pic0 (k,l) h) x n =
           group_id (curve_pic0 (k,l) h)}
     ==> group_isomorphism
          (subgroup_generated (curve_pic0 (k,l) h)
            {x | x IN group_carrier (curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id (curve_pic0 (k,l) h)},
           subgroup_generated
            (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
            {x | x IN group_carrier
                       (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
                 group_pow
                  (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) x n =
                 group_id
                  (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)})
          (curve_chart_sp (dom,pm))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov nn fin card" THEN
  USE_THEN "cov" (fun th ->
    let fs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    ASSUME_TAC(el 1 fs) THEN ASSUME_TAC(el 6 fs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`]
    CURVE_PIC0_TORSION_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `n:num`] CURVE_PIC0_TORSION_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  USE_THEN "cov" (fun th -> USE_THEN "nn" (fun nn ->
    MP_TAC(MATCH_MP CURVE_CHART_SP_TORSION_MONOMORPHISM (CONJ th nn)))) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; group_monomorphism] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SURJECTIVE_IMAGE_OF_INJECTIVE_CARD_LE THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 5. AUTOMORPHISMS THAT COMMUTE WITH THE PLACE MAP FIX THE TORSION PRIME    *)
(* TO THE RESIDUE CHARACTERISTIC.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A map of places that commutes with the place map does not change the      *)
(* reduction of a divisor.                                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REDUCTION_IMAGE = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) (sg:B->B) d.
        (!P. P IN frag_support d
             ==> P IN dom /\ IMAGE sg P IN dom /\ pm (IMAGE sg P) = pm P)
        ==> curve_chart_reduction (dom,pm)
              (frag_extend (frag_of o IMAGE sg) d) =
            curve_chart_reduction (dom,pm) d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `frag_support (d:(B->bool)frag) SUBSET dom /\
    frag_support (frag_extend (frag_of o IMAGE (sg:B->B)) d) SUBSET dom`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `IMAGE (IMAGE (sg:B->B)) (frag_support d)` THEN
      REWRITE_TAC[FRAG_SUPPORT_EXTEND_OF_SUBSET] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_CHART_REDUCTION_ON_DOM] THEN
  REWRITE_TAC[FRAG_EXTEND_COMPOSE] THEN MATCH_MP_TAC FRAG_EXTEND_EQ THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The specialization of the image of a class of Pic0 under such a map is    *)
(* the specialization of the class.                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_SP_IMAGE = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm (sg:B->B).
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     (!P. curve_place (k,l) h P
          ==> curve_place (k,l) h (IMAGE sg P) /\ pm (IMAGE sg P) = pm P)
     ==> !x. x IN group_carrier (curve_pic0 (k,l) h)
             ==> curve_chart_sp (dom,pm)
                   (IMAGE (frag_extend (frag_of o IMAGE sg)) x) =
                 curve_chart_sp (dom,pm) x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cov") (LABEL_TAC "sg")) THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS
     (MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th))) THEN
    LABEL_TAC "pl" (MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th)) THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN ASM_SIMP_TAC[CURVE_PIC0] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[curve_chart_sp; GSYM IMAGE_o] THEN
  MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `c:(B->bool)frag` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN MATCH_MP_TAC CURVE_CHART_REDUCTION_IMAGE THEN
  SUBGOAL_THEN
   `(c:(B->bool)frag) IN
    group_carrier (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `curve_principal_divisors (k,l) (h:A->B) INTER
       {e | curve_divisor_degree (k,l) h e = &0}`;
      `d:(B->bool)frag`] RIGHT_COSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
      MATCH_MP_TAC CURVE_PIC0_SUBGROUP THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN DISCH_TAC THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  USE_THEN "pl" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "sg" (fun th -> ASM_REWRITE_TAC
   [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]));;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_one_saved_interface;;
type_invention_error := mg_cover_one_saved_tie;;
