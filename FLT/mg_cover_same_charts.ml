(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE CHARTS DETERMINE THE    *)
(* CHART DOMAINS AND THE REDUCTIONS.                                         *)
(*                                                                           *)
(* A covering with two components (curve_two_component_covering of FLT/      *)
(* mg_cover_defs.ml) of a function field l over a valued field k consists of *)
(* two charts, each a valuation ring w_i of l over v with a residue map r_i  *)
(* onto the residue curve fb, of the chart domains dom_i (sets of places of  *)
(* l) with their place maps pm_i, and of annuli. This file shows that the    *)
(* domains and the place maps on them are determined by the charts and the   *)
(* node pairs:                                                               *)
(*  - CURVE_COVER_DOMAINS_OF_CHARTS: for two coverings of the same field l   *)
(*    over the same k, v, residue curve (fb,s) and node sets, if the         *)
(*    integers of each chart of the first lie in the integers of the same    *)
(*    chart of the second with the same residues, every node pair of the     *)
(*    second is a node pair of the first, and the group of divisor classes   *)
(*    of degree 0 of l is divisible, then each chart domain of the second    *)
(*    lies in the chart domain of the first, and the place maps agree on it. *)
(*    The absolute values, the elements pv, the annuli with their            *)
(*    parameters and the numbering of the node pairs may differ. The proof   *)
(*    is CURVE_COVER_MORPHISM_OF_CHARTS (FLT/mg_cover_corr_charts.ml)        *)
(*    for the identity of l: it is a morphism from the first covering to     *)
(*    the second.                                                            *)
(*  - CURVE_COVER_ADMISSIBLE_OF_CHARTS, CURVE_COVER_GOOD_CLASS_OF_CHARTS: an *)
(*    admissible divisor, a good class of the second covering is one of the  *)
(*    first.                                                                 *)
(*  - CURVE_COVER_SAME_CHARTS: with the same integers in both coverings and  *)
(*    the same node pairs, the chart domains are equal and the place maps    *)
(*    agree on them. CURVE_COVER_SAME_CHARTS_PARTS: then the reductions of   *)
(*    every divisor, the admissible divisors, the good classes, the          *)
(*    specialization curve_cover_sp and the three parts curve_cover_fin,     *)
(*    curve_cover_toric, curve_cover_finpart (FLT/mg_cover_parts.ml)         *)
(*    are the same for both coverings.                                       *)
(* So a statement on the good classes of one covering can be proved for      *)
(* another covering with the same charts, for instance one that has further  *)
(* properties.                                                               *)
(*                                                                           *)
(* Also, general lemmas: SET_RESTRICT_ALONG_I (the restriction of a set      *)
(* along the identity), CURVE_TWO_COMPONENT_COVERING_ABV (the absolute value *)
(* enters a covering only through its unit ball), CURVE_CHART_REDUCTION_EQ   *)
(* (the reduction of a divisor depends on the domain and the place map only  *)
(* at the places of the divisor).                                            *)
(*                                                                           *)
(* The file needs FLT/mg_cover_parts.ml and FLT/                             *)
(* mg_cover_corr_charts.ml; its text is read with num on top, then real,     *)
(* then int, and the interface and type_invention_error are restored at the  *)
(* end.                                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 8 theorems of this file are kept.    *)

let mg_cover_same_charts_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_parts.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_corr_charts.ml";;
type_invention_error := true;;

let mg_cover_same_charts_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The restriction of a subset of s along the identity of s is the subset.   *)
(* ------------------------------------------------------------------------- *)

let SET_RESTRICT_ALONG_I = prove
 (`!(s:A->bool) t. t SUBSET s ==> {x | x IN s /\ I x IN t} = t`,
  REWRITE_TAC[I_THM] THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The absolute value of a covering can be replaced by any absolute value    *)
(* with the same unit ball: no other clause of the covering names it.        *)
(* ------------------------------------------------------------------------- *)

let CURVE_TWO_COMPONENT_COVERING_ABV = prove
 (`!k l (h:A->B) v abv abv' pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     absolute_value k abv' /\
     (!a. a IN ring_carrier k ==> (a IN v <=> abv' a <= &1))
     ==> curve_two_component_covering (k,l) h (v,abv',pv) (fb,s)
           (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
           (adom,t1,t2,q,wd) (xs,xt)`,
  REWRITE_TAC[curve_two_component_covering] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of a divisor on a chart depends on the domain and on the    *)
(* place map only at the places of the divisor.                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REDUCTION_EQ = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) dom' pm' d.
        (!P. P IN frag_support d
             ==> (P IN dom' <=> P IN dom) /\ (P IN dom ==> pm' P = pm P))
        ==> curve_chart_reduction (dom',pm') d =
            curve_chart_reduction (dom,pm) d`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FRAG_EQ] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `y:C->bool` THEN
  REWRITE_TAC[DEST_FRAG_CURVE_CHART_REDUCTION] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

(* ========================================================================= *)
(* TWO COVERINGS OF ONE FIELD.                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The chart domains of the second covering lie in those of the first, and   *)
(* the place maps agree there: the identity of l is a morphism of coverings  *)
(* from the first to the second (CURVE_COVER_MORPHISM_OF_CHARTS with the     *)
(* embedding I over the automorphism I of k and the residue maps I).         *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_DOMAINS_OF_CHARTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    abv' pv' w1' r1' dom1' pm1' w2' r2' dom2' pm2' m' adom' t1' t2' q' wd'
    xs' xt'.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l) h (v,abv',pv') (fb,s)
       (w1',r1') (dom1',nodes1,pm1') (w2',r2') (dom2',nodes2,pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     (!n x. ~(n = 0) /\ x IN group_carrier(curve_pic0 (k,l) h)
            ==> ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                    group_pow (curve_pic0 (k,l) h) y n = x) /\
     (!f. f IN w1 ==> f IN w1' /\ r1' f = r1 f) /\
     (!f. f IN w2 ==> f IN w2' /\ r2' f = r2 f) /\
     (!e. e < m' ==> ?e0. e0 < m /\ xs e0 = xs' e /\ xt e0 = xt' e)
     ==> (!P. P IN dom1' ==> P IN dom1 /\ pm1 P = pm1' P) /\
         (!P. P IN dom2' ==> P IN dom2 /\ pm2 P = pm2' P)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp dv m1 m2 cr" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  (* the second covering with the absolute value of the first *)
  SUBGOAL_THEN
   `curve_two_component_covering (k,l) (h:A->B) (v,abv,pv') (fb:C ring,s)
      (w1',r1') (dom1',nodes1,pm1') (w2',r2') (dom2',nodes2,pm2') m'
      (adom',t1',t2',q',wd') (xs',xt')`
  (LABEL_TAC "covq") THENL
   [MATCH_MP_TAC CURVE_TWO_COMPONENT_COVERING_ABV THEN
    EXISTS_TAC `abv':A->real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* a place of the residue curve restricted along the identity *)
  SUBGOAL_THEN
   `!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y
        ==> {c | c IN ring_carrier fb /\ I c IN y} = y`
  (LABEL_TAC "ry") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SET_RESTRICT_ALONG_I THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_PLACE_IMP) THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the map of the crossings, the nodes, the places of the domains *)
  USE_THEN "cr" (X_CHOOSE_THEN `pe:num->num` (LABEL_TAC "pe") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  USE_THEN "covq" (LABEL_TAC "ninp" o last o CONJUNCTS o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    LABEL_TAC "np1" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    LABEL_TAC "np2" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2)))) THEN
  USE_THEN "covq" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    LABEL_TAC "pp1" (el 4 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    LABEL_TAC "pp2" (el 4 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2)))) THEN
  USE_THEN "covq" (LABEL_TAC "dj" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISJOINT) THEN
  (* the identity as an extension of l and of the residue curve *)
  SUBGOAL_THEN
   `finite_extension (l:B ring,l) I /\ finite_extension (fb:C ring,fb) I /\
    separable_extension (l:B ring,l) I /\
    separable_extension (fb:C ring,fb) I`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    (MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM ORELSE
     MATCH_MP_TAC SEPARABLE_EXTENSION_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[RING_ISOMORPHISM_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_fundamental_identity (k,l,l) (h:A->B) I /\
    curve_fundamental_identity
      (subfield_generated fb (IMAGE (s:A->C) v),fb,fb) I I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CURVE_FUNDAMENTAL_IDENTITY_SEPARABLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree (fb:C ring,fb) I = extension_degree (l:B ring,l) I`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EXTENSION_DEGREE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k ==> I ((h:A->B) c) = h (I c)) /\
    (!c. c IN ring_carrier k ==> (abv:A->real) (I c) = abv c) /\
    (!f. f IN w1 ==> I f IN w1' /\ (r1':B->C) (I f) = I ((r1:B->C) f)) /\
    (!f. f IN w2 ==> I f IN w2' /\ (r2':B->C) (I f) = I ((r2:B->C) f))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[I_THM]; ALL_TAC] THEN
  (* a place over a node is a node; the crossings *)
  SUBGOAL_THEN
   `(!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
         {c | c IN ring_carrier fb /\ I c IN y} IN nodes1
         ==> y IN nodes1) /\
    (!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
         {c | c IN ring_carrier fb /\ I c IN y} IN nodes2
         ==> y IN nodes2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `y:C->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m'
        ==> (pe:num->num) e < m /\
            (xs:num->C->bool) (pe e) =
            {c | c IN ring_carrier fb /\ I c IN (xs':num->C->bool) e} /\
            (xt:num->C->bool) (pe e) =
            {c | c IN ring_carrier fb /\ I c IN (xt':num->C->bool) e}`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "ninp" (MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    USE_THEN "np1" (MP_TAC o SPEC `(xs':num->C->bool) e`) THEN
    USE_THEN "np2" (MP_TAC o SPEC `(xt':num->C->bool) e`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the identity is a morphism from the first covering to the second *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
    `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `l:B ring`; `h:A->B`; `pv':A`; `fb:C ring`; `s:A->C`;
    `w1':B->bool`; `r1':B->C`; `dom1':(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1':(B->bool)->(C->bool)`; `w2':B->bool`;
    `r2':B->C`; `dom2':(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2':(B->bool)->(C->bool)`; `m':num`; `adom':num->(B->bool)->bool`;
    `t1':num->B`; `t2':num->B`; `q':num->A`; `wd':num->num`;
    `xs':num->C->bool`; `xt':num->C->bool`;
    `I:C->C`; `I:C->C`; `pe:num->num`; `I:B->B`; `I:A->A`]
   CURVE_COVER_MORPHISM_OF_CHARTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_AUTOMORPHISM_I]; ALL_TAC] THEN
  REWRITE_TAC[curve_cover_morphism; component_chart_morphism] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "c1" (el 7 cs) THEN LABEL_TAC "c2" (el 9 cs)) THEN
  CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THENL
   [USE_THEN "dj" (fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (CONJUNCT1 th)));
    USE_THEN "dj" (fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (CONJUNCT2 th)))] THEN
  (SUBGOAL_THEN `{x | x IN ring_carrier l /\ I x IN P} = (P:B->bool)`
   ASSUME_TAC THENL
    [MATCH_MP_TAC SET_RESTRICT_ALONG_I THEN
     FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_PLACE_IMP) THEN SIMP_TAC[];
     ALL_TAC]) THENL
   [USE_THEN "pp1" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    REMOVE_THEN "c1" (MP_TAC o SPEC `P:B->bool`) THEN ASM_SIMP_TAC[];
    USE_THEN "pp2" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    REMOVE_THEN "c2" (MP_TAC o SPEC `P:B->bool`) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE SAME CHARTS. Two coverings whose charts have the same integers, with  *)
(* residue maps that agree on them, and the same node pairs: the chart       *)
(* domains are equal and the place maps agree on them.                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SAME_CHARTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    abv' pv' w1' r1' dom1' pm1' w2' r2' dom2' pm2' m' adom' t1' t2' q' wd'
    xs' xt'.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l) h (v,abv',pv') (fb,s)
       (w1',r1') (dom1',nodes1,pm1') (w2',r2') (dom2',nodes2,pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     (!n x. ~(n = 0) /\ x IN group_carrier(curve_pic0 (k,l) h)
            ==> ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                    group_pow (curve_pic0 (k,l) h) y n = x) /\
     (!f. f IN w1' <=> f IN w1) /\
     (!f. f IN w1 ==> r1' f = r1 f) /\
     (!f. f IN w2' <=> f IN w2) /\
     (!f. f IN w2 ==> r2' f = r2 f) /\
     (!e. e < m' ==> ?e0. e0 < m /\ xs e0 = xs' e /\ xt e0 = xt' e) /\
     (!e. e < m ==> ?e0. e0 < m' /\ xs' e0 = xs e /\ xt' e0 = xt e)
     ==> dom1' = dom1 /\ dom2' = dom2 /\
         (!P. P IN dom1 ==> pm1' P = pm1 P) /\
         (!P. P IN dom2 ==> pm2' P = pm2 P)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp dv e1 m1 e2 m2 cr cr'" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
    `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `abv':A->real`; `pv':A`; `w1':B->bool`; `r1':B->C`;
    `dom1':(B->bool)->bool`; `pm1':(B->bool)->(C->bool)`; `w2':B->bool`;
    `r2':B->C`; `dom2':(B->bool)->bool`; `pm2':(B->bool)->(C->bool)`;
    `m':num`; `adom':num->(B->bool)->bool`; `t1':num->B`; `t2':num->B`;
    `q':num->A`; `wd':num->num`; `xs':num->C->bool`; `xt':num->C->bool`]
   CURVE_COVER_DOMAINS_OF_CHARTS) THEN
  (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1") (LABEL_TAC "a2")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv':A->real`; `pv':A`;
    `fb:C ring`; `s:A->C`; `w1':B->bool`; `r1':B->C`;
    `dom1':(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1':(B->bool)->(C->bool)`; `w2':B->bool`; `r2':B->C`;
    `dom2':(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2':(B->bool)->(C->bool)`; `m':num`; `adom':num->(B->bool)->bool`;
    `t1':num->B`; `t2':num->B`; `q':num->A`; `wd':num->num`;
    `xs':num->C->bool`; `xt':num->C->bool`;
    `abv:A->real`; `pv:A`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
    `r2:B->C`; `dom2:(B->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
    `m:num`; `adom:num->(B->bool)->bool`; `t1:num->B`; `t2:num->B`;
    `q:num->A`; `wd:num->num`; `xs:num->C->bool`; `xt:num->C->bool`]
   CURVE_COVER_DOMAINS_OF_CHARTS) THEN
  (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b1") (LABEL_TAC "b2")) THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    USE_THEN "a1" (fun a -> USE_THEN "b1" (fun b -> MESON_TAC[a; b]));
    GEN_REWRITE_TAC I [EXTENSION] THEN
    USE_THEN "a2" (fun a -> USE_THEN "b2" (fun b -> MESON_TAC[a; b]));
    USE_THEN "b1" (fun b -> MESON_TAC[b]);
    USE_THEN "b2" (fun b -> MESON_TAC[b])]);;

(* ------------------------------------------------------------------------- *)
(* Then everything that is defined from the chart domains and the place maps *)
(* is the same for both coverings: the reductions of a divisor, the          *)
(* admissible divisors, the good classes, the specialization, and the        *)
(* finite, the toric and the extending part of the classes killed by n.      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SAME_CHARTS_PARTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    abv' pv' w1' r1' dom1' pm1' w2' r2' dom2' pm2' m' adom' t1' t2' q' wd'
    xs' xt'.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l) h (v,abv',pv') (fb,s)
       (w1',r1') (dom1',nodes1,pm1') (w2',r2') (dom2',nodes2,pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     (!n x. ~(n = 0) /\ x IN group_carrier(curve_pic0 (k,l) h)
            ==> ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                    group_pow (curve_pic0 (k,l) h) y n = x) /\
     (!f. f IN w1' <=> f IN w1) /\
     (!f. f IN w1 ==> r1' f = r1 f) /\
     (!f. f IN w2' <=> f IN w2) /\
     (!f. f IN w2 ==> r2' f = r2 f) /\
     (!e. e < m' ==> ?e0. e0 < m /\ xs e0 = xs' e /\ xt e0 = xt' e) /\
     (!e. e < m ==> ?e0. e0 < m' /\ xs' e0 = xs e /\ xt' e0 = xt e)
     ==> (!d. curve_chart_reduction (dom1',pm1') d =
              curve_chart_reduction (dom1,pm1) d) /\
         (!d. curve_chart_reduction (dom2',pm2') d =
              curve_chart_reduction (dom2,pm2) d) /\
         (!d. curve_cover_admissible v (fb,s) (dom1',pm1') (dom2',pm2') d <=>
              curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d) /\
         (!x. curve_cover_good_class (k,l) h v (fb,s) (dom1',pm1')
                (dom2',pm2') x <=>
              curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                (dom2,pm2) x) /\
         (!gs x. curve_cover_sp (k,l) h v (fb,s) (dom1',pm1') (dom2',pm2')
                   gs x =
                 curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                   gs x) /\
         (!n. curve_cover_fin (k,l) h v (fb,s) (dom1',pm1') (dom2',pm2') n =
              curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n) /\
         (!n. curve_cover_toric (k,l) h v (fb,s) (dom1',pm1') (dom2',pm2')
                n =
              curve_cover_toric (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n) /\
         (!ig n. curve_cover_finpart (k,l) h v (fb,s) (dom1',pm1')
                   (dom2',pm2') ig n =
                 curve_cover_finpart (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                   ig n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CURVE_COVER_SAME_CHARTS) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `(!d. curve_chart_reduction (dom1,pm1') d =
         curve_chart_reduction
           (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool)) d) /\
    (!d. curve_chart_reduction (dom2,pm2') d =
         curve_chart_reduction
           (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool)) d)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC CURVE_CHART_REDUCTION_EQ THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[curve_cover_admissible; curve_cover_good_class;
                  curve_cover_sp; curve_cover_glue; curve_cover_fin;
                  curve_cover_toric; curve_cover_finpart]);;

the_interface := mg_cover_same_charts_saved_interface;;
type_invention_error := mg_cover_same_charts_saved_tie;;
