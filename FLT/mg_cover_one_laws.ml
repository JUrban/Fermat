(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH ONE COMPONENT FROM THE DEGREE LAW.          *)
(*                                                                           *)
(* A covering with one component (curve_one_component_covering of FLT/       *)
(* mg_cover_one.ml: good reduction) asks of a regular prolongation (w,r) of  *)
(* a valuation ring v to a function field l, with residue curve fb and a     *)
(* place map pm from the places of l to the places of fb, a component chart  *)
(* on all places (the pointwise law and the degree law), a disc over every   *)
(* place of fb, and equal genera. This file reduces these clauses to ONE     *)
(* law and one function for every place y of fb:                             *)
(*  - the degree law: for g in w with r g not 0, the orders of g at the      *)
(*    places P with pm P = y add up to the order of r g at y;                *)
(*  - a coordinate: a function z of w, regular at every P with pm P = y,     *)
(*    whose residue r z has order 1 at y.                                    *)
(* CURVE_ONE_COMPONENT_COVERING_OF_DEGREE_LAW: a regular prolongation with   *)
(* a place map that has these, over a finitely generated curve with          *)
(* algebraically closed constants, with residue curve a finitely generated   *)
(* curve of the same genus, is a covering with one component. Nothing is     *)
(* special to modular curves.                                                *)
(*                                                                           *)
(* How the proof goes. On the fibre of pm over y the degree law gives the    *)
(* regularity of residues (CHART_FIBRE_REGULAR_OF_DEGREE) and then the       *)
(* pointwise law (CHART_FIBRE_POINTWISE), both of FLT/                       *)
(* mg_x0model_fibres.ml; this is the component chart on all places with no   *)
(* nodes. The disc over y is COMPONENT_CHART_FIBRE_DISC of that file applied *)
(* to the coordinate: z minus a constant of the maximal ideal of v has the   *)
(* same residue, so by the degree law exactly one zero on the fibre, a       *)
(* simple one.                                                               *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_cover_one_laws_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_one.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_fibres.ml";;
type_invention_error := true;;

let mg_cover_one_laws_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A function that is not 0 has finitely many zeros and poles, when the      *)
(* field has principal divisors: its divisor is an element of the free       *)
(* abelian group on the places.                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_FINITE_SUPPORT = prove
 (`!k l (h:A->B) f.
        curve_has_principal_divisors (k,l) h /\
        f IN ring_carrier l /\ ~(f = ring_0 l)
        ==> FINITE {P | curve_place (k,l) h P /\ ~(curve_ord l P f = &0)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_has_principal_divisors] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `f:B`) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `frag_support(d:(B->bool)frag)` THEN
  REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* 1. THE COVERING FROM THE DEGREE LAW AND COORDINATES.                      *)
(* ========================================================================= *)

let CURVE_ONE_COMPONENT_COVERING_OF_DEGREE_LAW = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r pm.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        valuation_subring k v /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        curve_over (subfield_generated fb (IMAGE s v),fb) I /\
        finitely_generated_extension
         (subfield_generated fb (IMAGE s v),fb) I /\
        (!P. curve_place (k,l) h P
             ==> curve_place (subfield_generated fb (IMAGE s v),fb) I
                             (pm P)) /\
        (!g y. g IN w /\ ~(r g = ring_0 fb) /\
               curve_place (subfield_generated fb (IMAGE s v),fb) I y
               ==> isum {P | curve_place (k,l) h P /\ pm P = y /\
                             ~(curve_ord l P g = &0)}
                        (\P. curve_ord l P g) =
                   curve_ord fb y (r g)) /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
             ==> ?z. z IN w /\ curve_ord fb y (r z) = &1 /\
                     (!P. curve_place (k,l) h P /\ pm P = y ==> z IN P)) /\
        curve_genus (k,l) h =
        curve_genus (subfield_generated fb (IMAGE s v),fb) I
        ==> curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r)
              ({P | curve_place (k,l) h P},pm)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co fg vs av ub rp rc rf pl dg cd ge" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pd") (LABEL_TAC "dn")) THEN
  (* the places of l have degree 1 *)
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P ==> curve_place_degree (k,l) h P = 1`
  (LABEL_TAC "d1") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* finitely many zeros and poles *)
  SUBGOAL_THEN
   `!f:B. f IN ring_carrier l /\ ~(f = ring_0 l)
          ==> FINITE {P | curve_place (k,l) (h:A->B) P /\
                          ~(curve_ord l P f = &0)}`
  (LABEL_TAC "fin") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_ORD_FINITE_SUPPORT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the component chart on all places, without nodes *)
  SUBGOAL_THEN
   `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r)
      ({P | curve_place (k,l) h P},{},pm)`
  (LABEL_TAC "ch") THENL
   [REWRITE_TAC[component_chart; IN_ELIM_THM; NOT_IN_EMPTY; FINITE_EMPTY] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [(* the pointwise law, from the degree law on the fibre of pm P *)
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN X_GEN_TAC `f:B` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `curve_place
         (subfield_generated (fb:C ring) (IMAGE (s:A->C) v),fb) I
         ((pm:(B->bool)->(C->bool)) P)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!f1:B. f1 IN ring_carrier l /\ ~(f1 = ring_0 l)
               ==> FINITE {P':B->bool | curve_place (k,l) (h:A->B) P' /\
                                        pm P' = (pm:(B->bool)->(C->bool)) P /\
                                        ~(curve_ord l P' f1 = &0)}`
      ASSUME_TAC THENL
       [X_GEN_TAC `f1:B` THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `{P':B->bool | curve_place (k,l) (h:A->B) P' /\
                        ~(curve_ord l P' (f1:B) = &0)}` THEN
        CONJ_TAC THENL
         [USE_THEN "fin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!f1:B. f1 IN w /\ ~(r f1 = ring_0 (fb:C ring))
               ==> isum {P':B->bool | curve_place (k,l) (h:A->B) P' /\
                                      pm P' = (pm:(B->bool)->(C->bool)) P /\
                                      ~(curve_ord l P' f1 = &0)}
                        (\P'. curve_ord l P' f1) =
                   curve_ord fb (pm P) (r f1)`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN USE_THEN "dg" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!f1:B. f1 IN w /\
               (!P':B->bool. curve_place (k,l) (h:A->B) P' /\
                             pm P' = (pm:(B->bool)->(C->bool)) P
                             ==> f1 IN P')
               ==> (r:B->C) f1 IN pm P`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
          `s:A->C`; `w:B->bool`; `r:B->C`; `(pm:(B->bool)->(C->bool)) P`;
          `{P':B->bool | curve_place (k,l) (h:A->B) P' /\
                         pm P' = (pm:(B->bool)->(C->bool)) P}`]
         CHART_FIBRE_REGULAR_OF_DEGREE) THEN
        REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `(pm:(B->bool)->(C->bool)) P`;
        `{P':B->bool | curve_place (k,l) (h:A->B) P' /\
                       pm P' = (pm:(B->bool)->(C->bool)) P}`]
       CHART_FIBRE_POINTWISE) THEN
      REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[];
        DISCH_THEN(MP_TAC o SPECL [`P:B->bool`; `f:B`]) THEN
        ASM_REWRITE_TAC[]];
      (* the degree law for a divisor given as a frag *)
      X_GEN_TAC `g:B` THEN STRIP_TAC THEN X_GEN_TAC `e:(B->bool)frag` THEN
      STRIP_TAC THEN X_GEN_TAC `q:C->bool` THEN DISCH_TAC THEN
      USE_THEN "dg" (MP_TAC o SPECL [`g:B`; `q:C->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `{P:B->bool | P IN frag_support e /\ pm P = (q:C->bool)} =
        {P | curve_place (k,l) (h:A->B) P /\ pm P = q /\
             ~(curve_ord l P (g:B) = &0)}`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN
        REWRITE_TAC[IN_ELIM_THM; frag_support] THEN
        X_GEN_TAC `P:B->bool` THEN
        ASM_CASES_TAC `curve_place (k,l) (h:A->B) P` THEN
        ASM_SIMP_TAC[] THEN CONV_TAC TAUT;
        ALL_TAC] THEN
      MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the discs *)
  SUBGOAL_THEN
   `component_chart_discs (k,l) (h:A->B) v (fb:C ring,s) (w,r)
      ({P | curve_place (k,l) h P},{},pm)`
  (LABEL_TAC "di") THENL
   [REWRITE_TAC[component_chart_discs; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "cd" (MP_TAC o SPEC `y:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zr")))) THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `curve_ord fb y ((r:B->C) z) = &1` THEN
      ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `{P:B->bool | curve_place (k,l) (h:A->B) P}`;
      `{}:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `y:C->bool`; `z:B`]
     COMPONENT_CHART_FIBRE_DISC) THEN
    REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "va") (LABEL_TAC "un")) THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "un" ACCEPT_TAC] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "zr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "va" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the clauses of the covering *)
  REWRITE_TAC[curve_one_component_covering; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_one_laws_saved_interface;;
type_invention_error := mg_cover_one_laws_saved_tie;;
