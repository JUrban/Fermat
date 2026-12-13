(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: MORPHISMS OF COVERINGS AND  *)
(* CORRESPONDENCES.                                                          *)
(*                                                                           *)
(* Two function fields l and l' of one variable over an algebraically closed *)
(* valued field k, each with a covering of its places by two component       *)
(* charts and annuli (curve_two_component_covering of FLT/                   *)
(* mg_cover_defs.ml), and a finite embedding al of l into l' that is a       *)
(* morphism of the coverings (curve_cover_morphism of FLT/                   *)
(* mg_cover_corr_defs.ml: al respects the integers of the charts with their  *)
(* residues, the chart domains with their place maps, the annuli and the     *)
(* nodes; there are residue maps ph1, ph2 of the residue curve fb into the   *)
(* residue curve fb' and a map pe of the crossings). A place of l' restricts *)
(* along al to a place of l; divisors of l are pulled back to l' and         *)
(* divisors of l' are pushed forward to l (FLT/curvepushpull.ml), and        *)
(* likewise on the residue curves along the residue maps. Nothing here is    *)
(* special to modular curves; the Hecke correspondences of modular curves    *)
(* at a prime that divides the level once are to be instances.               *)
(*                                                                           *)
(* 1. THE LOCAL LAW OF A PULL BACK, for one chart (COMPONENT_CHART_MORPHISM_ *)
(*    PULLBACK_PLACE, COMPONENT_CHART_MORPHISM_PULLBACK). For a morphism of  *)
(*    charts the reduction of the pull back of a divisor is the pull back,   *)
(*    along the residue map, of its reduction. At a place P of the domain    *)
(*    with image y and a place y' of the upper residue curve over y this     *)
(*    says: the ramification indices of the places of the upper domain over  *)
(*    P with image y' add up to the ramification index of y' over y. Proof:  *)
(*    a coordinate z of the disc of y gives f = z - z(P) with a simple zero  *)
(*    at P and no other zero on the fibre of y (COMPONENT_CHART_FIBRE_       *)
(*    COORDINATE); the degree law of the upper chart for al f at y'          *)
(*    (COMPONENT_CHART_REDUCTION_ORD_RESIDUE) and ord (al f) = e * ord f     *)
(*    (CURVE_ORD_RESTRICT, on the fields and on the residue curves). It is   *)
(*    asked that the nodes of the upper chart restrict to nodes; no          *)
(*    hypothesis on ramification is made.                                    *)
(* 2. THE PULL BACK (CURVE_COVER_PULLBACK_REDUCTION, _GOOD_DIVISOR, _PART,   *)
(*    _ADMISSIBLE). The two reductions of the pull back of ANY divisor are   *)
(*    the pull backs along ph1 and ph2 of its reductions; the pull back of   *)
(*    an admissible divisor is admissible (the degrees through the parts on  *)
(*    the chart domains, COMPONENT_CHART_PULLBACK_REDUCTION_DEGREE, with the *)
(*    fundamental identity of al).                                           *)
(* 3. THE PUSH FORWARD (CURVE_COVER_PUSHFORWARD_REDUCTION, _ADMISSIBLE). The *)
(*    two reductions of the push forward of ANY divisor of l' are the push   *)
(*    forwards along the residue maps of its reductions (the places have     *)
(*    degree 1: the push forward of a place is its restriction; both         *)
(*    coverings are full, so that a place lies in a chart domain exactly     *)
(*    when its restriction does: CURVE_COVER_MORPHISM_DOMAINS); the push     *)
(*    forward of an admissible divisor is admissible.                        *)
(* 4. A CORRESPONDENCE (curve_cover_correspondence: two morphisms al, be;    *)
(*    pull back along al, then push forward along be; on the residue curve   *)
(*    pull back along ph1, ph2 and push forward along ps1, ps2).             *)
(*    CURVE_COVER_CORRESPONDENCE_ADMISSIBLE: the image of an admissible      *)
(*    divisor d is admissible and its reductions are the images of the       *)
(*    reductions of d under the two correspondences of the residue curve.    *)
(*    CURVE_COVER_CORRESPONDENCE_CLASS, _GOOD_CLASS: the map of Pic0 of      *)
(*    CURVE_PIC0_CORRESPONDENCE sends the class of d to the class of the     *)
(*    image of d, and good classes to good classes. CURVE_COVER_             *)
(*    CORRESPONDENCE_SP: THE SPECIALIZATION COMMUTES WITH THE                *)
(*    CORRESPONDENCE: the specialization of the image of the class of d is   *)
(*    the class, in the glued Pic0 of the residue curve, of the triple of    *)
(*    the images of the two reductions with the unit 1 at every node pair.   *)
(*    CURVE_COVER_CORRESPONDENCE_SP_PAIR: for a good class x the pair of     *)
(*    Pic0 classes of the residue curve of the specialization of the image   *)
(*    of x is the image, under the two correspondences of Pic0 of the        *)
(*    residue curve, of the pair of the specialization of x.                 *)
(*    CURVE_COVER_CORRESPONDENCE_TORIC: good classes whose specialization    *)
(*    has the trivial pair are sent to such classes.                         *)
(* 5. ONE MORPHISM ON CLASSES (CURVE_COVER_PULLBACK_SP, CURVE_COVER_         *)
(*    PUSHFORWARD_SP): the same for the pull back alone (with the            *)
(*    fundamental identity of al) and for the push forward alone (when       *)
(*    principal divisors push forward to principal divisors).                *)
(* 6. AN AUTOMORPHISM IS A MORPHISM (CURVE_COVER_AUTOMORPHISM_MORPHISM): an  *)
(*    automorphism (sg,tg) of a covering that keeps the charts               *)
(*    (curve_cover_automorphism of FLT/mg_cover_group_defs.ml with the       *)
(*    flag F) is a morphism of the covering to itself with al = sg, the      *)
(*    same residue maps and the inverse of its map of the crossings.         *)
(*    CURVE_TWO_COMPONENT_COVERING_EXCHANGE: the covering with the two       *)
(*    charts exchanged is a covering (for the automorphisms that swap the    *)
(*    charts).                                                               *)
(*                                                                           *)
(* NOT IN THIS FILE: the image of a glued class that is not given by an      *)
(* admissible divisor with unit 1, that is the transport of the node units   *)
(* (for the push forward: the product over the crossings above a crossing,   *)
(* each unit to the power of the ramification index of the residue map at    *)
(* its node; for the pull back: the unit of the crossing below). The triple  *)
(* of statement 4 has the unit 1, as the gluing datum of every admissible    *)
(* divisor has; no norm of a function of the residue curve is formed.        *)
(*                                                                           *)
(* The semilinear case: a morphism lies over a ring automorphism tg of k     *)
(* that keeps the absolute value (tg = I for maps of curves over k). The     *)
(* places of l' over k through al are then the places of l' (CURVE_PLACE_    *)
(* CONG_IMAGE: places depend on the image of the base field only), and the   *)
(* residue maps carry the constants of fb onto those of fb'                  *)
(* (COMPONENT_CHART_MORPHISM_CONSTANTS, _RESIDUE_PLACES).                    *)
(*                                                                           *)
(* GENERAL LEMMAS: CURVE_PLACE_CONG_IMAGE;                                   *)
(* ABSOLUTE_VALUE_AUTOMORPHISM_UNIT_BALL;                                    *)
(* COMPONENT_CHART_REDUCTION_DEGREE_PART; RING_AUTOMORPHISM_RESTRICT_IMAGE   *)
(* (the statement of RING_AUTOMORPHISM_PREIMAGE_IMAGE of                     *)
(* FLT/mf_ssnodeorbits.ml, a file that this one does not need); the          *)
(* tactic ASM_INSTANCES_TAC.                                                 *)
(*                                                                           *)
(* The file needs FLT/mg_cover_hom.ml, FLT/mg_cover_group_defs.ml            *)
(* and FLT/mg_cover_corr_defs.ml; its text is read with num on top,          *)
(* then real, then int, and the interface and type_invention_error are       *)
(* restored at the end.                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 28 theorems of this file are kept.  *)

let mg_cover_corr_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_hom.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_group_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_corr_defs.ml";;
type_invention_error := true;;

let mg_cover_corr_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A tactic: instances of labelled assumptions as antecedents of the goal,   *)
(* rewritten with the OTHER assumptions (under ASM_REWRITE_TAC an instance   *)
(* of an assumption that is an implication is rewritten to T by that         *)
(* assumption itself; here the labelled assumptions are taken out for the    *)
(* rewriting and put back after it).                                         *)
(* ------------------------------------------------------------------------- *)

let rec ASM_INSTANCES_TAC l ths =
  match l with
    [] -> ASM_REWRITE_TAC ths
  | (lbl,f)::rest ->
        REMOVE_THEN lbl (fun th ->
          MP_TAC(f th) THEN ASM_INSTANCES_TAC rest ths THEN
          LABEL_TAC lbl th);;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)


(* ------------------------------------------------------------------------- *)
(* The places of a function field, their degrees, the degree of a divisor    *)
(* and the principal divisors depend on the base field and its map only      *)
(* through the image of the base field.                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_CONG_IMAGE = prove
 (`!(k1:A ring) (k2:M ring) (l:B ring) h1 h2.
        IMAGE h1 (ring_carrier k1) = IMAGE h2 (ring_carrier k2)
        ==> curve_place (k1,l) h1 = curve_place (k2,l) h2 /\
            curve_place_degree (k1,l) h1 = curve_place_degree (k2,l) h2 /\
            curve_divisor_degree (k1,l) h1 =
            curve_divisor_degree (k2,l) h2 /\
            curve_principal_divisors (k1,l) h1 =
            curve_principal_divisors (k2,l) h2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_place (k1,l) (h1:A->B) = curve_place (k2,l) (h2:M->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; curve_place] THEN X_GEN_TAC `w:B->bool` THEN
    SUBGOAL_THEN
     `(!c. c IN ring_carrier k1 ==> (h1:A->B) c IN w) <=>
      (!c. c IN ring_carrier k2 ==> (h2:M->B) c IN w)`
     (fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place_degree (k1,l) (h1:A->B) =
    curve_place_degree (k2,l) (h2:M->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; curve_place_degree; residue_degree; IMAGE_o] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM; curve_divisor_degree; curve_principal_divisors] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A ring automorphism of a valued field that keeps the absolute value maps  *)
(* the unit ball onto itself.                                                *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_AUTOMORPHISM_UNIT_BALL = prove
 (`!(k:A ring) v abv tg.
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        (!a. a IN v ==> a IN ring_carrier k) /\
        ring_automorphism k tg /\
        (!c. c IN ring_carrier k ==> abv(tg c) = abv c)
        ==> (!a. a IN v ==> tg a IN v) /\
            (!b. b IN v ==> ?a. a IN v /\ tg a = b)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ub") (CONJUNCTS_THEN2
   (LABEL_TAC "vk") (CONJUNCTS_THEN2 (X_CHOOSE_THEN `gi:A->A`
     STRIP_ASSUME_TAC) (LABEL_TAC "av")))) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier k ==> (tg:A->A) x IN ring_carrier k) /\
    (!x. x IN ring_carrier k ==> (gi:A->A) x IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(abv:A->real) a <= &1` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    USE_THEN "ub" (MP_TAC o SPEC `(tg:A->A) a`) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(abv:A->real) b <= &1` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(abv:A->real) ((gi:A->A) b) <= &1` ASSUME_TAC THENL
     [USE_THEN "av" (MP_TAC o SPEC `(gi:A->A) b`) THEN
      SUBGOAL_THEN `(tg:A->A) ((gi:A->A) b) = b` SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `(gi:A->A) b` THEN CONJ_TAC THENL
     [USE_THEN "ub" (MP_TAC o SPEC `(gi:A->A) b`) THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]]]);;


(* ========================================================================= *)
(* ONE CHART.                                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A morphism of charts over a map of the base acts on the constants of the  *)
(* residue curves as the base map does.                                      *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_MORPHISM_CONSTANTS = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom pm
    (l':D ring) h' (fb':E ring) s' w' r' dom' pm' al ph tg.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        regular_prolongation (k,l') h' v (fb',s') (w',r') /\
        (!a. a IN v ==> a IN ring_carrier k) /\
        (!a. a IN v ==> tg a IN v) /\
        (!c. c IN ring_carrier k ==> al(h c) = h'(tg c)) /\
        component_chart_morphism (l,fb) (w,r) (dom,pm) (w',r') (dom',pm')
          (al,ph)
        ==> !a. a IN v ==> ph(s a) = s'(tg a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[component_chart_morphism] THEN
  INTRO_TAC "rp rpp vk tv sl (mint mpl)" THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (tg:A->A) a IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "rp" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[regular_prolongation] th) in
    ASSUME_TAC(el 1 ths) THEN ASSUME_TAC(el 5 ths)) THEN
  USE_THEN "rpp" (fun th ->
    ASSUME_TAC(el 5 (CONJUNCTS(REWRITE_RULE[regular_prolongation] th)))) THEN
  SUBGOAL_THEN `(h:A->B) a IN w` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "mint" (MP_TAC o SPEC `(h:A->B) a`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hence the residue map carries the constants of the residue curve onto     *)
(* those of the upper residue curve: the places of the upper residue curve   *)
(* over the lower constants (through the residue map) are its places.        *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_MORPHISM_RESIDUE_PLACES = prove
 (`!(fb:C ring) (fb':E ring) (s:A->C) s' v ph tg.
        ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
        ring_carrier (subfield_generated fb' (IMAGE s' v)) = IMAGE s' v /\
        (!a. a IN v ==> tg a IN v) /\
        (!b. b IN v ==> ?a. a IN v /\ tg a = b) /\
        (!a. a IN v ==> ph(s a) = s'(tg a))
        ==> curve_place (subfield_generated fb (IMAGE s v),fb') (ph o I) =
            curve_place (subfield_generated fb' (IMAGE s' v),fb') I /\
            curve_place_degree
             (subfield_generated fb (IMAGE s v),fb') (ph o I) =
            curve_place_degree
             (subfield_generated fb' (IMAGE s' v),fb') I /\
            curve_divisor_degree
             (subfield_generated fb (IMAGE s v),fb') (ph o I) =
            curve_divisor_degree
             (subfield_generated fb' (IMAGE s' v),fb') I /\
            curve_principal_divisors
             (subfield_generated fb (IMAGE s v),fb') (ph o I) =
            curve_principal_divisors
             (subfield_generated fb' (IMAGE s' v),fb') I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_PLACE_CONG_IMAGE THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM; I_THM] THEN
  X_GEN_TAC `x:E` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:C` (CONJUNCTS_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
    EXISTS_TAC `(s':A->E) ((tg:A->A) a)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; EXISTS_TAC `(tg:A->A) a` THEN ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c:E` (CONJUNCTS_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b:A` o check (fun th ->
      can (find_term is_exists) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(s:A->C) a` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]]]);;


(* ------------------------------------------------------------------------- *)
(* THE LOCAL LAW OF A PULL BACK. For a morphism of charts and a place P of   *)
(* the lower field the reduction of the pull back of P is the pull back      *)
(* (along the residue map) of the reduction of P. For P in the domain, y =   *)
(* pm P and y' a place of the upper residue curve over y it says that the    *)
(* ramification indices of the places of the upper domain over P with image  *)
(* y' add up to the ramification index of y' over y: take a coordinate z of  *)
(* the disc of y, so that f = z - z(P) has a simple zero at P and no other   *)
(* zero on the fibre of y, and read the degree law of the upper chart for    *)
(* al f at y'. The nodes of the upper chart must restrict to nodes.          *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_MORPHISM_PULLBACK_PLACE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm
    (l':D ring) h' (fb':E ring) s' w' r' dom' nodes' pm' al ph P.
        field_extension (k,l) h /\ valuation_subring k v /\
        curve_has_principal_divisors (k,l) h /\
        (!Q. curve_place (k,l) h Q ==> curve_place_degree (k,l) h Q = 1) /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        component_chart_discs (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        finite_extension (l,l') al /\ finite_extension (fb,fb') ph /\
        curve_place (k,l') (al o h) = curve_place (k,l') h' /\
        curve_place (subfield_generated fb (IMAGE s v),fb') (ph o I) =
        curve_place (subfield_generated fb' (IMAGE s' v),fb') I /\
        curve_has_principal_divisors (k,l') h' /\
        component_chart (k,l') h' v (fb',s') (w',r') (dom',nodes',pm') /\
        component_chart_morphism (l,fb) (w,r) (dom,pm) (w',r') (dom',pm')
          (al,ph) /\
        (!y. y IN nodes'
             ==> {c | c IN ring_carrier fb /\ ph c IN y} IN nodes) /\
        curve_place (k,l) h P
        ==> curve_chart_reduction (dom',pm')
              (curve_divisor_pullback (k,l,l') h al (frag_of P)) =
            curve_divisor_pullback
              (subfield_generated fb (IMAGE s v),fb,fb') I ph
              (curve_chart_reduction (dom,pm) (frag_of P))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[component_chart_morphism] THEN
  INTRO_TAC "fe vs pd deg ch dis feb fal fph pl plb pdp chp (mint mpl) \
             nod pP" THEN
  SUBGOAL_THEN
   `field_extension (l,l') (al:B->D) /\ field_extension (fb,fb') (ph:C->E)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  USE_THEN "ch" (fun th ->
    let ths = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th) in
    LABEL_TAC "rp" (el 0 ths) THEN LABEL_TAC "dpl" (el 1 ths) THEN
    LABEL_TAC "pmpl" (el 4 ths) THEN LABEL_TAC "pmn" (el 5 ths)) THEN
  USE_THEN "chp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th) in
    LABEL_TAC "rpp" (el 0 ths) THEN LABEL_TAC "dplp" (el 1 ths) THEN
    LABEL_TAC "pmplp" (el 4 ths)) THEN
  USE_THEN "rp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS th) in
    LABEL_TAC "wl" (el 0 ths) THEN LABEL_TAC "rfb" (el 3 ths)) THEN
  (* the pull back of P and its values *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`;
                 `frag_of (P:B->bool)`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[DEST_FRAG_OF] THEN
  ABBREV_TAC
   `dp = curve_divisor_pullback (k,l,l') (h:A->B) (al:B->D) (frag_of P)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "dpv")) THEN
  REWRITE_TAC[CURVE_CHART_REDUCTION_OF] THEN
  ASM_CASES_TAC `(P:B->bool) IN dom` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    (* P off the domain: both sides vanish *)
    MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                   `fb':E ring`; `I:C->C`; `ph:C->E`]
      CURVE_DIVISOR_PULLBACK_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC CURVE_CHART_REDUCTION_OFF_DOM THEN
    X_GEN_TAC `Q:D->bool` THEN REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
    USE_THEN "dpv" (fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `curve_place (k,l') (h':A->D) Q` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `{x | x IN ring_carrier l /\ (al:B->D) x IN Q} = P` THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO] THEN DISCH_THEN(K ALL_TAC) THEN
    DISCH_TAC THEN ASM_INSTANCES_TAC ["mpl",SPEC `Q:D->bool`] []] THEN
  (* P in the domain *)
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((pm:(B->bool)->(C->bool)) P) /\
    ~(pm P IN nodes)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `y = (pm:(B->bool)->(C->bool)) P` THEN
  (* the coordinate of the disc of y and the function f = z - z(P) *)
  USE_THEN "dis" (MP_TAC o SPEC `y:C->bool` o
    REWRITE_RULE[component_chart_discs]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "zfib") (K ALL_TAC)))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
                 `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `z:B`;
                 `P:B->bool`] COMPONENT_CHART_FIBRE_COORDINATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "zfib" (fun th ->
      MESON_TAC[th; ASSUME `(P:B->bool) IN dom`;
                ASSUME `(pm:(B->bool)->(C->bool)) P = y`]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `f = ring_sub l z ((h:A->B) (curve_eval (k,l) h P z))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fP")
     (LABEL_TAC "fQ"))))) THEN
  (* al f on the upper chart *)
  ASM_INSTANCES_TAC ["mint",SPEC `f:B`] [] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:B) IN ring_carrier l /\ (r:B->C) z IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (l,l') (al:B->D) /\
    ring_monomorphism (fb,fb') (ph:C->E)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(al:B->D) f IN ring_carrier l' /\ ~(al f = ring_0 l') /\
    ~((ph:C->E) ((r:B->C) z) = ring_0 fb')`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `al:B->D`; `f:B`]
      RING_MONOMORPHISM_EQ_0) THEN
    MP_TAC(ISPECL [`fb:C ring`; `fb':E ring`; `ph:C->E`; `(r:B->C) z`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  (* the divisor of al f *)
  USE_THEN "pdp" (MP_TAC o SPEC `(al:B->D) f` o
    REWRITE_RULE[curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dv:(D->bool)frag` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dvo") (K ALL_TAC)))) THEN
  (* on the fibre of a place y' over y the two divisors agree *)
  SUBGOAL_THEN
   `!y' Q. {c | c IN ring_carrier fb /\ (ph:C->E) c IN y'} = y /\
           Q IN dom' /\ (pm':(D->bool)->(E->bool)) Q = y'
           ==> dest_frag (dp:(D->bool)frag) Q = dest_frag dv Q`
  (LABEL_TAC "agree") THENL
   [MAP_EVERY X_GEN_TAC [`y':E->bool`; `Q:D->bool`] THEN STRIP_TAC THEN
    ASM_INSTANCES_TAC ["mpl",SPEC `Q:D->bool`] [] THEN
    ABBREV_TAC `QQ = {x | x IN ring_carrier l /\ (al:B->D) x IN Q}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `curve_place (k,l') (h':A->D) Q /\ curve_place (k,l) (h:A->B) QQ`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "dvo" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "dpv" (fun th -> ASM_REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`;
                   `QQ:B->bool`; `Q:D->bool`; `f:B`] CURVE_ORD_RESTRICT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "QQ" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    ASM_CASES_TAC `QQ:B->bool = P` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "fQ" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the values of the pull back of y *)
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `fb':E ring`; `I:C->C`; `ph:C->E`; `frag_of (y:C->bool)`]
    CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[DEST_FRAG_OF] THEN
  DISCH_THEN(LABEL_TAC "rpv" o CONJUNCT2) THEN
  REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN X_GEN_TAC `y':E->bool` THEN
  USE_THEN "rpv" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[DEST_FRAG_CURVE_CHART_REDUCTION] THEN
  ASM_CASES_TAC
   `curve_place (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
                (y':E->bool) /\
    {c | c IN ring_carrier fb /\ (ph:C->E) c IN y'} = y`
  THENL
   [ALL_TAC;
    (* y' not over y: the fibre of y' holds no place of the pull back *)
    SUBGOAL_THEN
     `{Q | Q IN frag_support (dp:(D->bool)frag) /\ Q IN dom' /\
           (pm':(D->bool)->(E->bool)) Q = y'} = {}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM; frag_support] THEN
      X_GEN_TAC `Q:D->bool` THEN
      USE_THEN "dpv" (fun th -> REWRITE_TAC[th]) THEN
      ASM_CASES_TAC `curve_place (k,l') (h':A->D) Q` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `{x | x IN ring_carrier l /\ (al:B->D) x IN Q} = P` THEN
      ASM_REWRITE_TAC[INT_MUL_RZERO] THEN
      REWRITE_TAC[TAUT `~(a /\ b /\ c) <=> a ==> b ==> c ==> F`] THEN
      DISCH_THEN(K ALL_TAC) THEN REPEAT DISCH_TAC THEN
      UNDISCH_TAC
       `~(curve_place (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
                      (y':E->bool) /\
          {c | c IN ring_carrier fb /\ (ph:C->E) c IN y'} = y)` THEN
      ASM_INSTANCES_TAC
       ["mpl",SPEC `Q:D->bool`; "pmplp",SPEC `Q:D->bool`] [] THEN
      MESON_TAC[];
      REWRITE_TAC[ISUM_CLAUSES] THEN
      UNDISCH_TAC
       `~(curve_place (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
                      (y':E->bool) /\
          {c | c IN ring_carrier fb /\ (ph:C->E) c IN y'} = y)` THEN
      ASM_CASES_TAC
       `curve_place (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
                    (y':E->bool)` THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[INT_MUL_RZERO]]] THEN
  (* y' over y *)
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "over")) THEN
  ASM_REWRITE_TAC[INT_MUL_RID] THEN
  SUBGOAL_THEN `~((y':E->bool) IN nodes')` ASSUME_TAC THENL
   [DISCH_TAC THEN ASM_INSTANCES_TAC ["nod",SPEC `y':E->bool`] [];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `h':A->D`; `v:A->bool`;
                 `fb':E ring`; `s':A->E`; `w':D->bool`; `r':D->E`;
                 `dom':(D->bool)->bool`; `nodes':(E->bool)->bool`;
                 `pm':(D->bool)->(E->bool)`; `dv:(D->bool)frag`;
                 `(al:B->D) f`; `y':E->bool`]
    COMPONENT_CHART_REDUCTION_ORD_RESIDUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:D->bool` THEN DISCH_TAC THEN
    USE_THEN "dvo" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[DEST_FRAG_CURVE_CHART_REDUCTION] THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `fb':E ring`; `I:C->C`; `ph:C->E`; `y:C->bool`;
                 `y':E->bool`; `(r:B->C) z`] CURVE_ORD_RESTRICT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "over" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[INT_MUL_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "dpv" (K ALL_TAC) THEN
  MATCH_MP_TAC(MESON[ISUM_EQ]
   `s = t /\ (!x. x IN t ==> f1 x = f2 x)
    ==> isum s f1 = isum t (f2:N->int)`)
  THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; frag_support] THEN
    X_GEN_TAC `Q:D->bool` THEN
    ASM_CASES_TAC `(Q:D->bool) IN dom'` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(pm':(D->bool)->(E->bool)) Q = y'` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_INSTANCES_TAC ["agree",SPECL [`y':E->bool`; `Q:D->bool`]] [] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    X_GEN_TAC `Q:D->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "agree" MATCH_MP_TAC THEN EXISTS_TAC `y':E->bool` THEN
    ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* The reduction of a pull back, for every divisor of the lower field.       *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_MORPHISM_PULLBACK = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm
    (l':D ring) h' (fb':E ring) s' w' r' dom' nodes' pm' al ph.
        field_extension (k,l) h /\ valuation_subring k v /\
        curve_has_principal_divisors (k,l) h /\
        (!Q. curve_place (k,l) h Q ==> curve_place_degree (k,l) h Q = 1) /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        component_chart_discs (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        finite_extension (l,l') al /\ finite_extension (fb,fb') ph /\
        curve_place (k,l') (al o h) = curve_place (k,l') h' /\
        curve_place (subfield_generated fb (IMAGE s v),fb') (ph o I) =
        curve_place (subfield_generated fb' (IMAGE s' v),fb') I /\
        curve_has_principal_divisors (k,l') h' /\
        component_chart (k,l') h' v (fb',s') (w',r') (dom',nodes',pm') /\
        component_chart_morphism (l,fb) (w,r) (dom,pm) (w',r') (dom',pm')
          (al,ph) /\
        (!y. y IN nodes'
             ==> {c | c IN ring_carrier fb /\ ph c IN y} IN nodes)
        ==> !d. d IN group_carrier
                      (free_abelian_group {P | curve_place (k,l) h P})
                ==> curve_chart_reduction (dom',pm')
                      (curve_divisor_pullback (k,l,l') h al d) =
                    curve_divisor_pullback
                      (subfield_generated fb (IMAGE s v),fb,fb') I ph
                      (curve_chart_reduction (dom,pm) d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`]
    CURVE_DIVISOR_PULLBACK_LINEAR) THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `fb':E ring`; `I:C->C`; `ph:C->E`]
    CURVE_DIVISOR_PULLBACK_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[CURVE_CHART_REDUCTION_0; CURVE_CHART_REDUCTION_SUB] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `l':D ring`; `h':A->D`; `fb':E ring`;
    `s':A->E`; `w':D->bool`; `r':D->E`; `dom':(D->bool)->bool`;
    `nodes':(E->bool)->bool`; `pm':(D->bool)->(E->bool)`; `al:B->D`;
    `ph:C->E`; `P:B->bool`] COMPONENT_CHART_MORPHISM_PULLBACK_PLACE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of the push forward of a place of the upper domain (the     *)
(* places have degree 1: the push forward of a place is its restriction).    *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_MORPHISM_PUSHFORWARD_PLACE = prove
 (`!k l (h:A->B) (v:A->bool) (fb:C ring) s w r dom pm
    (l':D ring) (fb':E ring) w' r' dom' pm' be ps P.
        field_extension (k,l) h /\ algebraic_extension (l,l') be /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        algebraic_extension (fb,fb') ps /\
        curve_place (k,l') (be o h) P /\
        curve_place_degree (k,l') (be o h) P = 1 /\
        curve_place (subfield_generated fb (IMAGE s v),fb') (ps o I)
                    (pm' P) /\
        curve_place_degree (subfield_generated fb (IMAGE s v),fb') (ps o I)
                           (pm' P) = 1 /\
        component_chart_morphism (l,fb) (w,r) (dom,pm) (w',r') (dom',pm')
          (be,ps) /\
        P IN dom'
        ==> curve_chart_reduction (dom,pm)
              (curve_divisor_pushforward (l,l') be (frag_of P)) =
            curve_divisor_pushforward (fb,fb') ps
              (curve_chart_reduction (dom',pm') (frag_of P))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[component_chart_morphism] THEN
  INTRO_TAC "fe ae feb aeb pl deg plb degb (mint mpl) pin" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `be:B->D`;
                 `P:D->bool`] CURVE_DIVISOR_PUSHFORWARD_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `fb':E ring`; `I:C->C`; `ps:C->E`;
                 `(pm':(D->bool)->(E->bool)) P`]
    CURVE_DIVISOR_PUSHFORWARD_RATIONAL) THEN
  ASM_REWRITE_TAC[CURVE_CHART_REDUCTION_OF] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_INSTANCES_TAC ["mpl",SPEC `P:D->bool`] [] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;


(* ========================================================================= *)
(* TWO CHARTS: A MORPHISM OF COVERINGS.                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The facts of a morphism of coverings that the proofs below use: the       *)
(* places of the upper field over k through al are its places; the residue   *)
(* maps act on the constants as tg does, and the places of the upper residue *)
(* curve are its places over the lower constants; the nodes of the upper     *)
(* charts restrict to nodes.                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_MORPHISM_FACTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe al tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg)
     ==> field_extension (k,l) h /\ finite_extension (l,l') al /\
         field_extension (l,l') al /\ algebraic_extension (l,l') al /\
         curve_place (k,l') (al o h) = curve_place (k,l') h' /\
         curve_place_degree (k,l') (al o h) = curve_place_degree (k,l') h' /\
         curve_divisor_degree (k,l') (al o h) =
         curve_divisor_degree (k,l') h' /\
         curve_principal_divisors (k,l') (al o h) =
         curve_principal_divisors (k,l') h' /\
         (!a. a IN v ==> ph1(s a) = s'(tg a)) /\
         (!a. a IN v ==> ph2(s a) = s'(tg a)) /\
         finite_extension (fb,fb') ph1 /\ finite_extension (fb,fb') ph2 /\
         curve_place
          (subfield_generated fb (IMAGE s v),fb') (ph1 o I) =
         curve_place
          (subfield_generated fb' (IMAGE s' v),fb') I /\
         curve_place_degree
          (subfield_generated fb (IMAGE s v),fb') (ph1 o I) =
         curve_place_degree
          (subfield_generated fb' (IMAGE s' v),fb') I /\
         curve_divisor_degree
          (subfield_generated fb (IMAGE s v),fb') (ph1 o I) =
         curve_divisor_degree
          (subfield_generated fb' (IMAGE s' v),fb') I /\
         curve_principal_divisors
          (subfield_generated fb (IMAGE s v),fb') (ph1 o I) =
         curve_principal_divisors
          (subfield_generated fb' (IMAGE s' v),fb') I /\
         curve_place
          (subfield_generated fb (IMAGE s v),fb') (ph2 o I) =
         curve_place
          (subfield_generated fb' (IMAGE s' v),fb') I /\
         curve_place_degree
          (subfield_generated fb (IMAGE s v),fb') (ph2 o I) =
         curve_place_degree
          (subfield_generated fb' (IMAGE s' v),fb') I /\
         curve_divisor_degree
          (subfield_generated fb (IMAGE s v),fb') (ph2 o I) =
         curve_divisor_degree
          (subfield_generated fb' (IMAGE s' v),fb') I /\
         curve_principal_divisors
          (subfield_generated fb (IMAGE s v),fb') (ph2 o I) =
         curve_principal_divisors
          (subfield_generated fb' (IMAGE s' v),fb') I /\
         (!y. y IN nodes1'
              ==> {c | c IN ring_carrier fb /\ ph1 c IN y} IN nodes1) /\
         (!y. y IN nodes2'
              ==> {c | c IN ring_carrier fb /\ ph2 c IN y} IN nodes2)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  USE_THEN "mor" (STRIP_ASSUME_TAC o MATCH_MP CURVE_COVER_MORPHISM_BASE) THEN
  USE_THEN "mor" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_COVER_MORPHISM_CHARTS) THEN
  (* tg maps the unit ball onto itself and the base field onto itself *)
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `tg:A->A`]
    ABSOLUTE_VALUE_AUTOMORPHISM_UNIT_BALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (tg:A->A) (ring_carrier k) = ring_carrier k`
  (LABEL_TAC "tgk") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM o
      GEN_REWRITE_RULE I [ring_automorphism]) THEN
    SIMP_TAC[ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((al:B->D) o (h:A->B)) (ring_carrier k) =
    IMAGE (h':A->D) (ring_carrier k)`
  ASSUME_TAC THENL
   [REMOVE_THEN "tgk" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x. x IN s ==> (f1:M->N) x = f2 x) ==> IMAGE f1 s = IMAGE f2 s`) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `l':D ring`;
                 `(al:B->D) o (h:A->B)`; `h':A->D`]
    CURVE_PLACE_CONG_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the constants and the places of the upper residue curve *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `l':D ring`; `h':A->D`; `fb':E ring`;
    `s':A->E`; `w1':D->bool`; `r1':D->E`; `dom1':(D->bool)->bool`;
    `pm1':(D->bool)->(E->bool)`; `al:B->D`; `ph1:C->E`; `tg:A->A`]
   COMPONENT_CHART_MORPHISM_CONSTANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `l':D ring`; `h':A->D`; `fb':E ring`;
    `s':A->E`; `w2':D->bool`; `r2':D->E`; `dom2':(D->bool)->bool`;
    `pm2':(D->bool)->(E->bool)`; `al:B->D`; `ph2:C->E`; `tg:A->A`]
   COMPONENT_CHART_MORPHISM_CONSTANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`fb:C ring`; `fb':E ring`; `s:A->C`; `s':A->E`;
                 `v:A->bool`; `ph1:C->E`; `tg:A->A`]
    COMPONENT_CHART_MORPHISM_RESIDUE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`fb:C ring`; `fb':E ring`; `s:A->C`; `s':A->E`;
                 `v:A->bool`; `ph2:C->E`; `tg:A->A`]
    COMPONENT_CHART_MORPHISM_RESIDUE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; FINITE_IMP_ALGEBRAIC_EXTENSION]
  THEN
  (* the nodes *)
  USE_THEN "cov" (LABEL_TAC "nin" o last o CONJUNCTS o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  USE_THEN "covp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    LABEL_TAC "n1p" (el 1 ths) THEN LABEL_TAC "n2p" (el 2 ths)) THEN
  USE_THEN "mor" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS th) in
    LABEL_TAC "pem" (el 0 ths) THEN LABEL_TAC "pex" (el 2 ths)) THEN
  CONJ_TAC THEN X_GEN_TAC `y:E->bool` THEN DISCH_TAC THENL
   [ASM_INSTANCES_TAC ["n1p",SPEC `y:E->bool`] [];
    ASM_INSTANCES_TAC ["n2p",SPEC `y:E->bool`] []] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (SUBST1_TAC o SYM))) THEN
  ASM_INSTANCES_TAC ["pex",SPEC `e:num`] [] THENL
   [DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1);
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
  ASM_INSTANCES_TAC
   ["nin",SPEC `(pe:num->num) e`; "pem",SPEC `e:num`] [] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The restriction of a place of the upper field is a place of the lower     *)
(* field, and it lies in a chart domain exactly when the place lies in the   *)
(* chart domain of the same number: both coverings are full.                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_MORPHISM_DOMAINS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe al tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg)
     ==> !P. curve_place (k,l') h' P
             ==> curve_place (k,l) h
                   {x | x IN ring_carrier l /\ al x IN P} /\
                 ({x | x IN ring_carrier l /\ al x IN P} IN dom1 <=>
                  P IN dom1') /\
                 ({x | x IN ring_carrier l /\ al x IN P} IN dom2 <=>
                  P IN dom2')`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  X_GEN_TAC `P:D->bool` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL CURVE_COVER_MORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) {x | x IN ring_carrier l /\ (al:B->D) x IN P}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':D ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Q = {x | x IN ring_carrier l /\ (al:B->D) x IN P}` THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "covp" (MP_TAC o SPEC `P:D->bool` o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  USE_THEN "cov" (MP_TAC o SPEC `Q:B->bool` o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  USE_THEN "mor" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_COVER_MORPHISM_CHARTS th) in
    MP_TAC(SPEC `P:D->bool`
      (CONJUNCT2(REWRITE_RULE[component_chart_morphism] c1))) THEN
    MP_TAC(SPEC `P:D->bool`
      (CONJUNCT2(REWRITE_RULE[component_chart_morphism] c2)))) THEN
  USE_THEN "mor" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS th) in
    MP_TAC(GEN `e:num` (SPECL [`e:num`; `P:D->bool`] (el 1 ths))) THEN
    MP_TAC(el 0 ths)) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* THE PULL BACK. The two reductions of the pull back of a divisor are the   *)
(* pull backs, along the two residue maps, of its reductions.                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_PULLBACK_REDUCTION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe al tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg)
     ==> !d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P})
             ==> curve_chart_reduction (dom1',pm1')
                   (curve_divisor_pullback (k,l,l') h al d) =
                 curve_divisor_pullback
                   (subfield_generated fb (IMAGE s v),fb,fb') I ph1
                   (curve_chart_reduction (dom1,pm1) d) /\
                 curve_chart_reduction (dom2',pm2')
                   (curve_divisor_pullback (k,l,l') h al d) =
                 curve_divisor_pullback
                   (subfield_generated fb (IMAGE s v),fb,fb') I ph2
                   (curve_chart_reduction (dom2,pm2) d)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  MP_TAC(SPEC_ALL CURVE_COVER_MORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISCS) THEN
  USE_THEN "mor" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_COVER_MORPHISM_CHARTS) THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
      `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `l':D ring`;
      `h':A->D`; `fb':E ring`; `s':A->E`; `w1':D->bool`; `r1':D->E`;
      `dom1':(D->bool)->bool`; `nodes1':(E->bool)->bool`;
      `pm1':(D->bool)->(E->bool)`; `al:B->D`; `ph1:C->E`]
     COMPONENT_CHART_MORPHISM_PULLBACK);
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
      `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`; `l':D ring`;
      `h':A->D`; `fb':E ring`; `s':A->E`; `w2':D->bool`; `r2':D->E`;
      `dom2':(D->bool)->bool`; `nodes2':(E->bool)->bool`;
      `pm2':(D->bool)->(E->bool)`; `al:B->D`; `ph2:C->E`]
     COMPONENT_CHART_MORPHISM_PULLBACK)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pull back of a divisor on the two chart domains lies on the two       *)
(* chart domains.                                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_PULLBACK_GOOD_DIVISOR = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe al tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg)
     ==> !d. curve_cover_good_divisor (dom1,dom2) d
             ==> curve_cover_good_divisor (dom1',dom2')
                   (curve_divisor_pullback (k,l,l') h al d)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  MP_TAC(SPEC_ALL CURVE_COVER_MORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CURVE_COVER_MORPHISM_DOMAINS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "doms") THEN
  X_GEN_TAC `d:(B->bool)frag` THEN
  REWRITE_TAC[curve_cover_good_divisor] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`;
                 `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:N. x IN t ==> x IN u) ==> s SUBSET t ==> s SUBSET u`) THEN
  X_GEN_TAC `P:D->bool` THEN REWRITE_TAC[IN_ELIM_THM; IN_UNION] THEN
  STRIP_TAC THEN
  ASM_INSTANCES_TAC ["doms",SPEC `P:D->bool`] [] THEN
  UNDISCH_TAC `frag_support (d:(B->bool)frag) SUBSET dom1 UNION dom2` THEN
  REWRITE_TAC[SUBSET; IN_UNION] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{x | x IN ring_carrier l /\ (al:B->D) x IN P}`) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The degree of the reduction of a divisor on a chart is the degree of its  *)
(* part on the domain of the chart.                                          *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_REDUCTION_DEGREE_PART = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm (d:(B->bool)frag).
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
             ==> curve_place_degree
                  (subfield_generated fb (IMAGE s v),fb) I y = 1) /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P})
        ==> curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
              (curve_chart_reduction (dom,pm) d) =
            curve_divisor_degree (k,l) h
              (frag_extend (\P. if P IN dom then frag_of P else frag_0) d)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPONENT_CHART_IMP) THEN
  REWRITE_TAC[curve_chart_reduction; o_DEF] THEN
  MATCH_MP_TAC CURVE_DIVISOR_DEGREE_LIFT THEN
  ASM_SIMP_TAC[FRAG_EXTEND_FILTER_IN_FREE_ABELIAN_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The part on an upper chart domain of a pull back is the pull back of the  *)
(* part on the lower chart domain.                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_PULLBACK_PART = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe al tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg)
     ==> !d. frag_extend (\P. if P IN dom1' then frag_of P else frag_0)
               (curve_divisor_pullback (k,l,l') h al d) =
             curve_divisor_pullback (k,l,l') h al
               (frag_extend (\P. if P IN dom1 then frag_of P else frag_0)
                            d) /\
             frag_extend (\P. if P IN dom2' then frag_of P else frag_0)
               (curve_divisor_pullback (k,l,l') h al d) =
             curve_divisor_pullback (k,l,l') h al
               (frag_extend (\P. if P IN dom2 then frag_of P else frag_0)
                            d)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  MP_TAC(SPEC_ALL CURVE_COVER_MORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CURVE_COVER_MORPHISM_DOMAINS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "doms") THEN
  X_GEN_TAC `d:(B->bool)frag` THEN
  REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_EXTEND_FILTER] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`]
    CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[DEST_FRAG_EXTEND_FILTER] THEN
  CONJ_TAC THEN X_GEN_TAC `P:D->bool` THEN
  ASM_CASES_TAC `curve_place (k,l') (h':A->D) P` THEN
  ASM_REWRITE_TAC[COND_ID] THEN
  ASM_INSTANCES_TAC ["doms",SPEC `P:D->bool`] [] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The degree of the reduction of a pull back on a chart: the degree of the  *)
(* extension times the degree of the reduction (through the parts on the     *)
(* chart domains and the fundamental identity of al).                        *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_PULLBACK_REDUCTION_DEGREE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm
    (l':D ring) h' (fb':E ring) s' w' r' dom' nodes' pm' al d.
        field_extension (k,l) h /\ finite_extension (l,l') al /\
        curve_fundamental_identity (k,l,l') h al /\
        curve_place (k,l') (al o h) = curve_place (k,l') h' /\
        curve_divisor_degree (k,l') (al o h) =
        curve_divisor_degree (k,l') h' /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
             ==> curve_place_degree
                  (subfield_generated fb (IMAGE s v),fb) I y = 1) /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        component_chart (k,l') h' v (fb',s') (w',r') (dom',nodes',pm') /\
        (!y. curve_place (subfield_generated fb' (IMAGE s' v),fb') I y
             ==> curve_place_degree
                  (subfield_generated fb' (IMAGE s' v),fb') I y = 1) /\
        (!P. curve_place (k,l') h' P
             ==> curve_place_degree (k,l') h' P = 1) /\
        d IN group_carrier
              (free_abelian_group {P | curve_place (k,l) h P}) /\
        frag_extend (\P. if P IN dom' then frag_of P else frag_0)
          (curve_divisor_pullback (k,l,l') h al d) =
        curve_divisor_pullback (k,l,l') h al
          (frag_extend (\P. if P IN dom then frag_of P else frag_0) d)
        ==> curve_divisor_degree
              (subfield_generated fb' (IMAGE s' v),fb') I
              (curve_chart_reduction (dom',pm')
                (curve_divisor_pullback (k,l,l') h al d)) =
            &(extension_degree (l,l') al) *
            curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
              (curve_chart_reduction (dom,pm) d)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe fal fi pl dg ch d1 d2 chp d1p d2p dd part" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`;
                 `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l':D ring`; `h':A->D`; `v:A->bool`; `fb':E ring`;
    `s':A->E`; `w':D->bool`; `r':D->E`; `dom':(D->bool)->bool`;
    `nodes':(E->bool)->bool`; `pm':(D->bool)->(E->bool)`;
    `curve_divisor_pullback (k,l,l') (h:A->B) (al:B->D) d`]
   COMPONENT_CHART_REDUCTION_DEGREE_PART) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
    `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`;
    `d:(B->bool)frag`] COMPONENT_CHART_REDUCTION_DEGREE_PART) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`;
    `frag_extend (\P:B->bool. if P IN dom then frag_of P else frag_0)
                 d`] CURVE_DIVISOR_DEGREE_PULLBACK) THEN
  ANTS_TAC THENL
   [USE_THEN "fi" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] th]) THEN
    ASM_SIMP_TAC[FRAG_EXTEND_FILTER_IN_FREE_ABELIAN_GROUP];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pull back of an admissible divisor is admissible.                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_PULLBACK_ADMISSIBLE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe al tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg) /\
     curve_fundamental_identity (k,l,l') h al
     ==> !d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d
             ==> curve_cover_admissible v (fb',s') (dom1',pm1') (dom2',pm2')
                   (curve_divisor_pullback (k,l,l') h al d)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor fi" THEN
  MP_TAC(SPEC_ALL CURVE_COVER_MORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  X_GEN_TAC `d:(B->bool)frag` THEN REWRITE_TAC[curve_cover_admissible] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(d:(B->bool)frag) IN
    group_carrier (free_abelian_group {P | curve_place (k,l) (h:A->B) P})`
  ASSUME_TAC THENL
   [USE_THEN "cov" (fun th -> MATCH_MP_TAC
     (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL CURVE_COVER_PULLBACK_GOOD_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL CURVE_COVER_PULLBACK_PART) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o SPEC `d:(B->bool)frag`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
      `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `l':D ring`;
      `h':A->D`; `fb':E ring`; `s':A->E`; `w1':D->bool`; `r1':D->E`;
      `dom1':(D->bool)->bool`; `nodes1':(E->bool)->bool`;
      `pm1':(D->bool)->(E->bool)`; `al:B->D`; `d:(B->bool)frag`]
     COMPONENT_CHART_PULLBACK_REDUCTION_DEGREE);
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
      `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`; `l':D ring`;
      `h':A->D`; `fb':E ring`; `s':A->E`; `w2':D->bool`; `r2':D->E`;
      `dom2':(D->bool)->bool`; `nodes2':(E->bool)->bool`;
      `pm2':(D->bool)->(E->bool)`; `al:B->D`; `d:(B->bool)frag`]
     COMPONENT_CHART_PULLBACK_REDUCTION_DEGREE)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_MUL_RZERO]);;


(* ------------------------------------------------------------------------- *)
(* THE PUSH FORWARD. The two reductions of the push forward of a divisor of  *)
(* the upper field are the push forwards, along the two residue maps, of     *)
(* its reductions.                                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_PUSHFORWARD_REDUCTION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe al tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg)
     ==> !d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l') h' P})
             ==> curve_chart_reduction (dom1,pm1)
                   (curve_divisor_pushforward (l,l') al d) =
                 curve_divisor_pushforward (fb,fb') ph1
                   (curve_chart_reduction (dom1',pm1') d) /\
                 curve_chart_reduction (dom2,pm2)
                   (curve_divisor_pushforward (l,l') al d) =
                 curve_divisor_pushforward (fb,fb') ph2
                   (curve_chart_reduction (dom2',pm2') d)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  MP_TAC(SPEC_ALL CURVE_COVER_MORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CURVE_COVER_MORPHISM_DOMAINS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "doms") THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "covp" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    ASSUME_TAC(el 4 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    ASSUME_TAC(el 4 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2)))) THEN
  USE_THEN "mor" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_COVER_MORPHISM_CHARTS) THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_LINEAR; CURVE_CHART_REDUCTION_0;
              CURVE_CHART_REDUCTION_SUB] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `P:D->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_INSTANCES_TAC ["doms",SPEC `P:D->bool`] [] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_divisor_pushforward (l,l') (al:B->D) (frag_of P) =
    frag_of {x | x IN ring_carrier l /\ al x IN P}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_PUSHFORWARD_RATIONAL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `(P:D->bool) IN dom1'` THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
        `pm1:(B->bool)->(C->bool)`; `l':D ring`; `fb':E ring`;
        `w1':D->bool`; `r1':D->E`; `dom1':(D->bool)->bool`;
        `pm1':(D->bool)->(E->bool)`; `al:B->D`; `ph1:C->E`; `P:D->bool`]
       COMPONENT_CHART_MORPHISM_PUSHFORWARD_PLACE) THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
      ASM_REWRITE_TAC[CURVE_CHART_REDUCTION_OF;
                      CURVE_DIVISOR_PUSHFORWARD_LINEAR]];
    ASM_CASES_TAC `(P:D->bool) IN dom2'` THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
        `pm2:(B->bool)->(C->bool)`; `l':D ring`; `fb':E ring`;
        `w2':D->bool`; `r2':D->E`; `dom2':(D->bool)->bool`;
        `pm2':(D->bool)->(E->bool)`; `al:B->D`; `ph2:C->E`; `P:D->bool`]
       COMPONENT_CHART_MORPHISM_PUSHFORWARD_PLACE) THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
      ASM_REWRITE_TAC[CURVE_CHART_REDUCTION_OF;
                      CURVE_DIVISOR_PUSHFORWARD_LINEAR]]]);;

(* ------------------------------------------------------------------------- *)
(* The push forward of an admissible divisor is admissible.                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_PUSHFORWARD_ADMISSIBLE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe al tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg)
     ==> !d. curve_cover_admissible v (fb',s') (dom1',pm1') (dom2',pm2') d
             ==> curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
                   (curve_divisor_pushforward (l,l') al d)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  MP_TAC(SPEC_ALL CURVE_COVER_MORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CURVE_COVER_MORPHISM_DOMAINS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "doms") THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  X_GEN_TAC `d:(D->bool)frag` THEN REWRITE_TAC[curve_cover_admissible] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(d:(D->bool)frag) IN
    group_carrier (free_abelian_group {P | curve_place (k,l') (h':A->D) P})`
  ASSUME_TAC THENL
   [USE_THEN "covp" (fun th -> MATCH_MP_TAC
     (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL CURVE_COVER_PUSHFORWARD_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(D->bool)frag`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l':D ring`; `h':A->D`; `v:A->bool`; `fb':E ring`;
    `s':A->E`; `w1':D->bool`; `r1':D->E`; `dom1':(D->bool)->bool`;
    `nodes1':(E->bool)->bool`; `pm1':(D->bool)->(E->bool)`;
    `d:(D->bool)frag`] COMPONENT_CHART_REDUCTION_IN_DIVISORS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l':D ring`; `h':A->D`; `v:A->bool`; `fb':E ring`;
    `s':A->E`; `w2':D->bool`; `r2':D->E`; `dom2':(D->bool)->bool`;
    `nodes2':(E->bool)->bool`; `pm2':(D->bool)->(E->bool)`;
    `d:(D->bool)frag`] COMPONENT_CHART_REDUCTION_IN_DIVISORS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `curve_cover_good_divisor ((dom1':(D->bool)->bool),dom2') d` THEN
    REWRITE_TAC[curve_cover_good_divisor] THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `IMAGE (\w. {x | x IN ring_carrier l /\ (al:B->D) x IN w})
            (frag_support (d:(D->bool)frag))` THEN
    REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_SUPPORT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNION] THEN
    X_GEN_TAC `P:D->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(P:D->bool) IN dom1' \/ P IN dom2'` MP_TAC THENL
     [UNDISCH_TAC
       `frag_support (d:(D->bool)frag) SUBSET dom1' UNION dom2'` THEN
      REWRITE_TAC[SUBSET; IN_UNION] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "covp" (MP_TAC o
      MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISJOINT) THEN
    USE_THEN "doms" (MP_TAC o SPEC `P:D->bool`) THEN SMT_TAC[];
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
      `fb':E ring`; `I:C->C`; `ph1:C->E`;
      `curve_chart_reduction
        ((dom1':(D->bool)->bool),(pm1':(D->bool)->(E->bool))) d`]
     CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
      `fb':E ring`; `I:C->C`; `ph2:C->E`;
      `curve_chart_reduction
        ((dom2':(D->bool)->bool),(pm2':(D->bool)->(E->bool))) d`]
     CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]]);;

(* ========================================================================= *)
(* A CORRESPONDENCE: PULL BACK ALONG al, PUSH FORWARD ALONG be.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* On admissible divisors: the image is admissible and its two reductions    *)
(* are the images of the two reductions under the correspondences of the     *)
(* residue curve.                                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CORRESPONDENCE_ADMISSIBLE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe ps1 ps2 pf al be tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg) /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ps1,ps2,pf) (be,tg) /\
     curve_fundamental_identity (k,l,l') h al
     ==> !d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d
             ==> curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
                   (curve_divisor_pushforward (l,l') be
                     (curve_divisor_pullback (k,l,l') h al d)) /\
                 curve_chart_reduction (dom1,pm1)
                   (curve_divisor_pushforward (l,l') be
                     (curve_divisor_pullback (k,l,l') h al d)) =
                 curve_divisor_pushforward (fb,fb') ps1
                   (curve_divisor_pullback
                     (subfield_generated fb (IMAGE s v),fb,fb') I ph1
                     (curve_chart_reduction (dom1,pm1) d)) /\
                 curve_chart_reduction (dom2,pm2)
                   (curve_divisor_pushforward (l,l') be
                     (curve_divisor_pullback (k,l,l') h al d)) =
                 curve_divisor_pushforward (fb,fb') ps2
                   (curve_divisor_pullback
                     (subfield_generated fb (IMAGE s v),fb,fb') I ph2
                     (curve_chart_reduction (dom2,pm2) d))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mora morb fi" THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [curve_cover_admissible]) THEN
  MP_TAC(SPEC_ALL CURVE_COVER_PULLBACK_ADMISSIBLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [curve_cover_admissible]) THEN
  MP_TAC(INST [`ps1:C->E`,`ph1:C->E`; `ps2:C->E`,`ph2:C->E`;
               `pf:num->num`,`pe:num->num`; `be:B->D`,`al:B->D`]
    (SPEC_ALL CURVE_COVER_PUSHFORWARD_ADMISSIBLE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `curve_divisor_pullback (k,l,l') (h:A->B) (al:B->D) d`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(d:(B->bool)frag) IN
    group_carrier (free_abelian_group {P | curve_place (k,l) (h:A->B) P}) /\
    curve_divisor_pullback (k,l,l') (h:A->B) (al:B->D) d IN
    group_carrier (free_abelian_group {P | curve_place (k,l') (h':A->D) P})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "cov" (fun th -> MATCH_MP_TAC
       (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th));
      USE_THEN "covp" (fun th -> MATCH_MP_TAC
       (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th))] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL CURVE_COVER_PULLBACK_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  MP_TAC(INST [`ps1:C->E`,`ph1:C->E`; `ps2:C->E`,`ph2:C->E`;
               `pf:num->num`,`pe:num->num`; `be:B->D`,`al:B->D`]
    (SPEC_ALL CURVE_COVER_PUSHFORWARD_REDUCTION)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `curve_divisor_pullback (k,l,l') (h:A->B) (al:B->D) d`) THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* ON CLASSES. The correspondence sends the class x of Pic0 to the class of  *)
(* the image of one of its divisors (CURVE_PIC0_CORRESPONDENCE of FLT/       *)
(* curvepushpull.ml). For an admissible divisor d the image of the class of  *)
(* d is the class of the image of d, an admissible divisor.                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CORRESPONDENCE_CLASS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe ps1 ps2 pf al be tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_correspondence (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (ps1,ps2,pf) (al,be,tg)
     ==> !d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d
             ==> curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
                   (curve_divisor_pushforward (l,l') be
                     (curve_divisor_pullback (k,l,l') h al d)) /\
                 right_coset
                  (free_abelian_group {P | curve_place (k,l) h P})
                  (curve_principal_divisors (k,l) h INTER
                   {c | curve_divisor_degree (k,l) h c = &0})
                  (curve_divisor_pushforward (l,l') be
                    (curve_divisor_pullback (k,l,l') h al
                      (@d'. d' IN
                            right_coset
                             (free_abelian_group {P | curve_place (k,l) h P})
                             (curve_principal_divisors (k,l) h INTER
                              {c | curve_divisor_degree (k,l) h c = &0}) d))) =
                 right_coset
                  (free_abelian_group {P | curve_place (k,l) h P})
                  (curve_principal_divisors (k,l) h INTER
                   {c | curve_divisor_degree (k,l) h c = &0})
                  (curve_divisor_pushforward (l,l') be
                    (curve_divisor_pullback (k,l,l') h al d))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp corr" THEN
  USE_THEN "corr" (fun th ->
    let a,b = CONJ_PAIR(MATCH_MP CURVE_COVER_CORRESPONDENCE_MORPHISMS th) in
    LABEL_TAC "mora" a THEN LABEL_TAC "morb" b) THEN
  USE_THEN "corr" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_COVER_CORRESPONDENCE_INPUTS) THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL CURVE_COVER_CORRESPONDENCE_ADMISSIBLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mora" (fun ma -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_MORPHISM_FACTS (CONJ c (CONJ cp ma)))) THEN
    USE_THEN "morb" (fun mb -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_MORPHISM_FACTS (CONJ c (CONJ cp mb)))))) THEN
  USE_THEN "mora" (fun th -> ASSUME_TAC
    (el 2 (CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_BASE th)))) THEN
  USE_THEN "morb" (fun th -> ASSUME_TAC
    (el 2 (CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_BASE th)))) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k ==> (be:B->D) ((h:A->B) c) = al (h c)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "cov" (fun th -> MP_TAC(SPEC `d:(B->bool)frag`
    (MATCH_MP CURVE_COVER_ADMISSIBLE_CLASS th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`;
                 `be:B->D`] CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL
   [USE_THEN "corr" (fun th ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_CORRESPONDENCE_INPUTS th) in
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] (el 0 ths);
                  REWRITE_RULE[curve_pushforward_principal] (el 1 ths)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The correspondence keeps the good classes.                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CORRESPONDENCE_GOOD_CLASS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe ps1 ps2 pf al be tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_correspondence (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (ps1,ps2,pf) (al,be,tg)
     ==> !x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x
             ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                  (right_coset
                    (free_abelian_group {P | curve_place (k,l) h P})
                    (curve_principal_divisors (k,l) h INTER
                     {c | curve_divisor_degree (k,l) h c = &0})
                    (curve_divisor_pushforward (l,l') be
                      (curve_divisor_pullback (k,l,l') h al
                        (@d. d IN x))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp corr" THEN
  MP_TAC(SPEC_ALL CURVE_COVER_CORRESPONDENCE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cls") THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN
  GEN_REWRITE_TAC LAND_CONV [curve_cover_good_class] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_INSTANCES_TAC ["cls",SPEC `d:(B->bool)frag`] [] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MATCH_MP_TAC CURVE_COVER_GOOD_CLASS_ADMISSIBLE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE PAIR OF Pic0 CLASSES. For a good class x the pair of classes of the   *)
(* residue curve of the specialization of the image of x is the image,       *)
(* under the two correspondences of the residue curve, of the pair of the    *)
(* specialization of x.                                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CORRESPONDENCE_SP_PAIR = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe ps1 ps2 pf al be tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_correspondence (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (ps1,ps2,pf) (al,be,tg)
     ==> !x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x
             ==> curve_glued_to_pic0_pair
                   (subfield_generated fb (IMAGE s v),fb) I
                   (curve_cover_nodes m (xs,xt))
                  (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) (curve_cover_nodes m (xs,xt))
                    (right_coset
                      (free_abelian_group {P | curve_place (k,l) h P})
                      (curve_principal_divisors (k,l) h INTER
                       {c | curve_divisor_degree (k,l) h c = &0})
                      (curve_divisor_pushforward (l,l') be
                        (curve_divisor_pullback (k,l,l') h al
                          (@d. d IN x))))) =
                 (right_coset
                   (free_abelian_group
                     {y | curve_place
                           (subfield_generated fb (IMAGE s v),fb) I y})
                   (curve_principal_divisors
                     (subfield_generated fb (IMAGE s v),fb) I INTER
                    {c | curve_divisor_degree
                          (subfield_generated fb (IMAGE s v),fb) I c = &0})
                   (curve_divisor_pushforward (fb,fb') ps1
                     (curve_divisor_pullback
                       (subfield_generated fb (IMAGE s v),fb,fb') I ph1
                       (@d. d IN
                          FST(curve_glued_to_pic0_pair
                                (subfield_generated fb (IMAGE s v),fb) I
                                (curve_cover_nodes m (xs,xt))
                                (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                                   (dom2,pm2) (curve_cover_nodes m (xs,xt))
                                    x))))),
                  right_coset
                   (free_abelian_group
                     {y | curve_place
                           (subfield_generated fb (IMAGE s v),fb) I y})
                   (curve_principal_divisors
                     (subfield_generated fb (IMAGE s v),fb) I INTER
                    {c | curve_divisor_degree
                          (subfield_generated fb (IMAGE s v),fb) I c = &0})
                   (curve_divisor_pushforward (fb,fb') ps2
                     (curve_divisor_pullback
                       (subfield_generated fb (IMAGE s v),fb,fb') I ph2
                       (@d. d IN
                          SND(curve_glued_to_pic0_pair
                                (subfield_generated fb (IMAGE s v),fb) I
                                (curve_cover_nodes m (xs,xt))
                                (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                                   (dom2,pm2) (curve_cover_nodes m (xs,xt))
                                    x))))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp corr" THEN
  USE_THEN "corr" (fun th ->
    let a,b = CONJ_PAIR(MATCH_MP CURVE_COVER_CORRESPONDENCE_MORPHISMS th) in
    LABEL_TAC "mora" a THEN LABEL_TAC "morb" b) THEN
  USE_THEN "corr" (fun th -> LABEL_TAC "fi"
    (CONJUNCT1(MATCH_MP CURVE_COVER_CORRESPONDENCE_INPUTS th))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mora" (fun ma -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_MORPHISM_FACTS (CONJ c (CONJ cp ma)))) THEN
    USE_THEN "morb" (fun mb -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_MORPHISM_FACTS (CONJ c (CONJ cp mb)))))) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  (* the two correspondences on the classes of the residue curve *)
  SUBGOAL_THEN
   `(!c. c IN ring_carrier (subfield_generated fb (IMAGE (s:A->C) v))
         ==> (ps1:C->E) (I c) = ph1 (I c)) /\
    (!c. c IN ring_carrier (subfield_generated fb (IMAGE (s:A->C) v))
         ==> (ps2:C->E) (I c) = ph2 (I c))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_REWRITE_TAC[IN_IMAGE; I_THM] THEN
    X_GEN_TAC `c:C` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `fb':E ring`; `I:C->C`; `ph1:C->E`; `ps1:C->E`]
    CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL
   [USE_THEN "corr" (fun th ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_CORRESPONDENCE_INPUTS th) in
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] (el 2 ths);
                  REWRITE_RULE[curve_pushforward_principal] (el 4 ths)]) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    DISCH_THEN(LABEL_TAC "cl1" o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `fb':E ring`; `I:C->C`; `ph2:C->E`; `ps2:C->E`]
    CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL
   [USE_THEN "corr" (fun th ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_CORRESPONDENCE_INPUTS th) in
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] (el 3 ths);
                  REWRITE_RULE[curve_pushforward_principal] (el 5 ths)]) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    DISCH_THEN(LABEL_TAC "cl2" o CONJUNCT2)] THEN
  (* a good class is the class of an admissible divisor *)
  X_GEN_TAC `x:(B->bool)frag->bool` THEN
  GEN_REWRITE_TAC LAND_CONV [curve_cover_good_class] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [curve_cover_admissible]) THEN
  MP_TAC(SPEC_ALL CURVE_COVER_CORRESPONDENCE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  USE_THEN "cov" (fun th ->
    MP_TAC(SPEC
     `curve_divisor_pushforward (l,l') (be:B->D)
       (curve_divisor_pullback (k,l,l') (h:A->B) (al:B->D) d)`
     (MATCH_MP CURVE_COVER_SP_TO_PIC0_PAIR th)) THEN
    MP_TAC(SPEC `d:(B->bool)frag`
     (MATCH_MP CURVE_COVER_SP_TO_PIC0_PAIR th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST; SND] THEN
  MP_TAC(SPEC_ALL CURVE_COVER_CORRESPONDENCE_ADMISSIBLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  (* the reductions of d are divisors of degree 0 of the residue curve *)
  SUBGOAL_THEN
   `(d:(B->bool)frag) IN
    group_carrier (free_abelian_group {P | curve_place (k,l) (h:A->B) P})`
  ASSUME_TAC THENL
   [USE_THEN "cov" (fun th -> MATCH_MP_TAC
     (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
    `d:(B->bool)frag`] COMPONENT_CHART_REDUCTION_IN_DIVISORS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
    `d:(B->bool)frag`] COMPONENT_CHART_REDUCTION_IN_DIVISORS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_INSTANCES_TAC
   ["cl1",SPEC
     `curve_chart_reduction
       ((dom1:(B->bool)->bool),(pm1:(B->bool)->(C->bool))) d`;
    "cl2",SPEC
     `curve_chart_reduction
       ((dom2:(B->bool)->bool),(pm2:(B->bool)->(C->bool))) d`] [] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE TORIC PART IS KEPT: a good class whose specialization has the trivial *)
(* pair of Pic0 classes of the residue curve is sent to such a class.        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CORRESPONDENCE_TORIC = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe ps1 ps2 pf al be tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_correspondence (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (ps1,ps2,pf) (al,be,tg)
     ==> !x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x /\
             curve_glued_to_pic0_pair
               (subfield_generated fb (IMAGE s v),fb) I
               (curve_cover_nodes m (xs,xt))
              (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) (curve_cover_nodes m (xs,xt)) x) =
             (group_id(curve_pic0 (subfield_generated fb (IMAGE s v),fb) I),
              group_id(curve_pic0 (subfield_generated fb (IMAGE s v),fb) I))
             ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                  (right_coset
                    (free_abelian_group {P | curve_place (k,l) h P})
                    (curve_principal_divisors (k,l) h INTER
                     {c | curve_divisor_degree (k,l) h c = &0})
                    (curve_divisor_pushforward (l,l') be
                      (curve_divisor_pullback (k,l,l') h al
                        (@d. d IN x)))) /\
                 curve_glued_to_pic0_pair
                   (subfield_generated fb (IMAGE s v),fb) I
                   (curve_cover_nodes m (xs,xt))
                  (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) (curve_cover_nodes m (xs,xt))
                    (right_coset
                      (free_abelian_group {P | curve_place (k,l) h P})
                      (curve_principal_divisors (k,l) h INTER
                       {c | curve_divisor_degree (k,l) h c = &0})
                      (curve_divisor_pushforward (l,l') be
                        (curve_divisor_pullback (k,l,l') h al
                          (@d. d IN x))))) =
                 (group_id
                   (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I),
                  group_id
                   (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp corr" THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CURVE_COVER_CORRESPONDENCE_GOOD_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:(B->bool)frag->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL CURVE_COVER_CORRESPONDENCE_SP_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:(B->bool)frag->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "corr" (fun th ->
    let a,b = CONJ_PAIR(MATCH_MP CURVE_COVER_CORRESPONDENCE_MORPHISMS th) in
    LABEL_TAC "mora" a THEN LABEL_TAC "morb" b) THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mora" (fun ma -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_MORPHISM_FACTS (CONJ c (CONJ cp ma)))) THEN
    USE_THEN "morb" (fun mb -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_MORPHISM_FACTS (CONJ c (CONJ cp mb)))))) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier (subfield_generated fb (IMAGE (s:A->C) v))
         ==> (ps1:C->E) (I c) = ph1 (I c)) /\
    (!c. c IN ring_carrier (subfield_generated fb (IMAGE (s:A->C) v))
         ==> (ps2:C->E) (I c) = ph2 (I c))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_REWRITE_TAC[IN_IMAGE; I_THM] THEN
    X_GEN_TAC `c:C` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `fb':E ring`; `I:C->C`; `ph1:C->E`; `ps1:C->E`]
    CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL
   [USE_THEN "corr" (fun th ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_CORRESPONDENCE_INPUTS th) in
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] (el 2 ths);
                  REWRITE_RULE[curve_pushforward_principal] (el 4 ths)]) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[group_homomorphism] o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `fb':E ring`; `I:C->C`; `ph2:C->E`; `ps2:C->E`]
    CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL
   [USE_THEN "corr" (fun th ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_CORRESPONDENCE_INPUTS th) in
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] (el 3 ths);
                  REWRITE_RULE[curve_pushforward_principal] (el 5 ths)]) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[group_homomorphism] o CONJUNCT1)] THEN
  REWRITE_TAC[FST; SND] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;


(* ========================================================================= *)
(* ONE MORPHISM, ON CLASSES: THE PULL BACK AND THE PUSH FORWARD.             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The pull back of classes (CURVE_PIC0_PULLBACK of FLT/                     *)
(* curvepushpull.ml) sends the class of an admissible divisor d to the class *)
(* of its pull back, a good class of the upper field, whose specialization   *)
(* is the class of the triple of the pull backs of the two reductions of d   *)
(* with the unit 1 at every node pair.                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_PULLBACK_SP = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe al tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg) /\
     curve_fundamental_identity (k,l,l') h al
     ==> !d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d
             ==> curve_cover_admissible v (fb',s') (dom1',pm1') (dom2',pm2')
                   (curve_divisor_pullback (k,l,l') h al d) /\
                 right_coset
                  (free_abelian_group {P | curve_place (k,l') h' P})
                  (curve_principal_divisors (k,l') h' INTER
                   {c | curve_divisor_degree (k,l') h' c = &0})
                  (curve_divisor_pullback (k,l,l') h al
                    (@d'. d' IN
                       right_coset
                        (free_abelian_group {P | curve_place (k,l) h P})
                        (curve_principal_divisors (k,l) h INTER
                         {c | curve_divisor_degree (k,l) h c = &0}) d)) =
                 right_coset
                  (free_abelian_group {P | curve_place (k,l') h' P})
                  (curve_principal_divisors (k,l') h' INTER
                   {c | curve_divisor_degree (k,l') h' c = &0})
                  (curve_divisor_pullback (k,l,l') h al d) /\
                 curve_cover_sp (k,l') h' v (fb',s') (dom1',pm1')
                   (dom2',pm2') (curve_cover_nodes m' (xs',xt'))
                  (right_coset
                    (free_abelian_group {P | curve_place (k,l') h' P})
                    (curve_principal_divisors (k,l') h' INTER
                     {c | curve_divisor_degree (k,l') h' c = &0})
                    (curve_divisor_pullback (k,l,l') h al d)) =
                 right_coset
                  (curve_gluing_group
                    (subfield_generated fb' (IMAGE s' v),fb') I
                    (curve_cover_nodes m' (xs',xt')))
                  (curve_glued_principal
                    (subfield_generated fb' (IMAGE s' v),fb') I
                    (curve_cover_nodes m' (xs',xt')) INTER
                   curve_glued_admissible
                    (subfield_generated fb' (IMAGE s' v),fb') I
                    (curve_cover_nodes m' (xs',xt')))
                  (curve_divisor_pullback
                    (subfield_generated fb (IMAGE s v),fb,fb') I ph1
                    (curve_chart_reduction (dom1,pm1) d),
                   curve_divisor_pullback
                    (subfield_generated fb (IMAGE s v),fb,fb') I ph2
                    (curve_chart_reduction (dom2,pm2) d),
                   RESTRICTION (curve_cover_nodes m' (xs',xt'))
                    (\x:(E->bool)#(E->bool). ring_1 fb'))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor fi" THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL CURVE_COVER_PULLBACK_ADMISSIBLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL CURVE_COVER_MORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "cov" (fun th -> MP_TAC(SPEC `d:(B->bool)frag`
    (MATCH_MP CURVE_COVER_ADMISSIBLE_CLASS th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`]
      CURVE_PIC0_PULLBACK) THEN
    ANTS_TAC THENL
     [USE_THEN "fi" (fun th ->
        REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] th]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "covp" (fun th -> MP_TAC(SPEC
   `curve_divisor_pullback (k,l,l') (h:A->B) (al:B->D) d`
   (MATCH_MP CURVE_COVER_SP th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[curve_cover_glue] THEN
  MP_TAC(SPEC_ALL CURVE_COVER_PULLBACK_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REFL_TAC);;


(* ========================================================================= *)
(* AN AUTOMORPHISM OF A COVERING IS A MORPHISM OF THE COVERING TO ITSELF.    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The restriction along an automorphism of the image of a set is the set.   *)
(* ------------------------------------------------------------------------- *)

let RING_AUTOMORPHISM_RESTRICT_IMAGE = prove
 (`!(r:A ring) f t.
        ring_automorphism r f /\ t SUBSET ring_carrier r
        ==> {x | x IN ring_carrier r /\ f x IN IMAGE f t} = t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_automorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) MP_TAC) THEN
  REWRITE_TAC[ring_monomorphism; EXTENSION; IN_ELIM_THM; IN_IMAGE; SUBSET] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An automorphism (sg,tg) of a covering that keeps the charts               *)
(* (curve_cover_automorphism with the flag F, residue maps ph1, ph2 and the  *)
(* map pe of the crossings) is a morphism of the covering to itself with the *)
(* embedding sg, the same residue maps and the INVERSE of pe on the          *)
(* crossings: the restriction of a place along sg is its image under the     *)
(* inverse of sg, and the automorphism predicate speaks of the images under  *)
(* sg. The crossings: an injective map of the m crossings is a permutation.  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_AUTOMORPHISM_MORPHISM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    ph1 ph2 pe sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (ph1,ph2,pe) (sg,tg)
     ==> ?pq. (!e. e < m ==> pq e < m /\ pe (pq e) = e /\ pq (pe e) = e) /\
              curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
                (w2,r2) (dom2,pm2) m adom (xs,xt)
                l h fb (w1,r1) (dom1,pm1) (w2,r2) (dom2,pm2)
                m adom (xs,xt) (ph1,ph2,pq) (sg,tg)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CURVE_COVER_AUTOMORPHISM_KEEP] THEN
  INTRO_TAC "cov asg atg sl av aph1 aph2 c1 c2 pem pei ann w1 w2 d1 d2 \
             nod" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    let i1 = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1)
    and i2 = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2) in
    LABEL_TAC "nd1" (el 3 i1) THEN LABEL_TAC "nd2" (el 3 i2) THEN
    LABEL_TAC "pm1pl" (el 4 i1) THEN LABEL_TAC "pm2pl" (el 4 i2)) THEN
  USE_THEN "cov" (LABEL_TAC "nin" o last o CONJUNCTS o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  SUBGOAL_THEN
   `!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y
        ==> y SUBSET ring_carrier fb`
  (LABEL_TAC "sub") THENL
   [SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  (* the map of the crossings is a permutation: its inverse pq *)
  SUBGOAL_THEN `!e'. e' < m ==> ?e. e < m /\ (pe:num->num) e = e'`
  (X_CHOOSE_THEN `pq:num->num` (LABEL_TAC "pq") o
   REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [MP_TAC(ISPECL [`{e:num | e < m}`; `{e:num | e < m}`; `pe:num->num`]
      SURJECTIVE_IFF_INJECTIVE_GEN) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `pq:num->num` THEN
  SUBGOAL_THEN `!e. e < m ==> (pq:num->num) ((pe:num->num) e) = e`
  (LABEL_TAC "pqpe") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN USE_THEN "pei" MATCH_MP_TAC THEN
    SUBGOAL_THEN `(pe:num->num) e < m` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "pq" (MP_TAC o SPEC `(pe:num->num) e`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the restriction of a place along sg *)
  USE_THEN "asg" (X_CHOOSE_THEN `sgi:B->B` (LABEL_TAC "iso") o
    REWRITE_RULE[ring_automorphism; ring_isomorphism]) THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> curve_place (k,l) h
              {x | x IN ring_carrier l /\ (sg:B->B) x IN P} /\
            IMAGE sg {x | x IN ring_carrier l /\ sg x IN P} = P`
  (LABEL_TAC "rest") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(P:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_PLACE_IMP) THEN SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `sgi:B->B`; `sg:B->B`; `P:B->bool`]
        RING_ISOMORPHISMS_IMAGE_PREIMAGE) THEN
      ANTS_TAC THENL
       [USE_THEN "iso" (fun th ->
          MESON_TAC[th; RING_ISOMORPHISMS_SYM;
                    ASSUME `(P:B->bool) SUBSET ring_carrier l`]);
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC CURVE_PLACE_IMAGE_INVERSE THEN
      MAP_EVERY EXISTS_TAC [`sg:B->B`; `tg:A->A`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CURVE_PLACE_RESTRICT_AUTOMORPHISM THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the three finite extensions *)
  SUBGOAL_THEN
   `finite_extension (l,l) (sg:B->B) /\
    finite_extension (fb,fb) (ph1:C->C) /\
    finite_extension (fb,fb) (ph2:C->C)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism];
    ALL_TAC] THEN
  (* the chart domains *)
  SUBGOAL_THEN
   `(!P. P IN dom1
         ==> {x | x IN ring_carrier l /\ (sg:B->B) x IN P} IN dom1 /\
             (pm1:(B->bool)->(C->bool))
               {x | x IN ring_carrier l /\ sg x IN P} =
             {c | c IN ring_carrier fb /\ (ph1:C->C) c IN pm1 P}) /\
    (!P. P IN dom2
         ==> {x | x IN ring_carrier l /\ (sg:B->B) x IN P} IN dom2 /\
             (pm2:(B->bool)->(C->bool))
               {x | x IN ring_carrier l /\ sg x IN P} =
             {c | c IN ring_carrier fb /\ (ph2:C->C) c IN pm2 P})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
     [USE_THEN "cov" (MP_TAC o
        MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISJOINT) THEN
      FIRST_ASSUM MP_TAC THEN MESON_TAC[];
      ALL_TAC;
      USE_THEN "cov" (MP_TAC o
        MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISJOINT) THEN
      FIRST_ASSUM MP_TAC THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_INSTANCES_TAC ["rest",SPEC `P:B->bool`] [] THEN
    ABBREV_TAC `Q = {x | x IN ring_carrier l /\ (sg:B->B) x IN P}` THEN
    STRIP_TAC THENL
     [SUBGOAL_THEN `(Q:B->bool) IN dom1` ASSUME_TAC THENL
       [USE_THEN "cov" (MP_TAC o SPEC `Q:B->bool` o
          MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
        USE_THEN "cov" (MP_TAC o
          MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
        USE_THEN "cov" (MP_TAC o
          MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISJOINT) THEN
        ASM_INSTANCES_TAC
         ["d2",SPEC `Q:B->bool`;
          "ann",(fun th -> GEN `e:num` (SPECL [`e:num`; `Q:B->bool`] th));
          "pem",I] [] THEN
        UNDISCH_TAC `(P:B->bool) IN dom1` THEN SMT_TAC[];
        ALL_TAC] THEN
      ASM_INSTANCES_TAC ["d1",SPEC `Q:B->bool`] [] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_AUTOMORPHISM_RESTRICT_IMAGE THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "sub" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN `(Q:B->bool) IN dom2` ASSUME_TAC THENL
       [USE_THEN "cov" (MP_TAC o SPEC `Q:B->bool` o
          MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
        USE_THEN "cov" (MP_TAC o
          MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
        USE_THEN "cov" (MP_TAC o
          MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISJOINT) THEN
        ASM_INSTANCES_TAC
         ["d1",SPEC `Q:B->bool`;
          "ann",(fun th -> GEN `e:num` (SPECL [`e:num`; `Q:B->bool`] th));
          "pem",I] [] THEN
        UNDISCH_TAC `(P:B->bool) IN dom2` THEN SMT_TAC[];
        ALL_TAC] THEN
      ASM_INSTANCES_TAC ["d2",SPEC `Q:B->bool`] [] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_AUTOMORPHISM_RESTRICT_IMAGE THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "sub" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the annuli *)
  SUBGOAL_THEN
   `!e P. e < m /\ P IN adom e
          ==> {x | x IN ring_carrier l /\ (sg:B->B) x IN P} IN
              (adom:num->(B->bool)->bool) ((pq:num->num) e)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`e':num`; `P:B->bool`] THEN STRIP_TAC THEN
    USE_THEN "cov" (MP_TAC o SPECL [`e':num`; `P:B->bool`] o
      MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_INSTANCES_TAC ["rest",SPEC `P:B->bool`] [] THEN
    ABBREV_TAC `Q = {x | x IN ring_carrier l /\ (sg:B->B) x IN P}` THEN
    STRIP_TAC THEN
    USE_THEN "cov" (MP_TAC o SPEC `Q:B->bool` o
      MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
    USE_THEN "cov" (MP_TAC o SPEC `P:B->bool` o
      MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
    ASM_INSTANCES_TAC
     ["d1",SPEC `Q:B->bool`; "d2",SPEC `Q:B->bool`;
      "ann",(fun th -> GEN `e:num` (SPECL [`e:num`; `Q:B->bool`] th));
      "pem",I; "pqpe",I] [] THEN
    UNDISCH_TAC `(P:B->bool) IN adom (e':num)` THEN
    UNDISCH_TAC `e' < m` THEN SMT_TAC[];
    ALL_TAC] THEN
  (* the nodes *)
  SUBGOAL_THEN
   `!e. e < m
        ==> (xs:num->C->bool) ((pq:num->num) e) =
            {c | c IN ring_carrier fb /\ (ph1:C->C) c IN xs e} /\
            (xt:num->C->bool) (pq e) =
            {c | c IN ring_carrier fb /\ (ph2:C->C) c IN xt e}`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    ASM_INSTANCES_TAC ["pq",SPEC `e:num`] [] THEN STRIP_TAC THEN
    ASM_INSTANCES_TAC ["nod",SPEC `(pq:num->num) e`] [] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    CONJ_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_AUTOMORPHISM_RESTRICT_IMAGE THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "sub" MATCH_MP_TAC THEN
    USE_THEN "nin" (MP_TAC o SPEC `(pq:num->num) e`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[curve_cover_morphism; component_chart_morphism] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The covering with the two charts exchanged (and with them the two         *)
(* parameters of every annulus and the two nodes of every crossing) is a     *)
(* covering. An automorphism that swaps the charts (curve_cover_automorphism *)
(* with the flag T) is to be read as a map of the covering to this one.      *)
(* ------------------------------------------------------------------------- *)

let CURVE_TWO_COMPONENT_COVERING_EXCHANGE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
           (w2,r2) (dom2,nodes2,pm2) (w1,r1) (dom1,nodes1,pm1) m
           (adom,t2,t1,q,wd) (xt,xs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_two_component_covering] THEN
  INTRO_TAC "fe ac co fg vs av ub pv1 pv2 pv3 c1 c2 rc rf d1 d2 m0 n1 n2 \
             i1 i2 pl an ge" THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "pl" (MP_TAC o SPEC `P:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    REMOVE_THEN "an" (MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rator(rhs(concl th)) = `h:A->B`)) THEN
    MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SMT_TAC[CURVE_ANNULUS_IMP]]);;


(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_corr_saved_interface;;
type_invention_error := mg_cover_corr_saved_tie;;
