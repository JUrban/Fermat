(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS AGAINST A CURVE WITH ONE     *)
(* COMPONENT: THE PULL BACK LAW.                                             *)
(*                                                                           *)
(* The setting of FLT/mg_cover_one_push.ml: a function field l over an       *)
(* algebraically closed valued field k with a covering by two component      *)
(* charts and annuli (residue curve fb), a function field l0 over k with a   *)
(* covering by one chart without nodes (good reduction; residue curve fb0),  *)
(* and a finite embedding be of l0 into l over k that is a morphism of       *)
(* charts from the chart of l0 to BOTH charts of l, with the residue maps    *)
(* ps1 and ps2 of fb0 into fb. Divisors of l0 are pulled back to l along be  *)
(* (FLT/curvepushpull.ml), divisors of fb0 to fb along ps1 and ps2.          *)
(* Asked: the fundamental identity (sum of e f = n) for be, ps1 and ps2,     *)
(* and deg ps1 + deg ps2 = deg be. Nothing is special to modular curves;     *)
(* the two degeneracy maps of a modular curve of level N q to the curve of   *)
(* level N are to be instances (degrees 1 + q = q + 1).                      *)
(*                                                                           *)
(* A place of fb0 is BELOW A NODE if it is the restriction of a node of the  *)
(* first chart along ps1 or of a node of the second chart along ps2; the     *)
(* places of l0 that reduce to such a place are the ones with places of the  *)
(* annuli of l above them. In the statements b is any set of places of fb0   *)
(* that holds the places below the nodes.                                    *)
(*                                                                           *)
(*  COMPONENT_CHART_MORPHISM_PULLBACK_PLACE_OFF  the local law of a pull     *)
(*     back at a place whose reduction is not below a node of the upper      *)
(*     chart (the law of FLT/mg_cover_corr.ml asks that nodes restrict       *)
(*     to nodes).                                                            *)
(*  CURVE_CHART_MOVE_REDUCTION, CURVE_CHART_CLASS_AVOID, CURVE_CHART_KERNEL_ *)
(*     CLASS_AVOID  (one chart) every class of Pic0 of l0 holds a divisor    *)
(*     none of whose places reduces into a given finite set b, with any      *)
(*     prescribed reduction e1 in the class of its reduction (e1 off b);     *)
(*     for a class with trivial specialization: with the reduction 0.        *)
(*  CURVE_COVER_CHART_PULLBACK_REDUCTION  for a divisor d of l0 none of      *)
(*     whose places reduces into b: the pull back of d has its support in    *)
(*     the two chart domains (no place on an annulus: by the degrees), and   *)
(*     its two reductions are the pull backs along ps1 and ps2 of the        *)
(*     reduction of d.                                                       *)
(*  CURVE_COVER_CHART_PULLBACK_SP  for such a d of degree 0 the pull back    *)
(*     is admissible, the pull back of the class of d is the class of the    *)
(*     pull back of d, and its specialization is the class of the triple     *)
(*     (ps1^* red d, ps2^* red d, 1) of the glued curve.                     *)
(*  CURVE_COVER_CHART_PULLBACK_GOOD_PAIR  THE PULL BACK LAW: for EVERY       *)
(*     class y of Pic0 of l0 the pull back of y is a good class, and the     *)
(*     pair of Pic0 classes of its specialization is the pair of the pull    *)
(*     backs along ps1 and ps2 of the specialization of y.                   *)
(*  CURVE_COVER_CHART_PULLBACK_KERNEL  THE NODE UNIT: if the specialization  *)
(*     of y is trivial, the specialization of the pull back of y is the      *)
(*     neutral element of the glued Pic0 (the node unit of the constant 1,   *)
(*     not only a class with trivial pair).                                  *)
(*  CURVE_COVER_CHART_PUSH_PULL_TORIC  with a second embedding al that is a  *)
(*     morphism of charts to both charts: "push forward along al, pull back  *)
(*     along be" sends a good class whose specialization has the trivial     *)
(*     pair to a good class with trivial specialization (with the push       *)
(*     forward law of FLT/mg_cover_one_push.ml).                             *)
(*                                                                           *)
(* The proofs. Goodness: for a place P of l0 off b the two reductions of     *)
(* the pull back D of P are the pull backs of the reduction of P, of the     *)
(* degrees deg ps1 and deg ps2; these are the degrees of the parts of D on   *)
(* the two chart domains, D has the degree deg be and no negative            *)
(* coefficient, so the rest of D is an effective divisor of degree 0. The    *)
(* representative: lift a representative e1 of the specialization off b      *)
(* place by place; the difference to the given divisor has a principal       *)
(* reduction, and CURVE_CHART_SECTION of FLT/mg_cover_one.ml moves it        *)
(* onto the fibres of places in general position, chosen off b.              *)
(*                                                                           *)
(* General lemmas: FREE_ABELIAN_GROUP_FRAG_CLOSED; CURVE_PIC0_PULLBACK_BASE; *)
(* CURVE_CHART_REDUCTION_EQ_ON_DOM;                                          *)
(* COMPONENT_CHART_MORPHISM_PULLBACK_PLACE_OFF.                              *)
(*                                                                           *)
(* The file needs FLT/mg_cover_one_push.ml; its text is read with num        *)
(* on top, then real, then int, and the interface and type_invention_error   *)
(* are restored at the end.                                                  *)
(* ========================================================================= *)

let mg_cover_one_pull_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_one_push.ml";;
type_invention_error := true;;

let mg_cover_one_pull_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The carrier of a free abelian group is closed under the operations of     *)
(* formal sums (FREE_ABELIAN_SUBGROUP_FRAG_CLOSED of FLT/                    *)
(* curvedivisorfilter.ml at the whole group).                                *)
(* ------------------------------------------------------------------------- *)

let FREE_ABELIAN_GROUP_FRAG_CLOSED = prove
 (`!(t:K->bool).
        frag_0 IN group_carrier(free_abelian_group t) /\
        (!x y. x IN group_carrier(free_abelian_group t) /\
               y IN group_carrier(free_abelian_group t)
               ==> frag_add x y IN group_carrier(free_abelian_group t)) /\
        (!x y. x IN group_carrier(free_abelian_group t) /\
               y IN group_carrier(free_abelian_group t)
               ==> frag_sub x y IN group_carrier(free_abelian_group t)) /\
        (!c x. x IN group_carrier(free_abelian_group t)
               ==> frag_cmul c x IN group_carrier(free_abelian_group t))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`t:K->bool`; `group_carrier(free_abelian_group (t:K->bool))`]
    FREE_ABELIAN_SUBGROUP_FRAG_CLOSED) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of a divisor on a chart depends only on its coefficients    *)
(* at the places of the domain.                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REDUCTION_EQ_ON_DOM = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) d d'.
        (!P. P IN dom ==> dest_frag d P = dest_frag d' P)
        ==> curve_chart_reduction (dom,pm) d =
            curve_chart_reduction (dom,pm) d'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_chart_reduction] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_EXTEND_FILTER] THEN
  X_GEN_TAC `P:B->bool` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pull back of classes with the base map of the upper field named       *)
(* (CURVE_PIC0_PULLBACK of FLT/curvepushpull.ml speaks of the upper          *)
(* field over k through j o h; the twin of CURVE_PIC0_PUSHFORWARD_BASE of    *)
(* FLT/mg_cover_one_push.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_PULLBACK_BASE = prove
 (`!k (l0:D ring) (l:B ring) (hz:A->D) h be.
        field_extension (k,l0) hz /\ finite_extension (l0,l) be /\
        (!c. c IN ring_carrier k ==> be(hz c) = h c) /\
        curve_fundamental_identity (k,l0,l) hz be
        ==> group_homomorphism (curve_pic0 (k,l0) hz,curve_pic0 (k,l) h)
             (\c. right_coset
                   (free_abelian_group {P | curve_place (k,l) h P})
                   (curve_principal_divisors (k,l) h INTER
                    {c | curve_divisor_degree (k,l) h c = &0})
                   (curve_divisor_pullback (k,l0,l) hz be (@d. d IN c))) /\
            (!d. d IN group_carrier
                       (free_abelian_group {P | curve_place (k,l0) hz P}) /\
                 curve_divisor_degree (k,l0) hz d = &0
                 ==> right_coset
                      (free_abelian_group {P | curve_place (k,l) h P})
                      (curve_principal_divisors (k,l) h INTER
                       {c | curve_divisor_degree (k,l) h c = &0})
                      (curve_divisor_pullback (k,l0,l) hz be
                        (@d'. d' IN
                              right_coset
                               (free_abelian_group
                                 {P | curve_place (k,l0) hz P})
                               (curve_principal_divisors (k,l0) hz INTER
                                {c | curve_divisor_degree (k,l0) hz c = &0})
                               d)) =
                     right_coset
                      (free_abelian_group {P | curve_place (k,l) h P})
                      (curve_principal_divisors (k,l) h INTER
                       {c | curve_divisor_degree (k,l) h c = &0})
                      (curve_divisor_pullback (k,l0,l) hz be d))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe fb sl fi" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(be:D->B) o (hz:A->D)`; `h:A->B`]
    CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `curve_pic0 (k,l) ((be:D->B) o (hz:A->D)) = curve_pic0 (k,l) (h:A->B)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[curve_pic0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:D ring`; `l:B ring`; `hz:A->D`; `be:D->B`]
    CURVE_PIC0_PULLBACK) THEN
  ANTS_TAC THENL
   [USE_THEN "fi" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] th]) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* ONE CHART: THE LOCAL LAW OF A PULL BACK OFF THE NODES.                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a morphism of charts and a place P of the lower field the reduction   *)
(* of the pull back of P is the pull back (along the residue map) of the     *)
(* reduction of P, PROVIDED NO NODE OF THE UPPER CHART RESTRICTS TO THE      *)
(* REDUCTION OF P. This is COMPONENT_CHART_MORPHISM_PULLBACK_PLACE of        *)
(* FLT/mg_cover_corr.ml with a weaker node clause (there: the nodes of       *)
(* the upper chart restrict to nodes of the lower chart, so to no reduction  *)
(* of a place of the lower domain); the proof is the proof of that theorem,  *)
(* word for word: it uses the node clause only to see that a place of the    *)
(* upper residue curve over the reduction of P is not a node. Needed where   *)
(* the lower chart has no nodes and the upper chart has some (a curve with   *)
(* good reduction under a curve with two components).                        *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_MORPHISM_PULLBACK_PLACE_OFF = prove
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
             ==> ~({c | c IN ring_carrier fb /\ ph c IN y} = pm P)) /\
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

(* ========================================================================= *)
(* ONE CHART WITHOUT NODES: A DIVISOR OF EVERY CLASS OFF A FINITE SET OF     *)
(* PLACES OF THE RESIDUE CURVE.                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Every divisor e of the residue curve is the reduction of a divisor of l   *)
(* of the same degree whose places reduce into the support of e              *)
(* (CURVE_CHART_REDUCTION_LIFT of FLT/mg_cover_one.ml with the last          *)
(* clause; the same proof: lift e place by place).                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REDUCTION_LIFT_SUPPORT = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm e.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     e IN group_carrier
           (free_abelian_group
             {y | curve_place (subfield_generated fb (IMAGE s v),fb) I y})
     ==> ?d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P}) /\
             curve_chart_reduction (dom,pm) d = e /\
             curve_divisor_degree (k,l) h d =
             curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I e /\
             (!P. P IN frag_support d ==> pm P IN frag_support e)`,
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
  SUBGOAL_THEN
   `!P. P IN frag_support (d:(B->bool)frag)
        ==> ?y. y IN frag_support (e:(C->bool)frag) /\
                P = (lf:(C->bool)->(B->bool)) y`
  (LABEL_TAC "sup") THENL
   [MP_TAC(ISPECL [`lf:(C->bool)->(B->bool)`; `e:(C->bool)frag`]
      FRAG_SUPPORT_EXTEND_OF_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `frag_support (d:(B->bool)frag) SUBSET dom`
  (LABEL_TAC "sd") THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "sup" (MP_TAC o C MATCH_MP
     (ASSUME `(P:B->bool) IN frag_support d`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:C->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "lfs" (fun th -> REWRITE_TAC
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
  EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "cov" (fun th -> USE_THEN "dc" (fun dc ->
      MP_TAC(CONJUNCT2(MATCH_MP CURVE_CHART_REDUCTION_DIVISOR
       (CONJ th dc))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "sup" (MP_TAC o C MATCH_MP
     (ASSUME `(P:B->bool) IN frag_support d`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:C->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "lfs" (fun th -> ASM_REWRITE_TAC
     [MATCH_MP th (ASSUME `(y:C->bool) IN frag_support e`)])]);;

(* ------------------------------------------------------------------------- *)
(* General position off a finite set b of places of the residue curve: g =   *)
(* genus places u in general position, none in b, a place lf y of l over     *)
(* every y of u, and the divisor ez of these lifts (CURVE_CHART_GENERAL_     *)
(* POSITION_DIVISOR of FLT/mg_cover_one.ml with b in the place of one        *)
(* place; the same proof).                                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_GENERAL_POSITION_AVOID = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm b.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     FINITE b
     ==> ?u lf ez.
           curve_chart_general_position (fb,s) v u /\
           (!y. y IN u ==> ~(y IN b)) /\
           (!y. y IN u ==> curve_place (k,l) h (lf y) /\ pm (lf y) = y) /\
           ez IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
           (!P. dest_frag ez P = if P IN IMAGE lf u then &1 else &0) /\
           curve_chart_reduction (dom,pm) ez = iterate frag_add u frag_of /\
           curve_divisor_degree (k,l) h ez = &(curve_genus (k,l) h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cov") ASSUME_TAC) THEN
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
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `b:(C->bool)->bool`] CURVE_GENERAL_POSITION_ORD) THEN
  ASM_REWRITE_TAC[I_THM] THEN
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
   [`u:(C->bool)->bool`; `lf:(C->bool)->(B->bool)`; `ez:(B->bool)frag`] THEN
  ASM_REWRITE_TAC[curve_chart_general_position] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "pu" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `(y:C->bool) IN u`)]);
    X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    REMOVE_THEN "gu" (MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "pu" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `(y:C->bool) IN u`)]);
    X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "lf" (STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(y:C->bool) IN u`)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
      MATCH_MP COMPONENT_CHART_IMP) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* MOVING A DIVISOR OF DEGREE 0 IN ITS CLASS. Let d0 be a divisor of degree  *)
(* 0 of l, e1 a divisor of the residue curve that differs from the           *)
(* reduction of d0 by a principal divisor, and b a finite set of places of   *)
(* the residue curve that does not meet the support of e1. Then the class    *)
(* of d0 holds a divisor d with the reduction e1 none of whose places        *)
(* reduces into b. Proof: lift e1 place by place to d1; c = d0 - d1 has a    *)
(* principal reduction; CURVE_CHART_SECTION for places u in general          *)
(* position off b gives f with de = div f + c + ez effective and of the      *)
(* reduction sum u (ez the divisor of the lifts of u); d = d0 + div f = d1 + *)
(* de - ez. A place of de reduces into u because the reduction of de has     *)
(* the coefficient 0 off u and de has no negative coefficient.               *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_MOVE_REDUCTION = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm b d0 e1.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     FINITE b /\
     d0 IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (k,l) h d0 = &0 /\
     e1 IN group_carrier
            (free_abelian_group
              {y | curve_place (subfield_generated fb (IMAGE s v),fb) I y}) /\
     frag_sub (curve_chart_reduction (dom,pm) d0) e1 IN
     curve_principal_divisors (subfield_generated fb (IMAGE s v),fb) I /\
     (!y. y IN frag_support e1 ==> ~(y IN b))
     ==> ?d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P}) /\
             curve_divisor_degree (k,l) h d = &0 /\
             right_coset (free_abelian_group {P | curve_place (k,l) h P})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) d =
             right_coset (free_abelian_group {P | curve_place (k,l) h P})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) d0 /\
             curve_chart_reduction (dom,pm) d = e1 /\
             (!P. P IN frag_support d ==> ~(pm P IN b))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov fb d0c d0d e1c pr e1b" THEN
  USE_THEN "cov" (fun th ->
    let fs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    ASSUME_TAC(el 1 fs) THEN LABEL_TAC "pd" (el 3 fs) THEN
    LABEL_TAC "pdb" (el 10 fs) THEN
    LABEL_TAC "pl" (MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th) THEN
    LABEL_TAC "pmp" (el 4 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP
      (MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS th))))) THEN
  (* e1 has the degree 0 *)
  SUBGOAL_THEN
   `curve_divisor_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      (e1:(C->bool)frag) = &0`
  (LABEL_TAC "e1d") THENL
   [USE_THEN "pdb" (fun pd -> USE_THEN "pr" (fun pr -> MP_TAC
     (MATCH_MP CURVE_PRINCIPAL_DIVISOR_DEGREE (CONJ pd pr)))) THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB] THEN
    USE_THEN "cov" (fun th -> USE_THEN "d0c" (fun dc -> REWRITE_TAC
     [CONJUNCT2(MATCH_MP CURVE_CHART_REDUCTION_DIVISOR (CONJ th dc))])) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  (* the lift d1 of e1 *)
  USE_THEN "cov" (fun th -> USE_THEN "e1c" (fun ec -> MP_TAC
   (MATCH_MP CURVE_CHART_REDUCTION_LIFT_SUPPORT (CONJ th ec)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "d1c") (CONJUNCTS_THEN2 (LABEL_TAC "d1r")
     (CONJUNCTS_THEN2 (LABEL_TAC "d1d") (LABEL_TAC "d1s"))))) THEN
  (* c = d0 - d1: of degree 0, with a principal reduction *)
  SUBGOAL_THEN
   `frag_sub d0 (d1:(B->bool)frag) IN
    group_carrier (free_abelian_group {P | curve_place (k,l) (h:A->B) P}) /\
    curve_divisor_degree (k,l) h (frag_sub d0 d1) = &0 /\
    curve_chart_reduction (dom,pm) (frag_sub d0 d1) IN
    curve_principal_divisors (subfield_generated fb (IMAGE (s:A->C) v),fb) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_FRAG_CLOSED; CURVE_DIVISOR_DEGREE_SUB;
                 CURVE_CHART_REDUCTION_SUB; INT_SUB_REFL];
    ALL_TAC] THEN
  ABBREV_TAC `c:(B->bool)frag = frag_sub d0 d1` THEN
  (* general position off b, and the section *)
  USE_THEN "cov" (fun th -> MP_TAC(SPEC `b:(C->bool)->bool` (MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_CHART_GENERAL_POSITION_AVOID) th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(C->bool)->bool`
   (X_CHOOSE_THEN `lf:(C->bool)->(B->bool)`
     (X_CHOOSE_THEN `ez:(B->bool)frag` MP_TAC))) THEN
  INTRO_TAC "gp ub lfu ezc ezv ezr ezd" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`; `c:(B->bool)frag`;
    `ez:(B->bool)frag`] CURVE_CHART_SECTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` (X_CHOOSE_THEN `de:(B->bool)frag`
    MP_TAC)) THEN
  INTRO_TAC "fc f0 dev dep der" THEN
  USE_THEN "gp" (ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[curve_chart_general_position]) THEN
  (* the divisor dq of f; d = d0 + dq *)
  USE_THEN "pd" (MP_TAC o SPEC `f:B` o
    REWRITE_RULE[curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dq:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "dqc") (CONJUNCTS_THEN2 (LABEL_TAC "dqv")
     (LABEL_TAC "dqd")))) THEN
  SUBGOAL_THEN
   `frag_add d0 (dq:(B->bool)frag) IN
    group_carrier (free_abelian_group {P | curve_place (k,l) (h:A->B) P})`
  (LABEL_TAC "dc") THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_FRAG_CLOSED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset (free_abelian_group {P | curve_place (k,l) (h:A->B) P})
     (curve_principal_divisors (k,l) h INTER
      {c | curve_divisor_degree (k,l) h c = &0}) (dq:(B->bool)frag) =
    group_id (curve_pic0 (k,l) h) /\
    right_coset (free_abelian_group {P | curve_place (k,l) (h:A->B) P})
     (curve_principal_divisors (k,l) h INTER
      {c | curve_divisor_degree (k,l) h c = &0}) (d0:(B->bool)frag) IN
    group_carrier (curve_pic0 (k,l) h)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[CURVE_PIC0_EQ_ID; IN_CURVE_PRINCIPAL_DIVISORS] THEN
      EXISTS_TAC `f:B` THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `d0:(B->bool)frag` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `frag_add d0 (dq:(B->bool)frag)` THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM CURVE_PIC0_MUL] THEN ASM_SIMP_TAC[GROUP_MUL_RID];
    (* the reduction of d is e1 *)
    USE_THEN "cov" (fun th -> USE_THEN "dc" (fun dc -> ASSUME_TAC
     (CONJUNCT1(MATCH_MP CURVE_CHART_REDUCTION_DIVISOR (CONJ th dc))))) THEN
    MATCH_MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`]
     CURVE_DIVISOR_EQ) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_chart_reduction (dom,pm) (frag_add d0 (dq:(B->bool)frag)) =
      frag_sub
       (frag_add (curve_chart_reduction (dom,pm) (de:(B->bool)frag)) e1)
       (iterate frag_add u (frag_of:(C->bool)->(C->bool)frag))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `curve_chart_reduction (dom,pm)
         (frag_sub (frag_add de d1) (ez:(B->bool)frag)):(C->bool)frag` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_CHART_REDUCTION_EQ_ON_DOM THEN
        X_GEN_TAC `P:B->bool` THEN
        USE_THEN "pl" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
        REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_SUB] THEN
        USE_THEN "dqv" (fun th -> REWRITE_TAC
         [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
        USE_THEN "dev" (fun th -> REWRITE_TAC
         [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
        USE_THEN "ezv" (fun th -> REWRITE_TAC[th]) THEN
        EXPAND_TAC "c" THEN REWRITE_TAC[DEST_FRAG_SUB] THEN
        COND_CASES_TAC THEN INT_ARITH_TAC;
        ASM_REWRITE_TAC[CURVE_CHART_REDUCTION_SUB;
                        CURVE_CHART_REDUCTION_ADD]];
      ALL_TAC] THEN
    REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_ADD] THEN
    USE_THEN "der" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    (y:C->bool)`)]) THEN
    ASM_SIMP_TAC[DEST_FRAG_ITERATE_FRAG_OF] THEN
    COND_CASES_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  (* no place of d reduces into b *)
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` (LABEL_TAC "pP") THENL
   [USE_THEN "dc" MP_TAC THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  (* d1 has the coefficient 0 at P *)
  SUBGOAL_THEN `dest_frag (d1:(B->bool)frag) P = &0` (LABEL_TAC "z1") THENL
   [ASM_INSTANCES_TAC
     ["d1s",SPEC `P:B->bool`;
      "e1b",SPEC `(pm:(B->bool)->(C->bool)) P`]
     [frag_support; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* P is not one of the lifts of u *)
  SUBGOAL_THEN `~((P:B->bool) IN IMAGE (lf:(C->bool)->(B->bool)) u)`
  (LABEL_TAC "z2") THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:C->bool`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    USE_THEN "lfu" (MP_TAC o C MATCH_MP (ASSUME `(y:C->bool) IN u`)) THEN
    DISCH_THEN(SUBST_ALL_TAC o CONJUNCT2) THEN
    USE_THEN "ub" (MP_TAC o C MATCH_MP (ASSUME `(y:C->bool) IN u`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* de has the coefficient 0 at P: its reduction vanishes at pm P *)
  SUBGOAL_THEN `dest_frag (de:(B->bool)frag) P = &0` (LABEL_TAC "z3") THENL
   [SUBGOAL_THEN `~((pm:(B->bool)->(C->bool)) P IN u)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      ASM_INSTANCES_TAC ["ub",SPEC `(pm:(B->bool)->(C->bool)) P`] [];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
        ((pm:(B->bool)->(C->bool)) P)`
    ASSUME_TAC THENL
     [USE_THEN "pmp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_INSTANCES_TAC ["der",SPEC `(pm:(B->bool)->(C->bool)) P`]
     [DEST_FRAG_CURVE_CHART_REDUCTION] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP (ONCE_REWRITE_RULE
     [TAUT `a /\ b /\ c ==> d <=> c ==> a /\ b ==> d`] ISUM_POS_EQ_0) th)) THEN
    ANTS_TAC THENL
     [SIMP_TAC[FINITE_RESTRICT; FINITE_FRAG_SUPPORT] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
      USE_THEN "dep" MATCH_MP_TAC THEN
      USE_THEN "pl" (fun th -> REWRITE_TAC[GSYM th]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN
    REWRITE_TAC[IN_ELIM_THM; frag_support] THEN
    USE_THEN "pl" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* hence d has the coefficient 0 at P *)
  UNDISCH_TAC `(P:B->bool) IN frag_support (frag_add d0 dq)` THEN
  REWRITE_TAC[frag_support; IN_ELIM_THM; DEST_FRAG_ADD] THEN
  USE_THEN "dqv" (fun th -> REWRITE_TAC
   [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
  USE_THEN "dev" (fun th -> MP_TAC
   (MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`))) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "c" THEN
  REWRITE_TAC[DEST_FRAG_SUB] THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Hence every class of Pic0 of l holds a divisor none of whose places       *)
(* reduces into a given finite set b (move the reduction off b on the        *)
(* residue curve: CURVE_PIC0_AVOID_SUPPORT of FLT/curvepic0.ml).             *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_CLASS_AVOID = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm b x.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     FINITE b /\ x IN group_carrier (curve_pic0 (k,l) h)
     ==> ?d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P}) /\
             curve_divisor_degree (k,l) h d = &0 /\
             right_coset (free_abelian_group {P | curve_place (k,l) h P})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) d = x /\
             (!P. P IN frag_support d ==> ~(pm P IN b))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov fb xc" THEN
  USE_THEN "cov" (fun th ->
    let fs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 1 fs; el 6 fs; el 7 fs; el 10 fs]) THEN
  REMOVE_THEN "xc" MP_TAC THEN ASM_SIMP_TAC[CURVE_PIC0] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:(B->bool)frag`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `d0:(B->bool)frag`]
   CURVE_CHART_REDUCTION_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* a representative e1 of the class of the reduction, off b *)
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `right_coset
      (free_abelian_group
        {y | curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y})
      (curve_principal_divisors
        (subfield_generated fb (IMAGE (s:A->C) v),fb) I INTER
       {c | curve_divisor_degree
             (subfield_generated fb (IMAGE (s:A->C) v),fb) I c = &0})
      (curve_chart_reduction (dom,pm) (d0:(B->bool)frag))`;
    `b:(C->bool)->bool`] CURVE_PIC0_AVOID_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC
     `curve_chart_reduction (dom,pm) (d0:(B->bool)frag):(C->bool)frag` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:(C->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "e1c") (CONJUNCTS_THEN2 (LABEL_TAC "e1d")
     (CONJUNCTS_THEN2 (LABEL_TAC "e1x") (LABEL_TAC "e1b"))))) THEN
  (* the reduction of d0 and e1 differ by a principal divisor *)
  SUBGOAL_THEN
   `frag_sub (curve_chart_reduction (dom,pm) (d0:(B->bool)frag))
             (e1:(C->bool)frag) IN
    curve_principal_divisors (subfield_generated fb (IMAGE (s:A->C) v),fb) I`
  (LABEL_TAC "pr") THENL
   [MP_TAC(ISPECL
     [`free_abelian_group
        {y | curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y}`;
      `curve_principal_divisors
        (subfield_generated fb (IMAGE (s:A->C) v),fb) I INTER
       {c | curve_divisor_degree
             (subfield_generated fb (IMAGE (s:A->C) v),fb) I c = &0}`;
      `curve_chart_reduction (dom,pm) (d0:(B->bool)frag):(C->bool)frag`;
      `e1:(C->bool)frag`] RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP] THEN
    REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER] THEN
    REWRITE_TAC[FRAG_MODULE
     `frag_add x (frag_neg y) = frag_sub (x:(C->bool)frag) y`] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `b:(C->bool)->bool`; `d0:(B->bool)frag`;
    `e1:(C->bool)frag`] CURVE_CHART_MOVE_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `d:(B->bool)frag` THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A class with trivial specialization holds such a divisor with the         *)
(* reduction 0.                                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_KERNEL_CLASS_AVOID = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm b x.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     FINITE b /\ x IN group_carrier (curve_pic0 (k,l) h) /\
     curve_chart_sp (dom,pm) x =
     group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
     ==> ?d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P}) /\
             curve_divisor_degree (k,l) h d = &0 /\
             right_coset (free_abelian_group {P | curve_place (k,l) h P})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) d = x /\
             curve_chart_reduction (dom,pm) d = frag_0 /\
             (!P. P IN frag_support d ==> ~(pm P IN b))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov fb xc xs" THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 1 (CONJUNCTS
    (MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th)))) THEN
  REMOVE_THEN "xs" MP_TAC THEN REMOVE_THEN "xc" MP_TAC THEN
  ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:(B->bool)frag`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `d0:(B->bool)frag`] CURVE_CHART_SP_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `b:(C->bool)->bool`; `d0:(B->bool)frag`;
    `frag_0:(C->bool)frag`] CURVE_CHART_MOVE_REDUCTION) THEN
  ASM_REWRITE_TAC[FREE_ABELIAN_GROUP_FRAG_CLOSED; FRAG_SUPPORT_0;
                  NOT_IN_EMPTY;
                  FRAG_MODULE `frag_sub x frag_0 = (x:(C->bool)frag)`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:(B->bool)frag` THEN
  SIMP_TAC[]);;

(* ========================================================================= *)
(* TWO CHARTS OVER ONE CHART: THE PULL BACK.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a covering by two charts: a divisor without negative coefficients     *)
(* whose two reductions have degrees that add up to its degree has no place  *)
(* on an annulus (the degrees of the reductions are the degrees of its       *)
(* parts on the two chart domains, COMPONENT_CHART_REDUCTION_DEGREE_PART,    *)
(* and the rest is an effective divisor of degree 0).                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_EFFECTIVE_GOOD_DIVISOR = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     (!P. curve_place (k,l) h P ==> &0 <= dest_frag d P) /\
     curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
       (curve_chart_reduction (dom1,pm1) d) +
     curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
       (curve_chart_reduction (dom2,pm2) d) =
     curve_divisor_degree (k,l) h d
     ==> curve_cover_good_divisor (dom1,dom2) d`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dc pos deg" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISJOINT) THEN
  (* the part of d on a set of places is a divisor *)
  SUBGOAL_THEN
   `!dm. (!Q. Q IN dm ==> curve_place (k,l) (h:A->B) Q)
         ==> frag_extend (\Q. if Q IN dm then frag_of Q else frag_0)
                         (d:(B->bool)frag) IN
             group_carrier (free_abelian_group {Q | curve_place (k,l) h Q})`
  (LABEL_TAC "part") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support;
                DEST_FRAG_EXTEND_FILTER] THEN
    X_GEN_TAC `Q:B->bool` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_extend (\Q. if Q IN dom1 then frag_of Q else frag_0)
                (d:(B->bool)frag) IN
    group_carrier (free_abelian_group {Q | curve_place (k,l) (h:A->B) Q}) /\
    frag_extend (\Q. if Q IN dom2 then frag_of Q else frag_0) d IN
    group_carrier (free_abelian_group {Q | curve_place (k,l) h Q})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "part" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the degrees of the two parts *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
    `d:(B->bool)frag`] COMPONENT_CHART_REDUCTION_DEGREE_PART) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
    `d:(B->bool)frag`] COMPONENT_CHART_REDUCTION_DEGREE_PART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "p2" o SYM) THEN DISCH_THEN(LABEL_TAC "p1" o SYM) THEN
  (* the rest of d is an effective divisor of degree 0 *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `frag_sub d
      (frag_add
        (frag_extend (\Q. if Q IN dom1 then frag_of Q else frag_0) d)
        (frag_extend (\Q. if Q IN dom2 then frag_of Q else frag_0)
                     (d:(B->bool)frag)))`]
   CURVE_DIVISOR_EFFECTIVE_DEGREE_ZERO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ARITH_TAC;
      ASM_SIMP_TAC[FREE_ABELIAN_GROUP_FRAG_CLOSED];
      X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_ADD; DEST_FRAG_EXTEND_FILTER] THEN
      ASM_CASES_TAC `(Q:B->bool) IN dom1` THEN ASM_SIMP_TAC[] THEN
      TRY(ASM_CASES_TAC `(Q:B->bool) IN dom2` THEN ASM_REWRITE_TAC[]) THEN
      USE_THEN "pos" (MP_TAC o SPEC `Q:B->bool`) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; INT_ARITH_TAC]);
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_ADD] THEN
      ASM_REWRITE_TAC[INT_SUB_REFL]];
    DISCH_THEN(LABEL_TAC "zero")] THEN
  REWRITE_TAC[curve_cover_good_divisor; SUBSET; IN_UNION; frag_support;
              IN_ELIM_THM] THEN
  X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) Q` ASSUME_TAC THENL
   [USE_THEN "dc" MP_TAC THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_INSTANCES_TAC ["zero",SPEC `Q:B->bool`]
   [DEST_FRAG_SUB; DEST_FRAG_ADD; DEST_FRAG_EXTEND_FILTER] THEN
  ASM_CASES_TAC `(Q:B->bool) IN dom1` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(Q:B->bool) IN dom2` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(dest_frag (d:(B->bool)frag) Q = &0)` THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE PULL BACK OF A PLACE of l0 whose reduction is not below a node: its   *)
(* two reductions are the pull backs of the reduction of the place along     *)
(* ps1 and ps2, and no place of it lies on an annulus (its reductions have   *)
(* the degrees deg ps1 and deg ps2, it has the degree deg be).               *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CHART_PULLBACK_PLACE = prove
 (`!k (l0:D ring) (l:B ring) hz (h:A->B) v abv pv (fb0:E ring) s0
    (fb:C ring) s w0 r0 dom0 pm0 w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt be ps1 ps2 P.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_one_component_covering (k,l0) hz (v,abv) (fb0,s0) (w0,r0)
       (dom0,pm0) /\
     finite_extension (l0,l) be /\
     (!c. c IN ring_carrier k ==> be(hz c) = h c) /\
     finite_extension (fb0,fb) ps1 /\ finite_extension (fb0,fb) ps2 /\
     component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w1,r1)
       (dom1,pm1) (be,ps1) /\
     component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w2,r2)
       (dom2,pm2) (be,ps2) /\
     curve_fundamental_identity (k,l0,l) hz be /\
     curve_fundamental_identity
       (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps1 /\
     curve_fundamental_identity
       (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps2 /\
     extension_degree (fb0,fb) ps1 + extension_degree (fb0,fb) ps2 =
     extension_degree (l0,l) be /\
     curve_place (k,l0) hz P /\
     (!y. y IN nodes1
          ==> ~({c | c IN ring_carrier fb0 /\ ps1 c IN y} = pm0 P)) /\
     (!y. y IN nodes2
          ==> ~({c | c IN ring_carrier fb0 /\ ps2 c IN y} = pm0 P))
     ==> curve_cover_good_divisor (dom1,dom2)
           (curve_divisor_pullback (k,l0,l) hz be (frag_of P)) /\
         curve_chart_reduction (dom1,pm1)
           (curve_divisor_pullback (k,l0,l) hz be (frag_of P)) =
         curve_divisor_pullback
           (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps1
           (frag_of (pm0 P)) /\
         curve_chart_reduction (dom2,pm2)
           (curve_divisor_pullback (k,l0,l) hz be (frag_of P)) =
         curve_divisor_pullback
           (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps2
           (frag_of (pm0 P))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov cov0 fe sl fp1 fp2 mor1 mor2 fi fi1 fi2 deg pP nd1 nd2" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov0" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov0" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE) THEN
  USE_THEN "cov0" (fun th ->
    ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS th) THEN
    ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_DISCS th) THEN
    ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th) THEN
    LABEL_TAC "pm0p" (el 4 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP
      (MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS th))))) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `fb0:E ring`;
    `s0:A->E`; `w0:D->bool`; `r0:D->E`; `dom0:(D->bool)->bool`;
    `pm0:(D->bool)->(E->bool)`; `l:B ring`; `h:A->B`; `fb:C ring`;
    `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `be:D->B`; `ps1:E->C`]
   COMPONENT_CHART_MORPHISM_BASE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `fb0:E ring`;
    `s0:A->E`; `w0:D->bool`; `r0:D->E`; `dom0:(D->bool)->bool`;
    `pm0:(D->bool)->(E->bool)`; `l:B ring`; `h:A->B`; `fb:C ring`;
    `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `be:D->B`; `ps2:E->C`]
   COMPONENT_CHART_MORPHISM_BASE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb0 (IMAGE (s0:A->E) v),fb0) I
      ((pm0:(D->bool)->(E->bool)) P)`
  ASSUME_TAC THENL
   [USE_THEN "pm0p" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `dp = curve_divisor_pullback (k,l0,l) (hz:A->D) (be:D->B) (frag_of P)` THEN
  (* the two reductions *)
  SUBGOAL_THEN
   `curve_chart_reduction (dom1,pm1) (dp:(B->bool)frag) =
    curve_divisor_pullback
      (subfield_generated fb0 (IMAGE (s0:A->E) v),fb0,fb) I (ps1:E->C)
      (frag_of ((pm0:(D->bool)->(E->bool)) P)) /\
    curve_chart_reduction (dom2,pm2) dp =
    curve_divisor_pullback
      (subfield_generated fb0 (IMAGE (s0:A->E) v),fb0,fb) I (ps2:E->C)
      (frag_of (pm0 P))`
  (CONJUNCTS_THEN2 (LABEL_TAC "r1") (LABEL_TAC "r2")) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `fb0:E ring`;
        `s0:A->E`; `w0:D->bool`; `r0:D->E`; `dom0:(D->bool)->bool`;
        `{}:(E->bool)->bool`; `pm0:(D->bool)->(E->bool)`; `l:B ring`;
        `h:A->B`; `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
        `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
        `pm1:(B->bool)->(C->bool)`; `be:D->B`; `ps1:E->C`; `P:D->bool`]
       COMPONENT_CHART_MORPHISM_PULLBACK_PLACE_OFF) THEN
      ASM_REWRITE_TAC[CURVE_CHART_REDUCTION_OF];
      MP_TAC(ISPECL
       [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `fb0:E ring`;
        `s0:A->E`; `w0:D->bool`; `r0:D->E`; `dom0:(D->bool)->bool`;
        `{}:(E->bool)->bool`; `pm0:(D->bool)->(E->bool)`; `l:B ring`;
        `h:A->B`; `fb:C ring`; `s:A->C`; `w2:B->bool`; `r2:B->C`;
        `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
        `pm2:(B->bool)->(C->bool)`; `be:D->B`; `ps2:E->C`; `P:D->bool`]
       COMPONENT_CHART_MORPHISM_PULLBACK_PLACE_OFF) THEN
      ASM_REWRITE_TAC[CURVE_CHART_REDUCTION_OF]];
    ALL_TAC] THEN
  (* dp is a divisor without negative coefficients, of the degree of be *)
  MP_TAC(ISPECL [`k:A ring`; `l0:D ring`; `l:B ring`; `hz:A->D`; `be:D->B`;
                 `frag_of (P:D->bool)`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[DEST_FRAG_OF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dpc") (LABEL_TAC "dpv")) THEN
  SUBGOAL_THEN `!Q:B->bool. &0 <= dest_frag (dp:(B->bool)frag) Q`
  (LABEL_TAC "pos") THENL
   [GEN_TAC THEN USE_THEN "dpv" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT(COND_CASES_TAC THEN
           REWRITE_TAC[INT_MUL_RID; INT_MUL_RZERO; INT_POS; INT_LE_REFL]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:D ring`; `l:B ring`; `hz:A->D`; `be:D->B`;
                 `frag_of (P:D->bool)`] CURVE_DIVISOR_DEGREE_PULLBACK) THEN
  ANTS_TAC THENL
   [USE_THEN "fi" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] th]) THEN
    ASM_REWRITE_TAC[FRAG_OF_IN_FREE_ABELIAN_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_OF; INT_MUL_RID] THEN
  DISCH_THEN(LABEL_TAC "dd") THEN
  (* the degrees of the pull backs of the reduction of P *)
  MP_TAC(ISPECL
   [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
    `fb:C ring`; `I:E->E`; `ps1:E->C`;
    `frag_of ((pm0:(D->bool)->(E->bool)) P)`]
   CURVE_DIVISOR_DEGREE_PULLBACK) THEN
  ANTS_TAC THENL
   [USE_THEN "fi1" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] th]) THEN
    ASM_REWRITE_TAC[FRAG_OF_IN_FREE_ABELIAN_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_OF; INT_MUL_RID] THEN
  DISCH_THEN(LABEL_TAC "dr1") THEN
  MP_TAC(ISPECL
   [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
    `fb:C ring`; `I:E->E`; `ps2:E->C`;
    `frag_of ((pm0:(D->bool)->(E->bool)) P)`]
   CURVE_DIVISOR_DEGREE_PULLBACK) THEN
  ANTS_TAC THENL
   [USE_THEN "fi2" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] th]) THEN
    ASM_REWRITE_TAC[FRAG_OF_IN_FREE_ABELIAN_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_OF; INT_MUL_RID] THEN
  DISCH_THEN(LABEL_TAC "dr2") THEN
  (* hence dp has no place on an annulus *)
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
    `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `dp:(B->bool)frag`]
   CURVE_COVER_EFFECTIVE_GOOD_DIVISOR) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_ADD]);;

(* ------------------------------------------------------------------------- *)
(* THE PULL BACK OF A DIVISOR OFF THE NODES. Let b hold the places of fb0    *)
(* below the nodes. For a divisor d of l0 none of whose places reduces into  *)
(* b the pull back of d has its support in the two chart domains, and its    *)
(* two reductions are the pull backs along ps1, ps2 of the reduction of d.   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CHART_PULLBACK_REDUCTION = prove
 (`!k (l0:D ring) (l:B ring) hz (h:A->B) v abv pv (fb0:E ring) s0
    (fb:C ring) s w0 r0 dom0 pm0 w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt be ps1 ps2 b.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_one_component_covering (k,l0) hz (v,abv) (fb0,s0) (w0,r0)
       (dom0,pm0) /\
     finite_extension (l0,l) be /\
     (!c. c IN ring_carrier k ==> be(hz c) = h c) /\
     finite_extension (fb0,fb) ps1 /\ finite_extension (fb0,fb) ps2 /\
     component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w1,r1)
       (dom1,pm1) (be,ps1) /\
     component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w2,r2)
       (dom2,pm2) (be,ps2) /\
     curve_fundamental_identity (k,l0,l) hz be /\
     curve_fundamental_identity
       (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps1 /\
     curve_fundamental_identity
       (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps2 /\
     extension_degree (fb0,fb) ps1 + extension_degree (fb0,fb) ps2 =
     extension_degree (l0,l) be /\
     (!y. y IN nodes1 ==> {c | c IN ring_carrier fb0 /\ ps1 c IN y} IN b) /\
     (!y. y IN nodes2 ==> {c | c IN ring_carrier fb0 /\ ps2 c IN y} IN b)
     ==> !d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l0) hz P}) /\
             (!P. P IN frag_support d ==> ~(pm0 P IN b))
             ==> curve_cover_good_divisor (dom1,dom2)
                   (curve_divisor_pullback (k,l0,l) hz be d) /\
                 curve_chart_reduction (dom1,pm1)
                   (curve_divisor_pullback (k,l0,l) hz be d) =
                 curve_divisor_pullback
                   (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps1
                   (curve_chart_reduction (dom0,pm0) d) /\
                 curve_chart_reduction (dom2,pm2)
                   (curve_divisor_pullback (k,l0,l) hz be d) =
                 curve_divisor_pullback
                   (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps2
                   (curve_chart_reduction (dom0,pm0) d)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov cov0 fe sl fp1 fp2 mor1 mor2 fi fi1 fi2 deg nb1 nb2" THEN
  USE_THEN "cov0" (fun th ->
    let fs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    ASSUME_TAC(el 7 fs) THEN
    ASSUME_TAC(el 0 (CONJUNCTS
     (MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th))) THEN
    ASSUME_TAC(MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th)) THEN
  SUBGOAL_THEN
   `!d. frag_support d SUBSET
        {P | curve_place (k,l0) (hz:A->D) P /\
             ~((pm0:(D->bool)->(E->bool)) P IN b)}
        ==> curve_cover_good_divisor (dom1,dom2)
              (curve_divisor_pullback (k,l0,l) hz (be:D->B) d) /\
            curve_chart_reduction (dom1,pm1)
              (curve_divisor_pullback (k,l0,l) hz be d) =
            curve_divisor_pullback
              (subfield_generated fb0 (IMAGE (s0:A->E) v),fb0,fb) I
              (ps1:E->C) (curve_chart_reduction (dom0,pm0) d) /\
            curve_chart_reduction (dom2,pm2)
              (curve_divisor_pullback (k,l0,l) hz be d) =
            curve_divisor_pullback
              (subfield_generated fb0 (IMAGE (s0:A->E) v),fb0,fb) I
              (ps2:E->C) (curve_chart_reduction (dom0,pm0) d)`
  MP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `d:(D->bool)frag` THEN
    MATCH_MP_TAC(TAUT `(p ==> q) ==> (q ==> r) ==> (p ==> r)`) THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN MESON_TAC[]] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:D ring`; `l:B ring`; `hz:A->D`; `be:D->B`]
    CURVE_DIVISOR_PULLBACK_LINEAR) THEN
  MP_TAC(ISPECL [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
                 `fb:C ring`; `I:E->E`; `ps1:E->C`]
    CURVE_DIVISOR_PULLBACK_LINEAR) THEN
  MP_TAC(ISPECL [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
                 `fb:C ring`; `I:E->E`; `ps2:E->C`]
    CURVE_DIVISOR_PULLBACK_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[CURVE_CHART_REDUCTION_0; CURVE_CHART_REDUCTION_SUB;
                  CURVE_COVER_GOOD_DIVISOR_0] THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[CURVE_COVER_GOOD_DIVISOR_SUB]] THEN
  X_GEN_TAC `P:D->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CURVE_COVER_CHART_PULLBACK_PLACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `y:C->bool` THEN
    DISCH_TAC THEN DISCH_TAC THENL
     [ASM_INSTANCES_TAC ["nb1",SPEC `y:C->bool`] [];
      ASM_INSTANCES_TAC ["nb2",SPEC `y:C->bool`] []];
    ASM_REWRITE_TAC[CURVE_CHART_REDUCTION_OF]]);;

(* ------------------------------------------------------------------------- *)
(* ON CLASSES OF DIVISORS OFF THE NODES. For a divisor d of degree 0 of l0   *)
(* none of whose places reduces into b: the pull back of d is admissible,    *)
(* the pull back of the class of d (CURVE_PIC0_PULLBACK_BASE) is the class   *)
(* of the pull back of d, and its specialization is the class of the triple  *)
(* of the pull backs of the reduction of d with the unit 1 at every node     *)
(* pair.                                                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CHART_PULLBACK_SP = prove
 (`!k (l0:D ring) (l:B ring) hz (h:A->B) v abv pv (fb0:E ring) s0
    (fb:C ring) s w0 r0 dom0 pm0 w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt be ps1 ps2 b.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_one_component_covering (k,l0) hz (v,abv) (fb0,s0) (w0,r0)
       (dom0,pm0) /\
     finite_extension (l0,l) be /\
     (!c. c IN ring_carrier k ==> be(hz c) = h c) /\
     finite_extension (fb0,fb) ps1 /\ finite_extension (fb0,fb) ps2 /\
     component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w1,r1)
       (dom1,pm1) (be,ps1) /\
     component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w2,r2)
       (dom2,pm2) (be,ps2) /\
     curve_fundamental_identity (k,l0,l) hz be /\
     curve_fundamental_identity
       (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps1 /\
     curve_fundamental_identity
       (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps2 /\
     extension_degree (fb0,fb) ps1 + extension_degree (fb0,fb) ps2 =
     extension_degree (l0,l) be /\
     (!y. y IN nodes1 ==> {c | c IN ring_carrier fb0 /\ ps1 c IN y} IN b) /\
     (!y. y IN nodes2 ==> {c | c IN ring_carrier fb0 /\ ps2 c IN y} IN b)
     ==> !d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l0) hz P}) /\
             curve_divisor_degree (k,l0) hz d = &0 /\
             (!P. P IN frag_support d ==> ~(pm0 P IN b))
             ==> curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
                   (curve_divisor_pullback (k,l0,l) hz be d) /\
                 right_coset
                  (free_abelian_group {P | curve_place (k,l) h P})
                  (curve_principal_divisors (k,l) h INTER
                   {c | curve_divisor_degree (k,l) h c = &0})
                  (curve_divisor_pullback (k,l0,l) hz be
                    (@d'. d' IN
                          right_coset
                           (free_abelian_group {P | curve_place (k,l0) hz P})
                           (curve_principal_divisors (k,l0) hz INTER
                            {c | curve_divisor_degree (k,l0) hz c = &0})
                           d)) =
                 right_coset
                  (free_abelian_group {P | curve_place (k,l) h P})
                  (curve_principal_divisors (k,l) h INTER
                   {c | curve_divisor_degree (k,l) h c = &0})
                  (curve_divisor_pullback (k,l0,l) hz be d) /\
                 curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                   (curve_cover_nodes m (xs,xt))
                   (right_coset
                     (free_abelian_group {P | curve_place (k,l) h P})
                     (curve_principal_divisors (k,l) h INTER
                      {c | curve_divisor_degree (k,l) h c = &0})
                     (curve_divisor_pullback (k,l0,l) hz be d)) =
                 right_coset
                  (curve_gluing_group
                    (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt)))
                  (curve_glued_principal
                    (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt)) INTER
                   curve_glued_admissible
                    (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt)))
                  (curve_divisor_pullback
                    (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps1
                    (curve_chart_reduction (dom0,pm0) d),
                   curve_divisor_pullback
                    (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps2
                    (curve_chart_reduction (dom0,pm0) d),
                   RESTRICTION (curve_cover_nodes m (xs,xt))
                    (\x:(C->bool)#(C->bool). ring_1 fb))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov cov0 fe sl fp1 fp2 mor1 mor2 fi fi1 fi2 deg nb1 nb2" THEN
  MP_TAC(SPEC_ALL CURVE_COVER_CHART_PULLBACK_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "red") THEN
  X_GEN_TAC `d:(D->bool)frag` THEN INTRO_TAC "dc dd db" THEN
  ASM_INSTANCES_TAC ["red",SPEC `d:(D->bool)frag`] [] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "good")
   (CONJUNCTS_THEN2 (LABEL_TAC "r1") (LABEL_TAC "r2"))) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov0" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov0" (fun th -> ASSUME_TAC(el 0 (CONJUNCTS
    (MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `fb0:E ring`;
    `s0:A->E`; `w0:D->bool`; `r0:D->E`; `dom0:(D->bool)->bool`;
    `pm0:(D->bool)->(E->bool)`; `l:B ring`; `h:A->B`; `fb:C ring`;
    `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `be:D->B`; `ps1:E->C`]
   COMPONENT_CHART_MORPHISM_BASE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `fb0:E ring`;
    `s0:A->E`; `w0:D->bool`; `r0:D->E`; `dom0:(D->bool)->bool`;
    `pm0:(D->bool)->(E->bool)`; `l:B ring`; `h:A->B`; `fb:C ring`;
    `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `be:D->B`; `ps2:E->C`]
   COMPONENT_CHART_MORPHISM_BASE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the reduction of d is a divisor of degree 0 of fb0 *)
  USE_THEN "cov0" (fun th -> USE_THEN "dc" (fun dc -> MP_TAC
   (MATCH_MP CURVE_CHART_REDUCTION_DIVISOR (CONJ th dc)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* so its pull backs have the degree 0 *)
  MP_TAC(ISPECL
   [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
    `fb:C ring`; `I:E->E`; `ps1:E->C`;
    `curve_chart_reduction (dom0,pm0) (d:(D->bool)frag):(E->bool)frag`]
   CURVE_DIVISOR_DEGREE_PULLBACK) THEN
  ANTS_TAC THENL
   [USE_THEN "fi1" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO] THEN DISCH_THEN(LABEL_TAC "g1") THEN
  MP_TAC(ISPECL
   [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
    `fb:C ring`; `I:E->E`; `ps2:E->C`;
    `curve_chart_reduction (dom0,pm0) (d:(D->bool)frag):(E->bool)frag`]
   CURVE_DIVISOR_DEGREE_PULLBACK) THEN
  ANTS_TAC THENL
   [USE_THEN "fi2" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO] THEN DISCH_THEN(LABEL_TAC "g2") THEN
  (* the pull back of d is admissible *)
  SUBGOAL_THEN
   `curve_cover_admissible v (fb:C ring,s:A->C) (dom1,pm1) (dom2,pm2)
      (curve_divisor_pullback (k,l0,l) (hz:A->D) (be:D->B) d)`
  (LABEL_TAC "adm") THENL
   [ASM_REWRITE_TAC[curve_cover_admissible]; ALL_TAC] THEN
  (* the pull back of the class is the class of the pull back *)
  MP_TAC(ISPECL [`k:A ring`; `l0:D ring`; `l:B ring`; `hz:A->D`; `h:A->B`;
                 `be:D->B`] CURVE_PIC0_PULLBACK_BASE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(D->bool)frag` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cls") THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a -> REWRITE_TAC
   [MATCH_MP (MATCH_MP CURVE_COVER_SP th) a])) THEN
  ASM_REWRITE_TAC[curve_cover_glue]);;

(* ------------------------------------------------------------------------- *)
(* THE PULL BACK LAW. For EVERY class y of Pic0 of l0 the pull back of y is  *)
(* a good class of l, and the pair of Pic0 classes of its specialization is  *)
(* the pair of the pull backs, along ps1 and ps2, of the specialization of   *)
(* y. (The set b of the places below the nodes is finite; y holds a divisor  *)
(* none of whose places reduces into b: CURVE_CHART_CLASS_AVOID.)            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CHART_PULLBACK_GOOD_PAIR = prove
 (`!k (l0:D ring) (l:B ring) hz (h:A->B) v abv pv (fb0:E ring) s0
    (fb:C ring) s w0 r0 dom0 pm0 w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt be ps1 ps2.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_one_component_covering (k,l0) hz (v,abv) (fb0,s0) (w0,r0)
       (dom0,pm0) /\
     finite_extension (l0,l) be /\
     (!c. c IN ring_carrier k ==> be(hz c) = h c) /\
     finite_extension (fb0,fb) ps1 /\ finite_extension (fb0,fb) ps2 /\
     component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w1,r1)
       (dom1,pm1) (be,ps1) /\
     component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w2,r2)
       (dom2,pm2) (be,ps2) /\
     curve_fundamental_identity (k,l0,l) hz be /\
     curve_fundamental_identity
       (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps1 /\
     curve_fundamental_identity
       (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps2 /\
     extension_degree (fb0,fb) ps1 + extension_degree (fb0,fb) ps2 =
     extension_degree (l0,l) be
     ==> !y. y IN group_carrier(curve_pic0 (k,l0) hz)
             ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                   (dom2,pm2)
                  (right_coset
                    (free_abelian_group {P | curve_place (k,l) h P})
                    (curve_principal_divisors (k,l) h INTER
                     {c | curve_divisor_degree (k,l) h c = &0})
                    (curve_divisor_pullback (k,l0,l) hz be (@d. d IN y))) /\
                 curve_glued_to_pic0_pair
                   (subfield_generated fb (IMAGE s v),fb) I
                   (curve_cover_nodes m (xs,xt))
                  (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt))
                    (right_coset
                      (free_abelian_group {P | curve_place (k,l) h P})
                      (curve_principal_divisors (k,l) h INTER
                       {c | curve_divisor_degree (k,l) h c = &0})
                      (curve_divisor_pullback (k,l0,l) hz be
                        (@d. d IN y)))) =
                 (right_coset
                   (free_abelian_group
                     {z | curve_place
                           (subfield_generated fb (IMAGE s v),fb) I z})
                   (curve_principal_divisors
                     (subfield_generated fb (IMAGE s v),fb) I INTER
                    {c | curve_divisor_degree
                          (subfield_generated fb (IMAGE s v),fb) I c = &0})
                   (curve_divisor_pullback
                     (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps1
                     (@d. d IN curve_chart_sp (dom0,pm0) y)),
                  right_coset
                   (free_abelian_group
                     {z | curve_place
                           (subfield_generated fb (IMAGE s v),fb) I z})
                   (curve_principal_divisors
                     (subfield_generated fb (IMAGE s v),fb) I INTER
                    {c | curve_divisor_degree
                          (subfield_generated fb (IMAGE s v),fb) I c = &0})
                   (curve_divisor_pullback
                     (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps2
                     (@d. d IN curve_chart_sp (dom0,pm0) y)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov cov0 fe sl fp1 fp2 mor1 mor2 fi fi1 fi2 deg" THEN
  (* the finite set b of the places of fb0 below the nodes *)
  ABBREV_TAC
   `b = IMAGE (\y. {c | c IN ring_carrier (fb0:E ring) /\ (ps1:E->C) c IN y})
              nodes1 UNION
        IMAGE (\y. {c | c IN ring_carrier fb0 /\ (ps2:E->C) c IN y})
              nodes2` THEN
  SUBGOAL_THEN
   `FINITE (b:(E->bool)->bool) /\
    (!y. y IN nodes1
         ==> {c | c IN ring_carrier (fb0:E ring) /\ (ps1:E->C) c IN y} IN b) /\
    (!y. y IN nodes2
         ==> {c | c IN ring_carrier fb0 /\ (ps2:E->C) c IN y} IN b)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[FINITE_UNION; IN_UNION] THEN
    USE_THEN "cov" (fun th ->
      let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
      SIMP_TAC[FINITE_IMAGE;
               el 2 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1));
               el 2 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2))]) THEN
    CONJ_TAC THEN X_GEN_TAC `y:C->bool` THEN DISCH_TAC THENL
     [DISJ1_TAC; DISJ2_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:C->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL CURVE_COVER_CHART_PULLBACK_SP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sp") THEN
  MP_TAC(SPEC_ALL CURVE_COVER_CHART_PULLBACK_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "red") THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov0" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `fb0:E ring`;
    `s0:A->E`; `w0:D->bool`; `r0:D->E`; `dom0:(D->bool)->bool`;
    `pm0:(D->bool)->(E->bool)`; `l:B ring`; `h:A->B`; `fb:C ring`;
    `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `be:D->B`; `ps1:E->C`]
   COMPONENT_CHART_MORPHISM_BASE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `fb0:E ring`;
    `s0:A->E`; `w0:D->bool`; `r0:D->E`; `dom0:(D->bool)->bool`;
    `pm0:(D->bool)->(E->bool)`; `l:B ring`; `h:A->B`; `fb:C ring`;
    `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `be:D->B`; `ps2:E->C`]
   COMPONENT_CHART_MORPHISM_BASE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the pull backs of classes of the residue curve *)
  MP_TAC(ISPECL [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
                 `fb:C ring`; `I:E->E`; `ps1:E->C`] CURVE_PIC0_PULLBACK) THEN
  ANTS_TAC THENL
   [USE_THEN "fi1" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] th]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "cl1" o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
                 `fb:C ring`; `I:E->E`; `ps2:E->C`] CURVE_PIC0_PULLBACK) THEN
  ANTS_TAC THENL
   [USE_THEN "fi2" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] th]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "cl2" o CONJUNCT2)] THEN
  (* a divisor of the class y off b *)
  X_GEN_TAC `y:(D->bool)frag->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `abv:A->real`;
    `fb0:E ring`; `s0:A->E`; `w0:D->bool`; `r0:D->E`;
    `dom0:(D->bool)->bool`; `pm0:(D->bool)->(E->bool)`;
    `b:(E->bool)->bool`; `y:(D->bool)frag->bool`]
   CURVE_CHART_CLASS_AVOID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(D->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "dc") (CONJUNCTS_THEN2 (LABEL_TAC "dd")
     (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (LABEL_TAC "db"))))) THEN
  ASM_INSTANCES_TAC ["sp",SPEC `d:(D->bool)frag`] [] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "adm")
   (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_COVER_GOOD_CLASS_ADMISSIBLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a -> REWRITE_TAC
   [MATCH_MP (MATCH_MP CURVE_COVER_SP_TO_PIC0_PAIR th) a])) THEN
  ASM_INSTANCES_TAC ["red",SPEC `d:(D->bool)frag`] [] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  (* the specialization of y is the class of the reduction of d *)
  USE_THEN "cov0" (fun th -> REWRITE_TAC[MATCH_MP CURVE_CHART_SP th]) THEN
  USE_THEN "cov0" (fun th -> USE_THEN "dc" (fun dc -> MP_TAC
   (MATCH_MP CURVE_CHART_REDUCTION_DIVISOR (CONJ th dc)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_INSTANCES_TAC
   ["cl1",SPEC
     `curve_chart_reduction (dom0,pm0) (d:(D->bool)frag):(E->bool)frag`;
    "cl2",SPEC
     `curve_chart_reduction (dom0,pm0) (d:(D->bool)frag):(E->bool)frag`]
   [] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE NODE UNIT. If the specialization of the class y of Pic0 of l0 is      *)
(* trivial, the specialization of the pull back of y is the neutral element  *)
(* of the glued Pic0 of the residue curve of l: the class of the triple      *)
(* (0,0,1), that is the node unit of the constant 1 (y holds a divisor with  *)
(* the reduction 0 none of whose places reduces below a node: CURVE_CHART_   *)
(* KERNEL_CLASS_AVOID; its pull back has the gluing datum of the divisor 0). *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CHART_PULLBACK_KERNEL = prove
 (`!k (l0:D ring) (l:B ring) hz (h:A->B) v abv pv (fb0:E ring) s0
    (fb:C ring) s w0 r0 dom0 pm0 w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt be ps1 ps2.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_one_component_covering (k,l0) hz (v,abv) (fb0,s0) (w0,r0)
       (dom0,pm0) /\
     finite_extension (l0,l) be /\
     (!c. c IN ring_carrier k ==> be(hz c) = h c) /\
     finite_extension (fb0,fb) ps1 /\ finite_extension (fb0,fb) ps2 /\
     component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w1,r1)
       (dom1,pm1) (be,ps1) /\
     component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w2,r2)
       (dom2,pm2) (be,ps2) /\
     curve_fundamental_identity (k,l0,l) hz be /\
     curve_fundamental_identity
       (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps1 /\
     curve_fundamental_identity
       (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps2 /\
     extension_degree (fb0,fb) ps1 + extension_degree (fb0,fb) ps2 =
     extension_degree (l0,l) be
     ==> !y. y IN group_carrier(curve_pic0 (k,l0) hz) /\
             curve_chart_sp (dom0,pm0) y =
             group_id
              (curve_pic0 (subfield_generated fb0 (IMAGE s0 v),fb0) I)
             ==> curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                   (curve_cover_nodes m (xs,xt))
                   (right_coset
                     (free_abelian_group {P | curve_place (k,l) h P})
                     (curve_principal_divisors (k,l) h INTER
                      {c | curve_divisor_degree (k,l) h c = &0})
                     (curve_divisor_pullback (k,l0,l) hz be
                       (@d. d IN y))) =
                 group_id
                  (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov cov0 fe sl fp1 fp2 mor1 mor2 fi fi1 fi2 deg" THEN
  ABBREV_TAC
   `b = IMAGE (\y. {c | c IN ring_carrier (fb0:E ring) /\ (ps1:E->C) c IN y})
              nodes1 UNION
        IMAGE (\y. {c | c IN ring_carrier fb0 /\ (ps2:E->C) c IN y})
              nodes2` THEN
  SUBGOAL_THEN
   `FINITE (b:(E->bool)->bool) /\
    (!y. y IN nodes1
         ==> {c | c IN ring_carrier (fb0:E ring) /\ (ps1:E->C) c IN y} IN b) /\
    (!y. y IN nodes2
         ==> {c | c IN ring_carrier fb0 /\ (ps2:E->C) c IN y} IN b)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[FINITE_UNION; IN_UNION] THEN
    USE_THEN "cov" (fun th ->
      let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
      SIMP_TAC[FINITE_IMAGE;
               el 2 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1));
               el 2 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2))]) THEN
    CONJ_TAC THEN X_GEN_TAC `y:C->bool` THEN DISCH_TAC THENL
     [DISJ1_TAC; DISJ2_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:C->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL CURVE_COVER_CHART_PULLBACK_SP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sp") THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 1 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  USE_THEN "cov0" (fun th ->
    ASSUME_TAC(el 7 (CONJUNCTS
     (MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th)))) THEN
  X_GEN_TAC `y:(D->bool)frag->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `abv:A->real`;
    `fb0:E ring`; `s0:A->E`; `w0:D->bool`; `r0:D->E`;
    `dom0:(D->bool)->bool`; `pm0:(D->bool)->(E->bool)`;
    `b:(E->bool)->bool`; `y:(D->bool)frag->bool`]
   CURVE_CHART_KERNEL_CLASS_AVOID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(D->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "dc") (CONJUNCTS_THEN2 (LABEL_TAC "dd")
     (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM)
       (CONJUNCTS_THEN2 (LABEL_TAC "dr") (LABEL_TAC "db")))))) THEN
  ASM_INSTANCES_TAC ["sp",SPEC `d:(D->bool)frag`] [] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)) THEN
  (* the triple is the gluing datum of the divisor 0 *)
  MP_TAC(ISPECL [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
                 `fb:C ring`; `I:E->E`; `ps1:E->C`]
    CURVE_DIVISOR_PULLBACK_LINEAR) THEN
  MP_TAC(ISPECL [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
                 `fb:C ring`; `I:E->E`; `ps2:E->C`]
    CURVE_DIVISOR_PULLBACK_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  USE_THEN "cov" (fun th -> MP_TAC(SPEC `frag_0:(B->bool)frag`
    (MATCH_MP CURVE_COVER_SP th))) THEN
  REWRITE_TAC[CURVE_COVER_ADMISSIBLE_0; curve_cover_glue;
              CURVE_CHART_REDUCTION_0] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
      (curve_principal_divisors (k,l) h INTER
       {c | curve_divisor_degree (k,l) h c = &0}) frag_0 =
    group_id (curve_pic0 (k,l) h)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CURVE_PIC0_ID] THEN
    MP_TAC(ISPECL
     [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `curve_principal_divisors (k,l) (h:A->B) INTER
       {c | curve_divisor_degree (k,l) h c = &0}`] RIGHT_COSET_ID) THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_PIC0_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of; FREE_ABELIAN_GROUP] THEN SIMP_TAC[];
    USE_THEN "cov" (ACCEPT_TAC o MATCH_MP CURVE_COVER_SP_ID)]);;

(* ========================================================================= *)
(* PUSH FORWARD ALONG al, THEN PULL BACK ALONG be.                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two embeddings al and be of l0 into l, both morphisms of charts to both   *)
(* charts (residue maps ph1, ph2 and ps1, ps2). A good class x of l whose    *)
(* specialization has the trivial pair is sent by "push forward along al,    *)
(* pull back along be" to a good class with TRIVIAL specialization: the      *)
(* push forward has trivial specialization (CURVE_COVER_CHART_PUSHFORWARD_   *)
(* TORIC of FLT/mg_cover_one_push.ml), and the pull back of such a           *)
(* class specializes to the neutral element (CURVE_COVER_CHART_PULLBACK_     *)
(* KERNEL). For the two degeneracy maps of a modular curve this is the       *)
(* operator U_q + w_q on the toric part.                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CHART_PUSH_PULL_TORIC = prove
 (`!k (l0:D ring) (l:B ring) hz (h:A->B) v abv pv (fb0:E ring) s0
    (fb:C ring) s w0 r0 dom0 pm0 w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt al ph1 ph2 be ps1 ps2.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_one_component_covering (k,l0) hz (v,abv) (fb0,s0) (w0,r0)
       (dom0,pm0) /\
     finite_extension (l0,l) al /\
     (!c. c IN ring_carrier k ==> al(hz c) = h c) /\
     finite_extension (fb0,fb) ph1 /\ finite_extension (fb0,fb) ph2 /\
     component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w1,r1)
       (dom1,pm1) (al,ph1) /\
     component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w2,r2)
       (dom2,pm2) (al,ph2) /\
     curve_pushforward_principal (k,l0,l) hz al /\
     curve_pushforward_principal
       (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ph1 /\
     curve_pushforward_principal
       (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ph2 /\
     finite_extension (l0,l) be /\
     (!c. c IN ring_carrier k ==> be(hz c) = h c) /\
     finite_extension (fb0,fb) ps1 /\ finite_extension (fb0,fb) ps2 /\
     component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w1,r1)
       (dom1,pm1) (be,ps1) /\
     component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w2,r2)
       (dom2,pm2) (be,ps2) /\
     curve_fundamental_identity (k,l0,l) hz be /\
     curve_fundamental_identity
       (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps1 /\
     curve_fundamental_identity
       (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ps2 /\
     extension_degree (fb0,fb) ps1 + extension_degree (fb0,fb) ps2 =
     extension_degree (l0,l) be
     ==> !x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
               x /\
             curve_glued_to_pic0_pair
               (subfield_generated fb (IMAGE s v),fb) I
               (curve_cover_nodes m (xs,xt))
               (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                 (curve_cover_nodes m (xs,xt)) x) =
             (group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I),
              group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I))
             ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                   (dom2,pm2)
                  (right_coset
                    (free_abelian_group {P | curve_place (k,l) h P})
                    (curve_principal_divisors (k,l) h INTER
                     {c | curve_divisor_degree (k,l) h c = &0})
                    (curve_divisor_pullback (k,l0,l) hz be
                      (@d. d IN
                           right_coset
                            (free_abelian_group
                              {P | curve_place (k,l0) hz P})
                            (curve_principal_divisors (k,l0) hz INTER
                             {c | curve_divisor_degree (k,l0) hz c = &0})
                            (curve_divisor_pushforward (l0,l) al
                              (@d. d IN x))))) /\
                 curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                   (curve_cover_nodes m (xs,xt))
                  (right_coset
                    (free_abelian_group {P | curve_place (k,l) h P})
                    (curve_principal_divisors (k,l) h INTER
                     {c | curve_divisor_degree (k,l) h c = &0})
                    (curve_divisor_pullback (k,l0,l) hz be
                      (@d. d IN
                           right_coset
                            (free_abelian_group
                              {P | curve_place (k,l0) hz P})
                            (curve_principal_divisors (k,l0) hz INTER
                             {c | curve_divisor_degree (k,l0) hz c = &0})
                            (curve_divisor_pushforward (l0,l) al
                              (@d. d IN x))))) =
                 group_id
                  (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov cov0 fea sla fph1 fph2 ma1 ma2 ppa pp1 pp2 \
             feb slb fps1 fps2 mb1 mb2 fib fi1 fi2 deg" THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN INTRO_TAC "gx px" THEN
  USE_THEN "cov0" (fun th -> ASSUME_TAC(el 0 (CONJUNCTS
    (MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th)))) THEN
  USE_THEN "cov" (fun th -> USE_THEN "gx" (fun g -> ASSUME_TAC
   (MATCH_MP (MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 th) g))) THEN
  ABBREV_TAC
   `y = right_coset
         (free_abelian_group {P | curve_place (k,l0) (hz:A->D) P})
         (curve_principal_divisors (k,l0) hz INTER
          {c | curve_divisor_degree (k,l0) hz c = &0})
         (curve_divisor_pushforward (l0,l) (al:D->B) (@d. d IN x))` THEN
  (* y is a class of Pic0 of l0 with trivial specialization *)
  MP_TAC(ISPECL [`k:A ring`; `l0:D ring`; `l:B ring`; `hz:A->D`; `h:A->B`;
                 `al:D->B`] CURVE_PIC0_PUSHFORWARD_BASE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[GROUP_HOMOMORPHISM] o
    CONJUNCT1) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `x:(B->bool)frag->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL CURVE_COVER_CHART_PUSHFORWARD_TORIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:(B->bool)frag->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* its pull back: good, with the neutral element as specialization *)
  MP_TAC(SPEC_ALL CURVE_COVER_CHART_PULLBACK_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `y:(D->bool)frag->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL CURVE_COVER_CHART_PULLBACK_GOOD_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `y:(D->bool)frag->bool`) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

the_interface := mg_cover_one_pull_saved_interface;;
type_invention_error := mg_cover_one_pull_saved_tie;;
