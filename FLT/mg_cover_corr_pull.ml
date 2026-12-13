(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE TRANSPORT OF THE GLUING *)
(* DATA UNDER ONE MORPHISM OF COVERINGS, THE COVERING WITH THE CHARTS        *)
(* EXCHANGED, AND AUTOMORPHISMS WITHOUT AND WITH EXCHANGE OF THE CHARTS.     *)
(*                                                                           *)
(* The setting of FLT/mg_cover_corr.ml: function fields l and l' over a      *)
(* valued field k, each with a covering by two component charts and annuli,  *)
(* and a morphism al of the coverings over an automorphism tg of k that      *)
(* keeps the absolute value, with its residue maps ph1, ph2 and its map pe   *)
(* of the crossings. In FLT/mg_cover_corr_transport.ml a correspondence      *)
(* (two morphisms over one tg) acts on the gluing data without a twist; one  *)
(* morphism alone acts with the twist by tg, and this is the case of a       *)
(* semilinear automorphism (a Frobenius element, an element of inertia).     *)
(*                                                                           *)
(* 1. THE TRANSPORT (curve_cover_unit_pullback, curve_cover_glue_pullback).  *)
(*    A triple (d1,d2,u) of the gluing group of the residue curve goes to    *)
(*    the pull backs of d1, d2 along ph1, ph2 and, at a node pair of the     *)
(*    upper covering, to the image under ph1 of the unit at the pair of the  *)
(*    restrictions of its two nodes: at the pair of the crossing e that is   *)
(*    ph1 (u (pair of pe e)) (CURVE_COVER_UNIT_PULLBACK_NODE). On the        *)
(*    constants of the residue curve ph1 and ph2 agree, map them into the    *)
(*    constants of the upper residue curve and respect units, products and   *)
(*    quotients (CURVE_COVER_MORPHISM_CONSTANTS).                            *)
(*    CURVE_COVER_GLUE_PULLBACK_HOMOMORPHISM: the transport is a             *)
(*    homomorphism of the gluing groups. CURVE_COVER_GLUE_PULLBACK_          *)
(*    PRINCIPAL: it maps principal admissible triples to principal           *)
(*    admissible triples (the divisor of f goes to the divisor of ph f, the  *)
(*    value of ph f at a node above a node is the image of the value of f:   *)
(*    CURVE_HAS_VALUE_RESTRICT; no separability is needed).                  *)
(*    CURVE_COVER_GLUE_PULLBACK_CLASS: it respects the classes of the glued  *)
(*    Pic0. CURVE_COVER_PULLBACK_SP_TRANSPORT: for a good class x of Pic0 of *)
(*    l and ANY admissible triple t in the class SP x, the specialization of *)
(*    the pull back of x is the class of the transport of t (given the       *)
(*    fundamental identity of al; CURVE_COVER_PULLBACK_SP is the case of     *)
(*    the gluing datum of an admissible divisor). CURVE_COVER_PULLBACK_SP_   *)
(*    NODE_UNIT: node units go to node units. CURVE_COVER_GLUE_PULLBACK_SP_  *)
(*    ADMISSIBLE: the transport of a triple of SP x is admissible.           *)
(* 2. THE EXCHANGED COVERING (CURVE_TWO_COMPONENT_COVERING_EXCHANGE).        *)
(*    Admissible divisors and good classes do not depend on the order of     *)
(*    the charts. CURVE_COVER_SP_EXCHANGE: if SP x is the class of           *)
(*    (d1,d2,u), the specialization of x for the exchanged covering is the   *)
(*    class of (d2,d1,p |-> the inverse of u (SND p,FST p)): the two         *)
(*    divisors change places and the units are inverted (a principal triple  *)
(*    with the values a, b of its two functions has the unit a / b, the      *)
(*    exchanged one b / a).                                                  *)
(* 3. AUTOMORPHISMS. A semilinear automorphism sg of l is a finite separable *)
(*    extension, so it has the fundamental identity, and the pull back of a  *)
(*    divisor along sg is its image under sg (CURVE_FUNDAMENTAL_IDENTITY_    *)
(*    AUTOMORPHISM, CURVE_DIVISOR_PULLBACK_SEMILINEAR). CURVE_COVER_         *)
(*    SEMILINEAR_MORPHISM_SP_TRANSPORT: if sg is a morphism of the covering  *)
(*    to a second covering of l, the image sg x of a good class x is good    *)
(*    for the second covering and its specialization there is the class of   *)
(*    the transport of any admissible triple of SP x.                        *)
(*    CURVE_COVER_AUTOMORPHISM_SP_TRANSPORT, _SP_NODE_UNIT: an automorphism  *)
(*    of the covering that keeps the charts (CURVE_COVER_AUTOMORPHISM_       *)
(*    MORPHISM); a node unit u goes to the node unit with the value          *)
(*    ph1 (u (pair of e)) at the pair of pe e: the unit moves with the       *)
(*    crossing and is twisted by ph1 (for a Frobenius element of a residue   *)
(*    field with q elements it is raised to the q-th power).                 *)
(*    CURVE_COVER_SWAP_SP_TRANSPORT, _SP_NODE_UNIT: an automorphism that is  *)
(*    a morphism of the covering to the exchanged covering (an automorphism  *)
(*    that exchanges the charts); the two transported divisors change        *)
(*    places and the transported unit is inverted: a node unit u goes to     *)
(*    the node unit with the value the inverse of ph1 (u (pair of pq e)) at  *)
(*    the pair of e, pq the map of the crossings of the morphism.            *)
(*                                                                           *)
(* The file needs FLT/mg_cover_corr_transport.ml; its text is read with      *)
(* num on top, then real, then int, and the interface and                    *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

let mg_cover_corr_pull_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_corr_transport.ml";;
type_invention_error := true;;

let mg_cover_corr_pull_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The pull back of a divisor along a semilinear automorphism sg (over an    *)
(* automorphism tg of the constants) is its image under sg; the              *)
(* fundamental identity of an automorphism.                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_PULLBACK_SEMILINEAR = prove
 (`!k l (h:A->B) sg tg d.
        field_extension (k,l) h /\ ring_automorphism l sg /\
        ring_automorphism k tg /\
        (!c. c IN ring_carrier k ==> sg(h c) = h(tg c)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> curve_divisor_pullback (k,l,l) h sg d =
            frag_extend (frag_of o IMAGE sg) d`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe asg atg sl dd" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `finite_extension (l:B ring,l) (sg:B->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) ((sg:B->B) o (h:A->B)) w <=> curve_place (k,l) h w`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `IMAGE (tg:A->A) (ring_carrier k) = ring_carrier k`
    (LABEL_TAC "tgk") THENL
     [USE_THEN "atg" (MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM o
        GEN_REWRITE_RULE I [ring_automorphism]) THEN
      SIMP_TAC[ring_epimorphism];
      ALL_TAC] THEN
    REWRITE_TAC[curve_place; o_THM] THEN X_GEN_TAC `w:B->bool` THEN
    SUBGOAL_THEN
     `(!c. c IN ring_carrier k ==> (sg:B->B) ((h:A->B) c) IN w) <=>
      (!c. c IN ring_carrier k ==> h c IN w)`
     (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "tgk" (MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE] THEN USE_THEN "sl" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "asg" (X_CHOOSE_TAC `u:B->B` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f")) THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_DIVISOR_EQ)
  THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `tg:A->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "f" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) w`)) THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier l /\ (sg:B->B) x IN w} = IMAGE (u:B->B) w`
  (LABEL_TAC "eqw") THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_ISOMORPHISMS_IMAGE_PREIMAGE THEN
    ASM_SMT_TAC[RING_ISOMORPHISMS_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) (IMAGE (u:B->B) w)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE_INVERSE THEN
    MAP_EVERY EXISTS_TAC [`sg:B->B`; `tg:A->A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (sg:B->B) (IMAGE u w) = w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `sg:B->B`; `u:B->B`; `w:B->bool`]
      RING_ISOMORPHISMS_IMAGE_INVERSE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index
     (subring_generated l {x | x IN ring_carrier l /\ (sg:B->B) x IN w},
      subring_generated l w) sg
     {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} = 1`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC o
      MATCH_MP CURVE_ORD_EQ_1 o
      check (fun th ->
        concl th = `curve_place (k,l) (h:A->B) (IMAGE (u:B->B) w)`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `IMAGE (u:B->B) w`; `w:B->bool`; `x:B`]
      CURVE_ORD_RESTRICT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN
      USE_THEN "eqw" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `IMAGE (u:B->B) w`; `x:B`] CURVE_ORD_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_MUL_LID] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `d:(B->bool)frag`; `IMAGE (u:B->B) w`]
    CURVE_DIVISOR_IMAGE_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

let CURVE_FUNDAMENTAL_IDENTITY_AUTOMORPHISM = prove
 (`!k l (h:A->B) sg.
        field_extension (k,l) h /\ ring_automorphism l sg
        ==> curve_fundamental_identity (k,l,l) h sg`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MATCH_MP_TAC CURVE_FUNDAMENTAL_IDENTITY_SEPARABLE THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM;
    MATCH_MP_TAC SEPARABLE_EXTENSION_ISOMORPHISM] THEN
  ASM_REWRITE_TAC[GSYM ring_automorphism]);;

(* ------------------------------------------------------------------------- *)
(* The transport of the gluing data under ONE morphism of coverings (the     *)
(* pull back): the two divisors are pulled back along the residue maps, and  *)
(* the unit at a node pair of the upper covering is the image under ph1 of   *)
(* the unit at the pair of the restrictions of its two nodes (ph1 and ph2    *)
(* agree on the constants of the residue curve: both act as the automorphism *)
(* of the base field does).                                                  *)
(* ------------------------------------------------------------------------- *)

let curve_cover_unit_pullback = new_definition
 `curve_cover_unit_pullback (fb:C ring)
        (gs':(E->bool)#(E->bool)->bool) (ph1:C->E,ph2:C->E)
        (u:(C->bool)#(C->bool)->C) =
        RESTRICTION gs'
         (\x. ph1 (u ({c | c IN ring_carrier fb /\ ph1 c IN FST x},
                      {c | c IN ring_carrier fb /\ ph2 c IN SND x})))`;;

let curve_cover_glue_pullback = new_definition
 `curve_cover_glue_pullback (fb:C ring,s:A->C) (v:A->bool) (fb':E ring)
        (gs':(E->bool)#(E->bool)->bool) (ph1:C->E,ph2:C->E)
        (t:(C->bool)frag#(C->bool)frag#((C->bool)#(C->bool)->C)) =
        (curve_divisor_pullback
          (subfield_generated fb (IMAGE s v),fb,fb') I ph1 (FST t),
         curve_divisor_pullback
          (subfield_generated fb (IMAGE s v),fb,fb') I ph2 (FST(SND t)),
         curve_cover_unit_pullback fb gs' (ph1,ph2) (SND(SND t)))`;;


(* ========================================================================= *)
(* THE TRANSPORT OF THE GLUING DATA UNDER ONE MORPHISM.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The first residue map of a morphism of coverings on the constants of the  *)
(* residue curve: it maps them into the constants of the upper residue       *)
(* curve, agrees there with the second residue map (both act as the          *)
(* automorphism of the base field does), and respects units, products and    *)
(* quotients.                                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_MORPHISM_CONSTANTS = prove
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
     ==> (!c. c IN ring_carrier (subfield_generated fb (IMAGE s v))
              ==> ph1 c IN
                  ring_carrier (subfield_generated fb' (IMAGE s' v)) /\
                  ph2 c = ph1 c) /\
         (!c. ring_unit (subfield_generated fb (IMAGE s v)) c
              ==> ring_unit (subfield_generated fb' (IMAGE s' v)) (ph1 c)) /\
         (!c d. c IN ring_carrier (subfield_generated fb (IMAGE s v)) /\
                d IN ring_carrier (subfield_generated fb (IMAGE s v))
                ==> ph1 (ring_mul (subfield_generated fb (IMAGE s v)) c d) =
                    ring_mul (subfield_generated fb' (IMAGE s' v))
                             (ph1 c) (ph1 d)) /\
         (!c d. ring_unit (subfield_generated fb (IMAGE s v)) c /\
                ring_unit (subfield_generated fb (IMAGE s v)) d
                ==> ph1 (ring_div (subfield_generated fb (IMAGE s v)) c d) =
                    ring_div (subfield_generated fb' (IMAGE s' v))
                             (ph1 c) (ph1 d)) /\
         ph1 (ring_1 fb) = ring_1 fb'`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                  (CONJ c (CONJ cp mo))) in
      LABEL_TAC "c1" (el 8 ths) THEN LABEL_TAC "c2" (el 9 ths) THEN
      ASSUME_TAC(el 10 ths)))) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    ASSUME_TAC(el 7 ths)) THEN
  USE_THEN "covp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    ASSUME_TAC(el 7 ths)) THEN
  SUBGOAL_THEN `!a:A. a IN v ==> tg a IN v` (LABEL_TAC "tgv") THENL
   [USE_THEN "cov" (fun c -> USE_THEN "mor" (fun mo ->
      let b = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE c)
      and f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS c)
      and mb = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_BASE mo) in
      ACCEPT_TAC(CONJUNCT1(MATCH_MP ABSOLUTE_VALUE_AUTOMORPHISM_UNIT_BALL
       (CONJ (el 6 b) (CONJ (el 13 f) (CONJ (el 1 mb) (el 3 mb))))))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (subfield_generated fb (IMAGE (s:A->C) v)) /\
    field (subfield_generated fb' (IMAGE (s':A->E) v))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (fb,fb') (ph1:C->E) /\
    ring_homomorphism (fb,fb') (ph1:C->E)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; FIELD_EXTENSION_IMP_MONOMORPHISM;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier (subfield_generated fb (IMAGE (s:A->C) v))
        ==> c IN ring_carrier fb`
  (LABEL_TAC "kfb") THENL
   [MP_TAC(ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier (subfield_generated fb (IMAGE (s:A->C) v))
        ==> (ph1:C->E) c IN
            ring_carrier (subfield_generated fb' (IMAGE (s':A->E) v)) /\
            (ph2:C->E) c = ph1 c`
  (LABEL_TAC "k1") THENL
   [USE_THEN "cov" (fun th -> REWRITE_TAC
     [el 10 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))]) THEN
    USE_THEN "covp" (fun th -> REWRITE_TAC
     [el 10 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))]) THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(tg:A->A) a` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. ring_unit (subfield_generated fb (IMAGE (s:A->C) v)) c
        ==> ring_unit (subfield_generated fb' (IMAGE (s':A->E) v))
                      ((ph1:C->E) c)`
  (LABEL_TAC "k2") THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
    X_GEN_TAC `c:C` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`fb:C ring`; `fb':E ring`; `ph1:C->E`; `c:C`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d. c IN ring_carrier (subfield_generated fb (IMAGE (s:A->C) v)) /\
          d IN ring_carrier (subfield_generated fb (IMAGE (s:A->C) v))
          ==> (ph1:C->E)
                (ring_mul (subfield_generated fb (IMAGE (s:A->C) v)) c d) =
              ring_mul (subfield_generated fb' (IMAGE (s':A->E) v))
                       (ph1 c) (ph1 d)`
  (LABEL_TAC "k3") THENL
   [REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d. ring_unit (subfield_generated fb (IMAGE (s:A->C) v)) c /\
          ring_unit (subfield_generated fb (IMAGE (s:A->C) v)) d
          ==> (ph1:C->E)
                (ring_div (subfield_generated fb (IMAGE (s:A->C) v)) c d) =
              ring_div (subfield_generated fb' (IMAGE (s':A->E) v))
                       (ph1 c) (ph1 d)`
  (LABEL_TAC "k4") THENL
   [MAP_EVERY X_GEN_TAC [`c:C`; `d:C`] THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(ph1:C->E) d IN
      ring_carrier (subfield_generated fb' (IMAGE (s':A->E) v)) /\
      ~(ph1 d = ring_0 fb')`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`fb:C ring`; `fb':E ring`; `ph1:C->E`; `d:C`]
          RING_MONOMORPHISM_EQ_0) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[ring_div; CONJUNCT2 SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[RING_INV_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`fb:C ring`; `fb':E ring`; `ph1:C->E`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `d:C`) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "k1" ACCEPT_TAC; USE_THEN "k2" ACCEPT_TAC;
    USE_THEN "k3" ACCEPT_TAC; USE_THEN "k4" ACCEPT_TAC;
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1)]);;

(* ------------------------------------------------------------------------- *)
(* The pull back of a family of units at the node pair of a crossing e of    *)
(* the upper covering: the image under ph1 of the unit at the node pair of   *)
(* the crossing pe e. The pull back of the family of units 1.                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_UNIT_PULLBACK_NODE = prove
 (`!k l (h:A->B) abv (fb:C ring) w1 r1 dom1 pm1 w2 r2 dom2 pm2 m adom
    xs xt (l':D ring) h' (fb':E ring) w1' r1' dom1' pm1' w2' r2' dom2'
    pm2' m' adom' xs' xt' ph1 ph2 pe al tg.
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg)
     ==> !u e. e < m'
               ==> curve_cover_unit_pullback fb
                     (curve_cover_nodes m' (xs',xt')) (ph1,ph2) u
                     (xs' e,xt' e) =
                   ph1 (u (xs (pe e),xt (pe e)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "pex" o el 2 o CONJUNCTS o
    MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS) THEN
  MAP_EVERY X_GEN_TAC [`u:(C->bool)#(C->bool)->C`; `e:num`] THEN
  DISCH_TAC THEN
  REWRITE_TAC[curve_cover_unit_pullback; RESTRICTION;
              IN_CURVE_COVER_NODES] THEN
  SUBGOAL_THEN
   `?e'. e' < m' /\
         ((xs':num->E->bool) e,(xt':num->E->bool) e) = (xs' e',xt' e')`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_INSTANCES_TAC ["pex",SPEC `e:num`] [] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN REFL_TAC);;

let CURVE_COVER_UNIT_PULLBACK_ONE = prove
 (`!k l (h:A->B) abv (fb:C ring) w1 r1 dom1 pm1 w2 r2 dom2 pm2 m adom
    xs xt (l':D ring) h' (fb':E ring) w1' r1' dom1' pm1' w2' r2' dom2'
    pm2' m' adom' xs' xt' ph1 ph2 pe al tg.
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg) /\
     ph1 (ring_1 fb) = ring_1 fb'
     ==> curve_cover_unit_pullback fb
           (curve_cover_nodes m' (xs',xt')) (ph1,ph2)
           (RESTRICTION (curve_cover_nodes m (xs,xt)) (\x. ring_1 fb)) =
         RESTRICTION (curve_cover_nodes m' (xs',xt')) (\x. ring_1 fb')`,
  REPEAT GEN_TAC THEN INTRO_TAC "mor one" THEN
  USE_THEN "mor" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS th) in
    LABEL_TAC "pem" (el 0 ths) THEN LABEL_TAC "pex" (el 2 ths)) THEN
  REWRITE_TAC[curve_cover_unit_pullback; RESTRICTION_EXTENSION;
              FORALL_IN_CURVE_COVER_NODES] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  ASM_INSTANCES_TAC ["pex",SPEC `e:num`] [] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[RESTRICTION; IN_CURVE_COVER_NODES] THEN
  SUBGOAL_THEN
   `?e'. e' < m /\
         ((xs:num->C->bool) (pe (e:num)),(xt:num->C->bool) (pe e)) =
         (xs e',xt e')`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXISTS_TAC `(pe:num->num) e` THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* The transport under one morphism is a homomorphism of the gluing groups.  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GLUE_PULLBACK_HOMOMORPHISM = prove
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
     ==> group_homomorphism
          (curve_gluing_group (subfield_generated fb (IMAGE s v),fb) I
             (curve_cover_nodes m (xs,xt)),
           curve_gluing_group (subfield_generated fb' (IMAGE s' v),fb') I
             (curve_cover_nodes m' (xs',xt')))
          (curve_cover_glue_pullback (fb,s) v fb'
             (curve_cover_nodes m' (xs',xt')) (ph1,ph2))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                  (CONJ c (CONJ cp mo)))
      and cs = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CONSTANTS
                  (CONJ c (CONJ cp mo))) in
      MAP_EVERY ASSUME_TAC [el 10 ths; el 11 ths; el 12 ths; el 16 ths] THEN
      LABEL_TAC "k2" (el 1 cs) THEN LABEL_TAC "k3" (el 2 cs)))) THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC
   (el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  USE_THEN "mor" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS th) in
    LABEL_TAC "pem" (el 0 ths) THEN LABEL_TAC "pex" (el 2 ths)) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`d1:(C->bool)frag`; `d2:(C->bool)frag`;
      `u:(C->bool)#(C->bool)->C`] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
     [curve_gluing_group; PROD_GROUP; IN_CROSS; PRODUCT_GROUP;
      cartesian_product; IN_ELIM_THM; UNIT_GROUP;
      FORALL_IN_CURVE_COVER_NODES]) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
      `I:C->C`; `ph1:C->E`; `d1:(C->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
      `I:C->C`; `ph2:C->E`; `d2:(C->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    REWRITE_TAC[curve_cover_glue_pullback; curve_gluing_group;
                PROD_GROUP; IN_CROSS; PRODUCT_GROUP; UNIT_GROUP] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[curve_cover_unit_pullback; RESTRICTION_IN_CARTESIAN_PRODUCT;
                FORALL_IN_CURVE_COVER_NODES; IN_ELIM_THM] THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    REMOVE_THEN "pex" (fun th -> MAP_EVERY (SUBST1_TAC o SYM)
     (CONJUNCTS(MP (SPEC `e:num` th) (ASSUME `(e:num) < m'`)))) THEN
    USE_THEN "k2" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`d1:(C->bool)frag`; `d2:(C->bool)frag`;
    `u:(C->bool)#(C->bool)->C`] THEN
  MAP_EVERY X_GEN_TAC
   [`d1':(C->bool)frag`; `d2':(C->bool)frag`;
    `u':(C->bool)#(C->bool)->C`] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
   [curve_gluing_group; PROD_GROUP; IN_CROSS; PRODUCT_GROUP;
    cartesian_product; IN_ELIM_THM; UNIT_GROUP;
    FORALL_IN_CURVE_COVER_NODES]) THEN
  REWRITE_TAC[cgp_gluing_ops; curve_cover_glue_pullback; PAIR_EQ] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
    `I:C->C`; `ph1:C->E`] CURVE_DIVISOR_PULLBACK_LINEAR) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
    `I:C->C`; `ph2:C->E`] CURVE_DIVISOR_PULLBACK_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[curve_cover_unit_pullback; RESTRICTION_EXTENSION;
              FORALL_IN_CURVE_COVER_NODES] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((xs':num->E->bool) e,(xt':num->E->bool) e) IN
    curve_cover_nodes m' (xs',xt') /\
    ((xs:num->C->bool) (pe (e:num)),(xt:num->C->bool) (pe e)) IN
    curve_cover_nodes m (xs,xt)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_CURVE_COVER_NODES] THEN CONJ_TAC THENL
     [EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `(pe:num->num) e` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
  REMOVE_THEN "pex" (fun th -> MAP_EVERY (SUBST1_TAC o SYM)
     (CONJUNCTS(MP (SPEC `e:num` th) (ASSUME `(e:num) < m'`)))) THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
  USE_THEN "k3" MATCH_MP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_SIMP_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The transport under one morphism of a principal admissible triple is      *)
(* principal and admissible (no separability is asked): the divisors of f1,  *)
(* f2 go to the divisors of ph1 f1, ph2 f2, whose values at the nodes of a   *)
(* crossing e of the upper covering are the images under ph1 (= ph2 on the   *)
(* constants) of the values of f1, f2 at the nodes of the crossing pe e.     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GLUE_PULLBACK_PRINCIPAL = prove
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
     ==> !t. t IN curve_glued_principal
                   (subfield_generated fb (IMAGE s v),fb) I
                   (curve_cover_nodes m (xs,xt)) /\
             t IN curve_glued_admissible
                   (subfield_generated fb (IMAGE s v),fb) I
                   (curve_cover_nodes m (xs,xt))
             ==> curve_cover_glue_pullback (fb,s) v fb'
                   (curve_cover_nodes m' (xs',xt')) (ph1,ph2) t IN
                 curve_glued_principal
                   (subfield_generated fb' (IMAGE s' v),fb') I
                   (curve_cover_nodes m' (xs',xt')) /\
                 curve_cover_glue_pullback (fb,s) v fb'
                   (curve_cover_nodes m' (xs',xt')) (ph1,ph2) t IN
                 curve_glued_admissible
                   (subfield_generated fb' (IMAGE s' v),fb') I
                   (curve_cover_nodes m' (xs',xt'))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                  (CONJ c (CONJ cp mo)))
      and cs = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CONSTANTS
                  (CONJ c (CONJ cp mo))) in
      MAP_EVERY ASSUME_TAC [el 10 ths; el 11 ths; el 12 ths; el 16 ths] THEN
      LABEL_TAC "k1" (el 0 cs) THEN LABEL_TAC "k2" (el 1 cs) THEN
      LABEL_TAC "k4" (el 3 cs) THEN
      LABEL_TAC "hom" (MATCH_MP CURVE_COVER_GLUE_PULLBACK_HOMOMORPHISM
                  (CONJ c (CONJ cp mo)))))) THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC
     (el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    LABEL_TAC "npl"
     (REWRITE_RULE[FORALL_IN_CURVE_COVER_NODES]
       (CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th)))) THEN
  USE_THEN "covp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    ASSUME_TAC(el 8 ths) THEN LABEL_TAC "hpp" (el 11 ths) THEN
    LABEL_TAC "nplp"
     (REWRITE_RULE[FORALL_IN_CURVE_COVER_NODES]
       (CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th)))) THEN
  USE_THEN "mor" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS th) in
    LABEL_TAC "pem" (el 0 ths) THEN LABEL_TAC "pex" (el 2 ths)) THEN
  SUBGOAL_THEN
   `field_extension (fb,fb') (ph1:C->E) /\
    field_extension (fb,fb') (ph2:C->E)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`d1:(C->bool)frag`; `d2:(C->bool)frag`;
    `u:(C->bool)#(C->bool)->C`] THEN
  INTRO_TAC "tp ta" THEN
  USE_THEN "ta" (MP_TAC o REWRITE_RULE
   [curve_glued_admissible; IN_ELIM_THM; FORALL_IN_CURVE_COVER_NODES]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tc")
   (LABEL_TAC "nm" o CONJUNCT2 o CONJUNCT2)) THEN
  (* the image is a triple of the upper gluing group *)
  USE_THEN "hom" (fun hom -> USE_THEN "tc" (fun tc -> LABEL_TAC "pc"
   (MATCH_MP (CONJUNCT1(REWRITE_RULE
      [GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] hom)) tc))) THEN
  (* the two functions and their values at the nodes *)
  USE_THEN "tp" (MP_TAC o REWRITE_RULE
   [curve_glued_principal; IN_ELIM_THM; FORALL_IN_CURVE_COVER_NODES;
    I_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:C` (X_CHOOSE_THEN `f2:C`
     (X_CHOOSE_THEN `a:(C->bool)#(C->bool)->C`
       (X_CHOOSE_THEN `b:(C->bool)#(C->bool)->C` MP_TAC))) o CONJUNCT2) THEN
  INTRO_TAC "f1c f1z f2c f2z dv nv" THEN
  SUBGOAL_THEN
   `(!w. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I w
         ==> dest_frag (d1:(C->bool)frag) w = curve_ord fb w (f1:C)) /\
    (!w. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I w
         ==> dest_frag (d2:(C->bool)frag) w = curve_ord fb w (f2:C))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((ph1:C->E) f1 IN ring_carrier fb' /\ ~(ph1 f1 = ring_0 fb')) /\
    ((ph2:C->E) f2 IN ring_carrier fb' /\ ~(ph2 f2 = ring_0 fb'))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`ph1:C->E`; `fb:C ring`; `fb':E ring`]
        FIELD_EXTENSION_CARRIER) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`fb:C ring`; `fb':E ring`; `ph1:C->E`; `f1:C`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM];
      MATCH_MP_TAC(ISPECL [`ph2:C->E`; `fb:C ring`; `fb':E ring`]
        FIELD_EXTENSION_CARRIER) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`fb:C ring`; `fb':E ring`; `ph2:C->E`; `f2:C`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM]];
    ALL_TAC] THEN
  (* the two pulled back divisors: divisors of ph1 f1, ph2 f2 *)
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
    `I:C->C`; `ph1:C->E`; `d1:(C->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
    `I:C->C`; `ph2:C->E`; `d2:(C->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fm2")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fm1")) THEN
  (* no mass at the nodes *)
  SUBGOAL_THEN
   `!e. e < m'
        ==> dest_frag
             (curve_divisor_pullback
               (subfield_generated fb (IMAGE (s:A->C) v),fb,fb') I
               (ph1:C->E) d1)
             ((xs':num->E->bool) e) = &0 /\
            dest_frag
             (curve_divisor_pullback
               (subfield_generated fb (IMAGE (s:A->C) v),fb,fb') I
               (ph2:C->E) d2)
             ((xt':num->E->bool) e) = &0`
  (LABEL_TAC "nmp") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "fm1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "fm2" (fun th -> REWRITE_TAC[th]) THEN
    REMOVE_THEN "pex" (fun th -> MAP_EVERY (SUBST1_TAC o SYM)
     (CONJUNCTS(MP (SPEC `e:num` th) (ASSUME `(e:num) < m'`)))) THEN
    SUBGOAL_THEN `(pe:num->num) e < m` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[INT_MUL_RZERO; COND_ID];
    ALL_TAC] THEN
  REMOVE_THEN "fm1" (K ALL_TAC) THEN REMOVE_THEN "fm2" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(!w. curve_place (subfield_generated fb' (IMAGE (s':A->E) v),fb') I w
         ==> dest_frag
              (curve_divisor_pullback
                (subfield_generated fb (IMAGE (s:A->C) v),fb,fb') I
                (ph1:C->E) d1) w = curve_ord fb' w (ph1 (f1:C))) /\
    (!w. curve_place (subfield_generated fb' (IMAGE (s':A->E) v),fb') I w
         ==> dest_frag
              (curve_divisor_pullback
                (subfield_generated fb (IMAGE (s:A->C) v),fb,fb') I
                (ph2:C->E) d2) w = curve_ord fb' w (ph2 (f2:C)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `y:E->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_DIVISOR_PULLBACK_ORD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* they have degree 0 *)
  SUBGOAL_THEN
   `curve_divisor_degree (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
      (curve_divisor_pullback
        (subfield_generated fb (IMAGE (s:A->C) v),fb,fb') I (ph1:C->E) d1) =
    &0 /\
    curve_divisor_degree (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
      (curve_divisor_pullback
        (subfield_generated fb (IMAGE (s:A->C) v),fb,fb') I (ph2:C->E) d2) =
    &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "hpp" (MP_TAC o SPEC `(ph1:C->E) f1` o
        REWRITE_RULE[curve_has_principal_divisors]);
      USE_THEN "hpp" (MP_TAC o SPEC `(ph2:C->E) f2` o
        REWRITE_RULE[curve_has_principal_divisors])] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `dv0:(E->bool)frag` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rand(lhs(concl th)) = `dv0:(E->bool)frag`)) THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`subfield_generated fb' (IMAGE (s':A->E) v)`; `fb':E ring`; `I:E->E`]
     CURVE_DIVISOR_EQ) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the values at the nodes of the upper covering *)
  SUBGOAL_THEN
   `!e. e < m'
        ==> ring_unit (subfield_generated fb' (IMAGE (s':A->E) v))
              ((ph1:C->E) (a ((xs:num->C->bool) (pe e),
                              (xt:num->C->bool) (pe e)))) /\
            ring_unit (subfield_generated fb' (IMAGE (s':A->E) v))
              (ph1 (b (xs (pe e),xt (pe e)))) /\
            ph1 (f1:C) IN (xs':num->E->bool) e /\
            (ph1 (a (xs (pe e),xt (pe e))) = ph1 f1 \/
             ~(ring_inv fb'
                (ring_sub fb' (ph1 (a (xs (pe e),xt (pe e)))) (ph1 f1)) IN
               xs' e)) /\
            (ph2:C->E) (f2:C) IN (xt':num->E->bool) e /\
            (ph1 (b (xs (pe e),xt (pe e))) = ph2 f2 \/
             ~(ring_inv fb'
                (ring_sub fb' (ph1 (b (xs (pe e),xt (pe e)))) (ph2 f2)) IN
               xt' e)) /\
            ph1 ((u:(C->bool)#(C->bool)->C) (xs (pe e),xt (pe e))) =
            ring_div (subfield_generated fb' (IMAGE (s':A->E) v))
              (ph1 (a (xs (pe e),xt (pe e))))
              (ph1 (b (xs (pe e),xt (pe e))))`
  (LABEL_TAC "nvp") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    REMOVE_THEN "pex" (fun th -> MAP_EVERY (ASSUME_TAC o SYM)
     (CONJUNCTS(MP (SPEC `e:num` th) (ASSUME `(e:num) < m'`)))) THEN
    SUBGOAL_THEN `(pe:num->num) e < m` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "nv" (MP_TAC o C MP (ASSUME `(pe:num->num) e < m`) o
      SPEC `(pe:num->num) e`) THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs; el 4 cs] THEN
      LABEL_TAC "h1" (el 3 cs) THEN LABEL_TAC "h2" (el 5 cs) THEN
      LABEL_TAC "hu" (el 6 cs)) THEN
    SUBGOAL_THEN
     `(a:(C->bool)#(C->bool)->C)
        ((xs:num->C->bool) (pe (e:num)),(xt:num->C->bool) (pe e)) IN
      ring_carrier (subfield_generated fb (IMAGE (s:A->C) v)) /\
      (b:(C->bool)#(C->bool)->C) (xs (pe e),xt (pe e)) IN
      ring_carrier (subfield_generated fb (IMAGE (s:A->C) v))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(ph2:C->E) ((b:(C->bool)#(C->bool)->C)
        ((xs:num->C->bool) (pe (e:num)),(xt:num->C->bool) (pe e))) =
      (ph1:C->E) (b (xs (pe e),xt (pe e))) /\
      ph1 ((a:(C->bool)#(C->bool)->C) (xs (pe e),xt (pe e))) IN
      ring_carrier (subfield_generated fb' (IMAGE (s':A->E) v)) /\
      ph1 (b (xs (pe e),xt (pe e))) IN
      ring_carrier (subfield_generated fb' (IMAGE (s':A->E) v))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xs:num->C->bool) (pe (e:num))) /\
      curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xt:num->C->bool) (pe (e:num))) /\
      curve_place (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
                  ((xs':num->E->bool) e) /\
      curve_place (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
                  ((xt':num->E->bool) e)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(ph1:C->E) f1 IN (xs':num->E->bool) e /\
      (ph2:C->E) f2 IN (xt':num->E->bool) e`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `(f1:C) IN (xs:num->C->bool) (pe (e:num))`;
        UNDISCH_TAC `(f2:C) IN (xt:num->C->bool) (pe (e:num))`] THEN
      FIRST_ASSUM(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    (* the values at the restrictions, then at the upper nodes *)
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) (pe (e:num))`; `f1:C`;
      `(a:(C->bool)#(C->bool)->C)
         ((xs:num->C->bool) (pe (e:num)),(xt:num->C->bool) (pe e))`]
     CURVE_HAS_VALUE_FORMS) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xt:num->C->bool) (pe (e:num))`; `f2:C`;
      `(b:(C->bool)#(C->bool)->C)
         ((xs:num->C->bool) (pe (e:num)),(xt:num->C->bool) (pe e))`]
     CURVE_HAS_VALUE_FORMS) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(LABEL_TAC "g2") THEN DISCH_THEN(LABEL_TAC "g1") THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
      `I:C->C`; `ph1:C->E`; `ph1:C->E`; `(xs':num->E->bool) e`; `f1:C`;
      `(a:(C->bool)#(C->bool)->C)
         ((xs:num->C->bool) (pe (e:num)),(xt:num->C->bool) (pe e))`]
     CURVE_HAS_VALUE_RESTRICT) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
      `I:C->C`; `ph2:C->E`; `ph2:C->E`; `(xt':num->E->bool) e`; `f2:C`;
      `(b:(C->bool)#(C->bool)->C)
         ((xs:num->C->bool) (pe (e:num)),(xt:num->C->bool) (pe e))`]
     CURVE_HAS_VALUE_RESTRICT) THEN
    ASM_REWRITE_TAC[I_THM; o_THM] THEN
    DISCH_THEN(LABEL_TAC "v2") THEN DISCH_THEN(LABEL_TAC "v1") THEN
    MP_TAC(ISPECL
     [`subfield_generated fb' (IMAGE (s':A->E) v)`; `fb':E ring`; `I:E->E`;
      `(xs':num->E->bool) e`; `(ph1:C->E) f1`;
      `(ph1:C->E) ((a:(C->bool)#(C->bool)->C)
         ((xs:num->C->bool) (pe (e:num)),(xt:num->C->bool) (pe e)))`]
     CURVE_HAS_VALUE_FORMS) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb' (IMAGE (s':A->E) v)`; `fb':E ring`; `I:E->E`;
      `(xt':num->E->bool) e`; `(ph2:C->E) f2`;
      `(ph1:C->E) ((b:(C->bool)#(C->bool)->C)
         ((xs:num->C->bool) (pe (e:num)),(xt:num->C->bool) (pe e)))`]
     CURVE_HAS_VALUE_FORMS) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "pex" (K ALL_TAC) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[curve_glued_principal; IN_ELIM_THM] THEN
    USE_THEN "pc" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[curve_cover_glue_pullback; FORALL_IN_CURVE_COVER_NODES;
                I_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`(ph1:C->E) f1`; `(ph2:C->E) f2`;
      `curve_cover_unit_pullback (fb:C ring)
         (curve_cover_nodes m' ((xs':num->E->bool),xt'))
         ((ph1:C->E),(ph2:C->E)) a`;
      `curve_cover_unit_pullback (fb:C ring)
         (curve_cover_nodes m' ((xs':num->E->bool),xt'))
         ((ph1:C->E),(ph2:C->E)) b`] THEN
    USE_THEN "mor" (fun th ->
      ASM_SIMP_TAC[MATCH_MP CURVE_COVER_UNIT_PULLBACK_NODE th]);
    REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM] THEN
    USE_THEN "pc" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[curve_cover_glue_pullback; FORALL_IN_CURVE_COVER_NODES] THEN
    ASM_SIMP_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* The transport under one morphism respects the classes of the glued Pic0.  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GLUE_PULLBACK_CLASS = prove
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
     ==> !t t'.
           t IN curve_glued_admissible
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt)) /\
           t' IN curve_glued_admissible
                   (subfield_generated fb (IMAGE s v),fb) I
                   (curve_cover_nodes m (xs,xt)) /\
           right_coset
            (curve_gluing_group
              (subfield_generated fb (IMAGE s v),fb) I
              (curve_cover_nodes m (xs,xt)))
            (curve_glued_principal
              (subfield_generated fb (IMAGE s v),fb) I
              (curve_cover_nodes m (xs,xt)) INTER
             curve_glued_admissible
              (subfield_generated fb (IMAGE s v),fb) I
              (curve_cover_nodes m (xs,xt))) t =
           right_coset
            (curve_gluing_group
              (subfield_generated fb (IMAGE s v),fb) I
              (curve_cover_nodes m (xs,xt)))
            (curve_glued_principal
              (subfield_generated fb (IMAGE s v),fb) I
              (curve_cover_nodes m (xs,xt)) INTER
             curve_glued_admissible
              (subfield_generated fb (IMAGE s v),fb) I
              (curve_cover_nodes m (xs,xt))) t'
           ==> right_coset
                (curve_gluing_group
                  (subfield_generated fb' (IMAGE s' v),fb') I
                  (curve_cover_nodes m' (xs',xt')))
                (curve_glued_principal
                  (subfield_generated fb' (IMAGE s' v),fb') I
                  (curve_cover_nodes m' (xs',xt')) INTER
                 curve_glued_admissible
                  (subfield_generated fb' (IMAGE s' v),fb') I
                  (curve_cover_nodes m' (xs',xt')))
                (curve_cover_glue_pullback (fb,s) v fb'
                   (curve_cover_nodes m' (xs',xt')) (ph1,ph2) t) =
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
                (curve_cover_glue_pullback (fb,s) v fb'
                   (curve_cover_nodes m' (xs',xt')) (ph1,ph2) t')`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  MAP_EVERY X_GEN_TAC
   [`t:(C->bool)frag#(C->bool)frag#((C->bool)#(C->bool)->C)`;
    `t':(C->bool)frag#(C->bool)frag#((C->bool)#(C->bool)->C)`] THEN
  INTRO_TAC "ta tb eq" THEN
  SUBGOAL_THEN
   `(curve_glued_principal (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       (curve_cover_nodes m (xs,xt)) INTER
     curve_glued_admissible (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       (curve_cover_nodes m (xs,xt))) subgroup_of
    curve_gluing_group (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       (curve_cover_nodes m (xs,xt)) /\
    (curve_glued_principal (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
       (curve_cover_nodes m' (xs',xt')) INTER
     curve_glued_admissible (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
       (curve_cover_nodes m' (xs',xt'))) subgroup_of
    curve_gluing_group (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
       (curve_cover_nodes m' (xs',xt'))`
  (CONJUNCTS_THEN2 (LABEL_TAC "sub") (LABEL_TAC "subp")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    REWRITE_TAC[cgp_admissible_subgroup] THEN
    MATCH_MP_TAC cgp_principal_subgroup THENL
     [USE_THEN "cov" (fun th -> REWRITE_TAC
       [el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th));
        CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th)]);
      USE_THEN "covp" (fun th -> REWRITE_TAC
       [el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th));
        CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th)])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `t IN group_carrier
          (curve_gluing_group (subfield_generated fb (IMAGE (s:A->C) v),fb) I
             (curve_cover_nodes m (xs,xt))) /\
    t' IN group_carrier
          (curve_gluing_group (subfield_generated fb (IMAGE (s:A->C) v),fb) I
             (curve_cover_nodes m (xs,xt)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "tc") (LABEL_TAC "td")) THENL
   [USE_THEN "ta" MP_TAC THEN USE_THEN "tb" MP_TAC THEN
    REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo ->
      LABEL_TAC "hom" (MATCH_MP CURVE_COVER_GLUE_PULLBACK_HOMOMORPHISM
        (CONJ c (CONJ cp mo)))))) THEN
  SUBGOAL_THEN
   `curve_cover_glue_pullback (fb:C ring,s:A->C) v (fb':E ring)
      (curve_cover_nodes m' ((xs':num->E->bool),xt'))
      ((ph1:C->E),(ph2:C->E)) t IN
    group_carrier
     (curve_gluing_group (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
        (curve_cover_nodes m' (xs',xt'))) /\
    curve_cover_glue_pullback (fb:C ring,s:A->C) v (fb':E ring)
      (curve_cover_nodes m' ((xs':num->E->bool),xt'))
      ((ph1:C->E),(ph2:C->E)) t' IN
    group_carrier
     (curve_gluing_group (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
        (curve_cover_nodes m' (xs',xt')))`
  (CONJUNCTS_THEN2 (LABEL_TAC "trc") (LABEL_TAC "trd")) THENL
   [USE_THEN "hom" (MP_TAC o CONJUNCT1 o
      REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]) THEN
    USE_THEN "tc" MP_TAC THEN USE_THEN "td" MP_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "eq" (fun eq -> USE_THEN "sub" (fun sub ->
    USE_THEN "tc" (fun a -> USE_THEN "td" (fun b ->
      LABEL_TAC "dn"
       (EQ_MP (MATCH_MP RIGHT_COSET_EQ (CONJ sub (CONJ a b))) eq))))) THEN
  USE_THEN "subp" (fun sub ->
    USE_THEN "trc" (fun a -> USE_THEN "trd" (fun b ->
      GEN_REWRITE_TAC I
       [MATCH_MP RIGHT_COSET_EQ (CONJ sub (CONJ a b))]))) THEN
  USE_THEN "hom" (fun hom ->
    USE_THEN "tc" (fun a -> USE_THEN "td" (fun b ->
      REWRITE_TAC[GSYM(MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_DIV hom)
                   (CONJ a b))]))) THEN
  REWRITE_TAC[IN_INTER] THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo -> MATCH_MP_TAC
     (MATCH_MP CURVE_COVER_GLUE_PULLBACK_PRINCIPAL
       (CONJ c (CONJ cp mo)))))) THEN
  USE_THEN "dn" MP_TAC THEN REWRITE_TAC[IN_INTER]);;

(* ------------------------------------------------------------------------- *)
(* THE SPECIALIZATION OF THE PULL BACK OF A GOOD CLASS: for a good class x   *)
(* and ANY admissible triple t in the class SP x, the specialization (in the *)
(* upper covering) of the pull back of x is the class of the transport of t. *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_PULLBACK_SP_TRANSPORT = prove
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
     ==> !x t. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) x /\
               t IN curve_glued_admissible
                      (subfield_generated fb (IMAGE s v),fb) I
                      (curve_cover_nodes m (xs,xt)) /\
               curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) (curve_cover_nodes m (xs,xt)) x =
               right_coset
                (curve_gluing_group
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt)))
                (curve_glued_principal
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt)) INTER
                 curve_glued_admissible
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt))) t
               ==> curve_cover_sp (k,l') h' v (fb',s') (dom1',pm1')
                     (dom2',pm2') (curve_cover_nodes m' (xs',xt'))
                    (right_coset
                      (free_abelian_group {P | curve_place (k,l') h' P})
                      (curve_principal_divisors (k,l') h' INTER
                       {c | curve_divisor_degree (k,l') h' c = &0})
                      (curve_divisor_pullback (k,l,l') h al (@d. d IN x))) =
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
                    (curve_cover_glue_pullback (fb,s) v fb'
                       (curve_cover_nodes m' (xs',xt')) (ph1,ph2) t)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor fi" THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo -> LABEL_TAC "one"
     (el 4 (CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CONSTANTS
       (CONJ c (CONJ cp mo)))))))) THEN
  MAP_EVERY X_GEN_TAC
   [`x:(B->bool)frag->bool`;
    `t:(C->bool)frag#(C->bool)frag#((C->bool)#(C->bool)->C)`] THEN
  INTRO_TAC "gx ta sp" THEN
  USE_THEN "gx" (X_CHOOSE_THEN `d:(B->bool)frag`
    (CONJUNCTS_THEN2 (LABEL_TAC "da") SUBST_ALL_TAC) o
    REWRITE_RULE[curve_cover_good_class]) THEN
  (* the class of the pull back and its specialization *)
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo -> USE_THEN "fi" (fun fi ->
      USE_THEN "da" (fun da ->
        let th = MATCH_MP (MATCH_MP CURVE_COVER_PULLBACK_SP
                   (CONJ c (CONJ cp (CONJ mo fi)))) da in
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [CONJUNCT1(CONJUNCT2 th)] THEN
        GEN_REWRITE_TAC LAND_CONV [CONJUNCT2(CONJUNCT2 th)]))))) THEN
  (* it is the class of the transport of the gluing datum of d *)
  SUBGOAL_THEN
   `right_coset
     (curve_gluing_group
       (subfield_generated fb' (IMAGE s' v),fb') I
       (curve_cover_nodes m' (xs',xt')))
     (curve_glued_principal
       (subfield_generated fb' (IMAGE s' v),fb') I
       (curve_cover_nodes m' (xs',xt')) INTER
      curve_glued_admissible
       (subfield_generated fb' (IMAGE s' v),fb') I
       (curve_cover_nodes m' (xs',xt')))
     (curve_cover_glue_pullback (fb:C ring,s:A->C) v (fb':E ring)
        (curve_cover_nodes m' ((xs':num->E->bool),xt')) ((ph1:C->E),(ph2:C->E))
        (curve_cover_glue fb (dom1,pm1) (dom2,pm2)
          (curve_cover_nodes m (xs,xt)) (d:(B->bool)frag))) =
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
     (curve_cover_glue_pullback (fb:C ring,s:A->C) v (fb':E ring)
        (curve_cover_nodes m' ((xs':num->E->bool),xt'))
        ((ph1:C->E),(ph2:C->E)) t)`
  MP_TAC THENL
   [USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
      USE_THEN "mor" (fun mo -> MATCH_MP_TAC
       (MATCH_MP CURVE_COVER_GLUE_PULLBACK_CLASS
         (CONJ c (CONJ cp mo)))))) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "cov" (fun th -> MATCH_MP_TAC
        (MATCH_MP CURVE_COVER_GLUE_IN_ADMISSIBLE th)) THEN
      USE_THEN "da" ACCEPT_TAC;
      USE_THEN "ta" ACCEPT_TAC;
      USE_THEN "cov" (fun th -> USE_THEN "da" (fun da -> REWRITE_TAC
       [GSYM(MATCH_MP (MATCH_MP CURVE_COVER_SP th) da)])) THEN
      USE_THEN "sp" ACCEPT_TAC];
    REWRITE_TAC[curve_cover_glue_pullback; curve_cover_glue] THEN
    USE_THEN "mor" (fun mo -> USE_THEN "one" (fun one -> REWRITE_TAC
     [MATCH_MP CURVE_COVER_UNIT_PULLBACK_ONE (CONJ mo one)]))]);;


(* ------------------------------------------------------------------------- *)
(* For a triple t in the class SP x of a good class x the transport of t is  *)
(* admissible: it differs from the gluing datum of the pull back of an       *)
(* admissible divisor by a principal admissible triple (no hypothesis on the *)
(* degrees of the residue maps is needed for these triples).                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GLUE_PULLBACK_SP_ADMISSIBLE = prove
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
     ==> !x t. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) x /\
               t IN curve_glued_admissible
                      (subfield_generated fb (IMAGE s v),fb) I
                      (curve_cover_nodes m (xs,xt)) /\
               curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) (curve_cover_nodes m (xs,xt)) x =
               right_coset
                (curve_gluing_group
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt)))
                (curve_glued_principal
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt)) INTER
                 curve_glued_admissible
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt))) t
               ==> curve_cover_glue_pullback (fb,s) v fb'
                     (curve_cover_nodes m' (xs',xt')) (ph1,ph2) t IN
                   curve_glued_admissible
                     (subfield_generated fb' (IMAGE s' v),fb') I
                     (curve_cover_nodes m' (xs',xt'))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor fi" THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo ->
      LABEL_TAC "one"
       (el 4 (CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CONSTANTS
         (CONJ c (CONJ cp mo))))) THEN
      LABEL_TAC "hom" (MATCH_MP CURVE_COVER_GLUE_PULLBACK_HOMOMORPHISM
        (CONJ c (CONJ cp mo)))))) THEN
  MAP_EVERY X_GEN_TAC
   [`x:(B->bool)frag->bool`;
    `t:(C->bool)frag#(C->bool)frag#((C->bool)#(C->bool)->C)`] THEN
  INTRO_TAC "gx ta sp" THEN
  USE_THEN "gx" (X_CHOOSE_THEN `d:(B->bool)frag`
    (CONJUNCTS_THEN2 (LABEL_TAC "da") SUBST_ALL_TAC) o
    REWRITE_RULE[curve_cover_good_class]) THEN
  (* the transport of the gluing datum of d is that of the pull back of d *)
  SUBGOAL_THEN
   `curve_cover_glue_pullback (fb:C ring,s:A->C) v (fb':E ring)
      (curve_cover_nodes m' ((xs':num->E->bool),xt'))
      ((ph1:C->E),(ph2:C->E))
      (curve_cover_glue fb (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) (d:(B->bool)frag)) IN
    curve_glued_admissible
      (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
      (curve_cover_nodes m' (xs',xt'))`
  (LABEL_TAC "pga") THENL
   [SUBGOAL_THEN
     `curve_cover_glue_pullback (fb:C ring,s:A->C) v (fb':E ring)
        (curve_cover_nodes m' ((xs':num->E->bool),xt'))
        ((ph1:C->E),(ph2:C->E))
        (curve_cover_glue fb (dom1,pm1) (dom2,pm2)
          (curve_cover_nodes m (xs,xt)) (d:(B->bool)frag)) =
      curve_cover_glue fb' (dom1',pm1') (dom2',pm2')
        (curve_cover_nodes m' (xs',xt'))
        (curve_divisor_pullback (k,l,l') (h:A->B) (al:B->D) d)`
    SUBST1_TAC THENL
     [REWRITE_TAC[curve_cover_glue_pullback; curve_cover_glue; PAIR_EQ] THEN
      USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
        USE_THEN "mor" (fun mo -> USE_THEN "da" (fun da ->
          REWRITE_TAC[MATCH_MP
           (MATCH_MP CURVE_COVER_PULLBACK_REDUCTION (CONJ c (CONJ cp mo)))
           (MATCH_MP (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS c)
             (CONJUNCT1(REWRITE_RULE[curve_cover_admissible] da)))])))) THEN
      USE_THEN "mor" (fun mo -> USE_THEN "one" (fun one -> REWRITE_TAC
       [MATCH_MP CURVE_COVER_UNIT_PULLBACK_ONE (CONJ mo one)]));
      USE_THEN "covp" (fun th -> MATCH_MP_TAC
        (MATCH_MP CURVE_COVER_GLUE_IN_ADMISSIBLE th)) THEN
      USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
        USE_THEN "mor" (fun mo -> USE_THEN "fi" (fun fi ->
          USE_THEN "da" (fun da -> ACCEPT_TAC(CONJUNCT1
           (MATCH_MP (MATCH_MP CURVE_COVER_PULLBACK_SP
              (CONJ c (CONJ cp (CONJ mo fi)))) da)))))))];
    ALL_TAC] THEN
  (* the two transports have the same class *)
  USE_THEN "cov" (fun c -> USE_THEN "da" (fun da -> USE_THEN "sp" (fun sp ->
    LABEL_TAC "eq" (TRANS (SYM sp)
      (MATCH_MP (MATCH_MP CURVE_COVER_SP c) da)) THEN
    LABEL_TAC "ga"
      (MATCH_MP (MATCH_MP CURVE_COVER_GLUE_IN_ADMISSIBLE c) da)))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo -> USE_THEN "ta" (fun ta ->
      USE_THEN "ga" (fun ga -> USE_THEN "eq" (fun eq ->
        LABEL_TAC "ceq"
         (MATCH_MP (MATCH_MP CURVE_COVER_GLUE_PULLBACK_CLASS
            (CONJ c (CONJ cp mo))) (CONJ ta (CONJ ga eq))))))))) THEN
  SUBGOAL_THEN
   `(curve_glued_principal (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
       (curve_cover_nodes m' (xs',xt')) INTER
     curve_glued_admissible (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
       (curve_cover_nodes m' (xs',xt'))) subgroup_of
    curve_gluing_group (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
       (curve_cover_nodes m' (xs',xt'))`
  (LABEL_TAC "subp") THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    REWRITE_TAC[cgp_admissible_subgroup] THEN
    MATCH_MP_TAC cgp_principal_subgroup THEN
    USE_THEN "covp" (fun th -> REWRITE_TAC
     [el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th));
      CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th)]);
    ALL_TAC] THEN
  USE_THEN "hom" (fun hom -> USE_THEN "ta" (fun ta ->
    LABEL_TAC "ptc"
     (MATCH_MP (CONJUNCT1(REWRITE_RULE
        [GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] hom))
      (CONJUNCT1(REWRITE_RULE[curve_glued_admissible; IN_ELIM_THM] ta))))) THEN
  USE_THEN "pga" (LABEL_TAC "pgc" o CONJUNCT1 o
    REWRITE_RULE[curve_glued_admissible; IN_ELIM_THM]) THEN
  USE_THEN "ptc" (fun ptc -> USE_THEN "pgc" (fun pgc ->
    USE_THEN "pga" (fun pga -> USE_THEN "subp" (fun subp ->
      USE_THEN "ceq" (fun ceq ->
        let dnp = EQ_MP (MATCH_MP RIGHT_COSET_EQ (CONJ subp (CONJ ptc pgc)))
                        ceq in
        let sub = ISPECL
         [`subfield_generated fb' (IMAGE (s':A->E) v)`; `fb':E ring`; `I:E->E`;
          `curve_cover_nodes m' ((xs':num->E->bool),xt')`]
         cgp_admissible_subgroup in
        let ipg = MATCH_MP IN_SUBGROUP_INV (CONJ sub pga) in
        let ipgc = MATCH_MP GROUP_INV pgc in
        let canc = CONJUNCT2(MATCH_MP IN_SUBGROUP_MUL_CANCEL
                    (CONJ sub (CONJ ptc ipgc))) in
        ACCEPT_TAC(EQ_MP (MATCH_MP canc ipg)
          (CONJUNCT2(REWRITE_RULE[IN_INTER; group_div] dnp)))))))));;


(* ========================================================================= *)
(* THE COVERING WITH THE CHARTS EXCHANGED.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Admissible divisors and good classes do not depend on the order of the    *)
(* two charts.                                                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ADMISSIBLE_EXCHANGE = prove
 (`!(v:A->bool) (fb:C ring) s (dom1:(B->bool)->bool) pm1 dom2 pm2 d.
        curve_cover_admissible v (fb,s) (dom2,pm2) (dom1,pm1) d <=>
        curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_cover_admissible; curve_cover_good_divisor] THEN
  REWRITE_TAC[ISPECL [`dom2:(B->bool)->bool`; `dom1:(B->bool)->bool`]
    UNION_COMM] THEN
  CONV_TAC TAUT);;

let CURVE_COVER_GOOD_CLASS_EXCHANGE = prove
 (`!k l (h:A->B) v (fb:C ring) s dom1 pm1 dom2 pm2 x.
        curve_cover_good_class (k,l) h v (fb,s) (dom2,pm2) (dom1,pm1) x <=>
        curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x`,
  REWRITE_TAC[curve_cover_good_class; CURVE_COVER_ADMISSIBLE_EXCHANGE]);;

(* ------------------------------------------------------------------------- *)
(* The exchange of a triple of the gluing group: the two divisors change     *)
(* places and the unit at a node pair is inverted. It maps the gluing group  *)
(* of the node pairs (xs e,xt e) to that of the pairs (xt e,xs e), and the   *)
(* principal admissible triples to principal admissible triples.             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GLUE_EXCHANGE_CARRIER = prove
 (`!(fb:C ring) (s:A->C) v m xs xt d1 d2 u.
        (d1,d2,u) IN
        group_carrier
         (curve_gluing_group (subfield_generated fb (IMAGE s v),fb) I
            (curve_cover_nodes m (xs,xt)))
        ==> (d2,d1,
             RESTRICTION (curve_cover_nodes m (xt,xs))
              (\p. ring_inv (subfield_generated fb (IMAGE s v))
                            (u (SND p,FST p)))) IN
            group_carrier
             (curve_gluing_group (subfield_generated fb (IMAGE s v),fb) I
                (curve_cover_nodes m (xt,xs)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_gluing_group; PROD_GROUP; IN_CROSS; PRODUCT_GROUP;
              RESTRICTION_IN_CARTESIAN_PRODUCT; UNIT_GROUP; IN_ELIM_THM;
              FORALL_IN_CURVE_COVER_NODES] THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM;
              FORALL_IN_CURVE_COVER_NODES] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_UNIT_INV]);;

let CURVE_COVER_GLUE_EXCHANGE_PRINCIPAL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !d1 d2 u.
           (d1,d2,u) IN
           curve_glued_principal (subfield_generated fb (IMAGE s v),fb) I
             (curve_cover_nodes m (xs,xt)) /\
           (d1,d2,u) IN
           curve_glued_admissible (subfield_generated fb (IMAGE s v),fb) I
             (curve_cover_nodes m (xs,xt))
           ==> (d2,d1,
                RESTRICTION (curve_cover_nodes m (xt,xs))
                 (\p. ring_inv (subfield_generated fb (IMAGE s v))
                               (u (SND p,FST p)))) IN
               curve_glued_principal (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xt,xs)) /\
               (d2,d1,
                RESTRICTION (curve_cover_nodes m (xt,xs))
                 (\p. ring_inv (subfield_generated fb (IMAGE s v))
                               (u (SND p,FST p)))) IN
               curve_glued_admissible (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xt,xs))`,
  let lemma = prove
   (`!(f:C ring) a b.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(a = ring_0 f) /\ ~(b = ring_0 f)
        ==> ring_inv f (ring_div f a b) = ring_div f b a`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov" THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC
   (el 7 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  SUBGOAL_THEN `field (subfield_generated fb (IMAGE (s:A->C) v))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`d1:(C->bool)frag`; `d2:(C->bool)frag`;
    `u:(C->bool)#(C->bool)->C`] THEN
  INTRO_TAC "tp ta" THEN
  USE_THEN "ta" (MP_TAC o REWRITE_RULE
   [curve_glued_admissible; IN_ELIM_THM; FORALL_IN_CURVE_COVER_NODES]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tc") STRIP_ASSUME_TAC) THEN
  USE_THEN "tc" (LABEL_TAC "pc" o
    MATCH_MP CURVE_COVER_GLUE_EXCHANGE_CARRIER) THEN
  USE_THEN "tp" (MP_TAC o REWRITE_RULE
   [curve_glued_principal; IN_ELIM_THM; FORALL_IN_CURVE_COVER_NODES;
    I_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:C` (X_CHOOSE_THEN `f2:C`
     (X_CHOOSE_THEN `a:(C->bool)#(C->bool)->C`
       (X_CHOOSE_THEN `b:(C->bool)#(C->bool)->C` MP_TAC))) o CONJUNCT2) THEN
  INTRO_TAC "f1c f1z f2c f2z dv nv" THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> ((xt:num->C->bool) e,(xs:num->C->bool) e) IN
            curve_cover_nodes m (xt,xs) /\
            ring_inv (subfield_generated fb (IMAGE (s:A->C) v))
             (ring_div (subfield_generated fb (IMAGE (s:A->C) v))
               ((a:(C->bool)#(C->bool)->C) (xs e,xt e))
               ((b:(C->bool)#(C->bool)->C) (xs e,xt e))) =
            ring_div (subfield_generated fb (IMAGE (s:A->C) v))
                     (b (xs e,xt e)) (a (xs e,xt e))`
  (LABEL_TAC "nvx") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_CURVE_COVER_NODES] THEN EXISTS_TAC `e:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "nv" (MP_TAC o C MP (ASSUME `(e:num) < m`) o SPEC `e:num`) THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      MP_TAC(CONJ (el 0 cs) (el 1 cs))) THEN
    REWRITE_TAC[MATCH_MP FIELD_UNIT
     (ASSUME `field (subfield_generated fb (IMAGE (s:A->C) v))`)] THEN
    STRIP_TAC THEN MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[curve_glued_principal; IN_ELIM_THM] THEN
    USE_THEN "pc" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FORALL_IN_CURVE_COVER_NODES; I_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`f2:C`; `f1:C`;
      `\p:(C->bool)#(C->bool).
          (b:(C->bool)#(C->bool)->C) (SND p,FST p)`;
      `\p:(C->bool)#(C->bool).
          (a:(C->bool)#(C->bool)->C) (SND p,FST p)`] THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[RESTRICTION_DEFINED];
    REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM] THEN
    USE_THEN "pc" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FORALL_IN_CURVE_COVER_NODES] THEN ASM_SIMP_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* THE SPECIALIZATION OF THE COVERING WITH THE CHARTS EXCHANGED: if SP x is  *)
(* the class of the admissible triple (d1,d2,u), the specialization of x in  *)
(* the exchanged covering is the class of the exchanged triple: the two      *)
(* divisors change places and the units are inverted.                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SP_EXCHANGE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !x d1 d2 u.
           curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
             (dom2,pm2) x /\
           (d1,d2,u) IN curve_glued_admissible
                          (subfield_generated fb (IMAGE s v),fb) I
                          (curve_cover_nodes m (xs,xt)) /\
           curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
             (dom2,pm2) (curve_cover_nodes m (xs,xt)) x =
           right_coset
            (curve_gluing_group
              (subfield_generated fb (IMAGE s v),fb) I
              (curve_cover_nodes m (xs,xt)))
            (curve_glued_principal
              (subfield_generated fb (IMAGE s v),fb) I
              (curve_cover_nodes m (xs,xt)) INTER
             curve_glued_admissible
              (subfield_generated fb (IMAGE s v),fb) I
              (curve_cover_nodes m (xs,xt))) (d1,d2,u)
           ==> curve_cover_sp (k,l) h v (fb,s) (dom2,pm2)
                 (dom1,pm1) (curve_cover_nodes m (xt,xs)) x =
               right_coset
                (curve_gluing_group
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xt,xs)))
                (curve_glued_principal
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xt,xs)) INTER
                 curve_glued_admissible
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xt,xs)))
                (d2,d1,
                 RESTRICTION (curve_cover_nodes m (xt,xs))
                  (\p. ring_inv (subfield_generated fb (IMAGE s v))
                                (u (SND p,FST p))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov" THEN
  USE_THEN "cov" (LABEL_TAC "covx" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_EXCHANGE) THEN
  MAP_EVERY X_GEN_TAC
   [`x:(B->bool)frag->bool`; `d1:(C->bool)frag`; `d2:(C->bool)frag`;
    `u:(C->bool)#(C->bool)->C`] THEN
  INTRO_TAC "gx ta sp" THEN
  USE_THEN "gx" (X_CHOOSE_THEN `d:(B->bool)frag`
    (CONJUNCTS_THEN2 (LABEL_TAC "da") SUBST_ALL_TAC) o
    REWRITE_RULE[curve_cover_good_class]) THEN
  USE_THEN "da" (LABEL_TAC "dax" o
    ONCE_REWRITE_RULE[GSYM CURVE_COVER_ADMISSIBLE_EXCHANGE]) THEN
  (* the two specializations of the class of d *)
  USE_THEN "covx" (fun th -> USE_THEN "dax" (fun da ->
    GEN_REWRITE_TAC LAND_CONV [MATCH_MP (MATCH_MP CURVE_COVER_SP th) da])) THEN
  USE_THEN "cov" (fun th -> USE_THEN "da" (fun da -> USE_THEN "sp" (fun sp ->
    LABEL_TAC "eq" (TRANS (SYM(MATCH_MP (MATCH_MP CURVE_COVER_SP th) da))
                          sp)))) THEN
  (* the subgroups and the carriers *)
  SUBGOAL_THEN
   `(curve_glued_principal (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       (curve_cover_nodes m (xs,xt)) INTER
     curve_glued_admissible (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       (curve_cover_nodes m (xs,xt))) subgroup_of
    curve_gluing_group (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       (curve_cover_nodes m (xs,xt)) /\
    (curve_glued_principal (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       (curve_cover_nodes m (xt,xs)) INTER
     curve_glued_admissible (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       (curve_cover_nodes m (xt,xs))) subgroup_of
    curve_gluing_group (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       (curve_cover_nodes m (xt,xs))`
  (CONJUNCTS_THEN2 (LABEL_TAC "sub") (LABEL_TAC "subx")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    REWRITE_TAC[cgp_admissible_subgroup] THEN
    MATCH_MP_TAC cgp_principal_subgroup THENL
     [USE_THEN "cov" (fun th -> REWRITE_TAC
       [el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th));
        CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th)]);
      USE_THEN "covx" (fun th -> REWRITE_TAC
       [el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th));
        CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th)])];
    ALL_TAC] THEN
  USE_THEN "cov" (fun th -> USE_THEN "da" (fun da ->
    LABEL_TAC "gc" (CONJUNCT1(REWRITE_RULE
      [curve_glued_admissible; IN_ELIM_THM]
      (MATCH_MP (MATCH_MP CURVE_COVER_GLUE_IN_ADMISSIBLE th) da))))) THEN
  USE_THEN "covx" (fun th -> USE_THEN "dax" (fun da ->
    LABEL_TAC "gcx" (CONJUNCT1(REWRITE_RULE
      [curve_glued_admissible; IN_ELIM_THM]
      (MATCH_MP (MATCH_MP CURVE_COVER_GLUE_IN_ADMISSIBLE th) da))))) THEN
  USE_THEN "ta" (LABEL_TAC "tc" o CONJUNCT1 o
    REWRITE_RULE[curve_glued_admissible; IN_ELIM_THM]) THEN
  USE_THEN "tc" (LABEL_TAC "tcx" o
    MATCH_MP CURVE_COVER_GLUE_EXCHANGE_CARRIER) THEN
  (* the quotient of the two triples is principal and admissible *)
  USE_THEN "eq" (fun eq -> USE_THEN "sub" (fun sub ->
    USE_THEN "gc" (fun a -> USE_THEN "tc" (fun b ->
      LABEL_TAC "dn"
       (EQ_MP (MATCH_MP RIGHT_COSET_EQ (CONJ sub (CONJ a b))) eq))))) THEN
  USE_THEN "subx" (fun sub ->
    USE_THEN "gcx" (fun a -> USE_THEN "tcx" (fun b ->
      GEN_REWRITE_TAC I
       [MATCH_MP RIGHT_COSET_EQ (CONJ sub (CONJ a b))]))) THEN
  USE_THEN "dn" (MP_TAC o REWRITE_RULE
   [group_div; cgp_gluing_ops; curve_cover_glue; IN_INTER]) THEN
  DISCH_THEN(fun th -> USE_THEN "cov" (fun c ->
    MP_TAC(MATCH_MP (MATCH_MP CURVE_COVER_GLUE_EXCHANGE_PRINCIPAL c) th))) THEN
  REWRITE_TAC[group_div; cgp_gluing_ops; curve_cover_glue; IN_INTER] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ; RESTRICTION_EXTENSION;
              FORALL_IN_CURVE_COVER_NODES] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  (SUBGOAL_THEN
    `((xs:num->C->bool) e,(xt:num->C->bool) e) IN
     curve_cover_nodes m (xs,xt) /\
     ((xt:num->C->bool) e,(xs:num->C->bool) e) IN
     curve_cover_nodes m (xt,xs) /\
     ring_unit (subfield_generated fb (IMAGE (s:A->C) v))
               ((u:(C->bool)#(C->bool)->C) (xs e,xt e))`
   STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[IN_CURVE_COVER_NODES] THEN REPEAT CONJ_TAC THENL
      [EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[];
       EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[];
       USE_THEN "tc" (MP_TAC o REWRITE_RULE
        [curve_gluing_group; PROD_GROUP; IN_CROSS; PRODUCT_GROUP;
         cartesian_product; IN_ELIM_THM; UNIT_GROUP;
         FORALL_IN_CURVE_COVER_NODES]) THEN
       ASM_SIMP_TAC[]];
     ALL_TAC]) THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
  (SUBGOAL_THEN
    `ring_1 fb = ring_1 (subfield_generated fb (IMAGE (s:A->C) v))`
   SUBST1_TAC THENL [REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_INV_MUL; RING_1; RING_INV; RING_INV_1]);;


(* ========================================================================= *)
(* AUTOMORPHISMS: THE SPECIALIZATION OF THE IMAGE OF A GOOD CLASS.           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A semilinear automorphism sg of the function field that is a morphism of  *)
(* the covering to a second covering of the same field (the covering itself, *)
(* or the covering with the charts exchanged). The pull back of a class      *)
(* along sg is its image under sg (CURVE_DIVISOR_PULLBACK_SEMILINEAR,        *)
(* CURVE_PIC0_IMAGE_COSET), and sg has the fundamental identity; so for a    *)
(* good class x and an admissible triple t in the class SP x the image of x  *)
(* is good for the second covering, its specialization there is the class of *)
(* the transport of t, and that transport is admissible.                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SEMILINEAR_MORPHISM_SP_TRANSPORT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l) h (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l h fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (sg,tg) /\
     ring_automorphism l sg
     ==> !x t. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) x /\
               t IN curve_glued_admissible
                      (subfield_generated fb (IMAGE s v),fb) I
                      (curve_cover_nodes m (xs,xt)) /\
               curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) (curve_cover_nodes m (xs,xt)) x =
               right_coset
                (curve_gluing_group
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt)))
                (curve_glued_principal
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt)) INTER
                 curve_glued_admissible
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt))) t
               ==> curve_cover_good_class (k,l) h v (fb',s') (dom1',pm1')
                     (dom2',pm2')
                     (IMAGE (frag_extend (frag_of o IMAGE sg)) x) /\
                   curve_cover_sp (k,l) h v (fb',s') (dom1',pm1')
                     (dom2',pm2') (curve_cover_nodes m' (xs',xt'))
                     (IMAGE (frag_extend (frag_of o IMAGE sg)) x) =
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
                    (curve_cover_glue_pullback (fb,s) v fb'
                       (curve_cover_nodes m' (xs',xt')) (ph1,ph2) t) /\
                   curve_cover_glue_pullback (fb,s) v fb'
                     (curve_cover_nodes m' (xs',xt')) (ph1,ph2) t IN
                   curve_glued_admissible
                     (subfield_generated fb' (IMAGE s' v),fb') I
                     (curve_cover_nodes m' (xs',xt'))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor asg" THEN
  USE_THEN "cov" (fun c -> LABEL_TAC "fe"
   (el 0 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE c)))) THEN
  USE_THEN "mor" (fun mo ->
    let b = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_BASE mo) in
    LABEL_TAC "atg" (el 1 b) THEN LABEL_TAC "sl" (el 2 b)) THEN
  USE_THEN "fe" (fun fe -> USE_THEN "asg" (fun asg -> LABEL_TAC "fi"
   (MATCH_MP CURVE_FUNDAMENTAL_IDENTITY_AUTOMORPHISM (CONJ fe asg)))) THEN
  MAP_EVERY X_GEN_TAC
   [`x:(B->bool)frag->bool`;
    `t:(C->bool)frag#(C->bool)frag#((C->bool)#(C->bool)->C)`] THEN
  INTRO_TAC "gx ta sp" THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo -> USE_THEN "fi" (fun fi ->
      USE_THEN "gx" (fun gx -> USE_THEN "ta" (fun ta ->
        USE_THEN "sp" (fun sp ->
          LABEL_TAC "pt"
           (MATCH_MP (MATCH_MP CURVE_COVER_PULLBACK_SP_TRANSPORT
              (CONJ c (CONJ cp (CONJ mo fi)))) (CONJ gx (CONJ ta sp))) THEN
          LABEL_TAC "pa"
           (MATCH_MP (MATCH_MP CURVE_COVER_GLUE_PULLBACK_SP_ADMISSIBLE
              (CONJ c (CONJ cp (CONJ mo fi))))
              (CONJ gx (CONJ ta sp)))))))))) THEN
  USE_THEN "gx" (X_CHOOSE_THEN `d:(B->bool)frag`
    (CONJUNCTS_THEN2 (LABEL_TAC "da") SUBST_ALL_TAC) o
    REWRITE_RULE[curve_cover_good_class]) THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo -> USE_THEN "fi" (fun fi ->
      USE_THEN "da" (fun da ->
        let e10 = MATCH_MP (MATCH_MP CURVE_COVER_PULLBACK_SP
                    (CONJ c (CONJ cp (CONJ mo fi)))) da in
        LABEL_TAC "ad2" (CONJUNCT1 e10) THEN
        LABEL_TAC "cl2" (CONJUNCT1(CONJUNCT2 e10))))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "da" (fun da ->
    let ac = MATCH_MP (MATCH_MP CURVE_COVER_ADMISSIBLE_CLASS c) da in
    LABEL_TAC "dc" (CONJUNCT1 ac) THEN
    LABEL_TAC "dg" (CONJUNCT1(CONJUNCT2 ac)))) THEN
  USE_THEN "fe" (fun fe -> USE_THEN "asg" (fun asg ->
    USE_THEN "atg" (fun atg -> USE_THEN "sl" (fun sl ->
      USE_THEN "dc" (fun dc -> USE_THEN "dg" (fun dg ->
        let pbe = MATCH_MP CURVE_DIVISOR_PULLBACK_SEMILINEAR
                   (CONJ fe (CONJ asg (CONJ atg (CONJ sl dc)))) in
        let ice = MATCH_MP CURVE_PIC0_IMAGE_COSET
                   (CONJ fe (CONJ asg (CONJ atg (CONJ sl (CONJ dc dg))))) in
        REWRITE_TAC[ice; GSYM pbe])))))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_COVER_GOOD_CLASS_ADMISSIBLE THEN
    USE_THEN "ad2" ACCEPT_TAC;
    USE_THEN "pt" (fun pt -> USE_THEN "cl2" (fun cl2 ->
      ACCEPT_TAC(GEN_REWRITE_RULE (LAND_CONV o RAND_CONV) [cl2] pt)));
    USE_THEN "pa" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* AN AUTOMORPHISM OF THE COVERING THAT KEEPS THE CHARTS (the flag F of      *)
(* curve_cover_automorphism): the specialization of the image sg x of a good *)
(* class is the class of the transport of any admissible triple of SP x; a   *)
(* node unit goes to the node unit whose value at the node pair of the       *)
(* crossing pe e is the image under ph1 of the value at the pair of e.       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_AUTOMORPHISM_SP_TRANSPORT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    ph1 ph2 pe sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (ph1,ph2,pe) (sg,tg)
     ==> !x t. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) x /\
               t IN curve_glued_admissible
                      (subfield_generated fb (IMAGE s v),fb) I
                      (curve_cover_nodes m (xs,xt)) /\
               curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) (curve_cover_nodes m (xs,xt)) x =
               right_coset
                (curve_gluing_group
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt)))
                (curve_glued_principal
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt)) INTER
                 curve_glued_admissible
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt))) t
               ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2)
                    (IMAGE (frag_extend (frag_of o IMAGE sg)) x) /\
                   curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) (curve_cover_nodes m (xs,xt))
                    (IMAGE (frag_extend (frag_of o IMAGE sg)) x) =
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
                    (curve_cover_glue_pullback (fb,s) v fb
                       (curve_cover_nodes m (xs,xt)) (ph1,ph2) t)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov aut" THEN
  USE_THEN "cov" (fun c -> USE_THEN "aut" (fun a ->
    X_CHOOSE_THEN `pq:num->num` (LABEL_TAC "mor" o CONJUNCT2)
     (MATCH_MP CURVE_COVER_AUTOMORPHISM_MORPHISM (CONJ c a)))) THEN
  USE_THEN "aut" (LABEL_TAC "asg" o CONJUNCT1 o
    REWRITE_RULE[curve_cover_automorphism]) THEN
  USE_THEN "cov" (fun c -> USE_THEN "mor" (fun mo ->
    USE_THEN "asg" (fun asg -> LABEL_TAC "gen"
     (MATCH_MP CURVE_COVER_SEMILINEAR_MORPHISM_SP_TRANSPORT
       (CONJ c (CONJ c (CONJ mo asg))))))) THEN
  MAP_EVERY X_GEN_TAC
   [`x:(B->bool)frag->bool`;
    `t:(C->bool)frag#(C->bool)frag#((C->bool)#(C->bool)->C)`] THEN
  DISCH_TAC THEN
  USE_THEN "gen" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  SIMP_TAC[]);;

let CURVE_COVER_AUTOMORPHISM_SP_NODE_UNIT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    ph1 ph2 pe sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (ph1,ph2,pe) (sg,tg)
     ==> !x u. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) x /\
               u IN group_carrier
                     (product_group (curve_cover_nodes m (xs,xt))
                       (\p. unit_group (subfield_generated fb (IMAGE s v)))) /\
               curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) (curve_cover_nodes m (xs,xt)) x =
               curve_glued_node_unit
                 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt)) u
               ==> curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) (curve_cover_nodes m (xs,xt))
                    (IMAGE (frag_extend (frag_of o IMAGE sg)) x) =
                   curve_glued_node_unit
                     (subfield_generated fb (IMAGE s v),fb) I
                     (curve_cover_nodes m (xs,xt))
                    (curve_cover_unit_pullback fb
                       (curve_cover_nodes m (xs,xt)) (ph1,ph2) u) /\
                   !e. e < m
                       ==> curve_cover_unit_pullback fb
                             (curve_cover_nodes m (xs,xt)) (ph1,ph2) u
                             (xs (pe e),xt (pe e)) =
                           ph1 (u (xs e,xt e))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov aut" THEN
  USE_THEN "cov" (fun c -> USE_THEN "aut" (fun a ->
    X_CHOOSE_THEN `pq:num->num`
     (CONJUNCTS_THEN2 (LABEL_TAC "pqi") (LABEL_TAC "mor"))
     (MATCH_MP CURVE_COVER_AUTOMORPHISM_MORPHISM (CONJ c a)))) THEN
  USE_THEN "aut" (LABEL_TAC "pem" o el 8 o CONJUNCTS o
    REWRITE_RULE[curve_cover_automorphism]) THEN
  MAP_EVERY X_GEN_TAC
   [`x:(B->bool)frag->bool`; `u:(C->bool)#(C->bool)->C`] THEN
  INTRO_TAC "gx uu sp" THEN CONJ_TAC THENL
   [REWRITE_TAC[curve_glued_node_unit] THEN
    USE_THEN "cov" (fun c -> USE_THEN "aut" (fun a -> MP_TAC(SPECL
     [`x:(B->bool)frag->bool`;
      `(frag_0:(C->bool)frag,frag_0:(C->bool)frag,
        u:(C->bool)#(C->bool)->C)`]
     (MATCH_MP CURVE_COVER_AUTOMORPHISM_SP_TRANSPORT (CONJ c a))))) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "gx" ACCEPT_TAC;
        REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; curve_gluing_group;
                    PROD_GROUP; IN_CROSS; CURVE_DIVISOR_DEGREE_0;
                    DEST_FRAG_0; FREE_ABELIAN_GROUP; FRAG_SUPPORT_0;
                    EMPTY_SUBSET] THEN
        USE_THEN "uu" ACCEPT_TAC;
        USE_THEN "sp" (ACCEPT_TAC o REWRITE_RULE[curve_glued_node_unit])];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    AP_TERM_TAC THEN REWRITE_TAC[curve_cover_glue_pullback; PAIR_EQ] THEN
    USE_THEN "cov" (fun c -> USE_THEN "mor" (fun mo ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                  (CONJ c (CONJ c mo))) in
      MAP_EVERY ASSUME_TAC [el 10 ths; el 11 ths])) THEN
    USE_THEN "cov" (fun th -> ASSUME_TAC
     (el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb:C ring`;
      `I:C->C`; `ph1:C->C`] CURVE_DIVISOR_PULLBACK_LINEAR) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb:C ring`;
      `I:C->C`; `ph2:C->C`] CURVE_DIVISOR_PULLBACK_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(pe:num->num) e < m` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "mor" (fun mo -> MP_TAC(SPECL
     [`u:(C->bool)#(C->bool)->C`; `(pe:num->num) e`]
     (MATCH_MP CURVE_COVER_UNIT_PULLBACK_NODE mo))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* AN AUTOMORPHISM THAT EXCHANGES THE CHARTS, given as a morphism of the     *)
(* covering to the covering with the charts exchanged (the flag T of         *)
(* curve_cover_automorphism gives such a morphism with the inverse pq of its *)
(* map of the crossings). If SP x is the class of (d1,d2,u), then SP of the  *)
(* image sg x is the class of the two pulled back divisors with their places *)
(* exchanged and the INVERSE of the transported unit; a node unit u goes to  *)
(* the node unit with the value the inverse of ph1 (u (pair of pq e)) at the *)
(* node pair of e.                                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SWAP_SP_TRANSPORT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    ph1 ph2 pq sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_automorphism l sg /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l h fb (w2,r2) (dom2,pm2) (w1,r1) (dom1,pm1)
       m adom (xt,xs) (ph1,ph2,pq) (sg,tg)
     ==> !x d1 d2 u.
           curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
             (dom2,pm2) x /\
           (d1,d2,u) IN curve_glued_admissible
                          (subfield_generated fb (IMAGE s v),fb) I
                          (curve_cover_nodes m (xs,xt)) /\
           curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
             (dom2,pm2) (curve_cover_nodes m (xs,xt)) x =
           right_coset
            (curve_gluing_group
              (subfield_generated fb (IMAGE s v),fb) I
              (curve_cover_nodes m (xs,xt)))
            (curve_glued_principal
              (subfield_generated fb (IMAGE s v),fb) I
              (curve_cover_nodes m (xs,xt)) INTER
             curve_glued_admissible
              (subfield_generated fb (IMAGE s v),fb) I
              (curve_cover_nodes m (xs,xt))) (d1,d2,u)
           ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2)
                (IMAGE (frag_extend (frag_of o IMAGE sg)) x) /\
               curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) (curve_cover_nodes m (xs,xt))
                (IMAGE (frag_extend (frag_of o IMAGE sg)) x) =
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
                  (subfield_generated fb (IMAGE s v),fb,fb) I ph2 d2,
                 curve_divisor_pullback
                  (subfield_generated fb (IMAGE s v),fb,fb) I ph1 d1,
                 RESTRICTION (curve_cover_nodes m (xs,xt))
                  (\p. ring_inv (subfield_generated fb (IMAGE s v))
                        (curve_cover_unit_pullback fb
                           (curve_cover_nodes m (xt,xs)) (ph1,ph2) u
                           (SND p,FST p))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov asg morx" THEN
  USE_THEN "cov" (LABEL_TAC "covx" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_EXCHANGE) THEN
  MAP_EVERY X_GEN_TAC
   [`x:(B->bool)frag->bool`; `d1:(C->bool)frag`; `d2:(C->bool)frag`;
    `u:(C->bool)#(C->bool)->C`] THEN
  INTRO_TAC "gx ta sp" THEN
  USE_THEN "cov" (fun c -> USE_THEN "covx" (fun cx ->
    USE_THEN "morx" (fun mx -> USE_THEN "asg" (fun asg ->
      USE_THEN "gx" (fun gx -> USE_THEN "ta" (fun ta ->
        USE_THEN "sp" (fun sp ->
          let g3 = REWRITE_RULE[curve_cover_glue_pullback]
            (MATCH_MP (MATCH_MP CURVE_COVER_SEMILINEAR_MORPHISM_SP_TRANSPORT
               (CONJ c (CONJ cx (CONJ mx asg)))) (CONJ gx (CONJ ta sp))) in
          let gdx = CONJUNCT1 g3 and spx = CONJUNCT1(CONJUNCT2 g3)
          and pax = CONJUNCT2(CONJUNCT2 g3) in
          CONJ_TAC THENL
           [ACCEPT_TAC(REWRITE_RULE[CURVE_COVER_GOOD_CLASS_EXCHANGE] gdx);
            ACCEPT_TAC(MATCH_MP (MATCH_MP CURVE_COVER_SP_EXCHANGE cx)
              (CONJ gdx (CONJ pax spx)))]))))))));;

let CURVE_COVER_SWAP_SP_NODE_UNIT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    ph1 ph2 pq sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_automorphism l sg /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l h fb (w2,r2) (dom2,pm2) (w1,r1) (dom1,pm1)
       m adom (xt,xs) (ph1,ph2,pq) (sg,tg)
     ==> !x u. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) x /\
               u IN group_carrier
                     (product_group (curve_cover_nodes m (xs,xt))
                       (\p. unit_group (subfield_generated fb (IMAGE s v)))) /\
               curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) (curve_cover_nodes m (xs,xt)) x =
               curve_glued_node_unit
                 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt)) u
               ==> curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) (curve_cover_nodes m (xs,xt))
                    (IMAGE (frag_extend (frag_of o IMAGE sg)) x) =
                   curve_glued_node_unit
                     (subfield_generated fb (IMAGE s v),fb) I
                     (curve_cover_nodes m (xs,xt))
                    (RESTRICTION (curve_cover_nodes m (xs,xt))
                      (\p. ring_inv (subfield_generated fb (IMAGE s v))
                            (curve_cover_unit_pullback fb
                               (curve_cover_nodes m (xt,xs)) (ph1,ph2) u
                               (SND p,FST p)))) /\
                   !e. e < m
                       ==> curve_cover_unit_pullback fb
                             (curve_cover_nodes m (xt,xs)) (ph1,ph2) u
                             (xt e,xs e) =
                           ph1 (u (xs (pq e),xt (pq e)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov asg morx" THEN
  USE_THEN "cov" (LABEL_TAC "covx" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_EXCHANGE) THEN
  MAP_EVERY X_GEN_TAC
   [`x:(B->bool)frag->bool`; `u:(C->bool)#(C->bool)->C`] THEN
  INTRO_TAC "gx uu sp" THEN CONJ_TAC THENL
   [REWRITE_TAC[curve_glued_node_unit] THEN
    USE_THEN "cov" (fun c -> USE_THEN "asg" (fun asg ->
      USE_THEN "morx" (fun mx -> MP_TAC(SPECL
       [`x:(B->bool)frag->bool`; `frag_0:(C->bool)frag`;
        `frag_0:(C->bool)frag`; `u:(C->bool)#(C->bool)->C`]
       (MATCH_MP CURVE_COVER_SWAP_SP_TRANSPORT
         (CONJ c (CONJ asg mx))))))) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "gx" ACCEPT_TAC;
        REWRITE_TAC[curve_glued_admissible; IN_ELIM_THM; curve_gluing_group;
                    PROD_GROUP; IN_CROSS; CURVE_DIVISOR_DEGREE_0;
                    DEST_FRAG_0; FREE_ABELIAN_GROUP; FRAG_SUPPORT_0;
                    EMPTY_SUBSET] THEN
        USE_THEN "uu" ACCEPT_TAC;
        USE_THEN "sp" (ACCEPT_TAC o REWRITE_RULE[curve_glued_node_unit])];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
    USE_THEN "cov" (fun c -> USE_THEN "covx" (fun cx ->
      USE_THEN "morx" (fun mx ->
        let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                    (CONJ c (CONJ cx mx))) in
        MAP_EVERY ASSUME_TAC [el 10 ths; el 11 ths]))) THEN
    USE_THEN "cov" (fun th -> ASSUME_TAC
     (el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb:C ring`;
      `I:C->C`; `ph1:C->C`] CURVE_DIVISOR_PULLBACK_LINEAR) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb:C ring`;
      `I:C->C`; `ph2:C->C`] CURVE_DIVISOR_PULLBACK_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    USE_THEN "morx" (fun mx -> MATCH_ACCEPT_TAC
     (SPEC `u:(C->bool)#(C->bool)->C`
       (MATCH_MP CURVE_COVER_UNIT_PULLBACK_NODE mx)))]);;


(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_corr_pull_saved_interface;;
type_invention_error := mg_cover_corr_pull_saved_tie;;
