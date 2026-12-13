(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: AN AUTOMORPHISM THAT SWAPS  *)
(* THE CHARTS IS A MORPHISM TO THE EXCHANGED COVERING.                       *)
(*                                                                           *)
(* For a covering of the places of a function field l by two component       *)
(* charts and m annuli (curve_two_component_covering of FLT/                 *)
(* mg_cover_defs.ml) an automorphism (sg,tg) that swaps the charts           *)
(* (curve_cover_automorphism of FLT/mg_cover_group_defs.ml with the          *)
(* flag T: sg maps the integers and the domain of each chart into those of   *)
(* the other, with residue maps ph1, ph2 and a one to one map pe of the      *)
(* crossings) is a morphism of coverings in the sense of                     *)
(* curve_cover_morphism (FLT/mg_cover_corr_defs.ml) from the covering        *)
(* to the covering with the two charts exchanged, with the embedding sg,     *)
(* the same residue maps and the INVERSE of pe on the crossings              *)
(* (CURVE_COVER_AUTOMORPHISM_SWAP_MORPHISM). The exchanged covering is a     *)
(* covering by CURVE_TWO_COMPONENT_COVERING_EXCHANGE of FLT/                 *)
(* mg_cover_corr.ml, so that the theorems on morphisms of coverings (the     *)
(* pull back and the push forward of divisors and of classes, the            *)
(* specialization) apply to an automorphism that swaps the charts; the       *)
(* theorem is the companion of CURVE_COVER_AUTOMORPHISM_MORPHISM of that     *)
(* file, which is for the automorphisms that keep the charts.                *)
(*                                                                           *)
(* How the proof goes. The restriction of a place P along sg is its image    *)
(* under the inverse of sg, a place Q with IMAGE sg Q = P. The covering is   *)
(* full and sg carries the first domain into the second, the second into     *)
(* the first and the annulus e into the annulus pe e: so Q lies in the       *)
(* first domain when P lies in the second, and so on; an injective map of    *)
(* the m crossings is a permutation. The place maps and the nodes: the       *)
(* restriction along a ring automorphism of the image of a set is the set.   *)
(*                                                                           *)
(* The file needs FLT/mg_cover_corr.ml only; its text is read with num       *)
(* on top, then real, then int, and the interface and type_invention_error   *)
(* are restored at the end.                                                  *)
(* ========================================================================= *)

let mg_cover_swap_morphism_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_corr.ml";;
type_invention_error := true;;

let mg_cover_swap_morphism_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* An automorphism (sg,tg) of a covering that swaps the charts is a morphism *)
(* of the covering to the covering with the charts exchanged, with the       *)
(* embedding sg, the same residue maps and the inverse pq of the map pe of   *)
(* the crossings.                                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_AUTOMORPHISM_SWAP_MORPHISM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    ph1 ph2 pe sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) T (ph1,ph2,pe) (sg,tg)
     ==> ?pq. (!e. e < m ==> pq e < m /\ pe (pq e) = e /\ pq (pe e) = e) /\
              curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
                (w2,r2) (dom2,pm2) m adom (xs,xt)
                l h fb (w2,r2) (dom2,pm2) (w1,r1) (dom1,pm1)
                m adom (xt,xs) (ph1,ph2,pq) (sg,tg)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CURVE_COVER_AUTOMORPHISM_SWAP] THEN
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
  (* the chart domains: the restriction of a place of the second domain    *)
  (* lies in the first, and conversely                                     *)
  SUBGOAL_THEN
   `(!P. P IN dom2
         ==> {x | x IN ring_carrier l /\ (sg:B->B) x IN P} IN dom1 /\
             (pm1:(B->bool)->(C->bool))
               {x | x IN ring_carrier l /\ sg x IN P} =
             {c | c IN ring_carrier fb /\ (ph1:C->C) c IN pm2 P}) /\
    (!P. P IN dom1
         ==> {x | x IN ring_carrier l /\ (sg:B->B) x IN P} IN dom2 /\
             (pm2:(B->bool)->(C->bool))
               {x | x IN ring_carrier l /\ sg x IN P} =
             {c | c IN ring_carrier fb /\ (ph2:C->C) c IN pm1 P})`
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
        UNDISCH_TAC `(P:B->bool) IN dom2` THEN SMT_TAC[];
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
        UNDISCH_TAC `(P:B->bool) IN dom1` THEN SMT_TAC[];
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
  (* the nodes: those of the exchanged covering are (xt,xs) *)
  SUBGOAL_THEN
   `!e. e < m
        ==> (xs:num->C->bool) ((pq:num->num) e) =
            {c | c IN ring_carrier fb /\ (ph1:C->C) c IN xt e} /\
            (xt:num->C->bool) (pq e) =
            {c | c IN ring_carrier fb /\ (ph2:C->C) c IN xs e}`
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
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_swap_morphism_saved_interface;;
type_invention_error := mg_cover_swap_morphism_saved_tie;;
