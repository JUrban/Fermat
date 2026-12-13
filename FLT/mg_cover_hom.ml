(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE SPECIALIZATION IS A     *)
(* HOMOMORPHISM.                                                             *)
(*                                                                           *)
(* For a two-component covering (curve_two_component_covering of FLT/        *)
(* mg_cover_defs.ml: a function field l over an algebraically closed valued  *)
(* field k, two charts with one residue curve fb, m annuli) this file        *)
(* proves:                                                                   *)
(*                                                                           *)
(*  1. The admissible divisors are a subgroup of the divisors of degree 0    *)
(*     (CURVE_COVER_ADMISSIBLE_SUBGROUP), and the good classes are a         *)
(*     subgroup of Pic0 of l (CURVE_COVER_GOOD_CLASS_SUBGROUP; pointwise:    *)
(*     CURVE_COVER_GOOD_CLASS_IN_PIC0, _ID, _INV, _MUL, _DIV, _POW).         *)
(*  2. The gluing datum is additive (CURVE_COVER_GLUE_0, _NEG, _ADD), and    *)
(*     the specialization curve_cover_sp is a group homomorphism from the    *)
(*     good classes to the glued Pic0 of the residue curve                   *)
(*     (CURVE_COVER_SP_HOMOMORPHISM; pointwise: CURVE_COVER_SP_IN_GLUED_     *)
(*     PIC0, _ID, _INV, _MUL, _DIV, _POW). Its pair of Pic0 classes is the   *)
(*     pair of the classes of the two reductions (CURVE_COVER_SP_TO_PIC0_    *)
(*     PAIR), and it is trivial exactly when the gluing datum is glued       *)
(*     principal (CURVE_COVER_SP_EQ_ID).                                     *)
(*  3. The good classes killed by n are a subgroup (CURVE_COVER_GOOD_        *)
(*     TORSION_SUBGROUP); when n is not 0 in the residue field, the          *)
(*     specialization is injective on it (CURVE_COVER_SP_TORSION_INJECTIVE,  *)
(*     CURVE_COVER_SP_TORSION_MONOMORPHISM): from CURVE_COVER_SP_TORSION of  *)
(*     FLT/mg_cover_sp.ml and 2.                                             *)
(*  4. An automorphism that fixes the covering (curve_cover_inertial) keeps  *)
(*     the two reductions of a good divisor (CURVE_COVER_INERTIAL_           *)
(*     REDUCTION), hence admissibility and the gluing datum (CURVE_COVER_    *)
(*     INERTIAL_ADMISSIBLE), good classes and their specializations          *)
(*     (CURVE_COVER_INERTIAL_SP); so it FIXES every good class killed by n,  *)
(*     n not 0 in the residue field (CURVE_COVER_INERTIAL_TORSION_FIXED).    *)
(*                                                                           *)
(* The proofs are formal: 1 and 2 by the homomorphic image of a subgroup     *)
(* (the class map of Pic0, CURVE_PIC0_MUL) and CURVE_COVER_SP (the           *)
(* specialization of the class of an admissible divisor is the class of its  *)
(* gluing datum); 4 by induction over the divisor (FRAG_INDUCTION) and       *)
(* CURVE_PIC0_IMAGE_COSET of FLT/curvegalois.ml.                             *)
(*                                                                           *)
(* GENERAL LEMMAS (no definition of mg_cover_defs.ml is used):               *)
(* CURVE_GLUED_PIC0_MK_HOMOMORPHISM, CURVE_GLUED_PIC0_MK_IN_CARRIER,         *)
(* CURVE_GLUED_PIC0_MK_MUL (the class map of the glued Pic0).                *)
(*                                                                           *)
(* The file needs FLT/mg_cover_sp.ml only; its text is read with num         *)
(* on top, then real, then int, and the interface and type_invention_error   *)
(* are restored at the end.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 32 theorems of this file are kept.  *)

let mg_cover_hom_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_sp.ml";;
type_invention_error := true;;

let mg_cover_hom_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The class map of the glued Pic0 is a homomorphism from the admissible     *)
(* triples.                                                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_GLUED_PIC0_MK_HOMOMORPHISM = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
        field_extension (k,l) h /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
        ==> group_homomorphism
             (subgroup_generated (curve_gluing_group (k,l) h gs)
                                 (curve_glued_admissible (k,l) h gs),
              curve_glued_pic0 (k,l) h gs)
             (right_coset (curve_gluing_group (k,l) h gs)
               (curve_glued_principal (k,l) h gs INTER
                curve_glued_admissible (k,l) h gs))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_glued_pic0] THEN
  SUBGOAL_THEN
   `right_coset (curve_gluing_group (k,l) (h:A->B) gs)
      (curve_glued_principal (k,l) h gs INTER
       curve_glued_admissible (k,l) h gs) =
    right_coset (subgroup_generated (curve_gluing_group (k,l) h gs)
                                    (curve_glued_admissible (k,l) h gs))
      (curve_glued_principal (k,l) h gs INTER
       curve_glued_admissible (k,l) h gs)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RIGHT_COSET_SUBGROUP_GENERATED]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_RIGHT_COSET THEN
  MATCH_MP_TAC cgp_principal_admissible_subgroup THEN ASM_REWRITE_TAC[]);;

let CURVE_GLUED_PIC0_MK_IN_CARRIER = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) x.
        field_extension (k,l) h /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
        x IN curve_glued_admissible (k,l) h gs
        ==> right_coset (curve_gluing_group (k,l) h gs)
             (curve_glued_principal (k,l) h gs INTER
              curve_glued_admissible (k,l) h gs) x IN
            group_carrier (curve_glued_pic0 (k,l) h gs)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`] cgp_pic0_carrier) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)` THEN
  ASM_REWRITE_TAC[]);;

let CURVE_GLUED_PIC0_MK_MUL = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) x y.
        field_extension (k,l) h /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
        x IN curve_glued_admissible (k,l) h gs /\
        y IN curve_glued_admissible (k,l) h gs
        ==> group_mul (curve_glued_pic0 (k,l) h gs)
             (right_coset (curve_gluing_group (k,l) h gs)
               (curve_glued_principal (k,l) h gs INTER
                curve_glued_admissible (k,l) h gs) x)
             (right_coset (curve_gluing_group (k,l) h gs)
               (curve_glued_principal (k,l) h gs INTER
                curve_glued_admissible (k,l) h gs) y) =
            right_coset (curve_gluing_group (k,l) h gs)
              (curve_glued_principal (k,l) h gs INTER
               curve_glued_admissible (k,l) h gs)
              (group_mul (curve_gluing_group (k,l) h gs) x y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`]
    CURVE_GLUED_PIC0_MK_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`;
    `y:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`] o
    MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; cgp_admissible_subgroup] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ========================================================================= *)
(* 1. THE GOOD CLASSES ARE A SUBGROUP OF Pic0.                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The domains of the two charts consist of places and are disjoint.         *)
(* ------------------------------------------------------------------------- *)

let CURVE_TWO_COMPONENT_COVERING_DISJOINT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> (!P. P IN dom1 ==> curve_place (k,l) h P /\ ~(P IN dom2)) /\
         (!P. P IN dom2 ==> curve_place (k,l) h P /\ ~(P IN dom1))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (LABEL_TAC "pl" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    LABEL_TAC "dp1" (el 1 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    LABEL_TAC "dp2" (el 1 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2)))) THEN
  CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THENL
   [USE_THEN "dp1" (ASSUME_TAC o C MATCH_MP
     (ASSUME `(P:B->bool) IN dom1`));
    USE_THEN "dp2" (ASSUME_TAC o C MATCH_MP
     (ASSUME `(P:B->bool) IN dom2`))] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "pl" (MP_TAC o SPEC `P:B->bool`) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The admissible divisors are a subgroup of the divisors of degree 0.       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ADMISSIBLE_SUBGROUP = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> {d | curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d}
         subgroup_of
         subgroup_generated
          (free_abelian_group {w | curve_place (k,l) h w})
          {d | curve_divisor_degree (k,l) h d = &0}`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN CONJ_TAC THENL
   [REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM;
                CONJUNCT2 FREE_ABELIAN_GROUP; CURVE_COVER_ADMISSIBLE_0;
                CURVE_COVER_ADMISSIBLE_NEG; CURVE_COVER_ADMISSIBLE_ADD] THEN
    X_GEN_TAC `d:(B->bool)frag` THEN
    REWRITE_TAC[curve_cover_admissible] THEN STRIP_TAC THEN
    USE_THEN "cov" (fun th -> MATCH_MP_TAC
     (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th)) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `d:(B->bool)frag` THEN DISCH_THEN(LABEL_TAC "adm") THEN
    USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a ->
      ACCEPT_TAC(MATCH_MP CURVE_COVER_ADMISSIBLE_DEGREE (CONJ th a))))]);;

(* ------------------------------------------------------------------------- *)
(* What is known of an admissible divisor d: it is a divisor of degree 0,    *)
(* its gluing datum is an admissible triple of the glued curve, and the      *)
(* specialization of its class is the class of its gluing datum.             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ADMISSIBLE_CLASS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d
             ==> d IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w}) /\
                 curve_divisor_degree (k,l) h d = &0 /\
                 curve_cover_glue fb (dom1,pm1) (dom2,pm2)
                   (curve_cover_nodes m (xs,xt)) d IN
                 curve_glued_admissible
                   (subfield_generated fb (IMAGE s v),fb) I
                   (curve_cover_nodes m (xs,xt)) /\
                 curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                   (curve_cover_nodes m (xs,xt))
                   (right_coset
                     (free_abelian_group {w | curve_place (k,l) h w})
                     (curve_principal_divisors (k,l) h INTER
                      {c | curve_divisor_degree (k,l) h c = &0}) d) =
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
                  (curve_cover_glue fb (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt)) d)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_THEN(LABEL_TAC "adm") THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "cov" (fun th -> MATCH_MP_TAC
     (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th)) THEN
    USE_THEN "adm" (ACCEPT_TAC o CONJUNCT1 o
      REWRITE_RULE[curve_cover_admissible]);
    USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a ->
      ACCEPT_TAC(MATCH_MP CURVE_COVER_ADMISSIBLE_DEGREE (CONJ th a))));
    USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a ->
      ACCEPT_TAC(MATCH_MP (MATCH_MP CURVE_COVER_GLUE_IN_ADMISSIBLE th) a)));
    USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a ->
      ACCEPT_TAC(MATCH_MP (MATCH_MP CURVE_COVER_SP th) a)))]);;

(* ------------------------------------------------------------------------- *)
(* THE GOOD CLASSES ARE A SUBGROUP OF Pic0: the image of the admissible      *)
(* divisors under the class map.                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GOOD_CLASS_SUBGROUP = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                (dom2,pm2) x}
         subgroup_of curve_pic0 (k,l) h`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (ASSUME_TAC o MATCH_MP CURVE_COVER_ADMISSIBLE_SUBGROUP) THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 1 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  SUBGOAL_THEN
   `{x | curve_cover_good_class (k,l) (h:A->B) v (fb:C ring,s) (dom1,pm1)
           (dom2,pm2) x} =
    IMAGE (right_coset
            (subgroup_generated
              (free_abelian_group {w | curve_place (k,l) h w})
              {d | curve_divisor_degree (k,l) h d = &0})
            (curve_principal_divisors (k,l) h INTER
             {d | curve_divisor_degree (k,l) h d = &0}))
          {d | curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; curve_cover_good_class;
                RIGHT_COSET_SUBGROUP_GENERATED] THEN
    GEN_TAC THEN EQ_TAC THEN MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[curve_pic0] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC
   `subgroup_generated
     (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
     {d | curve_divisor_degree (k,l) h d = &0}` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_RIGHT_COSET THEN
  ASM_SIMP_TAC[CURVE_PIC0_NORMAL]);;

(* ------------------------------------------------------------------------- *)
(* The same, pointwise.                                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GOOD_CLASS_IN_PIC0 = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
               (dom2,pm2) x
             ==> x IN group_carrier (curve_pic0 (k,l) h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP) THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]);;

let CURVE_COVER_GOOD_CLASS_ID = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (group_id (curve_pic0 (k,l) h))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP) THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]);;

let CURVE_COVER_GOOD_CLASS_INV = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
               (dom2,pm2) x
             ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                   (dom2,pm2) (group_inv (curve_pic0 (k,l) h) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP) THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]);;

let CURVE_COVER_GOOD_CLASS_MUL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !x y. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) x /\
               curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) y
               ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) (group_mul (curve_pic0 (k,l) h) x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP) THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]);;

let CURVE_COVER_GOOD_CLASS_DIV = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !x y. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) x /\
               curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) y
               ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) (group_div (curve_pic0 (k,l) h) x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP) THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM; group_div] THEN
  SIMP_TAC[]);;

let CURVE_COVER_GOOD_CLASS_POW = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !x n. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) x
               ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) (group_pow (curve_pic0 (k,l) h) x n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP) THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:(B->bool)frag->bool`; `n:num`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] IN_SUBGROUP_POW)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ========================================================================= *)
(* 2. THE SPECIALIZATION IS A HOMOMORPHISM.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The gluing datum is additive (with CURVE_COVER_GLUE_SUB of FLT/           *)
(* mg_cover_sp.ml). The residue map s and the ring v occur on the right      *)
(* hand sides only: instantiate them before rewriting.                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GLUE_0 = prove
 (`!(fb:C ring) (s:A->C) v (dom1:(B->bool)->bool) pm1 dom2 pm2 gs.
        curve_cover_glue fb (dom1,pm1) (dom2,pm2) gs frag_0 =
        group_id
         (curve_gluing_group (subfield_generated fb (IMAGE s v),fb) I gs)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cgp_gluing_ops; curve_cover_glue; CURVE_CHART_REDUCTION_0;
              PAIR_EQ] THEN
  REWRITE_TAC[SUBFIELD_GENERATED]);;

let CURVE_COVER_GLUE_ADD = prove
 (`!(fb:C ring) (s:A->C) v (dom1:(B->bool)->bool) pm1 dom2 pm2 gs d d'.
        curve_cover_glue fb (dom1,pm1) (dom2,pm2) gs (frag_add d d') =
        group_mul
         (curve_gluing_group (subfield_generated fb (IMAGE s v),fb) I gs)
         (curve_cover_glue fb (dom1,pm1) (dom2,pm2) gs d)
         (curve_cover_glue fb (dom1,pm1) (dom2,pm2) gs d')`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cgp_gluing_ops; curve_cover_glue; CURVE_CHART_REDUCTION_ADD;
              PAIR_EQ] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:(C->bool)#(C->bool)` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
  SUBGOAL_THEN
   `ring_1 fb = ring_1 (subfield_generated fb (IMAGE (s:A->C) v))`
  SUBST1_TAC THENL [REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  SIMP_TAC[RING_MUL_LID; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* THE SPECIALIZATION IS A GROUP HOMOMORPHISM from the good classes to the   *)
(* glued Pic0 of the residue curve.                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SP_HOMOMORPHISM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> group_homomorphism
          (subgroup_generated (curve_pic0 (k,l) h)
            {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                   (dom2,pm2) x},
           curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
            (curve_cover_nodes m (xs,xt)))
          (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (ASSUME_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP) THEN
  USE_THEN "cov" (LABEL_TAC "ac" o MATCH_MP CURVE_COVER_ADMISSIBLE_CLASS) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 1 ths; el 8 ths] THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th))) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:(B->bool)frag->bool` THEN
    GEN_REWRITE_TAC LAND_CONV [curve_cover_good_class] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
     (CONJUNCTS_THEN2 (LABEL_TAC "ad") SUBST1_TAC)) THEN
    USE_THEN "ac" (fun th -> USE_THEN "ad" (fun a ->
      STRIP_ASSUME_TAC(MATCH_MP th a))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_GLUED_PIC0_MK_IN_CARRIER THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`] THEN
    REWRITE_TAC[curve_cover_good_class] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d:(B->bool)frag`
       (CONJUNCTS_THEN2 (LABEL_TAC "ad") SUBST1_TAC))
     (X_CHOOSE_THEN `d':(B->bool)frag`
       (CONJUNCTS_THEN2 (LABEL_TAC "ae") SUBST1_TAC))) THEN
    SUBGOAL_THEN
     `curve_cover_admissible (v:A->bool) (fb:C ring,s) (dom1,pm1) (dom2,pm2)
        (frag_add d d':(B->bool)frag)`
    (LABEL_TAC "as") THENL
     [MATCH_MP_TAC CURVE_COVER_ADMISSIBLE_ADD THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "ac" (fun th ->
      USE_THEN "ad" (fun a -> STRIP_ASSUME_TAC(MATCH_MP th a)) THEN
      USE_THEN "ae" (fun a -> STRIP_ASSUME_TAC(MATCH_MP th a)) THEN
      USE_THEN "as" (fun a -> STRIP_ASSUME_TAC(MATCH_MP th a))) THEN
    ASM_SIMP_TAC[CURVE_PIC0_MUL; CURVE_GLUED_PIC0_MK_MUL] THEN
    REWRITE_TAC[ISPECL [`fb:C ring`; `s:A->C`; `v:A->bool`]
      CURVE_COVER_GLUE_ADD]]);;

(* ------------------------------------------------------------------------- *)
(* The same, pointwise.                                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SP_IN_GLUED_PIC0 = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
               (dom2,pm2) x
             ==> curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                   (curve_cover_nodes m (xs,xt)) x IN
                 group_carrier
                  (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (ASSUME_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP) THEN
  USE_THEN "cov" (MP_TAC o MATCH_MP CURVE_COVER_SP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE;
               IN_ELIM_THM] THEN
  SIMP_TAC[]);;

let CURVE_COVER_SP_ID = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (curve_cover_nodes m (xs,xt)) (group_id (curve_pic0 (k,l) h)) =
         group_id
          (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
            (curve_cover_nodes m (xs,xt)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (ASSUME_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP) THEN
  USE_THEN "cov" (MP_TAC o MATCH_MP CURVE_COVER_SP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE;
               IN_ELIM_THM] THEN
  SIMP_TAC[]);;

let CURVE_COVER_SP_INV = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
               (dom2,pm2) x
             ==> curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                   (curve_cover_nodes m (xs,xt))
                   (group_inv (curve_pic0 (k,l) h) x) =
                 group_inv
                  (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt)))
                  (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt)) x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (ASSUME_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP) THEN
  USE_THEN "cov" (MP_TAC o MATCH_MP CURVE_COVER_SP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE;
               IN_ELIM_THM] THEN
  SIMP_TAC[]);;

let CURVE_COVER_SP_MUL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !x y. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) x /\
               curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) y
               ==> curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                     (curve_cover_nodes m (xs,xt))
                     (group_mul (curve_pic0 (k,l) h) x y) =
                   group_mul
                    (curve_glued_pic0
                      (subfield_generated fb (IMAGE s v),fb) I
                      (curve_cover_nodes m (xs,xt)))
                    (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                      (curve_cover_nodes m (xs,xt)) x)
                    (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                      (curve_cover_nodes m (xs,xt)) y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (ASSUME_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP) THEN
  USE_THEN "cov" (MP_TAC o MATCH_MP CURVE_COVER_SP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE;
               IN_ELIM_THM] THEN
  SIMP_TAC[]);;

let CURVE_COVER_SP_DIV = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !x y. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) x /\
               curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) y
               ==> curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                     (curve_cover_nodes m (xs,xt))
                     (group_div (curve_pic0 (k,l) h) x y) =
                   group_div
                    (curve_glued_pic0
                      (subfield_generated fb (IMAGE s v),fb) I
                      (curve_cover_nodes m (xs,xt)))
                    (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                      (curve_cover_nodes m (xs,xt)) x)
                    (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                      (curve_cover_nodes m (xs,xt)) y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (ASSUME_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP) THEN
  USE_THEN "cov" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV o
    MATCH_MP CURVE_COVER_SP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_DIV_SUBGROUP_GENERATED; IN_ELIM_THM] THEN
  SIMP_TAC[]);;

let CURVE_COVER_SP_POW = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !x n. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) x
               ==> curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                     (curve_cover_nodes m (xs,xt))
                     (group_pow (curve_pic0 (k,l) h) x n) =
                   group_pow
                    (curve_glued_pic0
                      (subfield_generated fb (IMAGE s v),fb) I
                      (curve_cover_nodes m (xs,xt)))
                    (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                      (curve_cover_nodes m (xs,xt)) x) n`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (ASSUME_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP) THEN
  USE_THEN "cov" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW o
    MATCH_MP CURVE_COVER_SP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_POW_SUBGROUP_GENERATED; IN_ELIM_THM] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pair of Pic0 classes of a specialization (curve_glued_to_pic0_pair    *)
(* of FLT/curvegluedpic0.ml): the classes of the two reductions.             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SP_TO_PIC0_PAIR = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d
             ==> curve_glued_to_pic0_pair
                  (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt))
                  (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt))
                    (right_coset
                      (free_abelian_group {w | curve_place (k,l) h w})
                      (curve_principal_divisors (k,l) h INTER
                       {c | curve_divisor_degree (k,l) h c = &0}) d)) =
                 (right_coset
                   (free_abelian_group
                     {w | curve_place
                           (subfield_generated fb (IMAGE s v),fb) I w})
                   (curve_principal_divisors
                     (subfield_generated fb (IMAGE s v),fb) I INTER
                    {e | curve_divisor_degree
                          (subfield_generated fb (IMAGE s v),fb) I e = &0})
                   (curve_chart_reduction (dom1,pm1) d),
                  right_coset
                   (free_abelian_group
                     {w | curve_place
                           (subfield_generated fb (IMAGE s v),fb) I w})
                   (curve_principal_divisors
                     (subfield_generated fb (IMAGE s v),fb) I INTER
                    {e | curve_divisor_degree
                          (subfield_generated fb (IMAGE s v),fb) I e = &0})
                   (curve_chart_reduction (dom2,pm2) d))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_THEN(LABEL_TAC "ad") THEN
  USE_THEN "cov" (fun th -> USE_THEN "ad" (fun a -> STRIP_ASSUME_TAC
   (MATCH_MP (MATCH_MP CURVE_COVER_ADMISSIBLE_CLASS th) a))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `curve_cover_nodes m ((xs:num->C->bool),(xt:num->C->bool))`;
    `curve_cover_glue (fb:C ring) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt)) (d:(B->bool)frag)`]
   cgp_to_pair_mk) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "cov" (fun th -> REWRITE_TAC
   [el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th));
    CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th)]) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[curve_cover_glue]);;

(* ------------------------------------------------------------------------- *)
(* The kernel: the specialization of the class of an admissible divisor is   *)
(* trivial exactly when its gluing datum is glued principal.                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SP_EQ_ID = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d
             ==> (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                   (curve_cover_nodes m (xs,xt))
                   (right_coset
                     (free_abelian_group {w | curve_place (k,l) h w})
                     (curve_principal_divisors (k,l) h INTER
                      {c | curve_divisor_degree (k,l) h c = &0}) d) =
                  group_id
                   (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                     (curve_cover_nodes m (xs,xt))) <=>
                  curve_cover_glue fb (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt)) d IN
                  curve_glued_principal
                    (subfield_generated fb (IMAGE s v),fb) I
                    (curve_cover_nodes m (xs,xt)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_THEN(LABEL_TAC "ad") THEN
  USE_THEN "cov" (fun th -> USE_THEN "ad" (fun a ->
    STRIP_ASSUME_TAC
     (MATCH_MP (MATCH_MP CURVE_COVER_ADMISSIBLE_CLASS th) a) THEN
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[curve_glued_admissible; IN_ELIM_THM]
     (MATCH_MP (MATCH_MP CURVE_COVER_GLUE_IN_ADMISSIBLE th) a))))) THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 8 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th))) THEN
  SUBGOAL_THEN
   `(curve_glued_principal (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       (curve_cover_nodes m (xs,xt)) INTER
     curve_glued_admissible (subfield_generated fb (IMAGE s v),fb) I
       (curve_cover_nodes m (xs,xt))) subgroup_of
    curve_gluing_group (subfield_generated fb (IMAGE s v),fb) I
      (curve_cover_nodes m (xs,xt))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    REWRITE_TAC[cgp_admissible_subgroup] THEN
    MATCH_MP_TAC cgp_principal_subgroup THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[curve_glued_pic0] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ID; cgp_principal_admissible_subgroup] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; IN_INTER]);;

(* ========================================================================= *)
(* 3. TORSION PRIME TO THE RESIDUE CHARACTERISTIC: THE SPECIALIZATION IS     *)
(* INJECTIVE ON THE GOOD CLASSES KILLED BY n.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The good classes killed by n are a subgroup of Pic0.                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GOOD_TORSION_SUBGROUP = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !n. {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                    (dom2,pm2) x /\
                  group_pow (curve_pic0 (k,l) h) x n =
                  group_id (curve_pic0 (k,l) h)}
             subgroup_of curve_pic0 (k,l) h`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN GEN_TAC THEN
  USE_THEN "cov" (ASSUME_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP) THEN
  USE_THEN "cov" (ASSUME_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0) THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 1 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  SUBGOAL_THEN
   `{x | curve_cover_good_class (k,l) (h:A->B) v (fb:C ring,s) (dom1,pm1)
           (dom2,pm2) x /\
         group_pow (curve_pic0 (k,l) h) x n = group_id (curve_pic0 (k,l) h)} =
    {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x}
    INTER
    {x | x IN group_carrier (curve_pic0 (k,l) h) /\
         group_pow (curve_pic0 (k,l) h) x n = group_id (curve_pic0 (k,l) h)}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `x:(B->bool)frag->bool` THEN
    ASM_CASES_TAC
     `curve_cover_good_class (k,l) (h:A->B) v (fb:C ring,s) (dom1,pm1)
        (dom2,pm2) x` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    ASM_SIMP_TAC[CURVE_PIC0_TORSION_SUBGROUP]]);;

(* ------------------------------------------------------------------------- *)
(* On that subgroup the specialization is a monomorphism, when n is not 0    *)
(* in the residue field (CURVE_COVER_SP_TORSION and the homomorphism).       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SP_TORSION_MONOMORPHISM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ~(ring_of_num fb n = ring_0 fb)
     ==> group_monomorphism
          (subgroup_generated (curve_pic0 (k,l) h)
            {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                   (dom2,pm2) x /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id (curve_pic0 (k,l) h)},
           curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
            (curve_cover_nodes m (xs,xt)))
          (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cov") (LABEL_TAC "nn")) THEN
  USE_THEN "cov" (ASSUME_TAC o SPEC `n:num` o
    MATCH_MP CURVE_COVER_GOOD_TORSION_SUBGROUP) THEN
  REWRITE_TAC[GROUP_MONOMORPHISM_ALT; GROUP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
    USE_THEN "cov" (fun th -> MATCH_MP_TAC
     (MATCH_MP CURVE_COVER_SP_IN_GLUED_PIC0 th)) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "cov" (fun th -> MATCH_MP_TAC
     (MATCH_MP CURVE_COVER_SP_MUL th)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
    USE_THEN "cov" (fun th -> MATCH_MP_TAC(MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_SP_TORSION) th)) THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]]);;

let CURVE_COVER_SP_TORSION_INJECTIVE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ~(ring_of_num fb n = ring_0 fb)
     ==> !x y. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) x /\
               curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                 (dom2,pm2) y /\
               group_pow (curve_pic0 (k,l) h) x n =
               group_id (curve_pic0 (k,l) h) /\
               group_pow (curve_pic0 (k,l) h) y n =
               group_id (curve_pic0 (k,l) h) /\
               curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                 (curve_cover_nodes m (xs,xt)) x =
               curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                 (curve_cover_nodes m (xs,xt)) y
               ==> x = y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(SPEC `n:num` (MATCH_MP CURVE_COVER_GOOD_TORSION_SUBGROUP
      (CONJUNCT1 th))) THEN
    MP_TAC(CONJUNCT2(REWRITE_RULE[group_monomorphism]
      (MATCH_MP CURVE_COVER_SP_TORSION_MONOMORPHISM th)))) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   [MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    REPEAT STRIP_TAC THEN MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_hom_saved_interface;;
type_invention_error := mg_cover_hom_saved_tie;;
