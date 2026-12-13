(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS AGAINST A CURVE WITH ONE     *)
(* COMPONENT: THE PUSH FORWARD LAW.                                          *)
(*                                                                           *)
(* A function field l of one variable over an algebraically closed valued    *)
(* field k with a covering by two component charts and annuli                *)
(* (curve_two_component_covering of FLT/mg_cover_defs.ml; residue            *)
(* curve fb), a function field l0 over k with a covering by one chart        *)
(* without nodes (curve_one_component_covering of FLT/mg_cover_one.ml;       *)
(* residue curve fb0), and a finite embedding al of l0 into l over k that    *)
(* is a morphism of charts from the chart of l0 to BOTH charts of l          *)
(* (component_chart_morphism of FLT/mg_cover_corr_defs.ml), with the         *)
(* residue maps ph1 and ph2 of fb0 into fb. Divisors of l are pushed forward *)
(* to l0 along al (FLT/curvepushpull.ml), divisors of fb to fb0 along        *)
(* ph1 and along ph2. Nothing here is special to modular curves; the two     *)
(* degeneracy maps from a modular curve of level N q to the curve of level   *)
(* N, at a prime q that divides the level once, are to be instances (there   *)
(* one residue map is the identity and the other one the Frobenius map).     *)
(*                                                                           *)
(*  COMPONENT_CHART_MORPHISM_BASE_PLACES  a morphism of charts over the      *)
(*     identity of k: the residue map acts on the constants of the residue   *)
(*     curves as the identity of the residue field, and the places, degrees, *)
(*     principal divisors and Pic0 of the upper field and of the upper       *)
(*     residue curve over the lower constants are their own.                 *)
(*  CURVE_COVER_CHART_PUSHFORWARD_REDUCTION  for a divisor d of l with       *)
(*     support in the two chart domains, the reduction of the push forward   *)
(*     of d is the sum of the push forward along ph1 of the first reduction  *)
(*     of d and the push forward along ph2 of the second reduction of d.     *)
(*  CURVE_COVER_CHART_PUSHFORWARD_SP  THE PUSH FORWARD LAW on admissible     *)
(*     divisors, when principal divisors of l push forward to principal      *)
(*     divisors of l0: the specialization (curve_chart_sp) of the push       *)
(*     forward of the class of an admissible divisor d is the class of that  *)
(*     sum.                                                                  *)
(*  CURVE_COVER_CHART_PUSHFORWARD_SP_PAIR  THE PUSH FORWARD LAW on good      *)
(*     classes: if the specialization of the good class x has the pair       *)
(*     (a,b) of Pic0 classes of fb, the specialization of the push forward   *)
(*     of x is the product of the push forward of a along ph1 and the push   *)
(*     forward of b along ph2 (when principal divisors of fb push forward    *)
(*     to principal divisors of fb0 along ph1 and ph2).                      *)
(*  CURVE_COVER_CHART_PUSHFORWARD_TORIC  hence a good class whose            *)
(*     specialization has the trivial pair is pushed forward to a class      *)
(*     with trivial specialization.                                          *)
(*                                                                           *)
(* The cross terms are essential: the pair of the specialization of x is     *)
(* NOT the pair of the specializations of two push forwards of x (for two    *)
(* maps al, be with the residue maps (ph1,ph2) and (ph2,ph1) the two push    *)
(* forwards specialize to ph1 a + ph2 b and ph2 a + ph1 b).                  *)
(*                                                                           *)
(* The proofs: the push forward of a place of degree 1 is its restriction    *)
(* (CURVE_DIVISOR_PUSHFORWARD_RATIONAL), and COMPONENT_CHART_MORPHISM_       *)
(* PUSHFORWARD_PLACE of FLT/mg_cover_corr.ml reads the reduction of the      *)
(* restriction of a place of a chart domain off the morphism of charts; a    *)
(* place of the first domain is not in the second (the covering is full);    *)
(* CURVE_CHART_SP (the specialization of the class of ANY divisor of l0 is   *)
(* the class of its reduction) and CURVE_COVER_SP_TO_PIC0_PAIR do the rest.  *)
(*                                                                           *)
(* General lemmas:                                                           *)
(* CURVE_PIC0_PUSHFORWARD_BASE, the push forward of classes of Pic0 with     *)
(* the base map of the upper field named.                                    *)
(*                                                                           *)
(* The file needs FLT/mg_cover_corr.ml and FLT/mg_cover_one.ml;              *)
(* its text is read with num on top, then real, then int, and the interface  *)
(* and type_invention_error are restored at the end.                         *)
(* ========================================================================= *)

let mg_cover_one_push_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_corr.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_one.ml";;
type_invention_error := true;;

let mg_cover_one_push_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The push forward of classes with the base map of the upper field named:   *)
(* CURVE_PIC0_PUSHFORWARD of FLT/curvepushpull.ml speaks of the upper        *)
(* field over k through j o h; here the upper field has its own map h of k   *)
(* with al o hz = h on k (curve_pushforward_principal is of                  *)
(* FLT/mg_cover_corr_defs.ml).                                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_PUSHFORWARD_BASE = prove
 (`!k (l0:D ring) (l:B ring) (hz:A->D) h al.
        field_extension (k,l0) hz /\ algebraic_extension (l0,l) al /\
        (!c. c IN ring_carrier k ==> al(hz c) = h c) /\
        curve_pushforward_principal (k,l0,l) hz al
        ==> group_homomorphism (curve_pic0 (k,l) h,curve_pic0 (k,l0) hz)
             (\c. right_coset
                   (free_abelian_group {P | curve_place (k,l0) hz P})
                   (curve_principal_divisors (k,l0) hz INTER
                    {c | curve_divisor_degree (k,l0) hz c = &0})
                   (curve_divisor_pushforward (l0,l) al (@d. d IN c))) /\
            (!d. d IN group_carrier
                       (free_abelian_group {P | curve_place (k,l) h P}) /\
                 curve_divisor_degree (k,l) h d = &0
                 ==> right_coset
                      (free_abelian_group {P | curve_place (k,l0) hz P})
                      (curve_principal_divisors (k,l0) hz INTER
                       {c | curve_divisor_degree (k,l0) hz c = &0})
                      (curve_divisor_pushforward (l0,l) al
                        (@d'. d' IN
                              right_coset
                               (free_abelian_group
                                 {P | curve_place (k,l) h P})
                               (curve_principal_divisors (k,l) h INTER
                                {c | curve_divisor_degree (k,l) h c = &0})
                               d)) =
                     right_coset
                      (free_abelian_group {P | curve_place (k,l0) hz P})
                      (curve_principal_divisors (k,l0) hz INTER
                       {c | curve_divisor_degree (k,l0) hz c = &0})
                      (curve_divisor_pushforward (l0,l) al d))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe ae sl pp" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(al:D->B) o (hz:A->D)`; `h:A->B`]
    CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `curve_pic0 (k,l) ((al:D->B) o (hz:A->D)) = curve_pic0 (k,l) (h:A->B)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[curve_pic0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:D ring`; `l:B ring`; `hz:A->D`; `al:D->B`]
    CURVE_PIC0_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [USE_THEN "pp" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_pushforward_principal] th]) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* ONE CHART OVER ONE CHART, OVER THE IDENTITY OF THE BASE.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A morphism of charts over the identity of k (al o hz = h on k). The       *)
(* residue map agrees with the residue maps of v on the constants; the       *)
(* places, their degrees, the degrees of divisors, the principal divisors    *)
(* and Pic0 of the upper field over k through al are its own, and those of   *)
(* the upper residue curve over the lower constants through the residue map  *)
(* are its own (COMPONENT_CHART_MORPHISM_CONSTANTS and _RESIDUE_PLACES of    *)
(* FLT/mg_cover_corr.ml at the identity of k).                               *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_MORPHISM_BASE_PLACES = prove
 (`!k (l0:D ring) (hz:A->D) v (fb0:E ring) s0 w0 r0 dom0 pm0
    (l:B ring) h (fb:C ring) s w r dom pm al ph.
        regular_prolongation (k,l0) hz v (fb0,s0) (w0,r0) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        (!a. a IN v ==> a IN ring_carrier k) /\
        ring_carrier (subfield_generated fb0 (IMAGE s0 v)) = IMAGE s0 v /\
        ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
        (!c. c IN ring_carrier k ==> al(hz c) = h c) /\
        component_chart_morphism (l0,fb0) (w0,r0) (dom0,pm0) (w,r) (dom,pm)
          (al,ph)
        ==> (!a. a IN v ==> ph(s0 a) = s a) /\
            curve_place (k,l) (al o hz) = curve_place (k,l) h /\
            curve_place_degree (k,l) (al o hz) = curve_place_degree (k,l) h /\
            curve_divisor_degree (k,l) (al o hz) =
            curve_divisor_degree (k,l) h /\
            curve_principal_divisors (k,l) (al o hz) =
            curve_principal_divisors (k,l) h /\
            curve_pic0 (k,l) (al o hz) = curve_pic0 (k,l) h /\
            curve_place (subfield_generated fb0 (IMAGE s0 v),fb) (ph o I) =
            curve_place (subfield_generated fb (IMAGE s v),fb) I /\
            curve_place_degree
             (subfield_generated fb0 (IMAGE s0 v),fb) (ph o I) =
            curve_place_degree (subfield_generated fb (IMAGE s v),fb) I /\
            curve_divisor_degree
             (subfield_generated fb0 (IMAGE s0 v),fb) (ph o I) =
            curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I /\
            curve_principal_divisors
             (subfield_generated fb0 (IMAGE s0 v),fb) (ph o I) =
            curve_principal_divisors
             (subfield_generated fb (IMAGE s v),fb) I /\
            curve_pic0 (subfield_generated fb0 (IMAGE s0 v),fb) (ph o I) =
            curve_pic0 (subfield_generated fb (IMAGE s v),fb) I`,
  REPEAT GEN_TAC THEN INTRO_TAC "rp0 rp vk cb0 cb sl mor" THEN
  SUBGOAL_THEN `!a:A. a IN v ==> (ph:E->C) ((s0:A->E) a) = (s:A->C) a`
  (LABEL_TAC "cst") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `fb0:E ring`;
      `s0:A->E`; `w0:D->bool`; `r0:D->E`; `dom0:(D->bool)->bool`;
      `pm0:(D->bool)->(E->bool)`; `l:B ring`; `h:A->B`; `fb:C ring`;
      `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
      `pm:(B->bool)->(C->bool)`; `al:D->B`; `ph:E->C`; `I:A->A`]
     COMPONENT_CHART_MORPHISM_CONSTANTS) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(al:D->B) o (hz:A->D)`; `h:A->B`]
    CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`fb0:E ring`; `fb:C ring`; `s0:A->E`; `s:A->C`;
                 `v:A->bool`; `ph:E->C`; `I:A->A`]
    COMPONENT_CHART_MORPHISM_RESIDUE_PLACES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_THM] THEN MESON_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[curve_pic0]);;

(* ========================================================================= *)
(* TWO CHARTS OVER ONE CHART: THE PUSH FORWARD.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The reduction of the push forward of a divisor with support in the two    *)
(* chart domains: the push forward along ph1 of its first reduction plus     *)
(* the push forward along ph2 of its second reduction.                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CHART_PUSHFORWARD_REDUCTION = prove
 (`!k (l0:D ring) (l:B ring) hz (h:A->B) v abv pv (fb0:E ring) s0
    (fb:C ring) s w0 r0 dom0 pm0 w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt al ph1 ph2.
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
       (dom2,pm2) (al,ph2)
     ==> !d. curve_cover_good_divisor (dom1,dom2) d
             ==> curve_chart_reduction (dom0,pm0)
                   (curve_divisor_pushforward (l0,l) al d) =
                 frag_add
                  (curve_divisor_pushforward (fb0,fb) ph1
                    (curve_chart_reduction (dom1,pm1) d))
                  (curve_divisor_pushforward (fb0,fb) ph2
                    (curve_chart_reduction (dom2,pm2) d))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov cov0 fe sl fp1 fp2 mor1 mor2" THEN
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
    `pm1:(B->bool)->(C->bool)`; `al:D->B`; `ph1:E->C`]
   COMPONENT_CHART_MORPHISM_BASE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `fb0:E ring`;
    `s0:A->E`; `w0:D->bool`; `r0:D->E`; `dom0:(D->bool)->bool`;
    `pm0:(D->bool)->(E->bool)`; `l:B ring`; `h:A->B`; `fb:C ring`;
    `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `al:D->B`; `ph2:E->C`]
   COMPONENT_CHART_MORPHISM_BASE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "cov" (LABEL_TAC "dj" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISJOINT) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    LABEL_TAC "pmp1" (el 4 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    LABEL_TAC "pmp2" (el 4 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2)))) THEN
  REWRITE_TAC[curve_cover_good_divisor] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_LINEAR; CURVE_CHART_REDUCTION_0;
              CURVE_CHART_REDUCTION_SUB] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC FRAG_MODULE;
    ALL_TAC;
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    CONV_TAC FRAG_MODULE] THEN
  X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_UNION] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [ASM_INSTANCES_TAC ["dj",SPEC `P:B->bool` o CONJUNCT1] [] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
        ((pm1:(B->bool)->(C->bool)) P)`
    ASSUME_TAC THENL
     [USE_THEN "pmp1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `fb0:E ring`;
      `s0:A->E`; `w0:D->bool`; `r0:D->E`; `dom0:(D->bool)->bool`;
      `pm0:(D->bool)->(E->bool)`; `l:B ring`; `fb:C ring`;
      `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
      `pm1:(B->bool)->(C->bool)`; `al:D->B`; `ph1:E->C`; `P:B->bool`]
     COMPONENT_CHART_MORPHISM_PUSHFORWARD_PLACE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[CURVE_CHART_REDUCTION_OF;
                    CURVE_DIVISOR_PUSHFORWARD_LINEAR] THEN
    CONV_TAC FRAG_MODULE;
    ASM_INSTANCES_TAC ["dj",SPEC `P:B->bool` o CONJUNCT2] [] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
        ((pm2:(B->bool)->(C->bool)) P)`
    ASSUME_TAC THENL
     [USE_THEN "pmp2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `fb0:E ring`;
      `s0:A->E`; `w0:D->bool`; `r0:D->E`; `dom0:(D->bool)->bool`;
      `pm0:(D->bool)->(E->bool)`; `l:B ring`; `fb:C ring`;
      `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `al:D->B`; `ph2:E->C`; `P:B->bool`]
     COMPONENT_CHART_MORPHISM_PUSHFORWARD_PLACE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[CURVE_CHART_REDUCTION_OF;
                    CURVE_DIVISOR_PUSHFORWARD_LINEAR] THEN
    CONV_TAC FRAG_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* THE PUSH FORWARD LAW ON ADMISSIBLE DIVISORS: the specialization of the    *)
(* push forward of the class of an admissible divisor d is the class of the  *)
(* sum of the push forwards of the two reductions of d.                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CHART_PUSHFORWARD_SP = prove
 (`!k (l0:D ring) (l:B ring) hz (h:A->B) v abv pv (fb0:E ring) s0
    (fb:C ring) s w0 r0 dom0 pm0 w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt al ph1 ph2.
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
     curve_pushforward_principal (k,l0,l) hz al
     ==> !d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d
             ==> curve_chart_sp (dom0,pm0)
                  (right_coset
                    (free_abelian_group {P | curve_place (k,l0) hz P})
                    (curve_principal_divisors (k,l0) hz INTER
                     {c | curve_divisor_degree (k,l0) hz c = &0})
                    (curve_divisor_pushforward (l0,l) al
                      (@d'. d' IN
                            right_coset
                             (free_abelian_group {P | curve_place (k,l) h P})
                             (curve_principal_divisors (k,l) h INTER
                              {c | curve_divisor_degree (k,l) h c = &0})
                             d))) =
                 right_coset
                  (free_abelian_group
                    {y | curve_place
                          (subfield_generated fb0 (IMAGE s0 v),fb0) I y})
                  (curve_principal_divisors
                    (subfield_generated fb0 (IMAGE s0 v),fb0) I INTER
                   {c | curve_divisor_degree
                         (subfield_generated fb0 (IMAGE s0 v),fb0) I c = &0})
                  (frag_add
                    (curve_divisor_pushforward (fb0,fb) ph1
                      (curve_chart_reduction (dom1,pm1) d))
                    (curve_divisor_pushforward (fb0,fb) ph2
                      (curve_chart_reduction (dom2,pm2) d)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov cov0 fe sl fp1 fp2 mor1 mor2 pp" THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_THEN(LABEL_TAC "adm") THEN
  USE_THEN "cov0" (fun th -> ASSUME_TAC(el 0 (CONJUNCTS
    (MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th)))) THEN
  USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a -> MP_TAC
   (MATCH_MP (MATCH_MP CURVE_COVER_ADMISSIBLE_CLASS th) a))) THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:D ring`; `l:B ring`; `hz:A->D`; `h:A->B`;
                 `al:D->B`] CURVE_PIC0_PUSHFORWARD_BASE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "cov0" (fun th -> REWRITE_TAC[MATCH_MP CURVE_CHART_SP th]) THEN
  MP_TAC(SPEC_ALL CURVE_COVER_CHART_PUSHFORWARD_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN
  ANTS_TAC THENL
   [USE_THEN "adm" (ACCEPT_TAC o CONJUNCT1 o
      REWRITE_RULE[curve_cover_admissible]);
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* THE PUSH FORWARD LAW ON GOOD CLASSES. For a good class x whose            *)
(* specialization has the pair (a,b) of Pic0 classes of the residue curve    *)
(* fb, the specialization of the push forward of x is the product, in Pic0   *)
(* of the residue curve fb0, of the push forward of a along ph1 and the      *)
(* push forward of b along ph2.                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CHART_PUSHFORWARD_SP_PAIR = prove
 (`!k (l0:D ring) (l:B ring) hz (h:A->B) v abv pv (fb0:E ring) s0
    (fb:C ring) s w0 r0 dom0 pm0 w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt al ph1 ph2.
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
       (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ph2
     ==> !x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x
             ==> curve_chart_sp (dom0,pm0)
                  (right_coset
                    (free_abelian_group {P | curve_place (k,l0) hz P})
                    (curve_principal_divisors (k,l0) hz INTER
                     {c | curve_divisor_degree (k,l0) hz c = &0})
                    (curve_divisor_pushforward (l0,l) al (@d. d IN x))) =
                 group_mul
                  (curve_pic0 (subfield_generated fb0 (IMAGE s0 v),fb0) I)
                  (right_coset
                    (free_abelian_group
                      {y | curve_place
                            (subfield_generated fb0 (IMAGE s0 v),fb0) I y})
                    (curve_principal_divisors
                      (subfield_generated fb0 (IMAGE s0 v),fb0) I INTER
                     {c | curve_divisor_degree
                           (subfield_generated fb0 (IMAGE s0 v),fb0) I c =
                          &0})
                    (curve_divisor_pushforward (fb0,fb) ph1
                      (@d. d IN
                           FST(curve_glued_to_pic0_pair
                                (subfield_generated fb (IMAGE s v),fb) I
                                (curve_cover_nodes m (xs,xt))
                                (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                                  (dom2,pm2) (curve_cover_nodes m (xs,xt))
                                  x)))))
                  (right_coset
                    (free_abelian_group
                      {y | curve_place
                            (subfield_generated fb0 (IMAGE s0 v),fb0) I y})
                    (curve_principal_divisors
                      (subfield_generated fb0 (IMAGE s0 v),fb0) I INTER
                     {c | curve_divisor_degree
                           (subfield_generated fb0 (IMAGE s0 v),fb0) I c =
                          &0})
                    (curve_divisor_pushforward (fb0,fb) ph2
                      (@d. d IN
                           SND(curve_glued_to_pic0_pair
                                (subfield_generated fb (IMAGE s v),fb) I
                                (curve_cover_nodes m (xs,xt))
                                (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                                  (dom2,pm2) (curve_cover_nodes m (xs,xt))
                                  x)))))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov cov0 fe sl fp1 fp2 mor1 mor2 pp pp1 pp2" THEN
  MP_TAC(SPEC_ALL CURVE_COVER_CHART_PUSHFORWARD_SP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sp") THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov0" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `fb0:E ring`;
    `s0:A->E`; `w0:D->bool`; `r0:D->E`; `dom0:(D->bool)->bool`;
    `pm0:(D->bool)->(E->bool)`; `l:B ring`; `h:A->B`; `fb:C ring`;
    `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `al:D->B`; `ph1:E->C`]
   COMPONENT_CHART_MORPHISM_BASE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `fb0:E ring`;
    `s0:A->E`; `w0:D->bool`; `r0:D->E`; `dom0:(D->bool)->bool`;
    `pm0:(D->bool)->(E->bool)`; `l:B ring`; `h:A->B`; `fb:C ring`;
    `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `al:D->B`; `ph2:E->C`]
   COMPONENT_CHART_MORPHISM_BASE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the two push forwards on the classes of the residue curve *)
  MP_TAC(ISPECL [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
                 `fb:C ring`; `I:E->E`; `ph1:E->C`]
    CURVE_PIC0_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [USE_THEN "pp1" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_pushforward_principal] th]) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    DISCH_THEN(LABEL_TAC "cl1" o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
                 `fb:C ring`; `I:E->E`; `ph2:E->C`]
    CURVE_PIC0_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [USE_THEN "pp2" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_pushforward_principal] th]) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    DISCH_THEN(LABEL_TAC "cl2" o CONJUNCT2)] THEN
  (* a good class is the class of an admissible divisor *)
  X_GEN_TAC `x:(B->bool)frag->bool` THEN
  GEN_REWRITE_TAC LAND_CONV [curve_cover_good_class] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "adm") SUBST1_TAC)) THEN
  USE_THEN "adm" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [curve_cover_admissible]) THEN
  USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a -> SUBST1_TAC
   (MATCH_MP (MATCH_MP CURVE_COVER_SP_TO_PIC0_PAIR th) a))) THEN
  REWRITE_TAC[FST; SND] THEN
  ASM_INSTANCES_TAC ["sp",SPEC `d:(B->bool)frag`] [] THEN
  DISCH_THEN SUBST1_TAC THEN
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
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  (* the product of two classes is the class of the sum *)
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_PIC0_MUL THEN
  MP_TAC(ISPECL
   [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
    `fb:C ring`; `I:E->E`; `ph1:E->C`;
    `curve_chart_reduction
      ((dom1:(B->bool)->bool),(pm1:(B->bool)->(C->bool))) d`]
   CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
    `fb:C ring`; `I:E->E`; `ph1:E->C`;
    `curve_chart_reduction
      ((dom1:(B->bool)->bool),(pm1:(B->bool)->(C->bool))) d`]
   CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
    `fb:C ring`; `I:E->E`; `ph2:E->C`;
    `curve_chart_reduction
      ((dom2:(B->bool)->bool),(pm2:(B->bool)->(C->bool))) d`]
   CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
    `fb:C ring`; `I:E->E`; `ph2:E->C`;
    `curve_chart_reduction
      ((dom2:(B->bool)->bool),(pm2:(B->bool)->(C->bool))) d`]
   CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE TRIVIAL PAIR GOES TO THE TRIVIAL CLASS: a good class whose            *)
(* specialization has the trivial pair of Pic0 classes of the residue curve  *)
(* is pushed forward to a class with trivial specialization.                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CHART_PUSHFORWARD_TORIC = prove
 (`!k (l0:D ring) (l:B ring) hz (h:A->B) v abv pv (fb0:E ring) s0
    (fb:C ring) s w0 r0 dom0 pm0 w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt al ph1 ph2.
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
       (subfield_generated fb0 (IMAGE s0 v),fb0,fb) I ph2
     ==> !x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
               x /\
             curve_glued_to_pic0_pair
               (subfield_generated fb (IMAGE s v),fb) I
               (curve_cover_nodes m (xs,xt))
               (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                 (curve_cover_nodes m (xs,xt)) x) =
             (group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I),
              group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I))
             ==> curve_chart_sp (dom0,pm0)
                  (right_coset
                    (free_abelian_group {P | curve_place (k,l0) hz P})
                    (curve_principal_divisors (k,l0) hz INTER
                     {c | curve_divisor_degree (k,l0) hz c = &0})
                    (curve_divisor_pushforward (l0,l) al (@d. d IN x))) =
                 group_id
                  (curve_pic0 (subfield_generated fb0 (IMAGE s0 v),fb0) I)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov cov0 fe sl fp1 fp2 mor1 mor2 pp pp1 pp2" THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CURVE_COVER_CHART_PUSHFORWARD_SP_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:(B->bool)frag->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov0" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `fb0:E ring`;
    `s0:A->E`; `w0:D->bool`; `r0:D->E`; `dom0:(D->bool)->bool`;
    `pm0:(D->bool)->(E->bool)`; `l:B ring`; `h:A->B`; `fb:C ring`;
    `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `al:D->B`; `ph1:E->C`]
   COMPONENT_CHART_MORPHISM_BASE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:D ring`; `hz:A->D`; `v:A->bool`; `fb0:E ring`;
    `s0:A->E`; `w0:D->bool`; `r0:D->E`; `dom0:(D->bool)->bool`;
    `pm0:(D->bool)->(E->bool)`; `l:B ring`; `h:A->B`; `fb:C ring`;
    `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `al:D->B`; `ph2:E->C`]
   COMPONENT_CHART_MORPHISM_BASE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the push forward of classes along ph1, ph2 keeps the neutral element *)
  MP_TAC(ISPECL [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
                 `fb:C ring`; `I:E->E`; `ph1:E->C`]
    CURVE_PIC0_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [USE_THEN "pp1" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_pushforward_principal] th]) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[group_homomorphism] o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`subfield_generated fb0 (IMAGE (s0:A->E) v)`; `fb0:E ring`;
                 `fb:C ring`; `I:E->E`; `ph2:E->C`]
    CURVE_PIC0_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [USE_THEN "pp2" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_pushforward_principal] th]) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[group_homomorphism] o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[GROUP_MUL_LID; GROUP_ID]);;

the_interface := mg_cover_one_push_saved_interface;;
type_invention_error := mg_cover_one_push_saved_tie;;
