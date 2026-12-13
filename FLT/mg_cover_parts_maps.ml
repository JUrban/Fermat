(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE FINITE PART OF THE      *)
(* TORSION UNDER MAPS OF THE CURVE.                                          *)
(*                                                                           *)
(* For a covering with two components (curve_two_component_covering of       *)
(* FLT/mg_cover_defs.ml) the finite part curve_cover_fin .. n of             *)
(* FLT/mg_cover_parts.ml is the set of the good classes of Pic0 killed       *)
(* by n (n = 0: all good classes). This file has three general facts on it;  *)
(* nothing in it is special to modular curves.                               *)
(*  - CURVE_COVER_FIN_SUBGROUP: the finite part is a subgroup of Pic0        *)
(*    (CURVE_COVER_GOOD_TORSION_SUBGROUP of FLT/mg_cover_hom.ml in the       *)
(*    vocabulary of the parts).                                              *)
(*  - CURVE_COVER_INERTIAL_DEPTH_FIN: for a semilinear automorphism (sg,tg)  *)
(*    that is inertial in the form with the depth                            *)
(*    (curve_cover_inertial_depth: it keeps the chart domains, every         *)
(*    annulus and the depth of its places) and every class x killed by n,    *)
(*    the class sg x / x lies in the finite part: it is good by              *)
(*    CURVE_COVER_KERNEL_DEPTH_MAP (FLT/mg_cover_ker.ml), for every n        *)
(*    and without a hypothesis on the value group, and it is killed by n     *)
(*    because sg acts on Pic0 by a homomorphism.                             *)
(*  - CURVE_COVER_STABLE_DOMAINS_GOOD: a semilinear automorphism (sg,tg)     *)
(*    whose action on the places maps each of the two chart domains into     *)
(*    itself maps admissible divisors to admissible divisors, good classes   *)
(*    to good classes and the finite part into itself. Nothing is asked of   *)
(*    the residue maps, the place maps or the annuli: the support of the     *)
(*    image lies in the domains, and the degrees of the two reductions are   *)
(*    the same (COMPONENT_CHART_REDUCTION_DEGREE_MAP of FLT/                 *)
(*    mg_cover_swap.ml for the map that is sg on the two domains and the     *)
(*    identity on the annuli: every place of the residue curve has degree    *)
(*    1, and the two domains are disjoint). So an automorphism that          *)
(*    permutes the crossings, like a Frobenius element, keeps the finite     *)
(*    part.                                                                  *)
(*                                                                           *)
(* The file needs FLT/mg_cover_parts.ml, FLT/mg_cover_swap.ml and            *)
(* FLT/mg_cover_group.ml (CURVE_PIC0_DIV); its text is read with num on      *)
(* top, then real, then int, and the interface and type_invention_error are  *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

let mg_cover_parts_maps_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_parts.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_swap.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_group.ml";;
type_invention_error := true;;

let mg_cover_parts_maps_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The finite part is a subgroup of Pic0.                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FIN_SUBGROUP = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !n. curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n
             subgroup_of curve_pic0 (k,l) h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o
    MATCH_MP CURVE_COVER_GOOD_TORSION_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[curve_cover_fin] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An inertial pair in the form with the depth: for every class x killed by  *)
(* n the class sg x / x lies in the finite part.                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_INERTIAL_DEPTH_FIN = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt sg tg n x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_inertial_depth (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m (adom,t1) (sg,tg) /\
     x IN group_carrier(curve_pic0 (k,l) h) /\
     group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h)
     ==> group_div (curve_pic0 (k,l) h)
           (IMAGE (frag_extend (frag_of o IMAGE sg)) x) x IN
         curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ind xc xn" THEN
  USE_THEN "cov" (ASSUME_TAC o CONJUNCT1 o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  USE_THEN "cov" (ASSUME_TAC o el 1 o CONJUNCTS o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "ind" (STRIP_ASSUME_TAC o
    REWRITE_RULE[curve_cover_inertial_depth]) THEN
  SUBGOAL_THEN
   `group_homomorphism (curve_pic0 (k,l) (h:A->B),curve_pic0 (k,l) h)
      (IMAGE (frag_extend (frag_of o IMAGE (sg:B->B))))`
  (LABEL_TAC "gh") THENL
   [MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN EXISTS_TAC `tg:A->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_CURVE_COVER_FIN] THEN
  (* the class lies in the subgroup of the classes killed by n *)
  SUBGOAL_THEN
   `group_div (curve_pic0 (k,l) (h:A->B))
      (IMAGE (frag_extend (frag_of o IMAGE (sg:B->B))) x) x IN
    {y | y IN group_carrier(curve_pic0 (k,l) h) /\
         group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)}`
  MP_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_DIV THEN
    ASM_SIMP_TAC[CURVE_PIC0_TORSION_SUBGROUP; IN_ELIM_THM] THEN
    USE_THEN "gh" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
    USE_THEN "gh" (MP_TAC o
      REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  (* it is good: a divisor d of the class x, and the class of sg d - d *)
  REMOVE_THEN "xc" MP_TAC THEN
  ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `frag_extend (frag_of o IMAGE (sg:B->B)) d IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h (frag_extend (frag_of o IMAGE sg) d) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `tg:A->A` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `tg:A->A`;
        `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_IMAGE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `tg:A->A`;
    `d:(B->bool)frag`] CURVE_PIC0_IMAGE_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `frag_extend (frag_of o IMAGE (sg:B->B)) (d:(B->bool)frag)`;
    `d:(B->bool)frag`] CURVE_PIC0_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "cov" (fun c -> MP_TAC(ISPEC `IMAGE (sg:B->B)`
    (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_KERNEL_DEPTH_MAP)
      c))) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A semilinear automorphism that maps each of the two chart domains into    *)
(* itself keeps the admissible divisors, the good classes and the finite     *)
(* part.                                                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_STABLE_DOMAINS_GOOD = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_automorphism l sg /\ ring_automorphism k tg /\
     (!c. c IN ring_carrier k ==> sg(h c) = h(tg c)) /\
     (!P. P IN dom1 ==> IMAGE sg P IN dom1) /\
     (!P. P IN dom2 ==> IMAGE sg P IN dom2)
     ==> (!d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d
              ==> curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
                    (frag_extend (frag_of o IMAGE sg) d)) /\
         (!x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x
              ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                    (dom2,pm2) (IMAGE (frag_extend (frag_of o IMAGE sg)) x)) /\
         (!n x. x IN curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n
                ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x IN
                    curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                      n)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov asg atg sl d1 d2" THEN
  USE_THEN "cov" (ASSUME_TAC o CONJUNCT1 o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  USE_THEN "cov" (fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    ASSUME_TAC(el 1 c) THEN LABEL_TAC "dg" (el 12 c)) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    LABEL_TAC "ch1" c1 THEN LABEL_TAC "ch2" c2) THEN
  USE_THEN "cov" (LABEL_TAC "gd" o
    MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
  USE_THEN "cov" (LABEL_TAC "dj" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISJOINT) THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> curve_place (k,l) h (IMAGE (sg:B->B) P)`
  (LABEL_TAC "pl") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_IMAGE THEN
    EXISTS_TAC `tg:A->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* a map u of the places: sg on the two domains, the identity elsewhere *)
  ABBREV_TAC
   `u = \P:B->bool.
          if P IN dom1 \/ P IN dom2 then IMAGE (sg:B->B) P else P` THEN
  SUBGOAL_THEN
   `(!P. curve_place (k,l) (h:A->B) P
         ==> curve_place (k,l) h ((u:(B->bool)->(B->bool)) P)) /\
    (!P. curve_place (k,l) (h:A->B) P ==> (u P IN dom1 <=> P IN dom1)) /\
    (!P. curve_place (k,l) (h:A->B) P ==> (u P IN dom2 <=> P IN dom2))`
  (CONJUNCTS_THEN2 (LABEL_TAC "up") (CONJUNCTS_THEN2 (LABEL_TAC "u1")
     (LABEL_TAC "u2"))) THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ASM_CASES_TAC `(P:B->bool) IN dom1` THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "d2" (fun b -> FIRST_ASSUM(MP_TAC o MATCH_MP b)) THEN
      USE_THEN "dj" (fun dj -> MESON_TAC[dj]);
      ASM_CASES_TAC `(P:B->bool) IN dom2` THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "d1" (fun b -> FIRST_ASSUM(MP_TAC o MATCH_MP b)) THEN
      USE_THEN "dj" (fun dj -> MESON_TAC[dj])];
    ALL_TAC] THEN
  (* admissible divisors *)
  SUBGOAL_THEN
   `!d. curve_cover_admissible v (fb:C ring,s:A->C) (dom1,pm1) (dom2,pm2) d
        ==> curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
              (frag_extend (frag_of o IMAGE (sg:B->B)) d)`
  (LABEL_TAC "adm") THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN REWRITE_TAC[curve_cover_admissible] THEN
    INTRO_TAC "g r1 r2" THEN
    USE_THEN "gd" (fun th -> USE_THEN "g" (ASSUME_TAC o MATCH_MP th)) THEN
    USE_THEN "g" (LABEL_TAC "sup" o
      REWRITE_RULE[curve_cover_good_divisor]) THEN
    SUBGOAL_THEN
     `frag_extend (frag_of o IMAGE (sg:B->B)) d =
      frag_extend (frag_of o (u:(B->bool)->(B->bool))) (d:(B->bool)frag)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `P:B->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[o_THM] THEN EXPAND_TAC "u" THEN
      REWRITE_TAC[] THEN
      USE_THEN "sup" (MP_TAC o SPEC `P:B->bool` o
        REWRITE_RULE[SUBSET; IN_UNION]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[curve_cover_good_divisor] THEN
      W(MP_TAC o PART_MATCH lhand FRAG_SUPPORT_FRAG_EXTEND o lhand o snd) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] SUBSET_TRANS) THEN
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; o_THM; FRAG_SUPPORT_OF;
                  SING_SUBSET; IN_UNION] THEN
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "sup" (MP_TAC o SPEC `P:B->bool` o
        REWRITE_RULE[SUBSET; IN_UNION]) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      USE_THEN "dj" (fun dj -> USE_THEN "u1" (fun a -> USE_THEN "u2" (fun b ->
        MESON_TAC[dj; a; b])));
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
        `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
        `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
        `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
        `u:(B->bool)->(B->bool)`] COMPONENT_CHART_REDUCTION_DEGREE_MAP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
        `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
        `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
        `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
        `u:(B->bool)->(B->bool)`] COMPONENT_CHART_REDUCTION_DEGREE_MAP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* good classes *)
  SUBGOAL_THEN
   `!x. curve_cover_good_class (k,l) (h:A->B) v (fb:C ring,s) (dom1,pm1)
          (dom2,pm2) x
        ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
              (IMAGE (frag_extend (frag_of o IMAGE (sg:B->B))) x)`
  (LABEL_TAC "good") THENL
   [GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [curve_cover_good_class] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
     (CONJUNCTS_THEN2 (LABEL_TAC "ad") SUBST1_TAC)) THEN
    USE_THEN "cov" (fun th -> USE_THEN "ad" (fun a ->
      let th2 = MATCH_MP (MATCH_MP CURVE_COVER_ADMISSIBLE_CLASS th) a in
      ASSUME_TAC(CONJUNCT1 th2) THEN
      ASSUME_TAC(CONJUNCT1(CONJUNCT2 th2)))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `tg:A->A`;
      `d:(B->bool)frag`] CURVE_PIC0_IMAGE_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC CURVE_COVER_GOOD_CLASS_ADMISSIBLE THEN
    USE_THEN "adm" MATCH_MP_TAC THEN USE_THEN "ad" ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "adm" ACCEPT_TAC;
    USE_THEN "good" ACCEPT_TAC;
    ALL_TAC] THEN
  (* the finite part *)
  SUBGOAL_THEN
   `group_homomorphism (curve_pic0 (k,l) (h:A->B),curve_pic0 (k,l) h)
      (IMAGE (frag_extend (frag_of o IMAGE (sg:B->B))))`
  (LABEL_TAC "gh") THENL
   [MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN EXISTS_TAC `tg:A->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CURVE_COVER_FIN] THEN
  INTRO_TAC "xc xn xg" THEN REPEAT CONJ_TAC THENL
   [USE_THEN "gh" (MP_TAC o
      REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    USE_THEN "gh" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
    USE_THEN "gh" (MP_TAC o REWRITE_RULE[group_homomorphism]) THEN
    SIMP_TAC[];
    USE_THEN "good" MATCH_MP_TAC THEN USE_THEN "xg" ACCEPT_TAC]);;

the_interface := mg_cover_parts_maps_saved_interface;;
type_invention_error := mg_cover_parts_maps_saved_tie;;
