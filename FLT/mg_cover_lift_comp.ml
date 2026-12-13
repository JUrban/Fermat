(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: TORSION AND THE COMPONENT   *)
(* MAP.                                                                      *)
(*                                                                           *)
(* For a two-component covering (curve_two_component_covering of FLT/        *)
(* mg_cover_defs.ml) write J for Pic0 of the function field l, K for the     *)
(* group of the good classes and SP for the specialization of K into the     *)
(* glued Pic0 of the residue curve fb. Let ig be a set of inertial maps of   *)
(* the covering (curve_cover_automorphism with the identities on the         *)
(* residue curves and on the crossings, FLT/mg_cover_group_defs.ml):         *)
(* each of them acts on J, keeps K and does not change SP                    *)
(* (CURVE_COVER_INERT_SP of FLT/mg_cover_group.ml). Let n be a number        *)
(* that is not 0 in fb.                                                      *)
(*                                                                           *)
(* 1. CURVE_COVER_INERT_ROOT_FIXED: an inertial map fixes every good class   *)
(*    whose n-th power it fixes. (For the map sg and the class y the class   *)
(*    sg y / y is good, killed by n and has trivial specialization, so it    *)
(*    is trivial: CURVE_COVER_SP_TORSION of FLT/mg_cover_sp.ml. For          *)
(*    y^n = 1 this is CURVE_COVER_INERT_TORSION_FIXED of FLT/                *)
(*    mg_cover_group.ml.)                                                    *)
(* 2. CURVE_COVER_FIXED_TORSION_LIFT: in characteristic 0, with the bound    *)
(*    n^(2 genus fb) for the classes of Pic0 of the residue curve killed by  *)
(*    n: for every class x of J fixed by ig whose n-th power is good there   *)
(*    is a class y of J FIXED BY ig AND KILLED BY n such that x / y is       *)
(*    good. (The n-slopes of x are, modulo n, the n-slopes of a class y      *)
(*    killed by n: CURVE_COVER_TORSION_SLOPES_SURJECTIVE of FLT/             *)
(*    mg_cover_lift.ml. Then x / y is good by CURVE_COVER_CLASS_SLOPES_DIV_  *)
(*    GOOD; its n-th power is x^n, which ig fixes; so ig fixes x / y by 1,   *)
(*    and y with it.) So, modulo the good classes, the classes fixed by ig   *)
(*    that are killed by n come from the fixed classes killed by n.          *)
(* 3. CURVE_COVER_COMPONENT_TORSION_LIFT: for a group of automorphisms of    *)
(*    the covering with its inertia subgroup ig (curve_cover_group) every    *)
(*    element of the component group character_component_group {e | e < m}   *)
(*    wd that is killed by n is the value of the component map               *)
(*    curve_cover_component at a class of J fixed by ig and killed by n.     *)
(*    It rests on 2 and on the two theorems CURVE_PIC0_FIXED_SUBGROUP and    *)
(*    CURVE_COVER_GROUP_COMPONENT of FLT/mg_cover_comp.ml (the               *)
(*    component map is a group epimorphism from the classes fixed by ig      *)
(*    onto the component group, and its kernel is the good classes).         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines (num on top,   *)
(* then real, then int) and restores the interface and type_invention_error  *)
(* at its end.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

let mg_cover_lift_comp_saved_tie = !type_invention_error;;
(* The needs lines. The first is read as in its own fresh load; the second   *)
(* pins the numeral priorities for the files that it reads beyond the        *)
(* first.                                                                    *)
type_invention_error := false;;
needs "FLT/mg_cover_lift.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_comp.ml";;
type_invention_error := true;;

let mg_cover_lift_comp_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* 1. AN INERTIAL MAP FIXES A GOOD CLASS WHOSE n-TH POWER IT FIXES.          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For an inertial map (sg,tg) of the covering, a good class y and a number  *)
(* n that is not 0 in the residue field: if sg fixes y^n, it fixes y. The    *)
(* class sg y / y is good, it is killed by n, and its specialization is 1.   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_INERT_ROOT_FIXED = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt sg tg n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (I,I,I) (sg,tg) /\
     ~(ring_of_num fb n = ring_0 fb)
     ==> !y. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
               (dom2,pm2) y /\
             IMAGE (frag_extend (frag_of o IMAGE sg))
                   (group_pow (curve_pic0 (k,l) h) y n) =
             group_pow (curve_pic0 (k,l) h) y n
             ==> IMAGE (frag_extend (frag_of o IMAGE sg)) y = y`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov aut nn" THEN
  X_GEN_TAC `y:(B->bool)frag->bool` THEN INTRO_TAC "gy fx" THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    LABEL_TAC "fe" (CONJUNCT1
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)) THEN
    LABEL_TAC "gp" (MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 th) THEN
    LABEL_TAC "gd" (MATCH_MP CURVE_COVER_GOOD_CLASS_DIV th) THEN
    LABEL_TAC "sd" (MATCH_MP CURVE_COVER_SP_DIV th) THEN
    LABEL_TAC "sc" (MATCH_MP CURVE_COVER_SP_IN_GLUED_PIC0 th)) THEN
  USE_THEN "gp" (fun th -> USE_THEN "gy" (LABEL_TAC "yc" o MATCH_MP th)) THEN
  USE_THEN "aut" (fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_COVER_AUTOMORPHISM_PAIR th) in
    USE_THEN "fe" (fun fe -> LABEL_TAC "hom"
     (MATCH_MP CURVE_PIC0_IMAGE_HOMOMORPHISM
       (end_itlist CONJ [fe; el 0 c; el 1 c; el 2 c])))) THEN
  LABELS_THEN ["cov"; "aut"] (fun ths -> USE_THEN "gy" (fun gy ->
    CONJUNCTS_THEN2 (LABEL_TAC "ga") (LABEL_TAC "sa")
     (MATCH_MP (MATCH_MP CURVE_COVER_INERT_SP (end_itlist CONJ ths)) gy))) THEN
  USE_THEN "gp" (fun th -> USE_THEN "ga" (LABEL_TAC "ac" o MATCH_MP th)) THEN
  SUBGOAL_THEN
   `group_div (curve_pic0 (k,l) (h:A->B))
      (IMAGE (frag_extend (frag_of o IMAGE (sg:B->B))) y) y =
    group_id (curve_pic0 (k,l) h)`
  MP_TAC THENL
   [ALL_TAC;
    LABELS_THEN ["ac"; "yc"] (fun ths -> REWRITE_TAC
     [MATCH_MP GROUP_DIV_EQ_ID (end_itlist CONJ ths)])] THEN
  USE_THEN "cov" (fun th -> MATCH_MP_TAC(SPECL
   [`group_div (curve_pic0 (k,l) (h:A->B))
       (IMAGE (frag_extend (frag_of o IMAGE (sg:B->B))) y) y`; `n:num`]
   (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_SP_TORSION) th))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "gd" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "ga" ACCEPT_TAC; USE_THEN "gy" ACCEPT_TAC];
    USE_THEN "nn" ACCEPT_TAC;
    SUBGOAL_THEN `abelian_group (curve_pic0 (k,l) (h:A->B))` ASSUME_TAC THENL
     [MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (curve_pic0 (k,l) (h:A->B))
        (IMAGE (frag_extend (frag_of o IMAGE (sg:B->B))) y) n =
      group_pow (curve_pic0 (k,l) h) y n`
    ASSUME_TAC THENL
     [USE_THEN "hom" (fun th -> USE_THEN "yc" (fun yc -> REWRITE_TAC
       [GSYM(MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW th) yc)])) THEN
      USE_THEN "fx" ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[group_div; ABELIAN_GROUP_MUL_POW; GROUP_INV;
                 GSYM GROUP_INV_POW; GROUP_MUL_RINV; GROUP_POW];
    LABELS_THEN ["sd"; "ga"; "gy"] (fun ths -> REWRITE_TAC
     [MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))]) THEN
    USE_THEN "sa" SUBST1_TAC THEN MATCH_MP_TAC GROUP_DIV_REFL THEN
    USE_THEN "sc" (fun th -> USE_THEN "gy" (ACCEPT_TAC o MATCH_MP th))]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_lift_comp_saved_interface;;
type_invention_error := mg_cover_lift_comp_saved_tie;;
