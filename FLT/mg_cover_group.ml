(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: AUTOMORPHISMS AND THE       *)
(* CHANGE OF THE UNIFORMIZER.                                                *)
(*                                                                           *)
(* For a covering of the places of a function field l over a valued field k  *)
(* by two component charts and m annuli (curve_two_component_covering of     *)
(* FLT/mg_cover_defs.ml) and for the automorphisms and groups of FLT/        *)
(* FLT/mg_cover_group_defs.ml this file proves:                              *)
(*                                                                           *)
(* 1. AUTOMORPHISMS: THE DEPTH (CURVE_COVER_ANNULUS_MAP_ONTO, _DEPTH,        *)
(*    CURVE_COVER_AUTOMORPHISM_DEPTH, _DEPTH_SWAP, CURVE_COVER_INERT_KEEPS). *)
(*    The automorphism predicate asks only that the annulus e goes into the  *)
(*    annulus pe e. It then goes ONTO it, and the depth follows: sg (t1 e)   *)
(*    is integral on the chart to which the annulus pe e is attached, its    *)
(*    residue has order 1 at the node and it has no zero on that annulus,    *)
(*    so by the attachment it has there the absolute value of the parameter  *)
(*    of that annulus (CURVE_ANNULUS_ATTACHED_ABV_EVAL_LT_ONE of FLT/        *)
(*    curveattached.ml). Without a swap: abv (t1 (pe e) at sg P) = abv (t1 e *)
(*    at P); with a swap: abv (t2 (pe e) at sg P) = abv (t1 e at P).         *)
(*    curve_cover_inertial of FLT/mg_cover_defs.ml (with fixed               *)
(*    parameters) gives an inertial map (CURVE_COVER_INERTIAL_AUTOMORPHISM). *)
(* 2. INERTIAL MAPS ON GOOD CLASSES (CURVE_COVER_INERT_GOOD_DIVISOR,         *)
(*    _REDUCTION, _ADMISSIBLE, _SP, _TORSION_FIXED): an inertial map keeps   *)
(*    the two reductions of a divisor, hence admissible divisors, their      *)
(*    gluing data and the specialization of a good class; a good class       *)
(*    killed by n, n not 0 in the residue field, is fixed.                   *)
(* 3. THE CHANGE OF THE UNIFORMIZER (VALUATION_VALUES_RATIONAL_CHANGE_PV,    *)
(*    CURVE_TWO_COMPONENT_COVERING_CHANGE_PV_UNIT, _ROOT_PV, CURVE_COVER_    *)
(*    DEPTH_CHANGE_PV, CURVE_COVER_GROUP_CHANGE_PV). If pv = unit * pw^n     *)
(*    then the covering holds over pw with the widths n * wd e and the       *)
(*    values are rational for pw; the depths in units of a root of pv are    *)
(*    multiplied by n; a group with its inertia subgroup passes to           *)
(*    subgroups when the clauses that speak of the uniformizer are supplied  *)
(*    again. Good classes, the specialization and the automorphism           *)
(*    predicate do not mention pv: nothing changes for them.                 *)
(* 4. THE DEPTH (CURVE_COVER_ANNULUS_VALUE_BOUNDS, CURVE_COVER_DEPTH_        *)
(*    BOUNDS, CURVE_COVER_AUTOMORPHISM_KEEPS_DEPTH, CURVE_COVER_GROUP_       *)
(*    FIXED_PLACE_DEPTH): it lies strictly between 0 and the width, an       *)
(*    automorphism that keeps the charts keeps it, and at a place fixed by   *)
(*    the inertia subgroup of a group it is an integer.                      *)
(* 5. GROUPS (CURVE_COVER_GROUP_TORSION_FIXED) and maps that                 *)
(*    are not the identity outside the carriers (CURVE_COVER_AUTOMORPHISM_   *)
(*    AGREE, with the general lemmas RING_AUTOMORPHISM_NORMALIZE, CURVE_     *)
(*    SEMILINEAR_NORMALIZE, CURVE_PLACE_IMAGE_AGREE, CURVE_DIVISOR_IMAGE_    *)
(*    AGREE, CURVE_PIC0_IMAGE_AGREE): the group of FLT/curvegalois.ml        *)
(*    consists of pairs of permutations of the carriers; a pair of maps      *)
(*    given by a construction is made the identity outside the carriers,     *)
(*    which changes neither the predicate nor the action on places,          *)
(*    divisors and classes.                                                  *)
(*                                                                           *)
(* The laws of the tree that are used, in the two-chart form of              *)
(* FLT/mg_cover_sp.ml: the injectivity of the specialization on torsion      *)
(* in its divisor form (CURVE_COVER_TORSION_PRINCIPAL); and the action of    *)
(* semilinear automorphisms on places, divisors and classes of               *)
(* FLT/curvegalois.ml.                                                       *)
(*                                                                           *)
(* GENERAL LEMMAS (the first section): CURVE_PRINCIPAL_DIVISORS_0, _SUB,     *)
(* CURVE_PIC0_DIV; CURVE_PIC0_TORSION_DIVISOR; VALUATION_UNIT_MUL_POW;       *)
(* RING_MUL_POW_MUL_POW, RING_AUTOMORPHISM_NORMALIZE;                        *)
(* CURVE_SEMILINEAR_NORMALIZE, CURVE_PLACE_IMAGE_AGREE,                      *)
(* CURVE_DIVISOR_IMAGE_AGREE, CURVE_PIC0_IMAGE_AGREE.                        *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 36 theorems of this file are kept.  *)

let mg_cover_group_saved_tie = !type_invention_error;;
(* The needs lines: the first is read as in a fresh load of that file; the   *)
(* second reads one file more (the definitions), which pins its own          *)
(* priorities.                                                               *)
type_invention_error := false;;
needs "FLT/mg_cover_sp.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_group_defs.ml";;
type_invention_error := true;;

let mg_cover_group_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The zero divisor is principal, and principal divisors are closed under    *)
(* subtraction.                                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_PRINCIPAL_DIVISORS_0 = prove
 (`!k l (h:A->B).
        field l ==> frag_0 IN curve_principal_divisors (k,l) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_PRINCIPAL_DIVISORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FREE_ABELIAN_SUBGROUP_FRAG_CLOSED) THEN
  SIMP_TAC[]);;

let CURVE_PRINCIPAL_DIVISORS_SUB = prove
 (`!k l (h:A->B) x y.
        field l /\
        x IN curve_principal_divisors (k,l) h /\
        y IN curve_principal_divisors (k,l) h
        ==> frag_sub x y IN curve_principal_divisors (k,l) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_PRINCIPAL_DIVISORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FREE_ABELIAN_SUBGROUP_FRAG_CLOSED) THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The quotient of two classes of Pic0.                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_DIV = prove
 (`!k l (h:A->B) d e.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        curve_divisor_degree (k,l) h e = &0
        ==> group_div (curve_pic0 (k,l) h)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {c | curve_divisor_degree (k,l) h c = &0}) d)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {c | curve_divisor_degree (k,l) h c = &0}) e) =
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0})
               (frag_sub d e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_pic0] THEN
  MP_TAC(ISPECL
   [`subgroup_generated
      (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
      {d | curve_divisor_degree (k,l) h d = &0}`;
    `curve_principal_divisors (k,l) (h:A->B) INTER
     {c | curve_divisor_degree (k,l) h c = &0}`;
    `d:(B->bool)frag`; `e:(B->bool)frag`] QUOTIENT_GROUP_DIV) THEN
  ASM_SIMP_TAC[CURVE_PIC0_NORMAL; CURVE_DIVISOR_DEGREE_ZERO; IN_ELIM_THM;
               RIGHT_COSET_SUBGROUP_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_div; CONJUNCT2 SUBGROUP_GENERATED;
              CONJUNCT2 FREE_ABELIAN_GROUP] THEN
  AP_TERM_TAC THEN CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* A class of Pic0 killed by n is the class of a divisor d with n d          *)
(* principal (the converse of CURVE_PIC0_POW_EQ_ID).                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_TORSION_DIVISOR = prove
 (`!k l (h:A->B) d n.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        group_pow (curve_pic0 (k,l) h)
         (right_coset (free_abelian_group {w | curve_place (k,l) h w})
           (curve_principal_divisors (k,l) h INTER
            {e | curve_divisor_degree (k,l) h e = &0}) d) n =
        group_id(curve_pic0 (k,l) h)
        ==> frag_cmul (&n) d IN curve_principal_divisors (k,l) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`; `n:num`]
   CURVE_PIC0_POW_EQ_ID_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS; DEST_FRAG_CMUL] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM(ISPEC `{w | curve_place (k,l) (h:A->B) w}`
                  FREE_ABELIAN_GROUP_ZPOW)] THEN
    MATCH_MP_TAC GROUP_ZPOW THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `f:B` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The two chart domains: their elements are places, they are disjoint from  *)
(* one another and from the annuli.                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_TWO_COMPONENT_COVERING_DOMAINS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> (!P. P IN dom1
              ==> curve_place (k,l) h P /\ ~(P IN dom2) /\
                  (!e. e < m ==> ~(P IN adom e))) /\
         (!P. P IN dom2
              ==> curve_place (k,l) h P /\ ~(P IN dom1) /\
                  (!e. e < m ==> ~(P IN adom e)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "pl" o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THENL
   [SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC(el 1 (CONJUNCTS(MATCH_MP
        COMPONENT_CHART_IMP (el 0 (CONJUNCTS(MATCH_MP
          CURVE_TWO_COMPONENT_COVERING_CHARTS th))))))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC(el 1 (CONJUNCTS(MATCH_MP
        COMPONENT_CHART_IMP (el 1 (CONJUNCTS(MATCH_MP
          CURVE_TWO_COMPONENT_COVERING_CHARTS th))))))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]] THEN
  USE_THEN "pl" (MP_TAC o C MP (ASSUME `curve_place (k,l) (h:A->B) P`) o
                 SPEC `P:B->bool`) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The difference of two places of one chart domain is admissible; its       *)
(* reductions.                                                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ADMISSIBLE_PLACE_SUB = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> (!P Q. P IN dom1 /\ Q IN dom1
                ==> curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
                      (frag_sub (frag_of P) (frag_of Q)) /\
                    curve_chart_reduction (dom1,pm1)
                      (frag_sub (frag_of P) (frag_of Q)) =
                    frag_sub (frag_of (pm1 P)) (frag_of (pm1 Q)) /\
                    curve_chart_reduction (dom2,pm2)
                      (frag_sub (frag_of P) (frag_of Q)) = frag_0) /\
         (!P Q. P IN dom2 /\ Q IN dom2
                ==> curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
                      (frag_sub (frag_of P) (frag_of Q)) /\
                    curve_chart_reduction (dom1,pm1)
                      (frag_sub (frag_of P) (frag_of Q)) = frag_0 /\
                    curve_chart_reduction (dom2,pm2)
                      (frag_sub (frag_of P) (frag_of Q)) =
                    frag_sub (frag_of (pm2 P)) (frag_of (pm2 Q)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "o1") (LABEL_TAC "o2") o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_DOMAINS) THEN
  FIRST_ASSUM(LABEL_TAC "fd" o el 12 o CONJUNCTS o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    LABEL_TAC "pp1" (el 4 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP (el 0 c))))
    THEN
    LABEL_TAC "pp2" (el 4 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP (el 1 c)))))
  THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`P:B->bool`; `Q:B->bool`] THEN
  STRIP_TAC THENL
   [USE_THEN "o1" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(P:B->bool) IN dom1`)) THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(Q:B->bool) IN dom1`)));
    USE_THEN "o2" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(P:B->bool) IN dom2`)) THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(Q:B->bool) IN dom2`)))] THEN
 (SUBGOAL_THEN
   `curve_place_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      ((pm1:(B->bool)->(C->bool)) P) = 1 /\
    curve_place_degree (subfield_generated fb (IMAGE s v),fb) I
      (pm1 Q) = 1 /\
    curve_place_degree (subfield_generated fb (IMAGE s v),fb) I
      ((pm2:(B->bool)->(C->bool)) P) = 1 /\
    curve_place_degree (subfield_generated fb (IMAGE s v),fb) I
      (pm2 Q) = 1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "fd" MATCH_MP_TAC THENL
     [USE_THEN "pp1" MATCH_MP_TAC; USE_THEN "pp1" MATCH_MP_TAC;
      USE_THEN "pp2" MATCH_MP_TAC; USE_THEN "pp2" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[curve_cover_admissible; CURVE_CHART_REDUCTION_SUB;
              CURVE_CHART_REDUCTION_OF; CURVE_DIVISOR_DEGREE_SUB] THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_0; CURVE_DIVISOR_DEGREE_OF;
                  INT_SUB_REFL; FRAG_MODULE
                   `frag_sub frag_0 frag_0 = (frag_0:(C->bool)frag)`] THEN
  MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_SUB THEN
  ASM_REWRITE_TAC[CURVE_COVER_GOOD_DIVISOR_OF]));;

(* ------------------------------------------------------------------------- *)
(* A divisor that differs from an admissible divisor by a principal one has  *)
(* degree 0 and the same class.                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CLASS_EQ = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !x d'. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d' /\
                frag_sub x d' IN curve_principal_divisors (k,l) h
                ==> x IN group_carrier
                          (free_abelian_group {w | curve_place (k,l) h w}) /\
                    curve_divisor_degree (k,l) h x = &0 /\
                    right_coset
                     (free_abelian_group {w | curve_place (k,l) h w})
                     (curve_principal_divisors (k,l) h INTER
                      {c | curve_divisor_degree (k,l) h c = &0}) x =
                    right_coset
                     (free_abelian_group {w | curve_place (k,l) h w})
                     (curve_principal_divisors (k,l) h INTER
                      {c | curve_divisor_degree (k,l) h c = &0}) d'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:(B->bool)frag`; `d':(B->bool)frag`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 1 c; el 3 c]) THEN
  SUBGOAL_THEN
   `d' IN group_carrier
           (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
      CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
    ASM_SMT_TAC[curve_cover_admissible];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_divisor_degree (k,l) (h:A->B) d' = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_COVER_ADMISSIBLE_DEGREE THEN
    MAP_EVERY EXISTS_TAC
     [`v:A->bool`; `abv:A->real`; `pv:A`; `fb:C ring`; `s:A->C`;
      `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
      `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
      `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
      `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
      `xs:num->C->bool`; `xt:num->C->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_sub x d' IN
    group_carrier (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h (frag_sub x d') = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[IN_CURVE_PRINCIPAL_DIVISORS];
      MATCH_MP_TAC CURVE_PRINCIPAL_DIVISOR_DEGREE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN group_carrier
          (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `x = frag_add (frag_sub x d') (d':(B->bool)frag)`
    SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `frag_sub x (d':(B->bool)frag)`; `d':(B->bool)frag`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 FREE_ABELIAN_GROUP))];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `curve_divisor_degree (k,l) (h:A->B) (frag_sub x d') = &0` THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
    `curve_principal_divisors (k,l) (h:A->B) INTER
     {c | curve_divisor_degree (k,l) h c = &0}`;
    `x:(B->bool)frag`; `d':(B->bool)frag`] RIGHT_COSET_EQ) THEN
  ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER; IN_ELIM_THM;
              FRAG_MODULE
               `frag_add x (frag_neg y):(B->bool)frag = frag_sub x y`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 1. AUTOMORPHISMS OF THE COVERING: THE DEPTH.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A semilinear automorphism that maps the union of the two chart domains    *)
(* into itself and the annulus e into the annulus pe e, pe one to one, maps  *)
(* the annulus e ONTO the annulus pe e (every place lies in exactly one      *)
(* domain or annulus, and the automorphism permutes the places).             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ANNULUS_MAP_ONTO = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt sg tg pe.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_automorphism l sg /\ ring_automorphism k tg /\
     (!c. c IN ring_carrier k ==> sg(h c) = h(tg c)) /\
     (!P. P IN dom1 \/ P IN dom2
          ==> IMAGE sg P IN dom1 \/ IMAGE sg P IN dom2) /\
     (!e. e < m ==> pe e < m) /\
     (!e e'. e < m /\ e' < m /\ pe e = pe e' ==> e = e') /\
     (!e P. e < m /\ P IN adom e ==> IMAGE sg P IN adom (pe e))
     ==> !e Q. e < m /\ Q IN adom (pe e)
               ==> ?P. P IN adom e /\ IMAGE sg P = Q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "dd") (CONJUNCTS_THEN2 (LABEL_TAC "pm")
       (CONJUNCTS_THEN2 (LABEL_TAC "pi") (LABEL_TAC "ca")))))))) THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `Q:B->bool`] THEN STRIP_TAC THEN
  FIRST_ASSUM(LABEL_TAC "pl" o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  FIRST_ASSUM(LABEL_TAC "apl" o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  USE_THEN "pm" (ASSUME_TAC o C MP (ASSUME `(e:num) < m`) o SPEC `e:num`) THEN
  USE_THEN "apl" (STRIP_ASSUME_TAC o C MP
   (CONJ (ASSUME `(pe:num->num) e < m`)
         (ASSUME `(Q:B->bool) IN adom ((pe:num->num) e)`)) o
   SPECL [`(pe:num->num) e`; `Q:B->bool`]) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `sg':B->B` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism]) THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) (IMAGE (sg':B->B) Q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE_INVERSE THEN
    MAP_EVERY EXISTS_TAC [`sg:B->B`; `tg:A->A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (sg:B->B) (IMAGE (sg':B->B) Q) = Q` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `sg:B->B`; `sg':B->B`; `Q:B->bool`]
      RING_ISOMORPHISMS_IMAGE_INVERSE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> ACCEPT_TAC(el 3 (CONJUNCTS(MATCH_MP
        CURVE_PLACE_IMP th))));
      SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (sg':B->B) Q` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "pl" (MP_TAC o C MP
   (ASSUME `curve_place (k,l) (h:A->B) (IMAGE (sg':B->B) Q)`) o
   SPEC `IMAGE (sg':B->B) Q`) THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
   (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `ea:num` (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))))) THENL
   [USE_THEN "dd" (MP_TAC o C MP
     (DISJ1 (ASSUME `IMAGE (sg':B->B) Q IN dom1`)
            `IMAGE (sg':B->B) Q IN dom2`) o SPEC `IMAGE (sg':B->B) Q`) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "dd" (MP_TAC o C MP
     (DISJ2 `IMAGE (sg':B->B) Q IN dom1`
            (ASSUME `IMAGE (sg':B->B) Q IN dom2`)) o
     SPEC `IMAGE (sg':B->B) Q`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ca" (MP_TAC o C MP
   (CONJ (ASSUME `(ea:num) < m`)
         (ASSUME `IMAGE (sg':B->B) Q IN adom (ea:num)`)) o
   SPECL [`ea:num`; `IMAGE (sg':B->B) Q`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "pm" (ASSUME_TAC o C MP (ASSUME `(ea:num) < m`) o
                 SPEC `ea:num`) THEN
  USE_THEN "pl" (MP_TAC o C MP (ASSUME `curve_place (k,l) (h:A->B) Q`) o
                 SPEC `Q:B->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `eq:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uq")))) THEN
  SUBGOAL_THEN `(pe:num->num) e = pe ea` ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `eq:num` THEN CONJ_TAC THENL
     [USE_THEN "uq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN USE_THEN "uq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `e:num = ea` (fun th -> ASM_REWRITE_TAC[th]) THEN
  USE_THEN "pi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE DEPTH IS KEPT. An annulus (doma,ta) attached to a chart (w,r) at the  *)
(* node x, an annulus (domb,tb) attached to a chart (w',r') at the node      *)
(* ph x, and a semilinear automorphism sg that keeps the absolute value,     *)
(* maps w into w' with r' (sg f) = ph (r f) and doma onto domb: then         *)
(* abv (tb at sg P) = abv (ta at P). (sg ta is integral on the chart of      *)
(* domb, its residue has order 1 at ph x and it has no zero on domb: by the  *)
(* attachment it has the absolute value of tb on domb.)                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ANNULUS_MAP_DEPTH = prove
 (`!k l (h:A->B) v (abv:A->real) (fb:C ring) (s:A->C)
    doma ta qa w r cdom nodes pm x
    domb tb qb w' r' cdom' nodes' pm' sg tg ph.
     field_extension (k,l) h /\ valuation_subring k v /\
     absolute_value k abv /\
     (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
     ring_automorphism l sg /\ ring_automorphism k tg /\
     (!c. c IN ring_carrier k ==> sg(h c) = h(tg c)) /\
     (!c. c IN ring_carrier k ==> abv(tg c) = abv c) /\
     ring_automorphism fb ph /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_place (subfield_generated fb (IMAGE s v),fb) I x /\
     curve_annulus (k,l) h v (doma,ta,qa) /\
     curve_annulus_attached (k,l) h v (doma,ta,qa) (fb,s) (w,r)
       (cdom,nodes,pm) x /\
     curve_annulus (k,l) h v (domb,tb,qb) /\
     curve_annulus_attached (k,l) h v (domb,tb,qb) (fb,s) (w',r')
       (cdom',nodes',pm') (IMAGE ph x) /\
     (!f. f IN w ==> sg f IN w' /\ r'(sg f) = ph(r f)) /\
     (!Q. Q IN domb ==> ?P. P IN doma /\ IMAGE sg P = Q)
     ==> !P. P IN doma /\ IMAGE sg P IN domb
             ==> abv(curve_eval (k,l) h (IMAGE sg P) tb) =
                 abv(curve_eval (k,l) h P ta)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe vs av ub sa ta sl ab pa rp xp aa at ba bt cw on" THEN
  USE_THEN "at" (fun th ->
    let c = CONJUNCTS(GEN_REWRITE_RULE I [curve_annulus_attached] th) in
    MAP_EVERY ASSUME_TAC [el 1 c; el 2 c]) THEN
  SUBGOAL_THEN `(ta:B) IN ring_carrier l` ASSUME_TAC THENL
   [USE_THEN "aa" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP
      CURVE_ANNULUS_IMP);
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) ta IN ring_carrier fb` ASSUME_TAC THENL
   [USE_THEN "rp" (fun th -> MATCH_MP_TAC(el 3 (CONJUNCTS(MATCH_MP
      REGULAR_PROLONGATION_HOM_FACTS th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:B->B) ta IN w' /\
    curve_ord fb (IMAGE (ph:C->C) x) ((r':B->C)(sg ta)) = &1`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "cw" (MP_TAC o C MP (ASSUME `(ta:B) IN w`) o SPEC `ta:B`) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `ph:C->C`; `x:C->bool`; `(r:B->C) ta`] CURVE_ORD_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((r':B->C)((sg:B->B) ta) = ring_0 fb)` ASSUME_TAC THENL
   [DISCH_THEN(fun th ->
      UNDISCH_TAC
       `curve_ord fb (IMAGE (ph:C->C) x) ((r':B->C)((sg:B->B) ta)) = &1` THEN
      REWRITE_TAC[th; CURVE_ORD_0]) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!P. P IN doma ==> curve_ord l P (ta:B) = &0`
  (LABEL_TAC "oz") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `doma:(B->bool)->bool`; `ta:B`; `qa:A`; `P:B->bool`]
     CURVE_ANNULUS_PLACE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_CASES_TAC `ta:B = ring_0 l` THENL
     [ASM_REWRITE_TAC[CURVE_ORD_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `ta:B`]
      CURVE_EVAL_EQ_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `ta:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!Q. Q IN domb ==> curve_ord l Q ((sg:B->B) ta) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "on" (MP_TAC o C MP (ASSUME `(Q:B->bool) IN domb`) o
                   SPEC `Q:B->bool`) THEN
    DISCH_THEN(X_CHOOSE_THEN `P:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (SUBST1_TAC o SYM))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `doma:(B->bool)->bool`; `ta:B`; `qa:A`; `P:B->bool`]
     CURVE_ANNULUS_PLACE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `P:B->bool`;
                   `ta:B`] CURVE_ORD_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "oz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `domb:(B->bool)->bool`; `tb:B`; `qb:A`; `fb:C ring`; `s:A->C`;
    `w':B->bool`; `r':B->C`; `cdom':(B->bool)->bool`;
    `nodes':(C->bool)->bool`; `pm':(B->bool)->(C->bool)`;
    `IMAGE (ph:C->C) x`; `(sg:B->B) ta`]
   CURVE_ANNULUS_ATTACHED_ABV_EVAL_LT_ONE) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; ARITH; REAL_ZPOW_1] THEN
  DISCH_THEN(LABEL_TAC "ml") THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  USE_THEN "ml" (MP_TAC o C MP (ASSUME `IMAGE (sg:B->B) P IN domb`) o
                 SPEC `IMAGE (sg:B->B) P`) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `doma:(B->bool)->bool`; `ta:B`; `qa:A`; `P:B->bool`]
   CURVE_ANNULUS_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `tg:A->A`; `P:B->bool`;
    `ta:B`] CURVE_EVAL_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ab" MATCH_MP_TAC THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* THE DEPTH OF AN AUTOMORPHISM OF THE COVERING. Without a swap of the       *)
(* charts the depth of the places of the annuli is kept: abv (t1 (pe e) at   *)
(* sg P) = abv (t1 e at P).                                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_AUTOMORPHISM_DEPTH = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt ph1 ph2 pe sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (ph1,ph2,pe) (sg,tg)
     ==> !e P. e < m /\ P IN adom e
               ==> abv(curve_eval (k,l) h (IMAGE sg P) (t1 (pe e))) =
                   abv(curve_eval (k,l) h P (t1 e))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[CURVE_COVER_AUTOMORPHISM_KEEP] THEN
  DISCH_THEN(fun th ->
    let c = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 c; el 1 c; el 2 c; el 3 c; el 4 c] THEN
    LABEL_TAC "pm" (el 8 c) THEN LABEL_TAC "pi" (el 9 c) THEN
    LABEL_TAC "ca" (el 10 c) THEN LABEL_TAC "cw" (el 11 c) THEN
    LABEL_TAC "c1" (el 13 c) THEN LABEL_TAC "c2" (el 14 c) THEN
    LABEL_TAC "cn" (el 15 c)) THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `P:B->bool`] THEN STRIP_TAC THEN
  USE_THEN "pm" (ASSUME_TAC o C MP (ASSUME `(e:num) < m`) o SPEC `e:num`) THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 0 c; el 4 c; el 5 c; el 6 c]) THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 5 c]) THEN
  FIRST_ASSUM(fun th ->
    let a = MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI th in
    let ce = CONJUNCTS(MP (SPEC `e:num` a) (ASSUME `(e:num) < m`))
    and cp = CONJUNCTS(MP (SPEC `(pe:num->num) e` a)
                          (ASSUME `(pe:num->num) e < m`)) in
    MAP_EVERY ASSUME_TAC [el 0 ce; el 5 ce; el 0 cp; el 5 cp]) THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((xs:num->C->bool) e)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> MATCH_MP_TAC(el 3 (CONJUNCTS(MATCH_MP
      COMPONENT_CHART_IMP (el 0 (CONJUNCTS(MATCH_MP
        CURVE_TWO_COMPONENT_COVERING_CHARTS th))))))) THEN
    FIRST_ASSUM(fun th -> ACCEPT_TAC(CONJUNCT1(MP (SPEC `e:num`
      (el 5 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th))))
      (ASSUME `(e:num) < m`))));
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
    `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `sg:B->B`; `tg:A->A`; `pe:num->num`] CURVE_COVER_ANNULUS_MAP_ONTO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THENL
     [DISJ1_TAC THEN
      USE_THEN "c1" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(Q:B->bool) IN dom1`)]);
      DISJ2_TAC THEN
      USE_THEN "c2" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(Q:B->bool) IN dom2`)])];
    DISCH_THEN(MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "on")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`;
    `(adom:num->(B->bool)->bool) e`; `(t1:num->B) e`; `(q:num->A) e`;
    `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
    `(xs:num->C->bool) e`;
    `(adom:num->(B->bool)->bool) ((pe:num->num) e)`;
    `(t1:num->B) ((pe:num->num) e)`;
    `(q:num->A) ((pe:num->num) e)`;
    `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
    `sg:B->B`; `tg:A->A`; `ph1:C->C`] CURVE_COVER_ANNULUS_MAP_DEPTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "cn" (fun th -> REWRITE_TAC
     [GSYM(CONJUNCT1(MATCH_MP th (ASSUME `(e:num) < m`)))]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ca" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* With a swap of the charts the annulus is turned over: abv (t2 (pe e) at   *)
(* sg P) = abv (t1 e at P), so the depths of P and of sg P (measured by t1)  *)
(* add up to the width.                                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_AUTOMORPHISM_DEPTH_SWAP = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt ph1 ph2 pe sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) T (ph1,ph2,pe) (sg,tg)
     ==> !e P. e < m /\ P IN adom e
               ==> abv(curve_eval (k,l) h (IMAGE sg P) (t2 (pe e))) =
                   abv(curve_eval (k,l) h P (t1 e))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[CURVE_COVER_AUTOMORPHISM_SWAP] THEN
  DISCH_THEN(fun th ->
    let c = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 c; el 1 c; el 2 c; el 3 c; el 4 c] THEN
    LABEL_TAC "pm" (el 8 c) THEN LABEL_TAC "pi" (el 9 c) THEN
    LABEL_TAC "ca" (el 10 c) THEN LABEL_TAC "cw" (el 11 c) THEN
    LABEL_TAC "c1" (el 13 c) THEN LABEL_TAC "c2" (el 14 c) THEN
    LABEL_TAC "cn" (el 15 c)) THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `P:B->bool`] THEN STRIP_TAC THEN
  USE_THEN "pm" (ASSUME_TAC o C MP (ASSUME `(e:num) < m`) o SPEC `e:num`) THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 0 c; el 4 c; el 5 c; el 6 c]) THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 5 c]) THEN
  FIRST_ASSUM(fun th ->
    let a = MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI th in
    let ce = CONJUNCTS(MP (SPEC `e:num` a) (ASSUME `(e:num) < m`))
    and cp = CONJUNCTS(MP (SPEC `(pe:num->num) e` a)
                          (ASSUME `(pe:num->num) e < m`)) in
    MAP_EVERY ASSUME_TAC [el 0 ce; el 5 ce; el 1 cp; el 6 cp]) THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((xs:num->C->bool) e)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> MATCH_MP_TAC(el 3 (CONJUNCTS(MATCH_MP
      COMPONENT_CHART_IMP (el 0 (CONJUNCTS(MATCH_MP
        CURVE_TWO_COMPONENT_COVERING_CHARTS th))))))) THEN
    FIRST_ASSUM(fun th -> ACCEPT_TAC(CONJUNCT1(MP (SPEC `e:num`
      (el 5 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th))))
      (ASSUME `(e:num) < m`))));
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
    `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `sg:B->B`; `tg:A->A`; `pe:num->num`] CURVE_COVER_ANNULUS_MAP_ONTO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THENL
     [DISJ2_TAC THEN
      USE_THEN "c1" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(Q:B->bool) IN dom1`)]);
      DISJ1_TAC THEN
      USE_THEN "c2" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(Q:B->bool) IN dom2`)])];
    DISCH_THEN(MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "on")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`;
    `(adom:num->(B->bool)->bool) e`; `(t1:num->B) e`; `(q:num->A) e`;
    `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
    `(xs:num->C->bool) e`;
    `(adom:num->(B->bool)->bool) ((pe:num->num) e)`;
    `(t2:num->B) ((pe:num->num) e)`;
    `(q:num->A) ((pe:num->num) e)`;
    `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
    `sg:B->B`; `tg:A->A`; `ph1:C->C`] CURVE_COVER_ANNULUS_MAP_DEPTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "cn" (fun th -> REWRITE_TAC
     [GSYM(CONJUNCT1(MATCH_MP th (ASSUME `(e:num) < m`)))]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ca" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* An inertial map keeps the two chart domains with their place maps and     *)
(* every annulus with the depth of its places.                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_INERT_KEEPS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (I,I,I) (sg,tg)
     ==> (!P. P IN dom1 ==> IMAGE sg P IN dom1) /\
         (!P. P IN dom2 ==> IMAGE sg P IN dom2) /\
         (!e P. e < m /\ P IN adom e
                ==> IMAGE sg P IN adom e /\
                    abv(curve_eval (k,l) h (IMAGE sg P) (t1 e)) =
                    abv(curve_eval (k,l) h P (t1 e))) /\
         (!Q. Q IN dom1 ==> pm1 (IMAGE sg Q) = pm1 Q) /\
         (!Q. Q IN dom2 ==> pm2 (IMAGE sg Q) = pm2 Q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
    `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `I:C->C`; `I:C->C`; `I:num->num`;
    `sg:B->B`; `tg:A->A`] CURVE_COVER_AUTOMORPHISM_DEPTH) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(LABEL_TAC "dp") THEN
  FIRST_X_ASSUM(fun th ->
    let c = CONJUNCTS(GEN_REWRITE_RULE I
              [CURVE_COVER_AUTOMORPHISM_INERTIAL] th) in
    LABEL_TAC "c1" (el 7 c) THEN LABEL_TAC "c2" (el 8 c) THEN
    LABEL_TAC "ca" (el 9 c)) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "c1" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(P:B->bool) IN dom1`)]);
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "c2" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(P:B->bool) IN dom2`)]);
    MAP_EVERY X_GEN_TAC [`e:num`; `P:B->bool`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "ca" MATCH_MP_TAC; USE_THEN "dp" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "c1" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(Q:B->bool) IN dom1`)]);
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "c2" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(Q:B->bool) IN dom2`)])]);;

(* ========================================================================= *)
(* 2. INERTIAL MAPS ON ADMISSIBLE DIVISORS AND GOOD CLASSES.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An inertial map sends good divisors to good divisors and keeps the two    *)
(* reductions of every divisor.                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_INERT_GOOD_DIVISOR = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w1 r1 dom1 pm1 w2 r2 dom2 pm2 m
    adom xs xt sg tg.
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (I,I,I) (sg,tg)
     ==> !d. curve_cover_good_divisor (dom1,dom2) d
             ==> curve_cover_good_divisor (dom1,dom2)
                   (frag_extend (frag_of o IMAGE sg) d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CURVE_COVER_AUTOMORPHISM_INERTIAL] THEN
  DISCH_THEN(fun th ->
    let c = CONJUNCTS th in
    LABEL_TAC "c1" (el 7 c) THEN LABEL_TAC "c2" (el 8 c)) THEN
  GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV) [curve_cover_good_divisor] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[FRAG_EXTEND_0; CURVE_COVER_GOOD_DIVISOR_0; FRAG_EXTEND_SUB;
              CURVE_COVER_GOOD_DIVISOR_SUB] THEN
  X_GEN_TAC `P:B->bool` THEN
  REWRITE_TAC[IN_UNION; FRAG_EXTEND_OF; o_THM;
              CURVE_COVER_GOOD_DIVISOR_OF] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN
    USE_THEN "c1" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(P:B->bool) IN dom1`)]);
    DISJ2_TAC THEN
    USE_THEN "c2" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(P:B->bool) IN dom2`)])]);;

let CURVE_COVER_INERT_REDUCTION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (I,I,I) (sg,tg)
     ==> !d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P})
             ==> curve_chart_reduction (dom1,pm1)
                   (frag_extend (frag_of o IMAGE sg) d) =
                 curve_chart_reduction (dom1,pm1) d /\
                 curve_chart_reduction (dom2,pm2)
                   (frag_extend (frag_of o IMAGE sg) d) =
                 curve_chart_reduction (dom2,pm2) d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CURVE_COVER_AUTOMORPHISM_INERTIAL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    let c = CONJUNCTS th in
    LABEL_TAC "c1" (el 7 c) THEN LABEL_TAC "c2" (el 8 c) THEN
    LABEL_TAC "ca" (el 9 c))) THEN
  FIRST_ASSUM(LABEL_TAC "pl" o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  FIRST_ASSUM(LABEL_TAC "apl" o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "o1") (LABEL_TAC "o2") o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_DOMAINS) THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN CONJ_TAC THENL
   [REWRITE_TAC[FRAG_EXTEND_0]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; FRAG_EXTEND_OF; o_THM;
                CURVE_CHART_REDUCTION_OF] THEN
    DISCH_TAC THEN
    USE_THEN "pl" (MP_TAC o C MP (ASSUME `curve_place (k,l) (h:A->B) P`) o
                   SPEC `P:B->bool`) THEN
    STRIP_TAC THENL
     [USE_THEN "c1" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(P:B->bool) IN dom1`))) THEN
      USE_THEN "o1" (fun th -> STRIP_ASSUME_TAC
       (MATCH_MP th (ASSUME `IMAGE (sg:B->B) P IN dom1`))) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "c2" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(P:B->bool) IN dom2`))) THEN
      USE_THEN "o2" (fun th -> STRIP_ASSUME_TAC
       (MATCH_MP th (ASSUME `IMAGE (sg:B->B) P IN dom2`))) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
      USE_THEN "ca" (STRIP_ASSUME_TAC o C MP
       (CONJ (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`)) o
       SPECL [`e:num`; `P:B->bool`]) THEN
      USE_THEN "apl" (STRIP_ASSUME_TAC o C MP
       (CONJ (ASSUME `(e:num) < m`)
             (ASSUME `IMAGE (sg:B->B) P IN adom (e:num)`)) o
       SPECL [`e:num`; `IMAGE (sg:B->B) P`]) THEN
      ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`a:(B->bool)frag`; `b:(B->bool)frag`] THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[FRAG_EXTEND_SUB; CURVE_CHART_REDUCTION_SUB]]);;

(* ------------------------------------------------------------------------- *)
(* An inertial map keeps admissible divisors and their gluing data, good     *)
(* classes and their specialization.                                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_INERT_ADMISSIBLE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (I,I,I) (sg,tg)
     ==> !d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d
             ==> curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
                   (frag_extend (frag_of o IMAGE sg) d) /\
                 !gs. curve_cover_glue fb (dom1,pm1) (dom2,pm2) gs
                        (frag_extend (frag_of o IMAGE sg) d) =
                      curve_cover_glue fb (dom1,pm1) (dom2,pm2) gs d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `d:(B->bool)frag` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [curve_cover_admissible]) THEN
  SUBGOAL_THEN
   `d IN group_carrier
          (free_abelian_group {P | curve_place (k,l) (h:A->B) P})`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
      CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
    `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `sg:B->B`; `tg:A->A`]
   CURVE_COVER_INERT_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[curve_cover_admissible; curve_cover_glue] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP CURVE_COVER_INERT_GOOD_DIVISOR) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_COVER_INERT_SP = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (I,I,I) (sg,tg)
     ==> !x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
               (dom2,pm2) x
             ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                   (dom2,pm2) (IMAGE (frag_extend (frag_of o IMAGE sg)) x) /\
                 curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                   (curve_cover_nodes m (xs,xt))
                   (IMAGE (frag_extend (frag_of o IMAGE sg)) x) =
                 curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                   (curve_cover_nodes m (xs,xt)) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN
  GEN_REWRITE_TAC LAND_CONV [curve_cover_good_class] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
    `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `sg:B->B`; `tg:A->A`]
   CURVE_COVER_INERT_ADMISSIBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_COVER_AUTOMORPHISM_PAIR th) in
    MAP_EVERY ASSUME_TAC [el 0 c; el 1 c; el 2 c]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  SUBGOAL_THEN
   `d IN group_carrier
          (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h d = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
        CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
      ASM_SMT_TAC[curve_cover_admissible];
      FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP
        CURVE_COVER_ADMISSIBLE_DEGREE (CONJ th (ASSUME
         `curve_cover_admissible v (fb:C ring,s:A->C) (dom1,pm1)
            (dom2,pm2) (d:(B->bool)frag)`))))];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `tg:A->A`;
    `d:(B->bool)frag`] CURVE_PIC0_IMAGE_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[curve_cover_good_class] THEN
    EXISTS_TAC `frag_extend (frag_of o IMAGE (sg:B->B)) (d:(B->bool)frag)`
    THEN ASM_REWRITE_TAC[] THEN REFL_TAC;
    FIRST_ASSUM(fun th -> REWRITE_TAC
     [MATCH_MP (MATCH_MP CURVE_COVER_SP th) (ASSUME
       `curve_cover_admissible v (fb:C ring,s:A->C) (dom1,pm1)
          (dom2,pm2) (d:(B->bool)frag)`);
      MATCH_MP (MATCH_MP CURVE_COVER_SP th) (ASSUME
       `curve_cover_admissible v (fb:C ring,s:A->C) (dom1,pm1)
          (dom2,pm2)
          (frag_extend (frag_of o IMAGE (sg:B->B)) (d:(B->bool)frag))`)])
    THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A good class killed by n, n not 0 in the residue field, is fixed by       *)
(* every inertial map: for an admissible divisor d of the class, sigma d - d *)
(* is admissible with both reductions 0, it is killed by n, hence principal  *)
(* (the injectivity of the specialization on torsion, in its divisor form).  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_INERT_TORSION_FIXED = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt sg tg n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (I,I,I) (sg,tg) /\
     ~(ring_of_num fb n = ring_0 fb)
     ==> !x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
               (dom2,pm2) x /\
             group_pow (curve_pic0 (k,l) h) x n =
             group_id (curve_pic0 (k,l) h)
             ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [curve_cover_good_class] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST_ALL_TAC)) THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_COVER_AUTOMORPHISM_PAIR th) in
    MAP_EVERY ASSUME_TAC [el 0 c; el 1 c; el 2 c]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 1 c]) THEN
  SUBGOAL_THEN
   `d IN group_carrier
          (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h d = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
        CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
      ASM_SMT_TAC[curve_cover_admissible];
      FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP
        CURVE_COVER_ADMISSIBLE_DEGREE (CONJ th (ASSUME
         `curve_cover_admissible v (fb:C ring,s:A->C) (dom1,pm1)
            (dom2,pm2) (d:(B->bool)frag)`))))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_cmul (&n) (d:(B->bool)frag) IN
    curve_principal_divisors (k,l) (h:A->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`; `n:num`]
     CURVE_PIC0_POW_EQ_ID_ORD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS; DEST_FRAG_CMUL] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
        CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
      MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_CMUL THEN
      ASM_SMT_TAC[curve_cover_admissible];
      EXISTS_TAC `f:B` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
    `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `sg:B->B`; `tg:A->A`]
   CURVE_COVER_INERT_ADMISSIBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `tg:A->A`;
    `d:(B->bool)frag`] CURVE_PIC0_IMAGE_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `ed = frag_sub (frag_extend (frag_of o IMAGE (sg:B->B)) d)
                  (d:(B->bool)frag)` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `w2:B->bool`;
    `r2:B->C`; `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `sg:B->B`; `tg:A->A`]
   CURVE_COVER_INERT_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_cover_admissible v (fb:C ring,s:A->C) (dom1,pm1) (dom2,pm2)
      (ed:(B->bool)frag)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ed" THEN MATCH_MP_TAC CURVE_COVER_ADMISSIBLE_SUB THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_glue (fb:C ring) (dom1,pm1) (dom2,pm2)
      (curve_cover_nodes m (xs,xt)) (ed:(B->bool)frag) IN
    curve_glued_principal (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      (curve_cover_nodes m (xs,xt))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `curve_cover_glue (fb:C ring) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))
        (ed:(B->bool)frag) =
      curve_cover_glue fb (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) frag_0`
    SUBST1_TAC THENL
     [EXPAND_TAC "ed" THEN
      REWRITE_TAC[curve_cover_glue; CURVE_CHART_REDUCTION_SUB;
                  CURVE_CHART_REDUCTION_0] THEN
      ASM_REWRITE_TAC[FRAG_MODULE
       `frag_sub (x:(C->bool)frag) x = frag_0`];
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP CURVE_COVER_GLUE_PRINCIPAL) THEN
      REWRITE_TAC[CURVE_COVER_ADMISSIBLE_0] THEN
      MATCH_MP_TAC CURVE_PRINCIPAL_DIVISORS_0 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_cmul (&n) (ed:(B->bool)frag) IN
    curve_principal_divisors (k,l) (h:A->B)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `frag_cmul (&n) (ed:(B->bool)frag) =
      frag_sub (frag_extend (frag_of o IMAGE (sg:B->B)) (frag_cmul (&n) d))
               (frag_cmul (&n) d)`
    SUBST1_TAC THENL
     [EXPAND_TAC "ed" THEN REWRITE_TAC[FRAG_EXTEND_CMUL] THEN
      CONV_TAC FRAG_MODULE;
      MATCH_MP_TAC CURVE_PRINCIPAL_DIVISORS_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CURVE_PRINCIPAL_DIVISORS_IMAGE THEN
      EXISTS_TAC `tg:A->A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `ed:(B->bool)frag`; `n:num`]
   CURVE_COVER_TORSION_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`frag_extend (frag_of o IMAGE (sg:B->B)) (d:(B->bool)frag)`;
    `d:(B->bool)frag`] o MATCH_MP CURVE_COVER_CLASS_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2));;

(* ========================================================================= *)
(* 4. THE DEPTH OF THE PLACES OF AN ANNULUS.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The values of the parameter on the annulus e: 0 < abv pv < 1, and at a    *)
(* place P of the annulus abv pv pow wd e < abv (t1 e at P) < 1.             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ANNULUS_VALUE_BOUNDS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !e P. e < m /\ P IN adom e
               ==> &0 < abv pv /\ abv pv < &1 /\
                   abv pv pow (wd e) < abv(curve_eval (k,l) h P (t1 e)) /\
                   abv(curve_eval (k,l) h P (t1 e)) < &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `P:B->bool`] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 5 c; el 6 c; el 7 c; el 8 c; el 9 c]) THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    ASSUME_TAC(el 0 c) THEN LABEL_TAC "vc" (el 13 c)) THEN
  FIRST_ASSUM(fun th ->
    let ce = CONJUNCTS(MP (SPEC `e:num`
               (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI th))
               (ASSUME `(e:num) < m`)) in
    ASSUME_TAC(el 0 ce) THEN ASSUME_TAC(el 2 ce) THEN MP_TAC(el 4 ce)) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     SUBST_ALL_TAC)))) THEN
  FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o el 4 o CONJUNCTS o
    GEN_REWRITE_RULE I [curve_annulus]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `cv = curve_eval (k,l) (h:A->B) P (t1 (e:num))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `mm:A` (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qe"))))))))) THEN
  SUBGOAL_THEN
   `(cv:A) IN ring_carrier k /\ pv IN ring_carrier k /\
    (u:A) IN ring_carrier k /\ (mm:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "vc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(mm:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_mul k (u:A) (ring_pow k pv (wd (e:num))) = ring_0 k)` THEN
    USE_THEN "qe" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `cv:A`] RING_MUL_RZERO) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_inv k (mm:A) IN v)` ASSUME_TAC THENL
   [UNDISCH_TAC `mm = ring_0 k \/ ~(ring_inv k (mm:A) IN v)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < (abv:A->real) cv /\ abv cv < &1 /\
    &0 < abv pv /\ abv pv < &1 /\ abv u = &1 /\ abv mm < &1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `cv:A`]
      ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `pv:A`]
      ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `u:A`]
      ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `mm:A`]
      ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abv:A->real) pv pow (wd (e:num)) < abv(cv:A)`
  ASSUME_TAC THENL
   [REMOVE_THEN "qe" (MP_TAC o AP_TERM `abv:A->real`) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_POW; ABSOLUTE_VALUE_POW;
                 FIELD_NONTRIVIAL; REAL_MUL_LID] THEN
    DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_group_saved_interface;;
type_invention_error := mg_cover_group_saved_tie;;
