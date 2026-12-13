(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: COUNTING THE GOOD CLASSES   *)
(* OF p-POWER ORDER WITH TRIVIAL SPECIALIZATION.                             *)
(*                                                                           *)
(* For a covering with two components (curve_two_component_covering,         *)
(* FLT/mg_cover_defs.ml) of the function field l of a curve over k,          *)
(* with residue curve fb, the good classes of Pic0 l specialize to the       *)
(* glued Pic0 of fb (curve_cover_sp). This file has the lemmas on that map   *)
(* that a count of the good classes of p-power order needs when p is the     *)
(* characteristic of fb; nothing in it is special to modular curves.         *)
(*                                                                           *)
(*  GROUP_POW_PRIME_POWER_CARD_SUBGROUP   an element of p-power order of a   *)
(*     finite subgroup s is killed by p^(CARD s).                            *)
(*  GROUP_ANTIFIXED_PRIME_POWER_BOUND   te an endomorphism of a group with   *)
(*     finitely many c = te (te c): there is c0 such that two elements y1,   *)
(*     y2 of p-power order with y1 * te y2 = 1 = te y1 * y2 are killed by    *)
(*     p^c0 (both are fixed by te o te).                                     *)
(*  SUBGROUP_OF_LOWER_ORDER_SUBGROUP   the elements of a subgroup of an      *)
(*     abelian group that are killed by n are a subgroup.                    *)
(*  CURVE_COVER_SP_KERNEL_SUBGROUP   the good classes with trivial           *)
(*     specialization are a subgroup of Pic0 l.                              *)
(*  CURVE_COVER_ADMISSIBLE_CMUL   a multiple of an admissible divisor is     *)
(*     admissible.                                                           *)
(*  CURVE_PIC0_COSET_IN_CARRIER   the class of a divisor of degree 0 is an   *)
(*     element of Pic0.                                                      *)
(*  CURVE_COVER_PRINCIPAL_REDUCTIONS   the two reductions of a principal     *)
(*     admissible divisor are principal on fb.                               *)
(*  CURVE_COVER_SP_CHAR_POW_EQ_ID   let p be the characteristic of fb and d  *)
(*     an admissible divisor whose class has p-power order; if n times each  *)
(*     of the two reductions of d is principal on fb, the n-th power of the  *)
(*     class of d has trivial specialization. (The specialization of that    *)
(*     power has p-power order and lies over the trivial pair of classes of  *)
(*     fb, so it comes from the units at the nodes, which have no p-torsion  *)
(*     in characteristic p: CURVE_GLUED_KERNEL_CHAR_POW_EQ_ID of FLT/        *)
(*     curvegluedpic0.ml.)                                                   *)
(*  CURVE_COVER_SP_ANTIFIXED_POW   te an endomorphism of Pic0 fb with        *)
(*     finitely many classes fixed by te o te: there is c0 such that the     *)
(*     p^c0-th power of the class of d has trivial specialization whenever   *)
(*     that class has p-power order and the classes y1, y2 of the two        *)
(*     reductions of d have y1 * te y2 = 1 = te y1 * y2.                     *)
(*  CURVE_COVER_WILD_TOWER_CARD   a subgroup sb of good classes with trivial *)
(*     specialization, whose elements of order p satisfy the condition on    *)
(*     the residues of their Kummer functions (curve_cover_kummer_residues), *)
(*     has at most p^((m - 1) * j) elements killed by p^j, m the number of   *)
(*     nodes: the count of FLT/mg_cover_wild.ml for the elements of          *)
(*     order p, and the tower ABELIAN_GROUP_PRIME_POWER_TORSION_TOWER_CARD   *)
(*     of FLT/mg_ip_count_groups.ml.                                         *)
(*                                                                           *)
(* The needs lines, with a name that needs each:                             *)
(*   FLT/mg_cover_wild.ml         CURVE_COVER_WILD_COUNT; it brings the      *)
(*                                     vocabulary of the coverings and       *)
(*                                     FLT/mg_cover_hom.ml                   *)
(*   FLT/mg_cover_trop.ml         CURVE_PIC0_POW_CMUL                        *)
(*   FLT/mg_cover_group.ml        CURVE_PIC0_TORSION_DIVISOR                 *)
(*   FLT/mg_ip_count_groups.ml    ABELIAN_GROUP_PRIME_POWER_TORSION_         *)
(*                                     TOWER_CARD                            *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_cover_count_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_wild.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_trop.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_group.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_count_groups.ml";;
type_invention_error := true;;

let mg_cover_count_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* TWO LEMMAS ON GROUPS.                                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An element of p-power order of a finite subgroup s is killed by           *)
(* p^(CARD s): its order p^i divides CARD s, so i <= p^i <= CARD s.          *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_PRIME_POWER_CARD_SUBGROUP = prove
 (`!G (s:A->bool) p j y.
        prime p /\ s subgroup_of G /\ FINITE s /\ y IN s /\
        group_pow G y (p EXP j) = group_id G
        ==> group_pow G y (p EXP (CARD s)) = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(s:A->bool) = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CARD_EQ_0; NOT_IN_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G (y:A) (CARD(s:A->bool)) = group_id G`
  MP_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (s:A->bool)`; `y:A`]
      GROUP_POW_GROUP_ORDER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED] THEN
    REWRITE_TAC[SUBGROUP_GENERATED];
    ALL_TAC] THEN
  UNDISCH_TAC `group_pow G (y:A) (p EXP j) = group_id G` THEN
  ASM_SIMP_TAC[GROUP_POW_EQ_ID; DIVIDES_PRIMEPOW] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN EXISTS_TAC `i:num` THEN REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS `p EXP i` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS `2 EXP i` THEN
  SIMP_TAC[LT_IMP_LE; LT_POW2_REFL] THEN
  MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_SIMP_TAC[PRIME_GE_2]);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism te with finitely many c = te (te c). If y1 * te y2 = 1    *)
(* and te y1 * y2 = 1 then te y2 = y1^-1 and te y1 = y2^-1, so te (te y1) =  *)
(* y1 and te (te y2) = y2: both lie in the finite subgroup of the elements   *)
(* fixed by te o te.                                                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_ANTIFIXED_PRIME_POWER_BOUND = prove
 (`!(G:A group) te p.
        prime p /\ group_homomorphism (G,G) te /\
        FINITE {c | c IN group_carrier G /\ te (te c) = c}
        ==> ?c0. !j y1 y2.
                   y1 IN group_carrier G /\ y2 IN group_carrier G /\
                   group_mul G y1 (te y2) = group_id G /\
                   group_mul G (te y1) y2 = group_id G /\
                   group_pow G y1 (p EXP j) = group_id G /\
                   group_pow G y2 (p EXP j) = group_id G
                   ==> group_pow G y1 (p EXP c0) = group_id G /\
                       group_pow G y2 (p EXP c0) = group_id G`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp hom fin" THEN
  USE_THEN "hom" (STRIP_ASSUME_TAC o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `{c:A | c IN group_carrier G /\ te (te c) = c} subgroup_of G`
  ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL];
    ALL_TAC] THEN
  EXISTS_TAC `CARD {c:A | c IN group_carrier G /\ te (te c) = c}` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(te:A->A) y2 = group_inv G y1 /\ te y1 = group_inv G y2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC SYM_CONV THENL
     [MATCH_MP_TAC GROUP_LINV_UNIQUE; MATCH_MP_TAC GROUP_RINV_UNIQUE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y1:A) IN {c | c IN group_carrier G /\ te (te c) = c} /\
    y2 IN {c | c IN group_carrier G /\ te (te c) = c}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[GROUP_INV_INV];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC GROUP_POW_PRIME_POWER_CARD_SUBGROUP THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The elements of a subgroup of an abelian group that are killed by n are a *)
(* subgroup.                                                                 *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_OF_LOWER_ORDER_SUBGROUP = prove
 (`!G (sb:A->bool) n.
        abelian_group G /\ sb subgroup_of G
        ==> {x | x IN sb /\ group_pow G x n = group_id G} subgroup_of G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:A | x IN sb /\ group_pow G x n = group_id G} =
    sb INTER {x | x IN group_carrier G /\ group_pow G x n = group_id G}`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN SET_TAC[];
    MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    ASM_SIMP_TAC[SUBGROUP_OF_LOWER_ORDER_ALT]]);;

(* ========================================================================= *)
(* SUBGROUPS OF GOOD CLASSES OF A COVERING.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The good classes with trivial specialization are a subgroup of Pic0 l:    *)
(* the specialization is multiplicative on the good classes.                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SP_KERNEL_SUBGROUP = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                (dom2,pm2) x /\
              curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                (curve_cover_nodes m (xs,xt)) x =
              group_id
               (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                 (curve_cover_nodes m (xs,xt)))}
         subgroup_of curve_pic0 (k,l) h`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 th) THEN
    ASSUME_TAC(MATCH_MP CURVE_COVER_GOOD_CLASS_ID th) THEN
    ASSUME_TAC(MATCH_MP CURVE_COVER_GOOD_CLASS_INV th) THEN
    ASSUME_TAC(MATCH_MP CURVE_COVER_GOOD_CLASS_MUL th) THEN
    ASSUME_TAC(MATCH_MP CURVE_COVER_SP_ID th) THEN
    ASSUME_TAC(MATCH_MP CURVE_COVER_SP_INV th) THEN
    ASSUME_TAC(MATCH_MP CURVE_COVER_SP_MUL th)) THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID]);;

(* ------------------------------------------------------------------------- *)
(* A multiple of an admissible divisor is admissible.                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ADMISSIBLE_CMUL = prove
 (`!(v:A->bool) (fb:C ring) s (dom1:(B->bool)->bool) pm1 dom2 pm2 n d.
        curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d
        ==> curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
              (frag_cmul n d)`,
  REWRITE_TAC[curve_cover_admissible] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CURVE_COVER_GOOD_DIVISOR_CMUL; CURVE_CHART_REDUCTION_CMUL;
               CURVE_DIVISOR_DEGREE_CMUL; INT_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The class of a divisor of degree 0 is an element of Pic0.                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_COSET_IN_CARRIER = prove
 (`!k l (h:A->B) d.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> right_coset (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) d IN
            group_carrier(curve_pic0 (k,l) h)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CURVE_PIC0] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `d:(B->bool)frag` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two reductions of a principal admissible divisor are principal on the *)
(* residue curve (they are the divisors of the two functions of its gluing   *)
(* datum).                                                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_PRINCIPAL_REDUCTIONS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d /\
             d IN curve_principal_divisors (k,l) h
             ==> curve_chart_reduction (dom1,pm1) d IN
                 curve_principal_divisors
                  (subfield_generated fb (IMAGE s v),fb) I /\
                 curve_chart_reduction (dom2,pm2) d IN
                 curve_principal_divisors
                  (subfield_generated fb (IMAGE s v),fb) I`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  X_GEN_TAC `d:(B->bool)frag` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "adm") (LABEL_TAC "pr")) THEN
  W(fun (asl,w) ->
    let lab s = snd(find (fun (l,_) -> l = s) asl) in
    let cov = lab "cov" and adm = lab "adm" and pr = lab "pr" in
    let ch1,ch2 =
      CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS cov) in
    let din = CONJUNCT1
      (MATCH_MP (MATCH_MP CURVE_COVER_ADMISSIBLE_CLASS cov) adm) in
    let e1in = MATCH_MP COMPONENT_CHART_REDUCTION_IN_DIVISORS (CONJ ch1 din)
    and e2in = MATCH_MP COMPONENT_CHART_REDUCTION_IN_DIVISORS (CONJ ch2 din)
    and gp = MATCH_MP (MATCH_MP CURVE_COVER_GLUE_PRINCIPAL cov)
               (CONJ adm pr) in
    let fn = MATCH_MP CURVE_COVER_GLUE_PRINCIPAL_FUNCTIONS (CONJ cov gp) in
    X_CHOOSE_THEN `gg1:C` (X_CHOOSE_THEN `gg2:C` STRIP_ASSUME_TAC) fn THEN
    REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM; e1in; e2in] THEN
    CONJ_TAC THENL [EXISTS_TAC `gg1:C`; EXISTS_TAC `gg2:C`] THEN
    ASM_SIMP_TAC[]));;

(* ========================================================================= *)
(* TRIVIAL SPECIALIZATION IN THE RESIDUE CHARACTERISTIC.                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let p be the characteristic of the residue curve and d an admissible      *)
(* divisor whose class is killed by a power of p. If n times each of the two *)
(* reductions of d is principal, then the n-th power of the class of d has   *)
(* trivial specialization: that specialization is killed by a power of p,    *)
(* and its pair of classes of the residue curve is trivial.                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SP_CHAR_POW_EQ_ID = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !p j n d.
           prime p /\ ring_char fb = p /\
           curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d /\
           group_pow (curve_pic0 (k,l) h)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {c | curve_divisor_degree (k,l) h c = &0}) d) (p EXP j) =
           group_id (curve_pic0 (k,l) h) /\
           frag_cmul (&n) (curve_chart_reduction (dom1,pm1) d) IN
           curve_principal_divisors
            (subfield_generated fb (IMAGE s v),fb) I /\
           frag_cmul (&n) (curve_chart_reduction (dom2,pm2) d) IN
           curve_principal_divisors
            (subfield_generated fb (IMAGE s v),fb) I
           ==> curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                 (curve_cover_nodes m (xs,xt))
                 (group_pow (curve_pic0 (k,l) h)
                   (right_coset
                     (free_abelian_group {w | curve_place (k,l) h w})
                     (curve_principal_divisors (k,l) h INTER
                      {c | curve_divisor_degree (k,l) h c = &0}) d) n) =
               group_id
                (curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                  (curve_cover_nodes m (xs,xt)))`,
  let kk = `subfield_generated (fb:C ring) (IMAGE (s:A->C) v)`
  and gs = `curve_cover_nodes m ((xs:num->C->bool),(xt:num->C->bool))` in
  let th0 = ISPECL [kk; `fb:C ring`; `I:C->C`; `(xs:num->C->bool) 0`]
    CURVE_CONSTANTS_BASE in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "pp ch adm pw r1 r2" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC
     [el 1 ths; el 7 ths; el 8 ths; el 9 ths; el 11 ths; el 12 ths]) THEN
  USE_THEN "adm" (STRIP_ASSUME_TAC o
    REWRITE_RULE[curve_cover_admissible]) THEN
  USE_THEN "cov" (fun th -> USE_THEN "adm" (fun a ->
    let c = MATCH_MP (MATCH_MP CURVE_COVER_ADMISSIBLE_CLASS th) a in
    ASSUME_TAC(CONJUNCT1 c) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 c)))) THEN
  USE_THEN "adm" (fun a -> LABEL_TAC "gd"
    (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      (MATCH_MP CURVE_COVER_GOOD_CLASS_ADMISSIBLE a))) THEN
  SUBGOAL_THEN
   `curve_cover_admissible (v:A->bool) (fb:C ring,s) (dom1,pm1) (dom2,pm2)
      (frag_cmul (&n) (d:(B->bool)frag))`
  (LABEL_TAC "admn") THENL
   [MATCH_MP_TAC CURVE_COVER_ADMISSIBLE_CMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "r1" (ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[curve_principal_divisors; IN_ELIM_THM]) THEN
  USE_THEN "r2" (ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[curve_principal_divisors; IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      ((xs:num->C->bool) 0)`
  ASSUME_TAC THENL
   [USE_THEN "cov" (fun th -> MP_TAC(ISPEC
      `((xs:num->C->bool) 0,(xt:num->C->bool) 0)`
      (CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th)))) THEN
    REWRITE_TAC[IN_CURVE_COVER_NODES; FST; SND] THEN
    ANTS_TAC THENL
     [EXISTS_TAC `0` THEN REWRITE_TAC[] THEN
      USE_THEN "cov" (ACCEPT_TAC o CONJUNCT1 o
        MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES);
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN (rand(concl th0)) (LABEL_TAC "l0") THENL
   [MATCH_MP_TAC th0 THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "cov" (fun th ->
    let c = MATCH_MP CURVE_COVER_NODES_PLACES th in
    LABEL_TAC "npl" (CONJUNCT1 c) THEN LABEL_TAC "ndg" (CONJUNCT2 c)) THEN
  W(fun (asl,w) ->
    let th = ISPECL [kk; `fb:C ring`; `I:C->C`; gs; `p:num`; `j:num`;
                     lhand w] CURVE_GLUED_KERNEL_CHAR_POW_EQ_ID in
    let cjs = conjuncts(lhand(concl th)) in
    SUBGOAL_THEN (el 8 cjs) ASSUME_TAC THENL
     [USE_THEN "cov" (fun th ->
        MATCH_MP_TAC(MATCH_MP CURVE_COVER_SP_IN_GLUED_PIC0 th)) THEN
      USE_THEN "cov" (fun th ->
        MATCH_MP_TAC(MATCH_MP CURVE_COVER_GOOD_CLASS_POW th)) THEN
      USE_THEN "gd" ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (el 9 cjs) ASSUME_TAC THENL
     [USE_THEN "cov" (fun th -> USE_THEN "gd" (fun g ->
        let sp = MATCH_MP (MATCH_MP CURVE_COVER_SP_POW th) g in
        let wc = MATCH_MP (MATCH_MP CURVE_COVER_SP_IN_GLUED_PIC0 th) g in
        REWRITE_TAC[sp] THEN SIMP_TAC[wc; GROUP_POW_POW] THEN
        ONCE_REWRITE_TAC[MULT_SYM] THEN
        SIMP_TAC[wc; GSYM GROUP_POW_POW] THEN REWRITE_TAC[GSYM sp] THEN
        USE_THEN "pw" (fun pw -> REWRITE_TAC[pw]) THEN
        REWRITE_TAC[MATCH_MP CURVE_COVER_SP_ID th; GROUP_POW_ID]));
      ALL_TAC] THEN
    SUBGOAL_THEN (el 10 cjs) ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                     `n:num`] CURVE_PIC0_POW_CMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "cov" (fun th -> USE_THEN "admn" (fun a ->
        REWRITE_TAC[MATCH_MP (MATCH_MP CURVE_COVER_SP_TO_PIC0_PAIR th) a]))
      THEN
      REWRITE_TAC[PROD_GROUP; PAIR_EQ; CURVE_CHART_REDUCTION_CMUL] THEN
      CONJ_TAC THEN
      W(fun (asl,w) -> MP_TAC(ISPECL
        [kk; `fb:C ring`; `I:C->C`; rand(lhand w)] CURVE_PIC0_EQ_ID)) THEN
      ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; INT_MUL_RZERO];
      ALL_TAC] THEN
    MP_TAC th THEN
    ASM_REWRITE_TAC[FINITE_CURVE_COVER_NODES; RING_CHAR_SUBFIELD_GENERATED]));;

(* ------------------------------------------------------------------------- *)
(* Let te be an endomorphism of Pic0 of the residue curve with finitely many *)
(* classes fixed by te o te. There is c0 such that for every admissible      *)
(* divisor d whose class has p-power order and whose two reductions e1, e2   *)
(* have classes with [e1] * te [e2] = 1 = te [e1] * [e2], the p^c0-th power  *)
(* of the class of d has trivial specialization: the classes [e1], [e2] have *)
(* p-power order (the reductions of a principal admissible divisor are       *)
(* principal), so they are killed by p^c0.                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SP_ANTIFIXED_POW = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !te p.
           prime p /\ ring_char fb = p /\
           group_homomorphism
            (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I,
             curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) te /\
           FINITE {c | c IN group_carrier
                              (curve_pic0
                                (subfield_generated fb (IMAGE s v),fb) I) /\
                       te (te c) = c}
           ==> ?c0. !j d.
                 curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d /\
                 group_pow (curve_pic0 (k,l) h)
                  (right_coset
                    (free_abelian_group {w | curve_place (k,l) h w})
                    (curve_principal_divisors (k,l) h INTER
                     {c | curve_divisor_degree (k,l) h c = &0}) d)
                  (p EXP j) =
                 group_id (curve_pic0 (k,l) h) /\
                 group_mul
                  (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                  (right_coset
                    (free_abelian_group
                      {w | curve_place
                            (subfield_generated fb (IMAGE s v),fb) I w})
                    (curve_principal_divisors
                      (subfield_generated fb (IMAGE s v),fb) I INTER
                     {c | curve_divisor_degree
                           (subfield_generated fb (IMAGE s v),fb) I c = &0})
                    (curve_chart_reduction (dom1,pm1) d))
                  (te
                   (right_coset
                    (free_abelian_group
                      {w | curve_place
                            (subfield_generated fb (IMAGE s v),fb) I w})
                    (curve_principal_divisors
                      (subfield_generated fb (IMAGE s v),fb) I INTER
                     {c | curve_divisor_degree
                           (subfield_generated fb (IMAGE s v),fb) I c = &0})
                    (curve_chart_reduction (dom2,pm2) d))) =
                 group_id
                  (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I) /\
                 group_mul
                  (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                  (te
                   (right_coset
                    (free_abelian_group
                      {w | curve_place
                            (subfield_generated fb (IMAGE s v),fb) I w})
                    (curve_principal_divisors
                      (subfield_generated fb (IMAGE s v),fb) I INTER
                     {c | curve_divisor_degree
                           (subfield_generated fb (IMAGE s v),fb) I c = &0})
                    (curve_chart_reduction (dom1,pm1) d)))
                  (right_coset
                    (free_abelian_group
                      {w | curve_place
                            (subfield_generated fb (IMAGE s v),fb) I w})
                    (curve_principal_divisors
                      (subfield_generated fb (IMAGE s v),fb) I INTER
                     {c | curve_divisor_degree
                           (subfield_generated fb (IMAGE s v),fb) I c = &0})
                    (curve_chart_reduction (dom2,pm2) d)) =
                 group_id
                  (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                 ==> curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                       (curve_cover_nodes m (xs,xt))
                       (group_pow (curve_pic0 (k,l) h)
                         (right_coset
                           (free_abelian_group {w | curve_place (k,l) h w})
                           (curve_principal_divisors (k,l) h INTER
                            {c | curve_divisor_degree (k,l) h c = &0}) d)
                         (p EXP c0)) =
                     group_id
                      (curve_glued_pic0
                        (subfield_generated fb (IMAGE s v),fb) I
                        (curve_cover_nodes m (xs,xt)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "pp ch teh tef" THEN
  MP_TAC(ISPECL
   [`curve_pic0 (subfield_generated fb (IMAGE (s:A->C) v),fb) I`;
    `te:((C->bool)frag->bool)->((C->bool)frag->bool)`; `p:num`]
   GROUP_ANTIFIXED_PRIME_POWER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c0:num` THEN DISCH_THEN(LABEL_TAC "gb") THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `d:(B->bool)frag`] THEN
  INTRO_TAC "adm pw m1 m2" THEN
  W(fun (asl,w) ->
    let lab s = snd(find (fun (l,_) -> l = s) asl) in
    let cov = lab "cov" and pp = lab "pp" and ch = lab "ch"
    and adm = lab "adm" and pw = lab "pw" and m1 = lab "m1"
    and m2 = lab "m2" and gb = lab "gb" in
    let facts = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov) in
    let fl = el 1 facts and ffb = el 7 facts in
    let ch1,ch2 =
      CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS cov) in
    let acl = MATCH_MP (MATCH_MP CURVE_COVER_ADMISSIBLE_CLASS cov) adm in
    let din = CONJUNCT1 acl and dg = CONJUNCT1(CONJUNCT2 acl) in
    let adu = CONJUNCTS(REWRITE_RULE[curve_cover_admissible] adm) in
    let e1in = MATCH_MP COMPONENT_CHART_REDUCTION_IN_DIVISORS (CONJ ch1 din)
    and e2in = MATCH_MP COMPONENT_CHART_REDUCTION_IN_DIVISORS (CONJ ch2 din)
    and tors = MATCH_MP CURVE_PIC0_TORSION_DIVISOR
                (end_itlist CONJ [fl; din; dg; pw]) in
    let admj = SPEC (lhand(lhand(concl tors)))
                (MATCH_MP CURVE_COVER_ADMISSIBLE_CMUL adm) in
    let prj = REWRITE_RULE[CURVE_CHART_REDUCTION_CMUL]
               (MATCH_MP (MATCH_MP CURVE_COVER_PRINCIPAL_REDUCTIONS cov)
                 (CONJ admj tors)) in
    let b1 = [ffb; e1in; el 1 adu] and b2 = [ffb; e2in; el 2 adu] in
    let y1p = MATCH_MP CURVE_PIC0_POW_EQ_ID
               (end_itlist CONJ (b1 @ [CONJUNCT1 prj]))
    and y2p = MATCH_MP CURVE_PIC0_POW_EQ_ID
               (end_itlist CONJ (b2 @ [CONJUNCT2 prj]))
    and y1c = MATCH_MP CURVE_PIC0_COSET_IN_CARRIER (end_itlist CONJ b1)
    and y2c = MATCH_MP CURVE_PIC0_COSET_IN_CARRIER (end_itlist CONJ b2) in
    let kil = MATCH_MP gb (end_itlist CONJ [y1c; y2c; m1; m2; y1p; y2p]) in
    let k1 = MATCH_MP CURVE_PIC0_TORSION_DIVISOR
              (end_itlist CONJ (b1 @ [CONJUNCT1 kil]))
    and k2 = MATCH_MP CURVE_PIC0_TORSION_DIVISOR
              (end_itlist CONJ (b2 @ [CONJUNCT2 kil])) in
    ACCEPT_TAC(MATCH_MP (MATCH_MP CURVE_COVER_SP_CHAR_POW_EQ_ID cov)
      (end_itlist CONJ [pp; ch; adm; pw; k1; k2]))));;

(* ========================================================================= *)
(* THE COUNT OF THE CLASSES KILLED BY p^j.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A subgroup sb of good classes with trivial specialization whose elements  *)
(* of order p satisfy the condition on the residues of their Kummer          *)
(* functions has at most p^((m - 1) * j) elements killed by p^j.             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_WILD_TOWER_CARD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) v abv pv (fb:C ring) s
    w1 r1 dom1 nodes1 pm1 w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !p zeta (sb:((B->bool)frag->bool)->bool).
     ring_char k = 0 /\ prime p /\ ~(p = 2) /\
     ~(ring_inv k (ring_of_num k p) IN v) /\
     zeta IN ring_carrier k /\ ring_pow k zeta p = ring_1 k /\
     ~(zeta = ring_1 k) /\
     sb subgroup_of curve_pic0 (k,l) h /\
     (!x. x IN sb
          ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                x /\
              curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                (curve_cover_nodes m (xs,xt)) x =
              group_id(curve_glued_pic0
                        (subfield_generated fb (IMAGE s v),fb) I
                        (curve_cover_nodes m (xs,xt)))) /\
     (!x d gf.
          x IN sb /\
          group_pow (curve_pic0 (k,l) h) x p =
          group_id(curve_pic0 (k,l) h) /\
          curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d /\
          x = right_coset
                (free_abelian_group {P | curve_place (k,l) h P})
                (curve_principal_divisors (k,l) h INTER
                 {c | curve_divisor_degree (k,l) h c = &0}) d /\
          gf IN w1 /\ gf IN w2 /\
          r1 gf = ring_1 fb /\ r2 gf = ring_1 fb /\
          (!P. curve_place (k,l) h P
               ==> curve_ord l P gf = &p * dest_frag d P)
          ==> curve_cover_kummer_residues (k,l) h abv fb
                (w1,r1) (w2,r2) p (ring_sub k zeta (ring_1 k)) gf)
     ==> !j. FINITE {x | x IN sb /\
                         group_pow (curve_pic0 (k,l) h) x (p EXP j) =
                         group_id(curve_pic0 (k,l) h)} /\
             CARD {x | x IN sb /\
                       group_pow (curve_pic0 (k,l) h) x (p EXP j) =
                       group_id(curve_pic0 (k,l) h)} <=
             p EXP ((m - 1) * j)`,
  let x = `x:(B->bool)frag->bool` in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "chz pp p2 pu zc zp z1 sbs sbg kum" THEN
  SUBGOAL_THEN `abelian_group (curve_pic0 (k:A ring,l:B ring) (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    USE_THEN "cov" (fun th -> REWRITE_TAC
     [el 1 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))]);
    ALL_TAC] THEN
  MATCH_MP_TAC ABELIAN_GROUP_PRIME_POWER_TORSION_TOWER_CARD THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `p:num`; `zeta:A`;
    `{x | x IN (sb:((B->bool)frag->bool)->bool) /\
          group_pow (curve_pic0 (k:A ring,l:B ring) (h:A->B)) x p =
          group_id(curve_pic0 (k,l) h)}`]
   CURVE_COVER_WILD_COUNT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC x THEN STRIP_TAC THEN
  REMOVE_THEN "sbg" (MP_TAC o SPEC x) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "sbs" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`d:(B->bool)frag`; `gf:B`] THEN STRIP_TAC THEN
    USE_THEN "kum" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [x; `d:(B->bool)frag`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_count_saved_interface;;
type_invention_error := mg_cover_count_saved_tie;;
