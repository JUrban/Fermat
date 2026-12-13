(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE MAP TAU UNDER A         *)
(* CORRESPONDENCE.                                                           *)
(*                                                                           *)
(* The setting of FLT/mg_cover_corr_annulus.ml (two coverings and a          *)
(* correspondence: pull back along al with the residue maps ph1, ph2 and the *)
(* map pe of the crossings, push forward along be with ps1, ps2 and pf) and  *)
(* the map tau of FLT/mg_cover_comp.ml: for a divisor d of the lower         *)
(* field and an integer vector c on the crossings of the lower covering,     *)
(*   tau d c = the sum over e of c e * (L_e(d) / log |pv|)                   *)
(*             + deg (red_2 d) * wd 0 * c 0,                                 *)
(* L_e(d) the logarithmic sum of d on the annulus e, red_2 d the reduction   *)
(* of d on the second chart. Write n_al e, n_be e for the ramification       *)
(* indices of the node xs' e of the upper covering along ph1 and along ps1.  *)
(*                                                                           *)
(* curve_cover_crossing_transpose: the vector c goes to the vector           *)
(*   (Tt c) e0 = the sum over the e with pe e = e0 of n_be e * c (pf e)      *)
(* on the crossings e0 of the lower covering (restricted to them).           *)
(* CURVE_COVER_CORRESPONDENCE_WIDTH: n_be e * wd (pe e) = n_al e * wd (pf e) *)
(* for every crossing e of the upper covering (the upper widths drop out).   *)
(* CURVE_COVER_CORRESPONDENCE_REDUCTION_DEGREE: the reduction on the second  *)
(* chart of the image of d has the degree (degree of ph2) * deg (red_2 d).   *)
(* CURVE_COVER_CORRESPONDENCE_TAU, THE FORMULA FOR TAU: for the image T d of *)
(* a divisor d (pull back along al, push forward along be) and every c,      *)
(*   tau (T d) c = tau d (Tt c)                                              *)
(*                 + deg (red_2 d) * wd 0 * ((degree of ph2) * c 0 - Tt c 0) *)
(* (the logarithmic sums by CURVE_COVER_CORRESPONDENCE_ANNULUS_SUM, each     *)
(* side regrouped over the crossings of the upper covering).                 *)
(*                                                                           *)
(* General lemmas: COMPONENT_CHART_REDUCTION_DIVISOR (the reduction of a     *)
(* divisor on a chart is a divisor of the residue curve).                    *)
(*                                                                           *)
(* The file needs FLT/mg_cover_corr_annulus.ml and FLT/                      *)
(* mg_cover_comp.ml; its text is read with num on top, then real, then int,  *)
(* and the interface and type_invention_error are restored at the end.       *)
(* ========================================================================= *)

let mg_cover_corr_tau_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_corr_annulus.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_comp.ml";;
type_invention_error := true;;

let mg_cover_corr_tau_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;


(* ------------------------------------------------------------------------- *)
(* The transpose of the correspondence on the integer vectors on the         *)
(* crossings of the lower covering.                                          *)
(* ------------------------------------------------------------------------- *)

let curve_cover_crossing_transpose = new_definition
 `curve_cover_crossing_transpose (fb:C ring,fb':E ring)
        (xs:num->C->bool,xs':num->E->bool) (m:num,m':num)
        (pe:num->num,pf:num->num) (ps1:C->E) (c:num->int) =
        RESTRICTION {e | e < m}
         (\e0. isum {e | e < m' /\ pe e = e0}
                (\e. &(ramification_index
                        (subring_generated fb (xs (pf e)),
                         subring_generated fb' (xs' e)) ps1
                        {z | z IN xs' e /\
                             (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}) *
                     c (pf e)))`;;

(* ------------------------------------------------------------------------- *)
(* THE WIDTHS UNDER A CORRESPONDENCE: n_be e * wd (pe e) = n_al e *          *)
(* wd (pf e) for a crossing e of the upper covering (the relation of the     *)
(* moduli, with |q e| = |pv| ^ wd e and log |pv| < 0).                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CORRESPONDENCE_WIDTH = prove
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
     ==> !e. e < m'
             ==> ramification_index
                  (subring_generated fb (xs (pf e)),
                   subring_generated fb' (xs' e)) ps1
                  {z | z IN xs' e /\
                       (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))} *
                 wd (pe e) =
                 ramification_index
                  (subring_generated fb (xs (pe e)),
                   subring_generated fb' (xs' e)) ph1
                  {z | z IN xs' e /\
                       (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))} *
                 wd (pf e)`,
  let lemma = prove
   (`!a b c d L. L < &0 /\ a * (b * L) = c * (d * L) ==> a * b = c * d`,
    REPEAT GEN_TAC THEN REWRITE_TAC[REAL_MUL_ASSOC; REAL_EQ_MUL_RCANCEL] THEN
    REAL_ARITH_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp corr" THEN
  X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "em") THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
  MATCH_MP_TAC lemma THEN EXISTS_TAC `log((abv:A->real) pv)` THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "corr" (fun co -> USE_THEN "em" (fun em ->
      let ms = MATCH_MP CURVE_COVER_CORRESPONDENCE_MORPHISMS co in
      let pem = MATCH_MP (el 0 (CONJUNCTS(MATCH_MP
                  CURVE_COVER_MORPHISM_CROSSINGS (CONJUNCT1 ms)))) em
      and pfm = MATCH_MP (el 0 (CONJUNCTS(MATCH_MP
                  CURVE_COVER_MORPHISM_CROSSINGS (CONJUNCT2 ms)))) em
      and wl = CONJUNCTS(MATCH_MP CURVE_COVER_WIDTH_LOG c)
      and md = MATCH_MP CURVE_TWO_COMPONENT_COVERING_MODULUS c
      and mo = MATCH_MP (MATCH_MP CURVE_COVER_CORRESPONDENCE_MODULUS
                 (CONJ c (CONJ cp co))) em in
      let pos1 = el 2 (CONJUNCTS(MATCH_MP md pem))
      and pos2 = el 2 (CONJUNCTS(MATCH_MP md pfm))
      and wl1 = CONJUNCT2(MATCH_MP (el 3 wl) pem)
      and wl2 = CONJUNCT2(MATCH_MP (el 3 wl) pfm) in
      CONJ_TAC THENL
       [ACCEPT_TAC(el 2 wl);
        ACCEPT_TAC(REWRITE_RULE
         [MATCH_MP LOG_POW pos1; MATCH_MP LOG_POW pos2; wl1; wl2]
         (AP_TERM `log:real->real` mo))])))));;


(* ------------------------------------------------------------------------- *)
(* The reduction of a divisor on a component chart is a divisor of the       *)
(* residue curve.                                                            *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_REDUCTION_DIVISOR = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm d.
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P})
        ==> curve_chart_reduction (dom,pm) d IN
            group_carrier
             (free_abelian_group
               {y | curve_place (subfield_generated fb (IMAGE s v),fb) I y})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ch") MP_TAC) THEN
  USE_THEN "ch" (LABEL_TAC "pmp" o el 4 o CONJUNCTS o
    MATCH_MP COMPONENT_CHART_IMP) THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  SPEC_TAC(`d:(B->bool)frag`,`d:(B->bool)frag`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[CURVE_CHART_REDUCTION_0; CURVE_CHART_REDUCTION_OF;
              CURVE_CHART_REDUCTION_SUB; FRAG_SUPPORT_0; EMPTY_SUBSET] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[FRAG_SUPPORT_OF; FRAG_SUPPORT_0; EMPTY_SUBSET; SING_SUBSET;
                IN_ELIM_THM] THEN
    USE_THEN "pmp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`c1:(B->bool)frag`; `c2:(B->bool)frag`] THEN
    STRIP_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `frag_support
       (curve_chart_reduction (dom,pm:(B->bool)->(C->bool)) (c1:(B->bool)frag))
      UNION frag_support (curve_chart_reduction (dom,pm) c2)` THEN
    ASM_REWRITE_TAC[FRAG_SUPPORT_SUB; UNION_SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* The reduction on the second chart of the image of a divisor d under the   *)
(* correspondence: it is the image of the reduction of d under the           *)
(* correspondence of the residue curves (pull back along ph2, push forward   *)
(* along ps2), of degree (the degree of ph2) times the degree of the         *)
(* reduction of d.                                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CORRESPONDENCE_REDUCTION_DEGREE = prove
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
     ==> !d. d IN
             group_carrier (free_abelian_group {P | curve_place (k,l) h P})
             ==> curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
                  (curve_chart_reduction (dom2,pm2)
                    (curve_divisor_pushforward (l,l') be
                      (curve_divisor_pullback (k,l,l') h al d))) =
                 &(extension_degree (fb,fb') ph2) *
                 curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
                  (curve_chart_reduction (dom2,pm2) d)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp corr" THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_THEN(LABEL_TAC "dc") THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "corr" (fun co -> USE_THEN "dc" (fun dc ->
      let ms = MATCH_MP CURVE_COVER_CORRESPONDENCE_MORPHISMS co in
      let ma = CONJUNCT1 ms and mb = CONJUNCT2 ms in
      let fa = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                 (CONJ c (CONJ cp ma)))
      and fbs = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                 (CONJ c (CONJ cp mb)))
      and fc = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS c)
      and ch2 = CONJUNCT2(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS c)
      and fi2 = el 3 (CONJUNCTS(MATCH_MP
                  CURVE_COVER_CORRESPONDENCE_INPUTS co)) in
      let pbd = REWRITE_RULE[el 4 fa]
                 (CONJUNCT1(SPEC `d:(B->bool)frag`
                   (MATCH_MP CURVE_DIVISOR_PULLBACK
                     (CONJ (el 0 fa) (el 1 fa))))) in
      let r1 = CONJUNCT2(MATCH_MP (MATCH_MP CURVE_COVER_PUSHFORWARD_REDUCTION
                 (CONJ c (CONJ cp mb))) pbd)
      and r2 = CONJUNCT2(MATCH_MP (MATCH_MP CURVE_COVER_PULLBACK_REDUCTION
                 (CONJ c (CONJ cp ma))) dc)
      and rd = MATCH_MP COMPONENT_CHART_REDUCTION_DIVISOR (CONJ ch2 dc) in
      REWRITE_TAC[r1; r2] THEN
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
        `I:C->C`; `ph2:C->E`; `ps2:C->E`;
        `curve_chart_reduction (dom2,pm2:(B->bool)->(C->bool))
           (d:(B->bool)frag)`]
       CURVE_CORRESPONDENCE_DIVISOR_DEGREE) THEN
      REWRITE_TAC[el 8 fc; el 11 fa;
                  MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION (el 11 fbs);
                  el 16 fa; el 16 fbs; el 18 fa; el 18 fbs; fi2; rd] THEN
      SIMP_TAC[])))));;


(* ------------------------------------------------------------------------- *)
(* THE FORMULA FOR TAU. For the image T d of a divisor d of the lower field  *)
(* under the correspondence and an integer vector c on the crossings,        *)
(*   tau (T d) c = tau d (Tt c)                                              *)
(*                 + deg (red_2 d) * wd 0 * ((degree of ph2) * c 0 - Tt c 0) *)
(* with the transpose Tt of the correspondence on the vectors. The first     *)
(* sums of the two values of tau are both the sum over the crossings e of    *)
(* the upper covering of c (pf e) * n_be e * L_(pe e)(d) / log |pv|.         *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CORRESPONDENCE_TAU = prove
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
     ==> !d c. d IN
               group_carrier (free_abelian_group {P | curve_place (k,l) h P})
               ==> curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                     (adom,t1,wd)
                     (curve_divisor_pushforward (l,l') be
                       (curve_divisor_pullback (k,l,l') h al d)) c =
                   curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                     (adom,t1,wd) d
                     (curve_cover_crossing_transpose (fb,fb') (xs,xs') (m,m')
                        (pe,pf) ps1 c) +
                   real_of_int
                    (curve_divisor_degree
                      (subfield_generated fb (IMAGE s v),fb) I
                      (curve_chart_reduction (dom2,pm2) d) *
                     &(wd 0) *
                     (&(extension_degree (fb,fb') ph2) * c 0 -
                      curve_cover_crossing_transpose (fb,fb') (xs,xs') (m,m')
                        (pe,pf) ps1 c 0))`,
  let lemma_r = prove
   (`!(pe:num->num) (pf:num->num) m m' (c:num->real) (n:num->real)
      (L:num->real).
        (!e. e < m' ==> pe e < m /\ pf e < m)
        ==> sum {e | e < m}
                (\e. c e * sum {e' | e' < m' /\ pf e' = e}
                               (\e'. n e' * L (pe e'))) =
            sum {e | e < m}
                (\e. sum {e' | e' < m' /\ pe e' = e}
                         (\e'. n e' * c (pf e')) * L e)`,
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "bd") THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
     `sum {e':num | e' < m'}
          (\e'. (c:num->real) ((pf:num->num) e') * (n:num->real) e' *
                (L:num->real) ((pe:num->num) e'))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`pf:num->num`;
        `\e':num. (c:num->real) ((pf:num->num) e') * (n:num->real) e' *
                  (L:num->real) ((pe:num->num) e')`;
        `{e':num | e' < m'}`; `{e:num | e < m}`] SUM_GROUP) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE;
                    IN_ELIM_THM] THEN
        ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `e:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
      X_GEN_TAC `e':num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      REWRITE_TAC[];
      MP_TAC(ISPECL
       [`pe:num->num`;
        `\e':num. (c:num->real) ((pf:num->num) e') * (n:num->real) e' *
                  (L:num->real) ((pe:num->num) e')`;
        `{e':num | e' < m'}`; `{e:num | e < m}`] SUM_GROUP) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE;
                    IN_ELIM_THM] THEN
        ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `e:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_EQ THEN
      X_GEN_TAC `e':num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      CONV_TAC REAL_RING]) in
  let lemma_c = prove
   (`!(pe:num->num) (pf:num->num) m m' (c:num->int) (nn:num->num)
      (lsm:num->real) (ld:num->real) ll.
        (!e. e < m' ==> pe e < m /\ pf e < m) /\
        (!e. e < m
             ==> lsm e = sum {e' | e' < m' /\ pf e' = e}
                             (\e'. &(nn e') * ld (pe e')))
        ==> sum {e | e < m} (\e. real_of_int(c e) * (lsm e / ll)) =
            sum {e | e < m}
                (\e. real_of_int
                      (RESTRICTION {e | e < m}
                        (\e0. isum {e' | e' < m' /\ pe e' = e0}
                                   (\e'. &(nn e') * c (pf e'))) e) *
                     (ld e / ll))`,
    REPEAT GEN_TAC THEN INTRO_TAC "bd ls" THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
     `sum {e:num | e < m}
          (\e. real_of_int((c:num->int) e) *
               sum {e' | e' < m' /\ (pf:num->num) e' = e}
                   (\e'. &((nn:num->num) e') *
                         ((ld:num->real) ((pe:num->num) e') / ll)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `e:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      USE_THEN "ls" (fun th -> FIRST_ASSUM(fun em ->
        REWRITE_TAC[MATCH_MP th em])) THEN
      AP_TERM_TAC THEN
      REWRITE_TAC[real_div; GSYM SUM_RMUL; REAL_MUL_ASSOC];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
     `sum {e:num | e < m}
          (\e. sum {e' | e' < m' /\ (pe:num->num) e' = e}
                   (\e'. &((nn:num->num) e') *
                         real_of_int((c:num->int) ((pf:num->num) e'))) *
               ((ld:num->real) e / ll))` THEN
    CONJ_TAC THENL
     [USE_THEN "bd" (fun bd -> MP_TAC(MATCH_MP (ISPECL
       [`pe:num->num`; `pf:num->num`; `m:num`; `m':num`;
        `\e:num. real_of_int((c:num->int) e)`;
        `\e:num. &((nn:num->num) e)`;
        `\e:num. (ld:num->real) e / ll`] lemma_r) bd)) THEN
      REWRITE_TAC[];
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `e:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; int_isum; int_mul_th;
                      int_of_num_th]]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp corr" THEN
  MAP_EVERY X_GEN_TAC [`d:(B->bool)frag`; `c:num->int`] THEN
  DISCH_THEN(LABEL_TAC "dc") THEN
  REWRITE_TAC[curve_cover_tau] THEN
  USE_THEN "cov" (fun cv -> USE_THEN "covp" (fun cp ->
    USE_THEN "corr" (fun co -> USE_THEN "dc" (fun dc ->
      REWRITE_TAC[MATCH_MP
        (MATCH_MP CURVE_COVER_CORRESPONDENCE_REDUCTION_DEGREE
          (CONJ cv (CONJ cp co))) dc])))) THEN
  MATCH_MP_TAC(REAL_ARITH
   `(s1:real) = s2 /\ x = y + z ==> s1 + x = (s2 + y) + z`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[curve_cover_crossing_transpose] THEN
    W(fun (asl,w) ->
      let e1,b1 = dest_abs(rand(lhand w))
      and e2,b2 = dest_abs(rand(rand w)) in
      let q1 = rand b1 and q2 = rand b2 in
      let gg = rand(snd(dest_abs(rand(rator(rand(lhand b2)))))) in
      let e3,b3 = dest_abs gg in
      MP_TAC(ISPECL
       [`pe:num->num`; `pf:num->num`; `m:num`; `m':num`; `c:num->int`;
        mk_abs(e3,rand(lhand b3)); mk_abs(e1,lhand q1);
        mk_abs(e2,lhand q2); rand q1] lemma_c)) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "corr" (fun co ->
          let ms = MATCH_MP CURVE_COVER_CORRESPONDENCE_MORPHISMS co in
          let pem = el 0 (CONJUNCTS(MATCH_MP
                      CURVE_COVER_MORPHISM_CROSSINGS (CONJUNCT1 ms)))
          and pfm = el 0 (CONJUNCTS(MATCH_MP
                      CURVE_COVER_MORPHISM_CROSSINGS (CONJUNCT2 ms))) in
          X_GEN_TAC `e:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[pem; pfm]);
        USE_THEN "cov" (fun cv -> USE_THEN "covp" (fun cp ->
          USE_THEN "corr" (fun co -> USE_THEN "dc" (fun dc ->
            X_GEN_TAC `e:num` THEN
            DISCH_THEN(fun em -> ACCEPT_TAC(MATCH_MP
              (MATCH_MP CURVE_COVER_CORRESPONDENCE_ANNULUS_SUM
                (CONJ cv (CONJ cp co))) (CONJ dc em)))))))];
      DISCH_THEN ACCEPT_TAC];
    REWRITE_TAC[GSYM int_add_th] THEN AP_TERM_TAC THEN
    CONV_TAC(ALPHA_CANON_CONV 0) THEN CONV_TAC INT_RING]);;


(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_corr_tau_saved_interface;;
type_invention_error := mg_cover_corr_tau_saved_tie;;
