(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE ANNULI UNDER A MORPHISM *)
(* OF COVERINGS AND UNDER A CORRESPONDENCE.                                  *)
(*                                                                           *)
(* The setting of FLT/mg_cover_corr.ml: function fields l and l' over a      *)
(* valued field k, each with a covering by two component charts and annuli   *)
(* (curve_two_component_covering), and a morphism al of the coverings with   *)
(* its residue maps ph1, ph2 and its map pe of the crossings. For a crossing *)
(* e of the upper covering write n e for the ramification index of the node  *)
(* xs' e over the node xs (pe e) along ph1 (the node index; it is also that  *)
(* of xt' e over xt (pe e) along ph2: CURVE_COVER_MORPHISM_NODE_             *)
(* RAMIFICATION of FLT/mg_cover_corr_units.ml), and L_e(d) for the           *)
(* logarithmic sum of a divisor d on the annulus e: the sum over the places  *)
(* P of d on that annulus of d(P) * log |t1 e at P|.                         *)
(*                                                                           *)
(* 1. ONE MORPHISM. Every annulus has a place (CURVE_TWO_COMPONENT_COVERING_ *)
(*    ANNULUS_NONEMPTY). At a place P of the annulus e of the upper covering *)
(*    log |t1 (pe e) at the restriction of P| = n e * log |t1' e at P|, and  *)
(*    n e is not 0 (CURVE_COVER_MORPHISM_LOG_DEPTH, _NODE_INDEX_NONZERO).    *)
(*    THE LOCAL LAW OF AN ANNULUS (CURVE_COVER_MORPHISM_ANNULUS_FIBRE): for  *)
(*    a place Q of the annulus pe e the ramification indices of the places   *)
(*    of the annulus e over Q add up to n e. Its proof: the parameter        *)
(*    t1 (pe e) minus its value c at Q has on the lower annulus the one      *)
(*    zero Q, a simple one; its image under al has on the upper annulus the  *)
(*    zeros P over Q, of the order of their ramification indices; on the     *)
(*    first upper chart it has the residue of the image of the parameter,    *)
(*    of order n e at the node xs' e, and on the second, divided by tg c,    *)
(*    the residue - 1 (CURVE_COVER_MORPHISM_ANNULUS_PARAMETER); the two end  *)
(*    sums of the upper annulus (CURVE_TWO_COMPONENT_COVERING_TWO_END_SUMS)  *)
(*    give the count.                                                        *)
(*    THE LOGARITHMIC SUMS: L'_e(pull back of d) = L_(pe e)(d) for a divisor *)
(*    d of l (CURVE_COVER_PULLBACK_ANNULUS_SUM), and for a divisor d' of l'  *)
(*    L_e(push forward of d') is the sum over the crossings e' of the upper  *)
(*    covering that the morphism maps to e of n e' * L'_e'(d')               *)
(*    (CURVE_COVER_PUSHFORWARD_ANNULUS_SUM).                                 *)
(*    THE COUNT AT A NODE (CURVE_COVER_MORPHISM_NODE_COUNT): if ph1 has the  *)
(*    fundamental identity, the n e with pe e = e0 add up to the degree of   *)
(*    ph1, for every crossing e0 of the lower covering; if ph2 has it, they  *)
(*    add up to the degree of ph2 (CURVE_COVER_MORPHISM_NODE_COUNT_SND), so  *)
(*    the two residue maps of a morphism have the same degree                *)
(*    (CURVE_COVER_MORPHISM_RESIDUE_DEGREES).                                *)
(* 2. A CORRESPONDENCE (pull back along al with ph1, pe; push forward along  *)
(*    be with ps1, pf). CURVE_COVER_CORRESPONDENCE_ANNULUS_SUM: the          *)
(*    logarithmic sum on the annulus e of the image of a divisor d is the    *)
(*    sum over the e' with pf e' = e of (the node index of e' along ps1) *   *)
(*    L_(pe e')(d). CURVE_COVER_CORRESPONDENCE_MODULUS: the moduli of the    *)
(*    lower annuli satisfy |q (pe e)| ^ n_be = |q (pf e)| ^ n_al with the    *)
(*    two node indices of e; the upper moduli and widths drop out.           *)
(*                                                                           *)
(* Nothing is asked of the depths, parameters or widths of the upper         *)
(* covering beyond the two predicates. GENERAL LEMMA:                        *)
(* REGULAR_PROLONGATION_NONUNIT_RESIDUE (a constant of v that is not a unit  *)
(* of v has the residue 0).                                                  *)
(*                                                                           *)
(* The file needs FLT/mg_cover_corr_units.ml and FLT/                        *)
(* mg_cover_ker.ml (the weighted sums of a divisor, CURVE_COVER_ANNULUS_     *)
(* UNIQUE); its text is read with num on top, then real, then int, and the   *)
(* interface and type_invention_error are restored at the end.               *)
(* ========================================================================= *)

let mg_cover_corr_annulus_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_corr_units.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_ker.ml";;
type_invention_error := true;;

let mg_cover_corr_annulus_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;


(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A constant a of the valuation ring v that is not 0 and not a unit of v    *)
(* lies in the ring w of a regular prolongation and has the residue 0.       *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_NONUNIT_RESIDUE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r a.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        field k /\ ring_homomorphism (k,l) h /\
        a IN ring_carrier k /\ a IN v /\ ~(ring_inv k a IN v)
        ==> h a IN w /\ r (h a) = ring_0 fb`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o REWRITE_RULE[regular_prolongation]) MP_TAC) THEN
  INTRO_TAC "fk hh ac av ai" THEN INTRO_TAC "vw hv rh im ker rs ex" THEN
  SUBGOAL_THEN `(h:A->B) a IN w` (LABEL_TAC "haw") THENL
   [USE_THEN "hv" (fun th -> USE_THEN "ac" (fun ac ->
      REWRITE_TAC[MATCH_MP th ac])) THEN
    USE_THEN "av" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "haw" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ker" (fun th -> USE_THEN "haw" (fun haw ->
    REWRITE_TAC[MATCH_MP th haw])) THEN
  DISJ2_TAC THEN
  SUBGOAL_THEN `ring_inv k (a:A) IN ring_carrier k` (LABEL_TAC "ic") THENL
   [MATCH_MP_TAC RING_INV THEN USE_THEN "ac" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "fk" (fun fk -> USE_THEN "hh" (fun hh -> USE_THEN "ac" (fun ac ->
    REWRITE_TAC[GSYM(MATCH_MP
      (MATCH_MP FIELD_HOMOMORPHISM_INV (CONJ fk hh)) ac)]))) THEN
  USE_THEN "hv" (fun th -> USE_THEN "ic" (fun ic ->
    REWRITE_TAC[MATCH_MP th ic])) THEN
  USE_THEN "ai" ACCEPT_TAC);;


(* ========================================================================= *)
(* THE ANNULI UNDER ONE MORPHISM.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Every annulus of a covering has a place: k is algebraically closed and    *)
(* the modulus of the annulus is not 0.                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_TWO_COMPONENT_COVERING_ANNULUS_NONEMPTY = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !e. e < m ==> ?P. P IN adom e`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov" THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  USE_THEN "cov" (fun th ->
    let b = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)
    and a = CONJUNCTS(MP (SPEC `e:num`
              (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI th))
              (ASSUME `(e:num) < m`)) in
    MP_TAC(MATCH_MP CURVE_ANNULUS_PARAM_EVAL_SQUARE_EXISTS
     (CONJ (el 0 b) (CONJ (el 1 b) (CONJ (el 4 b)
        (CONJ (el 0 a) (el 2 a))))))) THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The depths under a morphism, in logarithms: at a place P of the annulus e *)
(* of the upper covering the logarithm of the absolute value of the lower    *)
(* parameter at the restriction of P is n times that of the upper parameter  *)
(* at P, n the ramification index of the node xs' e over the node xs (pe e); *)
(* and n is not 0.                                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_MORPHISM_LOG_DEPTH = prove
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
     ==> !e P. e < m' /\ P IN adom' e
               ==> ~(ramification_index
                      (subring_generated fb (xs (pe e)),
                       subring_generated fb' (xs' e)) ph1
                      {z | z IN xs' e /\
                           (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}
                     = 0) /\
                   log(abv(curve_eval (k,l) h
                            {x | x IN ring_carrier l /\ al x IN P}
                            (t1 (pe e)))) =
                   &(ramification_index
                      (subring_generated fb (xs (pe e)),
                       subring_generated fb' (xs' e)) ph1
                      {z | z IN xs' e /\
                           (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}) *
                   log(abv(curve_eval (k,l') h' P (t1' e)))`,
  let lemma = prove
   (`!a b n. &0 < b /\ a < &1 /\ a = b pow n
             ==> ~(n = 0) /\ log a = &n * log b`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `a < &1` THEN
      ASM_REWRITE_TAC[real_pow; REAL_LT_REFL];
      ASM_SIMP_TAC[LOG_POW]]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `P:D->bool`] THEN INTRO_TAC "em pa" THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo -> USE_THEN "em" (fun em ->
      USE_THEN "pa" (fun pa ->
        LABEL_TAC "dep" (CONJUNCT1(MATCH_MP
          (MATCH_MP CURVE_COVER_MORPHISM_DEPTH (CONJ c (CONJ cp mo)))
          (CONJ em pa)))))))) THEN
  USE_THEN "mor" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS th) in
    USE_THEN "em" (fun em -> USE_THEN "pa" (fun pa ->
      LABEL_TAC "pem" (MATCH_MP (el 0 ths) em) THEN
      LABEL_TAC "ra" (MATCH_MP (el 1 ths) (CONJ em pa))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "pem" (fun pem ->
    USE_THEN "ra" (fun ra ->
      let an = el 0 (CONJUNCTS(MATCH_MP
                 (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI c) pem)) in
      let cs = CONJUNCTS(MATCH_MP CURVE_ANNULUS_PLACE (CONJ an ra)) in
      LABEL_TAC "c0v" (el 3 cs) THEN LABEL_TAC "c0i" (el 4 cs) THEN
      LABEL_TAC "c0z" (el 5 cs)))) THEN
  USE_THEN "covp" (fun c -> USE_THEN "em" (fun em ->
    USE_THEN "pa" (fun pa ->
      let an = el 0 (CONJUNCTS(MATCH_MP
                 (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI c) em)) in
      let cs = CONJUNCTS(MATCH_MP CURVE_ANNULUS_PLACE (CONJ an pa)) in
      LABEL_TAC "c1v" (el 3 cs) THEN LABEL_TAC "c1z" (el 5 cs)))) THEN
  USE_THEN "cov" (fun c ->
    let b = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE c)
    and f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS c) in
    let cases xv xz =
      CONJUNCTS(MATCH_MP ABSOLUTE_VALUE_VALUATION_UNIT_CASES
        (CONJ (el 0 f) (CONJ (el 5 b) (CONJ (el 6 b)
          (CONJ (MATCH_MP (el 13 f) xv) xz))))) in
    USE_THEN "c0v" (fun xv -> USE_THEN "c0i" (fun xi ->
      USE_THEN "c0z" (fun xz ->
        LABEL_TAC "lt1" (EQ_MP (el 0 (cases xv xz)) (CONJ xv xi))))) THEN
    USE_THEN "c1v" (fun xv -> USE_THEN "c1z" (fun xz ->
      LABEL_TAC "pos" (el 2 (cases xv xz))))) THEN
  MATCH_MP_TAC lemma THEN REPEAT CONJ_TAC THENL
   [USE_THEN "pos" ACCEPT_TAC;
    USE_THEN "lt1" ACCEPT_TAC;
    USE_THEN "dep" ACCEPT_TAC]);;

let CURVE_COVER_MORPHISM_NODE_INDEX_NONZERO = prove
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
     ==> !e. e < m'
             ==> ~(ramification_index
                    (subring_generated fb (xs (pe e)),
                     subring_generated fb' (xs' e)) ph1
                    {z | z IN xs' e /\
                         (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}
                   = 0)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  USE_THEN "covp" (fun th -> X_CHOOSE_TAC `P:D->bool`
    (MATCH_MP (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_NONEMPTY th)
      (ASSUME `(e:num) < m'`))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo -> MP_TAC(SPECL [`e:num`; `P:D->bool`]
      (MATCH_MP CURVE_COVER_MORPHISM_LOG_DEPTH (CONJ c (CONJ cp mo))))))) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The places of an annulus of the upper covering over one place of the      *)
(* annulus below are finitely many.                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_MORPHISM_ANNULUS_FIBRE_FINITE = prove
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
     ==> !e Q. e < m' /\ Q IN adom (pe e)
               ==> FINITE {P | P IN adom' e /\
                               {x | x IN ring_carrier l /\ al x IN P} = Q}`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `Q:B->bool`] THEN INTRO_TAC "em qa" THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                  (CONJ c (CONJ cp mo))) in
      LABEL_TAC "fe" (el 0 ths) THEN LABEL_TAC "fin" (el 1 ths) THEN
      LABEL_TAC "pleq" (el 4 ths)))) THEN
  USE_THEN "mor" (fun th -> USE_THEN "em" (fun em ->
    LABEL_TAC "pem" (MATCH_MP
      (el 0 (CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS th))) em))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "pem" (fun pem ->
    USE_THEN "qa" (fun qa ->
      LABEL_TAC "qpl" (CONJUNCT1(MATCH_MP
        (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES c)
        (CONJ pem qa)))))) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{w | curve_place (k,l') ((al:B->D) o (h:A->B)) w /\
         !x. x IN ring_carrier l ==> (al x IN w <=> x IN (Q:B->bool))}` THEN
  CONJ_TAC THENL
   [USE_THEN "fe" (fun fe -> USE_THEN "fin" (fun fin ->
      USE_THEN "qpl" (fun qpl -> ACCEPT_TAC(MATCH_MP
        CURVE_PLACE_RESTRICT_FIBER_FINITE (CONJ fe (CONJ fin qpl))))));
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:D->bool` THEN
    INTRO_TAC "pa req" THEN
    USE_THEN "pleq" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [USE_THEN "covp" (fun cp -> USE_THEN "em" (fun em ->
        USE_THEN "pa" (fun pa -> ACCEPT_TAC(CONJUNCT1(MATCH_MP
          (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES cp)
          (CONJ em pa))))));
      USE_THEN "req" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]]]);;


(* ------------------------------------------------------------------------- *)
(* THE SHIFTED PARAMETER. Let Q be a place of the annulus pe e of the lower  *)
(* covering, c the value at Q of its parameter t1 (pe e), and gz the image   *)
(* under al of t1 (pe e) - c (a function with a simple zero at Q and no      *)
(* other zero on that annulus). On the first chart of the upper covering gz  *)
(* has the residue of the image of the parameter (c has the residue 0), of   *)
(* order the ramification index of the node xs' e over xs (pe e) at that     *)
(* node. On the second chart gz / tg c is (tg q / tg c) / al (t2 (pe e)) - 1 *)
(* with the residue - 1, of order 0 at the node xt' e (q / c is not a unit). *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_MORPHISM_ANNULUS_PARAMETER = prove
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
     ==> !e Q c gz.
           e < m' /\ Q IN adom (pe e) /\
           curve_eval (k,l) h Q (t1 (pe e)) = c /\
           al (ring_sub l (t1 (pe e)) (h c)) = gz
           ==> gz IN ring_carrier l' /\
               ring_inv k (tg c) IN ring_carrier k /\
               ring_mul l' (h' (ring_1 k)) gz IN w1' /\
               ~(r1' (ring_mul l' (h' (ring_1 k)) gz) = ring_0 fb') /\
               curve_ord fb' (xs' e)
                 (r1' (ring_mul l' (h' (ring_1 k)) gz)) =
               &(ramification_index
                  (subring_generated fb (xs (pe e)),
                   subring_generated fb' (xs' e)) ph1
                  {z | z IN xs' e /\
                       (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}) /\
               ring_mul l' (h' (ring_inv k (tg c))) gz IN w2' /\
               ~(r2' (ring_mul l' (h' (ring_inv k (tg c))) gz) =
                 ring_0 fb') /\
               curve_ord fb' (xt' e)
                 (r2' (ring_mul l' (h' (ring_inv k (tg c))) gz)) =
               &0`,
  let lemma = prove
   (`!(r:D ring) a b d x y.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        d IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        ~(y = ring_0 r) /\ ring_mul r y x = ring_mul r b d /\
        ring_mul r a b = ring_1 r
        ==> ring_mul r a (ring_sub r x b) =
            ring_sub r (ring_mul r d (ring_inv r y)) (ring_1 r)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `Q:B->bool`; `c:A`; `gz:D`] THEN
  INTRO_TAC "em qa cdef gdef" THEN
  (* the facts of the two coverings and of the morphism *)
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                  (CONJ c (CONJ cp mo))) in
      LABEL_TAC "fea" (el 2 ths) THEN
      LABEL_TAC "fx1" (MATCH_MP FINITE_IMP_FIELD_EXTENSION (el 10 ths)) THEN
      LABEL_TAC "fx2" (MATCH_MP FINITE_IMP_FIELD_EXTENSION (el 11 ths)) THEN
      LABEL_TAC "pl1" (el 12 ths)))) THEN
  USE_THEN "cov" (fun c ->
    let f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS c)
    and b = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE c)
    and c1 = CONJUNCT1(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS c) in
    LABEL_TAC "fk" (el 0 f) THEN LABEL_TAC "hh" (el 2 f) THEN
    LABEL_TAC "rp1" (el 5 f) THEN LABEL_TAC "rp2" (el 6 f) THEN
    LABEL_TAC "fekb" (el 8 f) THEN LABEL_TAC "vc" (el 13 f) THEN
    LABEL_TAC "abs" (el 5 b) THEN LABEL_TAC "vabv" (el 6 b) THEN
    LABEL_TAC "nd1" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    LABEL_TAC "hf1" (MATCH_MP REGULAR_PROLONGATION_HOM_FACTS (el 5 f)) THEN
    LABEL_TAC "hf2" (MATCH_MP REGULAR_PROLONGATION_HOM_FACTS (el 6 f))) THEN
  USE_THEN "covp" (fun c ->
    let f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS c)
    and cs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS c) in
    LABEL_TAC "flp" (el 1 f) THEN LABEL_TAC "hhp" (el 2 f) THEN
    LABEL_TAC "rp2p" (el 6 f) THEN LABEL_TAC "ffbp" (el 7 f) THEN
    LABEL_TAC "nd1p"
     (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP (el 0 cs)))) THEN
    LABEL_TAC "nd2p"
     (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP (el 1 cs)))) THEN
    LABEL_TAC "hf1p" (MATCH_MP REGULAR_PROLONGATION_HOM_FACTS (el 5 f)) THEN
    LABEL_TAC "hf2p" (MATCH_MP REGULAR_PROLONGATION_HOM_FACTS (el 6 f)) THEN
    USE_THEN "em" (fun em -> LABEL_TAC "ninp" (MATCH_MP
      (last(CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES c))) em)))
  THEN
  USE_THEN "mor" (fun th ->
    let bs = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_BASE th)
    and c1,c2 = CONJ_PAIR(MATCH_MP CURVE_COVER_MORPHISM_CHARTS th)
    and xs = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS th) in
    LABEL_TAC "atg" (el 1 bs) THEN LABEL_TAC "sl" (el 2 bs) THEN
    LABEL_TAC "tgabv" (el 3 bs) THEN
    LABEL_TAC "mint1"
     (CONJUNCT1(REWRITE_RULE[component_chart_morphism] c1)) THEN
    LABEL_TAC "mint2"
     (CONJUNCT1(REWRITE_RULE[component_chart_morphism] c2)) THEN
    USE_THEN "em" (fun em ->
      LABEL_TAC "pem" (MATCH_MP (el 0 xs) em) THEN
      LABEL_TAC "pex" (MATCH_MP (el 2 xs) em))) THEN
  (* the annulus pe e below: its parameters, the value c, its cofactor mm *)
  USE_THEN "cov" (fun c -> USE_THEN "pem" (fun pem ->
    let an = CONJUNCTS(MATCH_MP
               (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI c) pem) in
    let a1 = CONJUNCTS(REWRITE_RULE[curve_annulus_attached] (el 5 an))
    and a2 = CONJUNCTS(REWRITE_RULE[curve_annulus_attached] (el 6 an)) in
    LABEL_TAC "an1" (el 0 an) THEN LABEL_TAC "qz" (el 2 an) THEN
    LABEL_TAC "tt" (el 3 an) THEN
    LABEL_TAC "x1n" (el 0 a1) THEN LABEL_TAC "t1w" (el 1 a1) THEN
    LABEL_TAC "o1l" (el 2 a1) THEN
    LABEL_TAC "t2w" (el 1 a2) THEN LABEL_TAC "o2l" (el 2 a2))) THEN
  USE_THEN "an1" (fun an -> USE_THEN "qa" (fun qa ->
    USE_THEN "cdef" (fun cd ->
      let cs = CONJUNCTS(REWRITE_RULE[cd]
                 (MATCH_MP CURVE_ANNULUS_PLACE (CONJ an qa))) in
      LABEL_TAC "cv" (el 3 cs) THEN LABEL_TAC "ci" (el 4 cs) THEN
      LABEL_TAC "cz" (el 5 cs) THEN
      X_CHOOSE_THEN `mm:A` (CONJUNCTS_THEN2 (LABEL_TAC "mv")
        (CONJUNCTS_THEN2 (LABEL_TAC "mn") (LABEL_TAC "qcm")))
       (REWRITE_RULE[cd] (last(CONJUNCTS(MATCH_MP
          (el 4 (CONJUNCTS(REWRITE_RULE[curve_annulus] an))) qa))))))) THEN
  USE_THEN "vc" (fun vc -> USE_THEN "cv" (fun cv -> USE_THEN "mv" (fun mv ->
    USE_THEN "an1" (fun an ->
      LABEL_TAC "cc" (MATCH_MP vc cv) THEN LABEL_TAC "mc" (MATCH_MP vc mv) THEN
      LABEL_TAC "qc" (MATCH_MP vc
        (el 2 (CONJUNCTS(MATCH_MP CURVE_ANNULUS_IMP an)))))))) THEN
  SUBGOAL_THEN `~(mm:A = ring_0 k)` (LABEL_TAC "mz") THENL
   [DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "qz" MP_TAC THEN
    USE_THEN "qcm" SUBST1_TAC THEN
    USE_THEN "cc" (fun cc -> REWRITE_TAC[MATCH_MP RING_MUL_RZERO cc]);
    ALL_TAC] THEN
  USE_THEN "mn" (fun th -> USE_THEN "mz" (fun mz ->
    LABEL_TAC "mi" (REWRITE_RULE[mz] th))) THEN
  (* their images under the automorphism tg of the constants *)
  USE_THEN "atg" (fun atg ->
    let mono = MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM
                (GEN_REWRITE_RULE I [ring_automorphism] atg) in
    let hom = MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM mono in
    USE_THEN "cc" (fun cc -> USE_THEN "cz" (fun cz ->
      LABEL_TAC "tcc" (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ hom cc))
      THEN LABEL_TAC "tcz" (REWRITE_RULE[cz]
        (MATCH_MP RING_MONOMORPHISM_EQ_0 (CONJ mono cc))))) THEN
    USE_THEN "mc" (fun mc -> USE_THEN "mz" (fun mz ->
      LABEL_TAC "tmc" (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ hom mc))
      THEN LABEL_TAC "tmz" (REWRITE_RULE[mz]
        (MATCH_MP RING_MONOMORPHISM_EQ_0 (CONJ mono mc))))) THEN
    USE_THEN "cc" (fun cc -> USE_THEN "mc" (fun mc ->
      USE_THEN "qcm" (fun qcm ->
        LABEL_TAC "tq" (TRANS (AP_TERM `tg:A->A` qcm)
          (MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL hom) (CONJ cc mc)))))))
  THEN
  USE_THEN "tcc" (LABEL_TAC "tic" o MATCH_MP RING_INV) THEN
  (* tg mm is in v and is not a unit of v *)
  USE_THEN "fk" (fun fk -> USE_THEN "abs" (fun ab ->
    USE_THEN "vabv" (fun va ->
      let cases xc xz =
        CONJUNCTS(MATCH_MP ABSOLUTE_VALUE_VALUATION_UNIT_CASES
          (CONJ fk (CONJ ab (CONJ va (CONJ xc xz))))) in
      USE_THEN "mc" (fun mc -> USE_THEN "mz" (fun mz ->
        USE_THEN "mv" (fun mv -> USE_THEN "mi" (fun mi ->
          USE_THEN "tmc" (fun tmc -> USE_THEN "tmz" (fun tmz ->
            USE_THEN "tgabv" (fun ta ->
              let mlt = EQ_MP (el 0 (cases mc mz)) (CONJ mv mi) in
              let tlt = REWRITE_RULE[GSYM(MATCH_MP ta mc)] mlt in
              let tv = EQ_MP (SYM(el 0 (cases tmc tmz))) tlt in
              LABEL_TAC "tmv" (CONJUNCT1 tv) THEN
              LABEL_TAC "tmi" (CONJUNCT2 tv))))))))))) THEN
  (* the residues of c on the first chart and of tg mm on the second *)
  USE_THEN "rp1" (fun rp -> USE_THEN "fk" (fun fk -> USE_THEN "hh" (fun hh ->
    USE_THEN "cc" (fun cc -> USE_THEN "cv" (fun cv -> USE_THEN "ci" (fun ci ->
      LABEL_TAC "hc1" (MATCH_MP REGULAR_PROLONGATION_NONUNIT_RESIDUE
        (CONJ rp (CONJ fk (CONJ hh (CONJ cc (CONJ cv ci)))))))))))) THEN
  USE_THEN "rp2p" (fun rp -> USE_THEN "fk" (fun fk ->
    USE_THEN "hhp" (fun hh -> USE_THEN "tmc" (fun cc ->
      USE_THEN "tmv" (fun cv -> USE_THEN "tmi" (fun ci ->
        LABEL_TAC "hm2" (MATCH_MP REGULAR_PROLONGATION_NONUNIT_RESIDUE
          (CONJ rp (CONJ fk (CONJ hh (CONJ cc (CONJ cv ci)))))))))))) THEN
  (* the first chart: t1 (pe e) - c lies in w1 with the residue of t1 (pe e) *)
  USE_THEN "hf1" (fun hf -> USE_THEN "t1w" (fun tw -> USE_THEN "hc1" (fun hc ->
    USE_THEN "hf2" (fun hf2 -> USE_THEN "t2w" (fun tw2 ->
      let sb = MATCH_MP (el 7 (CONJUNCTS hf)) (CONJ tw (CONJUNCT1 hc))
      and rc = MATCH_MP (el 3 (CONJUNCTS hf)) tw in
      LABEL_TAC "rt1c" rc THEN
      LABEL_TAC "t1c" (MATCH_MP (el 0 (CONJUNCTS hf)) tw) THEN
      LABEL_TAC "t2c" (MATCH_MP (el 0 (CONJUNCTS hf2)) tw2) THEN
      LABEL_TAC "hcc" (MATCH_MP (el 0 (CONJUNCTS hf)) (CONJUNCT1 hc)) THEN
      LABEL_TAC "fw" (CONJUNCT1 sb) THEN
      LABEL_TAC "rf" (REWRITE_RULE[CONJUNCT2 hc; MATCH_MP RING_SUB_RZERO rc]
                       (CONJUNCT2 sb))))))) THEN
  USE_THEN "mint1" (fun mi -> USE_THEN "fw" (fun fw ->
    USE_THEN "gdef" (fun gd -> USE_THEN "rf" (fun rf ->
      let th = REWRITE_RULE[gd; rf] (MATCH_MP mi fw) in
      LABEL_TAC "gw1" (CONJUNCT1 th) THEN LABEL_TAC "rg1" (CONJUNCT2 th)))))
  THEN
  USE_THEN "hf1p" (fun hf -> USE_THEN "gw1" (fun gw ->
    LABEL_TAC "gc" (MATCH_MP (el 0 (CONJUNCTS hf)) gw))) THEN
  USE_THEN "hhp" (fun hh -> USE_THEN "gc" (fun gc ->
    LABEL_TAC "one" (REWRITE_RULE[GSYM(MATCH_MP RING_HOMOMORPHISM_1 hh)]
      (MATCH_MP RING_MUL_LID gc)))) THEN
  (* the residues of the two parameters are not 0 *)
  SUBGOAL_THEN
   `~((r1:B->C) (t1 ((pe:num->num) e)) = ring_0 fb) /\
    ~((r2:B->C) (t2 (pe e)) = ring_0 fb)`
  (CONJUNCTS_THEN2 (LABEL_TAC "r1z") (LABEL_TAC "r2z")) THENL
   [CONJ_TAC THENL
     [DISCH_THEN(fun rz -> USE_THEN "o1l"
        (MP_TAC o REWRITE_RULE[rz; curve_ord]));
      DISCH_THEN(fun rz -> USE_THEN "o2l"
        (MP_TAC o REWRITE_RULE[rz; curve_ord]))] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  USE_THEN "fx1" (fun fx -> USE_THEN "rt1c" (fun rc ->
    USE_THEN "r1z" (fun rz ->
      LABEL_TAC "p1z" (REWRITE_RULE[rz]
        (MATCH_MP RING_MONOMORPHISM_EQ_0
          (CONJ (MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM fx) rc)))))) THEN
  (* the order of the residue of gz at the node xs' e *)
  SUBGOAL_THEN
   `curve_ord fb' ((xs':num->E->bool) e)
      ((ph1:C->E) ((r1:B->C) (t1 ((pe:num->num) e)))) =
    &(ramification_index
       (subring_generated fb ((xs:num->C->bool) ((pe:num->num) e)),
        subring_generated fb' ((xs':num->E->bool) e)) (ph1:C->E)
       {z | z IN xs' e /\
            (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))})`
  (LABEL_TAC "o1") THENL
   [MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
      `I:C->C`; `ph1:C->E`; `(xs:num->C->bool) ((pe:num->num) e)`;
      `(xs':num->E->bool) e`; `(r1:B->C) (t1 ((pe:num->num) e))`]
     CURVE_ORD_RESTRICT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "fekb" ACCEPT_TAC;
        USE_THEN "fx1" ACCEPT_TAC;
        USE_THEN "nd1" (fun nd -> USE_THEN "x1n" (fun xn ->
          ACCEPT_TAC(MATCH_MP nd xn)));
        USE_THEN "pl1" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "nd1p" (fun nd -> USE_THEN "ninp" (fun nn ->
          ACCEPT_TAC(MATCH_MP nd (CONJUNCT1 nn))));
        USE_THEN "pex" (fun th ->
          REWRITE_TAC[CONJUNCT1 th; IN_ELIM_THM]) THEN
        SIMP_TAC[];
        USE_THEN "rt1c" ACCEPT_TAC];
      USE_THEN "o1l" (fun th -> REWRITE_TAC[th; INT_MUL_RID])];
    ALL_TAC] THEN
  USE_THEN "one" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "rg1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "gc" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "tic" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "gw1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "p1z" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "o1" (fun th -> REWRITE_TAC[th]) THEN
  (* the second chart: al (t2 (pe e)) is a unit of w2' *)
  USE_THEN "mint2" (fun mi -> USE_THEN "t2w" (fun tw ->
    let th = MATCH_MP mi tw in
    LABEL_TAC "f2w" (CONJUNCT1 th) THEN LABEL_TAC "rf2" (CONJUNCT2 th))) THEN
  USE_THEN "fx2" (fun fx -> USE_THEN "hf2" (fun hf -> USE_THEN "t2w" (fun tw ->
    USE_THEN "r2z" (fun rz -> USE_THEN "rf2" (fun rf ->
      LABEL_TAC "p2z" (REWRITE_RULE[rz; GSYM rf]
        (MATCH_MP RING_MONOMORPHISM_EQ_0
          (CONJ (MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM fx)
                (MATCH_MP (el 3 (CONJUNCTS hf)) tw))))))))) THEN
  USE_THEN "rp2p" (fun rp -> USE_THEN "f2w" (fun fw ->
   USE_THEN "p2z" (fun pz ->
    let ker = el 4 (CONJUNCTS(REWRITE_RULE[regular_prolongation] rp)) in
    let th = REWRITE_RULE[pz; DE_MORGAN_THM] (MATCH_MP ker fw) in
    LABEL_TAC "f2z" (CONJUNCT1 th) THEN LABEL_TAC "if2w" (CONJUNCT2 th))))
  THEN
  USE_THEN "hf1p" (fun hf1 -> USE_THEN "hf2p" (fun hf2 ->
    USE_THEN "mint1" (fun mi -> USE_THEN "t1w" (fun tw ->
      USE_THEN "f2w" (fun fw -> USE_THEN "fea" (fun fea ->
        LABEL_TAC "f1c" (MATCH_MP (el 0 (CONJUNCTS hf1))
          (CONJUNCT1(MATCH_MP mi tw))) THEN
        LABEL_TAC "f2c" (MATCH_MP (el 0 (CONJUNCTS hf2)) fw) THEN
        LABEL_TAC "ah" (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
          (MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM fea)))))))) THEN
  (* al t2 * al t1 = h' (tg c) * h' (tg mm) *)
  SUBGOAL_THEN
   `ring_mul l' ((al:B->D) (t2 ((pe:num->num) e))) (al (t1 (pe e))) =
    ring_mul l' ((h':A->D) ((tg:A->A) c)) (h' (tg mm))`
  (LABEL_TAC "prod") THENL
   [USE_THEN "ah" (fun ah -> USE_THEN "t2c" (fun a -> USE_THEN "t1c" (fun b ->
      REWRITE_TAC[GSYM(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL ah)
                    (CONJ a b))]))) THEN
    USE_THEN "tt" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sl" (fun sl -> USE_THEN "qc" (fun qc ->
      REWRITE_TAC[MATCH_MP sl qc])) THEN
    USE_THEN "tq" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "hhp" (fun hh -> USE_THEN "tcc" (fun a -> USE_THEN "tmc" (fun b ->
      REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL hh) (CONJ a b)])));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l' ((h':A->D) (ring_inv k ((tg:A->A) c))) (h' (tg c)) =
    ring_1 l'`
  (LABEL_TAC "ab") THENL
   [USE_THEN "hhp" (fun hh -> USE_THEN "tic" (fun a -> USE_THEN "tcc" (fun b ->
      REWRITE_TAC[GSYM(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL hh)
                    (CONJ a b))]))) THEN
    USE_THEN "fk" (fun fk -> USE_THEN "tcc" (fun b -> USE_THEN "tcz" (fun z ->
      REWRITE_TAC[MATCH_MP FIELD_MUL_LINV (CONJ fk (CONJ b z))]))) THEN
    USE_THEN "hhp" (fun hh -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 hh]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(gz:D) = ring_sub l' ((al:B->D) (t1 ((pe:num->num) e)))
                        ((h':A->D) ((tg:A->A) c))`
  (LABEL_TAC "gsub") THENL
   [USE_THEN "gdef" (SUBST1_TAC o SYM) THEN
    USE_THEN "ah" (fun ah -> USE_THEN "t1c" (fun a -> USE_THEN "hcc" (fun b ->
      REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB ah) (CONJ a b)])))
    THEN
    USE_THEN "sl" (fun sl -> USE_THEN "cc" (fun cc ->
      REWRITE_TAC[MATCH_MP sl cc]));
    ALL_TAC] THEN
  (* gz / tg c = (tg mm / al t2) - 1, by the field lemma *)
  USE_THEN "hhp" (fun hh -> USE_THEN "tic" (fun a -> USE_THEN "tcc" (fun b ->
    USE_THEN "tmc" (fun d ->
      LABEL_TAC "ac" (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ hh a)) THEN
      LABEL_TAC "bc" (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ hh b)) THEN
      LABEL_TAC "dc" (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ hh d))))))
  THEN
  USE_THEN "flp" (fun fl -> USE_THEN "ac" (fun a -> USE_THEN "bc" (fun b ->
    USE_THEN "dc" (fun d -> USE_THEN "f1c" (fun x -> USE_THEN "f2c" (fun y ->
      USE_THEN "f2z" (fun yz -> USE_THEN "prod" (fun pr ->
        USE_THEN "ab" (fun ab -> USE_THEN "gsub" (fun gs ->
          LABEL_TAC "key" (REWRITE_RULE[GSYM gs] (MATCH_MP lemma
            (CONJ fl (CONJ a (CONJ b (CONJ d (CONJ x (CONJ y
              (CONJ yz (CONJ pr ab)))))))))))))))))))) THEN
  (* its residue is - 1 *)
  USE_THEN "hf2p" (fun hf -> USE_THEN "hm2" (fun hm ->
   USE_THEN "if2w" (fun iw ->
    let cs = CONJUNCTS hf in
    let ml = MATCH_MP (el 8 cs) (CONJ (CONJUNCT1 hm) iw) in
    let rz = REWRITE_RULE
              [CONJUNCT2 hm; MATCH_MP RING_MUL_LZERO (MATCH_MP (el 3 cs) iw)]
              (CONJUNCT2 ml) in
    let sb = MATCH_MP (el 7 cs) (CONJ (CONJUNCT1 ml) (el 2 cs)) in
    LABEL_TAC "xw2" (CONJUNCT1 sb) THEN
    LABEL_TAC "rx2" (REWRITE_RULE
      [rz; el 5 cs; MATCH_MP RING_SUB_LZERO (ISPEC `fb':E ring` RING_1)]
      (CONJUNCT2 sb))))) THEN
  USE_THEN "key" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "rx2" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "xw2" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ffbp" (fun ff -> REWRITE_TAC
   [MATCH_MP RING_NEG_EQ_0 (ISPEC `fb':E ring` RING_1);
    MATCH_MP FIELD_NONTRIVIAL ff]) THEN
  USE_THEN "nd2p" (fun nd -> USE_THEN "ninp" (fun nn ->
    let pl = MATCH_MP nd (CONJUNCT2 nn) in
    REWRITE_TAC[MATCH_MP CURVE_ORD_NEG (CONJ pl (ISPEC `fb':E ring` RING_1));
                MATCH_MP CURVE_ORD_1 pl])));;


(* ------------------------------------------------------------------------- *)
(* THE LOCAL LAW OF AN ANNULUS. For a place Q of the annulus pe e of the     *)
(* lower covering the ramification indices of the places of the annulus e of *)
(* the upper covering over Q add up to the ramification index of the node    *)
(* xs' e over the node xs (pe e): the two end sums of the upper annulus for  *)
(* the shifted parameter, whose zeros on that annulus are the places over Q, *)
(* each of the order of its ramification index.                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_MORPHISM_ANNULUS_FIBRE = prove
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
     ==> !e Q. e < m' /\ Q IN adom (pe e)
               ==> nsum {P | P IN adom' e /\
                             {x | x IN ring_carrier l /\ al x IN P} = Q}
             (\P. ramification_index
                   (subring_generated l Q,subring_generated l' P) al
                   {y | y IN P /\ (y = ring_0 l' \/ ~(ring_inv l' y IN P))}) =
                   ramification_index
                    (subring_generated fb (xs (pe e)),
                     subring_generated fb' (xs' e)) ph1
                    {z | z IN xs' e /\
                         (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}`,
  let isum_lemma = prove
   (`!(f:(D->bool)->num) s.
        FINITE s ==> isum s (\x. &(f x)) = &(nsum s f)`,
    GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[ISUM_CLAUSES; NSUM_CLAUSES; INT_OF_NUM_ADD]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `Q:B->bool`] THEN INTRO_TAC "em qa" THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                  (CONJ c (CONJ cp mo))) in
      LABEL_TAC "fe" (el 0 ths) THEN LABEL_TAC "fea" (el 2 ths) THEN
      LABEL_TAC "pleq" (el 4 ths) THEN
      USE_THEN "em" (fun em -> USE_THEN "qa" (fun qa ->
        LABEL_TAC "fin" (MATCH_MP
          (MATCH_MP CURVE_COVER_MORPHISM_ANNULUS_FIBRE_FINITE
            (CONJ c (CONJ cp mo))) (CONJ em qa)) THEN
        LABEL_TAC "par" (MATCH_MP
          (MATCH_MP CURVE_COVER_MORPHISM_ANNULUS_PARAMETER
            (CONJ c (CONJ cp mo)))
          (CONJ em (CONJ qa (CONJ
            (REFL `curve_eval (k,l) (h:A->B) Q (t1 ((pe:num->num) e))`)
            (REFL `(al:B->D) (ring_sub l (t1 ((pe:num->num) e))
                     ((h:A->B) (curve_eval (k,l) h Q (t1 (pe e)))))`))))))))))
  THEN
  USE_THEN "mor" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS th) in
    USE_THEN "em" (fun em ->
      LABEL_TAC "pem" (MATCH_MP (el 0 ths) em) THEN
      LABEL_TAC "pea" (REWRITE_RULE[em] (SPEC `e:num` (el 1 ths))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "pem" (fun pem -> USE_THEN "qa" (fun qa ->
    USE_THEN "fe" (fun fe ->
      let an = el 0 (CONJUNCTS(MATCH_MP
                 (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI c) pem)) in
      let ps = CONJUNCTS(MATCH_MP CURVE_ANNULUS_PARAM_SUB_EVAL
                 (CONJ fe (CONJ an qa))) in
      LABEL_TAC "fc" (el 0 ps) THEN LABEL_TAC "fo" (el 2 ps) THEN
      LABEL_TAC "foth" (el 3 ps) THEN
      LABEL_TAC "apl"
       (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES c))))) THEN
  USE_THEN "covp" (fun cp -> USE_THEN "em" (fun em ->
    LABEL_TAC "aplp" (REWRITE_RULE[em] (SPEC `e:num`
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES cp))))) THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) Q (t1 ((pe:num->num) e))` THEN
  ABBREV_TAC
   `gz = (al:B->D) (ring_sub l (t1 ((pe:num->num) e)) ((h:A->B) c))` THEN
  FIRST_ASSUM(LABEL_TAC "gdef" o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `gz:D`)) THEN
  (* the order of gz at a place of the upper annulus *)
  SUBGOAL_THEN
   `!P. P IN (adom':num->(D->bool)->bool) e
        ==> curve_ord l' P (gz:D) =
            &(ramification_index
               (subring_generated l
                  {x | x IN ring_carrier l /\ (al:B->D) x IN P},
                subring_generated l' P) al
               {y | y IN P /\ (y = ring_0 l' \/ ~(ring_inv l' y IN P))}) *
            curve_ord l {x | x IN ring_carrier l /\ al x IN P}
              (ring_sub l (t1 ((pe:num->num) e)) ((h:A->B) c))`
  (LABEL_TAC "ordp") THENL
   [X_GEN_TAC `P:D->bool` THEN DISCH_THEN(LABEL_TAC "pa") THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`;
      `{x | x IN ring_carrier l /\ (al:B->D) x IN P}`; `P:D->bool`;
      `ring_sub l (t1 ((pe:num->num) e)) ((h:A->B) c)`]
     CURVE_ORD_RESTRICT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "fe" ACCEPT_TAC;
        USE_THEN "fea" ACCEPT_TAC;
        USE_THEN "apl" (fun apl -> USE_THEN "pem" (fun pem ->
          USE_THEN "pea" (fun pea -> USE_THEN "pa" (fun pa ->
            ACCEPT_TAC(CONJUNCT1(MATCH_MP apl
              (CONJ pem (MATCH_MP pea pa))))))));
        USE_THEN "pleq" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "aplp" (fun ap -> USE_THEN "pa" (fun pa ->
          ACCEPT_TAC(CONJUNCT1(MATCH_MP ap pa))));
        REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
        USE_THEN "fc" ACCEPT_TAC];
      DISCH_THEN(fun th -> USE_THEN "gdef" (fun gd ->
        ACCEPT_TAC(REWRITE_RULE[gd] th)))];
    ALL_TAC] THEN
  (* the two end sums of the upper annulus, with the places over Q *)
  USE_THEN "covp" (MP_TAC o SPECL
   [`e:num`; `gz:D`; `ring_1 k:A`; `ring_inv k ((tg:A->A) c)`;
    `{P | P IN (adom':num->(D->bool)->bool) e /\
          {x | x IN ring_carrier l /\ (al:B->D) x IN P} = (Q:B->bool)}`] o
   MATCH_MP CURVE_TWO_COMPONENT_COVERING_TWO_END_SUMS) THEN
  USE_THEN "par" (fun par ->
    let ps = CONJUNCTS par in
    ANTS_TAC THENL
     [REWRITE_TAC[el 0 ps; el 1 ps; el 2 ps; el 3 ps; el 5 ps; el 6 ps;
                  RING_1] THEN
      USE_THEN "em" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `P:D->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      INTRO_TAC "pa nq" THEN
      USE_THEN "ordp" (fun th -> USE_THEN "pa" (fun pa ->
        REWRITE_TAC[MATCH_MP th pa])) THEN
      USE_THEN "foth" (fun fo -> USE_THEN "pea" (fun pea ->
        USE_THEN "pa" (fun pa -> USE_THEN "nq" (fun nq ->
          REWRITE_TAC[CONJUNCT2(MATCH_MP fo
                       (CONJ (MATCH_MP pea pa) (REWRITE_RULE[pa] nq)));
                      INT_MUL_RZERO]))));
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[el 4 ps; el 7 ps; INT_ADD_RID]]) THEN
  (* the sum of the orders is the sum of the ramification indices *)
  SUBGOAL_THEN
   `isum {P | P IN (adom':num->(D->bool)->bool) e /\
              {x | x IN ring_carrier l /\ (al:B->D) x IN P} = (Q:B->bool)}
         (\P. curve_ord l' P (gz:D)) =
    &(nsum {P | P IN adom' e /\
                {x | x IN ring_carrier l /\ al x IN P} = Q}
           (\P. ramification_index
                 (subring_generated l Q,subring_generated l' P) al
                 {y | y IN P /\ (y = ring_0 l' \/ ~(ring_inv l' y IN P))}))`
  SUBST1_TAC THENL
   [USE_THEN "fin" (fun fin ->
      REWRITE_TAC[GSYM(MATCH_MP isum_lemma fin)]) THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `P:D->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN INTRO_TAC "pa req" THEN
    USE_THEN "ordp" (fun th -> USE_THEN "pa" (fun pa ->
      USE_THEN "req" (fun req -> USE_THEN "fo" (fun fo ->
        REWRITE_TAC[REWRITE_RULE[req; fo; INT_MUL_RID] (MATCH_MP th pa)]))));
    REWRITE_TAC[INT_OF_NUM_EQ]]);;


(* ------------------------------------------------------------------------- *)
(* THE LOGARITHMIC SUM OF A PULL BACK. For a divisor d of the lower field    *)
(* the sum over the places P of the pull back of d on the annulus e of the   *)
(* upper covering of the coefficient at P times the logarithm of the         *)
(* absolute value of the parameter t1' e at P is the same sum for d on the   *)
(* annulus pe e: the places over Q carry d(Q) times their ramification       *)
(* indices, these add up to n (the local law), and the depth at P is 1 / n   *)
(* of the depth at Q.                                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_PULLBACK_ANNULUS_SUM = prove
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
     ==> !d e. d IN group_carrier
                     (free_abelian_group {P | curve_place (k,l) h P}) /\
               e < m'
               ==> sum {P | P IN frag_support
                                  (curve_divisor_pullback (k,l,l') h al d) /\
                            P IN adom' e}
                       (\P. real_of_int
                             (dest_frag
                               (curve_divisor_pullback (k,l,l') h al d) P) *
                            log(abv(curve_eval (k,l') h' P (t1' e)))) =
                   sum {Q | Q IN frag_support d /\ Q IN adom (pe e)}
                       (\Q. real_of_int(dest_frag d Q) *
                            log(abv(curve_eval (k,l) h Q (t1 (pe e)))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  MAP_EVERY X_GEN_TAC [`d:(B->bool)frag`; `e:num`] THEN INTRO_TAC "dc em" THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo -> USE_THEN "em" (fun em ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                  (CONJ c (CONJ cp mo))) in
      LABEL_TAC "fe" (el 0 ths) THEN LABEL_TAC "fin" (el 1 ths) THEN
      LABEL_TAC "pleq" (el 4 ths) THEN
      LABEL_TAC "lde" (REWRITE_RULE[em] (SPEC `e:num`
        (MATCH_MP CURVE_COVER_MORPHISM_LOG_DEPTH (CONJ c (CONJ cp mo))))) THEN
      LABEL_TAC "alfe" (REWRITE_RULE[em] (SPEC `e:num`
        (MATCH_MP CURVE_COVER_MORPHISM_ANNULUS_FIBRE
          (CONJ c (CONJ cp mo))))) THEN
      LABEL_TAC "fine" (REWRITE_RULE[em] (SPEC `e:num`
        (MATCH_MP CURVE_COVER_MORPHISM_ANNULUS_FIBRE_FINITE
          (CONJ c (CONJ cp mo))))) THEN
      LABEL_TAC "nze" (MATCH_MP
        (MATCH_MP CURVE_COVER_MORPHISM_NODE_INDEX_NONZERO
          (CONJ c (CONJ cp mo))) em) THEN
      LABEL_TAC "aplp" (REWRITE_RULE[em] (SPEC `e:num`
        (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES cp))))))) THEN
  USE_THEN "mor" (fun th -> USE_THEN "em" (fun em ->
    LABEL_TAC "pea" (REWRITE_RULE[em] (SPEC `e:num`
      (el 1 (CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS th))))))) THEN
  ABBREV_TAC
   `n = ramification_index
         (subring_generated fb ((xs:num->C->bool) ((pe:num->num) e)),
          subring_generated fb' ((xs':num->E->bool) e)) (ph1:C->E)
         {z | z IN xs' e /\
              (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}` THEN
  USE_THEN "fe" (fun fe -> USE_THEN "fin" (fun fin ->
    let pb = SPEC `d:(B->bool)frag`
              (MATCH_MP CURVE_DIVISOR_PULLBACK (CONJ fe fin))
    and pbs = SPEC `d:(B->bool)frag`
               (MATCH_MP CURVE_DIVISOR_PULLBACK_SUPPORT (CONJ fe fin)) in
    LABEL_TAC "pbs" (REWRITE_RULE[SUBSET; IN_ELIM_THM] pbs) THEN
    LABEL_TAC "pbv" (CONJUNCT2 pb))) THEN
  (* group the places of the pull back on the upper annulus by restriction *)
  MP_TAC(ISPECL
   [`\P:D->bool. {x | x IN ring_carrier l /\ (al:B->D) x IN P}`;
    `\P:D->bool.
        real_of_int
         (dest_frag (curve_divisor_pullback (k,l,l') (h:A->B) (al:B->D) d)
                    P) *
        log(abv(curve_eval (k,l') (h':A->D) P (t1' (e:num))))`;
    `{P | P IN frag_support
               (curve_divisor_pullback (k,l,l') (h:A->B) (al:B->D) d) /\
          P IN (adom':num->(D->bool)->bool) e}`;
    `{Q | Q IN frag_support (d:(B->bool)frag) /\
          Q IN (adom:num->(B->bool)->bool) ((pe:num->num) e)}`]
   SUM_GROUP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN REWRITE_TAC[FINITE_FRAG_SUPPORT];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `P:D->bool` THEN INTRO_TAC "ps pa" THEN CONJ_TAC THENL
       [USE_THEN "pbs" (fun th -> USE_THEN "ps" (fun ps ->
          ACCEPT_TAC(CONJUNCT2(MATCH_MP th ps))));
        USE_THEN "pea" (fun th -> USE_THEN "pa" (fun pa ->
          ACCEPT_TAC(MATCH_MP th pa)))]];
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th])] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `Q:B->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN INTRO_TAC "qs qa" THEN
  USE_THEN "alfe" (fun th -> USE_THEN "qa" (fun qa ->
    LABEL_TAC "cnt" (MATCH_MP th qa))) THEN
  USE_THEN "fine" (fun th -> USE_THEN "qa" (fun qa ->
    LABEL_TAC "fq" (MATCH_MP th qa))) THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
   `sum {P | P IN (adom':num->(D->bool)->bool) e /\
             {x | x IN ring_carrier l /\ (al:B->D) x IN P} = (Q:B->bool)}
        (\P. (real_of_int(dest_frag (d:(B->bool)frag) Q) *
              log(abv(curve_eval (k,l) (h:A->B) Q (t1 ((pe:num->num) e)))) /
              &n) *
             &(ramification_index
                (subring_generated l Q,subring_generated l' P) (al:B->D)
                {y | y IN P /\ (y = ring_0 l' \/ ~(ring_inv l' y IN P))}))`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
     `sum {P | P IN (adom':num->(D->bool)->bool) e /\
               {x | x IN ring_carrier l /\ (al:B->D) x IN P} = (Q:B->bool)}
          (\P:D->bool.
              real_of_int
               (dest_frag
                 (curve_divisor_pullback (k,l,l') (h:A->B) (al:B->D) d) P) *
              log(abv(curve_eval (k,l') (h':A->D) P (t1' (e:num)))))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `P:D->bool` THEN REWRITE_TAC[IN_ELIM_THM; frag_support] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 (LABEL_TAC "pa") (LABEL_TAC "req"))
       (LABEL_TAC "ns")) THEN
      USE_THEN "ns" (fun ns -> USE_THEN "pa" (fun pa ->
        USE_THEN "req" (fun req -> REWRITE_TAC
         [REWRITE_RULE[pa; req] ns; int_of_num_th; REAL_MUL_LZERO])));
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `P:D->bool` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN INTRO_TAC "pa req" THEN
      USE_THEN "pbv" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "pleq" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "aplp" (fun ap -> USE_THEN "pa" (fun pa ->
        REWRITE_TAC[CONJUNCT1(MATCH_MP ap pa)])) THEN
      USE_THEN "req" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "lde" (fun ld -> USE_THEN "pa" (fun pa ->
        USE_THEN "req" (fun req ->
          REWRITE_TAC[REWRITE_RULE[req] (CONJUNCT2(MATCH_MP ld pa))]))) THEN
      REWRITE_TAC[int_mul_th; int_of_num_th] THEN
      USE_THEN "nze" (fun nz ->
        MP_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_EQ] nz)) THEN
      CONV_TAC(ALPHA_CANON_CONV 0) THEN CONV_TAC REAL_FIELD];
    REWRITE_TAC[SUM_LMUL] THEN
    USE_THEN "fq" (fun fq ->
      REWRITE_TAC[GSYM(MATCH_MP REAL_OF_NUM_SUM fq)]) THEN
    USE_THEN "cnt" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "nze" (fun nz ->
      MP_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_EQ] nz)) THEN
    CONV_TAC(ALPHA_CANON_CONV 0) THEN CONV_TAC REAL_FIELD]);;


(* ------------------------------------------------------------------------- *)
(* THE LOGARITHMIC SUM OF A PUSH FORWARD. For a divisor d of the upper field *)
(* the logarithmic sum of its push forward on the annulus e of the lower     *)
(* covering is the sum, over the crossings e' of the upper covering that pf  *)
(* maps to e, of the ramification index of the node xs' e' times the         *)
(* logarithmic sum of d on the annulus e' (a place of the upper field whose  *)
(* restriction lies on the annulus e lies on exactly one such annulus; the   *)
(* residue degrees are 1). By induction on the divisor.                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_PUSHFORWARD_ANNULUS_SUM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ps1 ps2 pf be tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ps1,ps2,pf) (be,tg)
     ==> !d e. d IN group_carrier
                     (free_abelian_group {P | curve_place (k,l') h' P}) /\
               e < m
               ==> sum {Q | Q IN frag_support
                                  (curve_divisor_pushforward (l,l') be d) /\
                            Q IN adom e}
                       (\Q. real_of_int
                             (dest_frag
                               (curve_divisor_pushforward (l,l') be d) Q) *
                            log(abv(curve_eval (k,l) h Q (t1 e)))) =
                   sum {e' | e' < m' /\ pf e' = e}
                       (\e'. &(ramification_index
                                (subring_generated fb (xs (pf e')),
                                 subring_generated fb' (xs' e')) ps1
                                {z | z IN xs' e' /\
                                     (z = ring_0 fb' \/
                                      ~(ring_inv fb' z IN xs' e'))}) *
                             sum {P | P IN frag_support d /\ P IN adom' e'}
                                 (\P. real_of_int(dest_frag d P) *
                                      log(abv(curve_eval (k,l') h' P
                                                (t1' e')))))`,
  let psub = prove
   (`!(l:B ring) (l':D ring) (j:B->D) c1 c2.
        curve_divisor_pushforward (l,l') j (frag_sub c1 c2) =
        frag_sub (curve_divisor_pushforward (l,l') j c1)
                 (curve_divisor_pushforward (l,l') j c2)`,
    REWRITE_TAC[curve_divisor_pushforward; FRAG_EXTEND_SUB])
  and pzero = prove
   (`!(l:B ring) (l':D ring) (j:B->D).
        curve_divisor_pushforward (l,l') j frag_0 = frag_0`,
    REWRITE_TAC[curve_divisor_pushforward; FRAG_EXTEND_0])
  and fin_idx = prove
   (`!(pf:num->num) m' e. FINITE {e' | e' < m' /\ pf e' = e}`,
    REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{e':num | e' < m'}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[])
  and lemma_sum1 = prove
   (`!(f:num->real) s a.
        a IN s /\ (!x. x IN s /\ ~(x = a) ==> f x = &0)
        ==> sum s f = f a`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:num->real`; `{a:num}`; `s:num->bool`] SUM_SUPERSET) THEN
    ASM_SIMP_TAC[SUM_SING; SING_SUBSET; IN_SING]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                  (CONJ c (CONJ cp mo)))
      and b = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE c)
      and xs = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS mo) in
      LABEL_TAC "sing" (REWRITE_RULE
        [el 1 b; el 0 ths;
         MATCH_MP FIELD_EXTENSION_TRANS (CONJ (el 0 ths) (el 2 ths));
         el 2 b; el 3 ths; el 1 ths]
        (ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `be:B->D`]
          CURVE_DIVISOR_PUSHFORWARD_SINGLE_ALGCLOSED)) THEN
      LABEL_TAC "pleq" (el 4 ths) THEN
      LABEL_TAC "pfm" (el 0 xs) THEN LABEL_TAC "pfa" (el 1 xs) THEN
      LABEL_TAC "ld" (MATCH_MP CURVE_COVER_MORPHISM_LOG_DEPTH
        (CONJ c (CONJ cp mo))) THEN
      LABEL_TAC "doms" (MATCH_MP CURVE_COVER_MORPHISM_DOMAINS
        (CONJ c (CONJ cp mo))) THEN
      LABEL_TAC "plsp" (MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES cp) THEN
      LABEL_TAC "auq" (MATCH_MP CURVE_COVER_ANNULUS_UNIQUE c)))) THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[pzero; FRAG_WEIGHT_0; REAL_MUL_RZERO; SUM_0];
    ALL_TAC;
    MAP_EVERY X_GEN_TAC [`c1:(D->bool)frag`; `c2:(D->bool)frag`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h1") (LABEL_TAC "h2")) THEN
    X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "em") THEN
    REWRITE_TAC[psub; FRAG_WEIGHT_SUB; REAL_SUB_LDISTRIB] THEN
    REWRITE_TAC[MATCH_MP SUM_SUB (SPEC_ALL fin_idx)] THEN
    USE_THEN "h1" (fun th -> USE_THEN "em" (fun em ->
      REWRITE_TAC[MATCH_MP th em])) THEN
    USE_THEN "h2" (fun th -> USE_THEN "em" (fun em ->
      REWRITE_TAC[MATCH_MP th em]))] THEN
  (* a single place P of the upper field *)
  X_GEN_TAC `P:D->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "pl") THEN
  X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "em") THEN
  USE_THEN "sing" (fun sg -> USE_THEN "pleq" (fun pleq ->
    USE_THEN "pl" (fun pl ->
      REWRITE_TAC[MATCH_MP sg (EQ_MP (SYM(AP_THM pleq `P:D->bool`)) pl)])))
  THEN REWRITE_TAC[FRAG_WEIGHT_OF] THEN
  USE_THEN "doms" (fun dm -> USE_THEN "pl" (fun pl ->
    let ds = CONJUNCTS(MATCH_MP dm pl) in
    LABEL_TAC "deq" (MK_DISJ (el 1 ds) (el 2 ds)))) THEN
  USE_THEN "plsp" (fun pls -> USE_THEN "pl" (fun pl ->
    MP_TAC(MATCH_MP
     (TAUT `a /\ b' /\ n \/ b /\ a' /\ n \/ a'' /\ b'' /\ x
            ==> (a \/ b) /\ n \/ x`)
     (MATCH_MP pls pl)))) THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "inch") (LABEL_TAC "nann"))
   (X_CHOOSE_THEN `e0:num` (CONJUNCTS_THEN2 (LABEL_TAC "e0m")
     (CONJUNCTS_THEN2 (LABEL_TAC "pa0") (LABEL_TAC "uniq"))))) THENL
   [(* P on a chart domain: both sides are 0 *)
    USE_THEN "auq" (fun au -> USE_THEN "em" (fun em ->
      USE_THEN "deq" (fun deq -> USE_THEN "inch" (fun inch ->
        REWRITE_TAC[MATCH_MP (CONJUNCT2 au)
                     (CONJ em (EQ_MP (SYM deq) inch))])))) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_EQ_0 THEN
    X_GEN_TAC `e':num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> USE_THEN "nann" (fun na ->
      REWRITE_TAC[MATCH_MP na (CONJUNCT1 th); REAL_MUL_RZERO]));
    ALL_TAC] THEN
  (* P on the annulus e0 of the upper covering, and on no other *)
  USE_THEN "pfm" (fun th -> USE_THEN "e0m" (fun em ->
    LABEL_TAC "pfm0" (MATCH_MP th em))) THEN
  USE_THEN "pfa" (fun th -> USE_THEN "e0m" (fun em -> USE_THEN "pa0" (fun pa ->
    LABEL_TAC "ra" (MATCH_MP th (CONJ em pa))))) THEN
  USE_THEN "ld" (fun th -> USE_THEN "e0m" (fun em -> USE_THEN "pa0" (fun pa ->
    LABEL_TAC "ld0" (CONJUNCT2(MATCH_MP th (CONJ em pa)))))) THEN
  ASM_CASES_TAC `(pf:num->num) e0 = e` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    USE_THEN "ra" (fun th -> REWRITE_TAC[th]) THEN
    W(fun (asl,w) ->
      let sm = rand w in
      MP_TAC(ISPECL [rand sm; rand(rator sm); `e0:num`] lemma_sum1)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "e0m" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `e':num` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ei") (LABEL_TAC "ne")) THEN
      USE_THEN "uniq" (fun u -> USE_THEN "ei" (fun ei ->
        USE_THEN "ne" (fun ne -> REWRITE_TAC
         [REWRITE_RULE[CONJUNCT1 ei; ne] (SPEC `e':num` u);
          REAL_MUL_RZERO])));
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "pa0" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ld0" ACCEPT_TAC];
    SUBGOAL_THEN
     `~({x | x IN ring_carrier l /\ (be:B->D) x IN P} IN
        (adom:num->(B->bool)->bool) e)`
    (fun th -> REWRITE_TAC[th]) THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((pf:num->num) e0 = e)` THEN
      REWRITE_TAC[] THEN
      USE_THEN "auq" (fun au -> MATCH_MP_TAC(CONJUNCT1 au)) THEN
      EXISTS_TAC `{x | x IN ring_carrier l /\ (be:B->D) x IN P}` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_EQ_0 THEN
    X_GEN_TAC `e':num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")) THEN
    SUBGOAL_THEN `~((P:D->bool) IN adom' (e':num))`
    (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
    DISCH_TAC THEN UNDISCH_TAC `~((pf:num->num) e0 = e)` THEN
    REWRITE_TAC[] THEN
    USE_THEN "uniq" (fun u -> USE_THEN "e1" (fun e1 ->
      FIRST_ASSUM(fun pa ->
        SUBST1_TAC(SYM(MATCH_MP u (CONJ e1 pa)))))) THEN
    USE_THEN "e2" ACCEPT_TAC]);;


(* ========================================================================= *)
(* THE ANNULI UNDER A CORRESPONDENCE.                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The logarithmic sum of the image of a divisor d under the correspondence  *)
(* (pull back along al, push forward along be) on the annulus e: the sum,    *)
(* over the crossings e' of the upper covering that pf maps to e, of the     *)
(* ramification index of the node xs' e' along ps1 times the logarithmic sum *)
(* of d on the annulus pe e'.                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CORRESPONDENCE_ANNULUS_SUM = prove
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
     ==> !d e. d IN group_carrier
                     (free_abelian_group {P | curve_place (k,l) h P}) /\
               e < m
               ==> sum {Q | Q IN frag_support
                                (curve_divisor_pushforward (l,l') be
                                  (curve_divisor_pullback (k,l,l') h al d)) /\
                            Q IN adom e}
                       (\Q. real_of_int
                             (dest_frag
                               (curve_divisor_pushforward (l,l') be
                                 (curve_divisor_pullback (k,l,l') h al d)) Q) *
                            log(abv(curve_eval (k,l) h Q (t1 e)))) =
                   sum {e' | e' < m' /\ pf e' = e}
                       (\e'. &(ramification_index
                                (subring_generated fb (xs (pf e')),
                                 subring_generated fb' (xs' e')) ps1
                                {z | z IN xs' e' /\
                                     (z = ring_0 fb' \/
                                      ~(ring_inv fb' z IN xs' e'))}) *
                             sum {Q | Q IN frag_support d /\
                                      Q IN adom (pe e')}
                                 (\Q. real_of_int(dest_frag d Q) *
                                      log(abv(curve_eval (k,l) h Q
                                                (t1 (pe e'))))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp corr" THEN
  USE_THEN "corr" (fun th ->
    let ms = MATCH_MP CURVE_COVER_CORRESPONDENCE_MORPHISMS th in
    LABEL_TAC "mora" (CONJUNCT1 ms) THEN LABEL_TAC "morb" (CONJUNCT2 ms)) THEN
  MAP_EVERY X_GEN_TAC [`d:(B->bool)frag`; `e:num`] THEN INTRO_TAC "dc em" THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mora" (fun ma -> USE_THEN "morb" (fun mb ->
      USE_THEN "dc" (fun dc -> USE_THEN "em" (fun em ->
        let fs = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                   (CONJ c (CONJ cp ma))) in
        let pbd = REWRITE_RULE[el 4 fs]
                   (CONJUNCT1(SPEC `d:(B->bool)frag`
                     (MATCH_MP CURVE_DIVISOR_PULLBACK
                       (CONJ (el 0 fs) (el 1 fs))))) in
        REWRITE_TAC[MATCH_MP
          (MATCH_MP CURVE_COVER_PUSHFORWARD_ANNULUS_SUM (CONJ c (CONJ cp mb)))
          (CONJ pbd em)] THEN
        MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `e':num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP
          (MATCH_MP CURVE_COVER_PULLBACK_ANNULUS_SUM (CONJ c (CONJ cp ma)))
          (CONJ dc (CONJUNCT1 th))]))))))));;


(* ------------------------------------------------------------------------- *)
(* THE MODULI UNDER A CORRESPONDENCE: for a crossing e of the upper covering *)
(* the moduli of the annuli pe e and pf e of the lower covering satisfy      *)
(* |q (pe e)| ^ n_be = |q (pf e)| ^ n_al, with the ramification indices n_al *)
(* and n_be of the node xs' e along ph1 and along ps1 (both sides are        *)
(* |q' e| ^ (n_al * n_be); the upper modulus drops out).                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CORRESPONDENCE_MODULUS = prove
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
             ==> abv (q (pe e)) pow
                 (ramification_index
                   (subring_generated fb (xs (pf e)),
                    subring_generated fb' (xs' e)) ps1
                   {z | z IN xs' e /\
                        (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}) =
                 abv (q (pf e)) pow
                 (ramification_index
                   (subring_generated fb (xs (pe e)),
                    subring_generated fb' (xs' e)) ph1
                   {z | z IN xs' e /\
                        (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))})`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp corr" THEN
  USE_THEN "corr" (fun th ->
    let ms = MATCH_MP CURVE_COVER_CORRESPONDENCE_MORPHISMS th in
    LABEL_TAC "mora" (CONJUNCT1 ms) THEN LABEL_TAC "morb" (CONJUNCT2 ms)) THEN
  X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "em") THEN
  USE_THEN "covp" (fun cp -> USE_THEN "em" (fun em ->
    X_CHOOSE_THEN `P:D->bool` (LABEL_TAC "pa")
     (MATCH_MP (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_NONEMPTY cp)
       em))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mora" (fun ma -> USE_THEN "morb" (fun mb ->
      USE_THEN "em" (fun em -> USE_THEN "pa" (fun pa -> REWRITE_TAC
       [MATCH_MP (MATCH_MP CURVE_COVER_MORPHISM_WIDTH (CONJ c (CONJ cp ma)))
                 (CONJ em pa);
        MATCH_MP (MATCH_MP CURVE_COVER_MORPHISM_WIDTH (CONJ c (CONJ cp mb)))
                 (CONJ em pa)])))))) THEN
  REWRITE_TAC[REAL_POW_POW] THEN AP_TERM_TAC THEN
  MATCH_ACCEPT_TAC MULT_SYM);;


(* ------------------------------------------------------------------------- *)
(* THE COUNT AT A NODE. If the residue map ph1 has the fundamental identity, *)
(* the ramification indices of the nodes xs' e over the node xs e0, e over   *)
(* the crossings of the upper covering that pe maps to e0, add up to the     *)
(* degree of ph1: the places over xs e0 are exactly these nodes, and all     *)
(* places have degree 1.                                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_MORPHISM_NODE_COUNT = prove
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
     curve_fundamental_identity
      (subfield_generated fb (IMAGE s v),fb,fb') I ph1
     ==> !e0. e0 < m
              ==> nsum {e | e < m' /\ pe e = e0}
                 (\e. ramification_index
                       (subring_generated fb (xs (pe e)),
                        subring_generated fb' (xs' e)) ph1
                       {z | z IN xs' e /\
                            (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}) =
                  extension_degree (fb,fb') ph1`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor fi" THEN
  X_GEN_TAC `e0:num` THEN DISCH_THEN(LABEL_TAC "e0m") THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo ->
      let fs = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                 (CONJ c (CONJ cp mo))) in
      LABEL_TAC "pl1" (el 12 fs) THEN LABEL_TAC "dg1" (el 13 fs) THEN
      LABEL_TAC "nf1" (CONJUNCT1(MATCH_MP CURVE_COVER_MORPHISM_NODE_FIBRE
        (CONJ c (CONJ cp mo))))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "e0m" (fun em ->
    let f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS c)
    and c1 = CONJUNCT1(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS c)
    and nn = MATCH_MP
              (last(CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES c)))
              em in
    let pxe = MATCH_MP (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1)))
                       (CONJUNCT1 nn) in
    LABEL_TAC "pxe" pxe THEN LABEL_TAC "dxe" (MATCH_MP (el 12 f) pxe))) THEN
  USE_THEN "covp" (fun c ->
    let f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS c)
    and c1 = CONJUNCT1(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS c)
    and ns = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES c) in
    LABEL_TAC "dgp" (el 12 f) THEN
    LABEL_TAC "nd1p" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    LABEL_TAC "i1p" (el 3 ns) THEN LABEL_TAC "ninp" (last ns)) THEN
  USE_THEN "mor" (fun th -> LABEL_TAC "pex"
    (el 2 (CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS th)))) THEN
  (* the fundamental identity of ph1 at the node xs e0 *)
  USE_THEN "fi" (fun fi -> USE_THEN "pxe" (fun pxe ->
    MP_TAC(MATCH_MP (REWRITE_RULE[curve_fundamental_identity] fi) pxe))) THEN
  USE_THEN "dxe" (fun th -> REWRITE_TAC[th; MULT_CLAUSES]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  (* the places over xs e0 are the nodes xs' e with pe e = e0 *)
  SUBGOAL_THEN
   `{w | curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb')
                     ((ph1:C->E) o (I:C->C)) w /\
         (!x. x IN ring_carrier fb
              ==> (ph1 x IN w <=> x IN (xs:num->C->bool) e0))} =
    IMAGE (xs':num->E->bool) {e | e < m' /\ (pe:num->num) e = e0}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:E->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    USE_THEN "pl1" (fun th -> REWRITE_TAC[th]) THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "py") (LABEL_TAC "ov")) THEN
      USE_THEN "nf1" (fun nf -> USE_THEN "e0m" (fun em ->
        USE_THEN "py" (fun py -> MP_TAC(MATCH_MP nf (CONJ em py))))) THEN
      SUBGOAL_THEN
       `{c | c IN ring_carrier fb /\ (ph1:C->E) c IN y} =
        (xs:num->C->bool) e0`
       (fun th -> REWRITE_TAC[th]) THENL
       [USE_THEN "pxe" (MP_TAC o el 3 o CONJUNCTS o
          MATCH_MP CURVE_PLACE_IMP) THEN
        USE_THEN "ov" MP_TAC THEN
        REWRITE_TAC[SUBSET; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
        MESON_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 SUBST1_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "em") (LABEL_TAC "pee")))) THEN
      CONJ_TAC THENL
       [USE_THEN "nd1p" (fun nd -> USE_THEN "ninp" (fun nn ->
          USE_THEN "em" (fun em ->
            ACCEPT_TAC(MATCH_MP nd (CONJUNCT1(MATCH_MP nn em))))));
        USE_THEN "pex" (fun px -> USE_THEN "em" (fun em ->
          USE_THEN "pee" (fun pee -> SUBST1_TAC
           (REWRITE_RULE[pee] (CONJUNCT1(MATCH_MP px em)))))) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "i1p" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `e:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "em") (LABEL_TAC "pee")) THEN
  USE_THEN "pee" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "dg1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "dgp" (fun dg -> USE_THEN "nd1p" (fun nd ->
    USE_THEN "ninp" (fun nn -> USE_THEN "em" (fun em ->
      REWRITE_TAC[MATCH_MP dg (MATCH_MP nd (CONJUNCT1(MATCH_MP nn em)));
                  MULT_CLAUSES])))));;


(* ------------------------------------------------------------------------- *)
(* The same count along the second residue map ph2 (the nodes xt' e over the *)
(* node xt e0; the two nodes of a crossing have the same ramification        *)
(* index), and so the two residue maps of a morphism have the same degree.   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_MORPHISM_NODE_COUNT_SND = prove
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
     curve_fundamental_identity
      (subfield_generated fb (IMAGE s v),fb,fb') I ph2
     ==> !e0. e0 < m
              ==> nsum {e | e < m' /\ pe e = e0}
                 (\e. ramification_index
                       (subring_generated fb (xs (pe e)),
                        subring_generated fb' (xs' e)) ph1
                       {z | z IN xs' e /\
                            (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}) =
                  extension_degree (fb,fb') ph2`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor fi" THEN
  X_GEN_TAC `e0:num` THEN DISCH_THEN(LABEL_TAC "e0m") THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo ->
      let fs = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                 (CONJ c (CONJ cp mo))) in
      LABEL_TAC "pl1" (el 16 fs) THEN LABEL_TAC "dg1" (el 17 fs) THEN
      LABEL_TAC "nf1" (CONJUNCT2(MATCH_MP CURVE_COVER_MORPHISM_NODE_FIBRE
        (CONJ c (CONJ cp mo))))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "e0m" (fun em ->
    let f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS c)
    and c1 = CONJUNCT2(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS c)
    and nn = MATCH_MP
              (last(CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES c)))
              em in
    let pxe = MATCH_MP (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1)))
                       (CONJUNCT2 nn) in
    LABEL_TAC "pxe" pxe THEN LABEL_TAC "dxe" (MATCH_MP (el 12 f) pxe))) THEN
  USE_THEN "covp" (fun c ->
    let f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS c)
    and c1 = CONJUNCT2(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS c)
    and ns = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES c) in
    LABEL_TAC "dgp" (el 12 f) THEN
    LABEL_TAC "nd1p" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    LABEL_TAC "i1p" (el 4 ns) THEN LABEL_TAC "ninp" (last ns)) THEN
  USE_THEN "mor" (fun th -> LABEL_TAC "pex"
    (el 2 (CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS th)))) THEN
  (* the fundamental identity of ph1 at the node xs e0 *)
  USE_THEN "fi" (fun fi -> USE_THEN "pxe" (fun pxe ->
    MP_TAC(MATCH_MP (REWRITE_RULE[curve_fundamental_identity] fi) pxe))) THEN
  USE_THEN "dxe" (fun th -> REWRITE_TAC[th; MULT_CLAUSES]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  (* the places over xs e0 are the nodes xs' e with pe e = e0 *)
  SUBGOAL_THEN
   `{w | curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb')
                     ((ph2:C->E) o (I:C->C)) w /\
         (!x. x IN ring_carrier fb
              ==> (ph2 x IN w <=> x IN (xt:num->C->bool) e0))} =
    IMAGE (xt':num->E->bool) {e | e < m' /\ (pe:num->num) e = e0}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:E->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    USE_THEN "pl1" (fun th -> REWRITE_TAC[th]) THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "py") (LABEL_TAC "ov")) THEN
      USE_THEN "nf1" (fun nf -> USE_THEN "e0m" (fun em ->
        USE_THEN "py" (fun py -> MP_TAC(MATCH_MP nf (CONJ em py))))) THEN
      SUBGOAL_THEN
       `{c | c IN ring_carrier fb /\ (ph2:C->E) c IN y} =
        (xt:num->C->bool) e0`
       (fun th -> REWRITE_TAC[th]) THENL
       [USE_THEN "pxe" (MP_TAC o el 3 o CONJUNCTS o
          MATCH_MP CURVE_PLACE_IMP) THEN
        USE_THEN "ov" MP_TAC THEN
        REWRITE_TAC[SUBSET; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
        MESON_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 SUBST1_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "em") (LABEL_TAC "pee")))) THEN
      CONJ_TAC THENL
       [USE_THEN "nd1p" (fun nd -> USE_THEN "ninp" (fun nn ->
          USE_THEN "em" (fun em ->
            ACCEPT_TAC(MATCH_MP nd (CONJUNCT2(MATCH_MP nn em))))));
        USE_THEN "pex" (fun px -> USE_THEN "em" (fun em ->
          USE_THEN "pee" (fun pee -> SUBST1_TAC
           (REWRITE_RULE[pee] (CONJUNCT2(MATCH_MP px em)))))) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "i1p" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `e:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "em") (LABEL_TAC "pee")) THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo -> USE_THEN "em" (fun em ->
      REWRITE_TAC[MATCH_MP
        (MATCH_MP CURVE_COVER_MORPHISM_NODE_RAMIFICATION
          (CONJ c (CONJ cp mo))) em])))) THEN
  USE_THEN "pee" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "dg1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "dgp" (fun dg -> USE_THEN "nd1p" (fun nd ->
    USE_THEN "ninp" (fun nn -> USE_THEN "em" (fun em ->
      REWRITE_TAC[MATCH_MP dg (MATCH_MP nd (CONJUNCT2(MATCH_MP nn em)));
                  MULT_CLAUSES])))));;

let CURVE_COVER_MORPHISM_RESIDUE_DEGREES = prove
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
     curve_fundamental_identity
      (subfield_generated fb (IMAGE s v),fb,fb') I ph1 /\
     curve_fundamental_identity
      (subfield_generated fb (IMAGE s v),fb,fb') I ph2
     ==> extension_degree (fb,fb') ph1 = extension_degree (fb,fb') ph2`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor fi1 fi2" THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mor" (fun mo -> USE_THEN "fi1" (fun f1 ->
      USE_THEN "fi2" (fun f2 ->
        let m0 = CONJUNCT1(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES c) in
        ACCEPT_TAC(TRANS
          (SYM(MATCH_MP (MATCH_MP CURVE_COVER_MORPHISM_NODE_COUNT
                 (CONJ c (CONJ cp (CONJ mo f1)))) m0))
          (MATCH_MP (MATCH_MP CURVE_COVER_MORPHISM_NODE_COUNT_SND
             (CONJ c (CONJ cp (CONJ mo f2)))) m0))))))));;


(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_corr_annulus_saved_interface;;
type_invention_error := mg_cover_corr_annulus_saved_tie;;
