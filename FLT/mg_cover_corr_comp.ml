(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE COMPONENT MAP UNDER A   *)
(* CORRESPONDENCE.                                                           *)
(*                                                                           *)
(* The setting of FLT/mg_cover_corr_tau.ml: two coverings, a                 *)
(* correspondence T (pull back along al with the map pe of the crossings,    *)
(* push forward along be with pf and the residue map ps1), the map tau and   *)
(* the component map curve_cover_component of FLT/mg_cover_comp.ml into      *)
(* the component group: the linear forms on the character lattice X (the     *)
(* integer vectors of sum 0 on the crossings of the lower covering) modulo   *)
(* the Gram functionals of the width pairing. Every linear form on X is the  *)
(* dot product with an integer vector a. n_al e, n_be e are the ramification *)
(* indices of the node xs' e of the upper covering along ph1 and along ps1.  *)
(*                                                                           *)
(* curve_cover_crossing_correspondence: the correspondence on the            *)
(* coefficient vectors,                                                      *)
(*   (Ts a) e0 = the sum over the e with pf e = e0 of n_be e * a (pe e);     *)
(* curve_cover_crossing_transpose Tt is its transpose for the dot product    *)
(* (CURVE_COVER_CROSSING_TRANSPOSE_DOT) and maps X into X when ps1 has the   *)
(* fundamental identity (CURVE_COVER_CROSSING_TRANSPOSE_LATTICE).            *)
(* CURVE_COVER_CORRESPONDENCE_GRAM: the second term of the formula for tau,  *)
(* D * wd 0 * ((degree of ph2) * c 0 - Tt c 0), is the Gram functional of a  *)
(* vector of X.                                                              *)
(* CURVE_COVER_CORRESPONDENCE_COMPONENT, THE COMPONENT OF THE IMAGE: if d is *)
(* a divisor of degree 0 of the lower field with tau d = the dot product     *)
(* with a on X, then the component of the class of T d is the class of the   *)
(* dot product with Ts a. So the correspondence acts on the component group  *)
(* through a |-> Ts a: through the maps pe, pf of the crossings and the node *)
(* indices along ps1 alone.                                                  *)
(* CURVE_COVER_CORRESPONDENCE_COMPONENT_POW: if on X the dot product with    *)
(* Ts a is n times that with a plus a Gram functional, the component of the  *)
(* class of T d is the n-th power of the component of the class of d.        *)
(* CURVE_COVER_CROSSING_CORRESPONDENCE_UNIT_WIDTHS, CURVE_COVER_             *)
(* CORRESPONDENCE_COMPONENT_UNIT_WIDTHS: when all widths of the lower        *)
(* covering are 1, this holds with n = N, the degree of the residue map ph1  *)
(* of the pull back (then n_be = n_al, and the n_al over a crossing add up   *)
(* to N): THE CORRESPONDENCE IS THE N-TH POWER MAP ON THE COMPONENTS. (For a *)
(* Hecke correspondence T_l the degree N is l + 1.) With other widths the    *)
(* hypothesis of the first statement is a finite statement on the crossings. *)
(*                                                                           *)
(* The file needs FLT/mg_cover_corr_tau.ml; its text is read with num        *)
(* on top, then real, then int, and the interface and type_invention_error   *)
(* are restored at the end.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 7 theorems of this file are kept.    *)

let mg_cover_corr_comp_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_corr_tau.ml";;
type_invention_error := true;;

let mg_cover_corr_comp_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;


(* ------------------------------------------------------------------------- *)
(* The correspondence on the coefficient vectors of the linear forms on the  *)
(* crossings of the lower covering: pull back along pe, weights n_be, push   *)
(* forward along pf. (curve_cover_crossing_transpose is its transpose.)      *)
(* ------------------------------------------------------------------------- *)

let curve_cover_crossing_correspondence = new_definition
 `curve_cover_crossing_correspondence (fb:C ring,fb':E ring)
        (xs:num->C->bool,xs':num->E->bool) (m:num,m':num)
        (pe:num->num,pf:num->num) (ps1:C->E) (a:num->int) =
        RESTRICTION {e | e < m}
         (\e0. isum {e | e < m' /\ pf e = e0}
                (\e. &(ramification_index
                        (subring_generated fb (xs (pf e)),
                         subring_generated fb' (xs' e)) ps1
                        {z | z IN xs' e /\
                             (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}) *
                     a (pe e)))`;;

(* ------------------------------------------------------------------------- *)
(* The transpose maps the character lattice (the vectors of sum 0) into      *)
(* itself when the residue map ps1 of the push forward has the fundamental   *)
(* identity: the sum of Tt c is the degree of ps1 times the sum of c (the    *)
(* count at the nodes).                                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CROSSING_TRANSPOSE_LATTICE = prove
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
       m' adom' (xs',xt') (ph1,ph2,pe) (ps1,ps2,pf) (al,be,tg) /\
     curve_fundamental_identity
      (subfield_generated fb (IMAGE s v),fb,fb') I ps1
     ==> !c. c IN character_lattice {e | e < m}
             ==> curve_cover_crossing_transpose (fb,fb') (xs,xs') (m,m')
                   (pe,pf) ps1 c IN
                 character_lattice {e | e < m}`,
  let isum_lemma = prove
   (`!(f:num->num) s. FINITE s ==> isum s (\x. &(f x)) = &(nsum s f)`,
    GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[ISUM_CLAUSES; NSUM_CLAUSES; INT_OF_NUM_ADD]) in
  let lemma_fib = prove
   (`!(pf:num->num) m' y (nn:num->num) (c:num->int).
        isum {x | x < m' /\ pf x = y} (\e. &(nn e) * c (pf e)) =
        &(nsum {x | x < m' /\ pf x = y} nn) * c y`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `FINITE {x:num | x < m' /\ (pf:num->num) x = y}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{x:num | x < m'}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM isum_lemma; GSYM ISUM_RMUL] THEN
    MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp corr fi" THEN
  X_GEN_TAC `c:num->int` THEN
  DISCH_THEN(LABEL_TAC "c0" o CONJUNCT2 o
    REWRITE_RULE[IN_CHARACTER_LATTICE]) THEN
  REWRITE_TAC[curve_cover_crossing_transpose] THEN
  SIMP_TAC[RESTRICTION_IN_CHARACTER_LATTICE; FINITE_NUMSEG_LT] THEN
  USE_THEN "corr" (fun co ->
    let ms = MATCH_MP CURVE_COVER_CORRESPONDENCE_MORPHISMS co in
    LABEL_TAC "pem" (el 0 (CONJUNCTS(MATCH_MP
      CURVE_COVER_MORPHISM_CROSSINGS (CONJUNCT1 ms)))) THEN
    LABEL_TAC "pfm" (el 0 (CONJUNCTS(MATCH_MP
      CURVE_COVER_MORPHISM_CROSSINGS (CONJUNCT2 ms)))) THEN
    LABEL_TAC "morb" (CONJUNCT2 ms)) THEN
  (* regroup along pe, then along pf *)
  W(fun (asl,w) ->
    let gg = rand(snd(dest_abs(rand(lhand w)))) in
    MP_TAC(ISPECL [`pe:num->num`; gg; `{e:num | e < m'}`; `{e:num | e < m}`]
      ISUM_GROUP) THEN
    MP_TAC(ISPECL [`pf:num->num`; gg; `{e:num | e < m'}`; `{e:num | e < m}`]
      ISUM_GROUP)) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  USE_THEN "pem" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "pfm" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    REWRITE_TAC[th2; SYM th1])) THEN
  REWRITE_TAC[lemma_fib] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
   `isum {e:num | e < m}
         (\y. &(extension_degree (fb:C ring,fb':E ring) (ps1:C->E)) *
              (c:num->int) y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `y:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    USE_THEN "cov" (fun cv -> USE_THEN "covp" (fun cp ->
      USE_THEN "morb" (fun mb -> USE_THEN "fi" (fun fi ->
        FIRST_ASSUM(fun ym -> REWRITE_TAC[MATCH_MP
          (MATCH_MP CURVE_COVER_MORPHISM_NODE_COUNT
            (CONJ cv (CONJ cp (CONJ mb fi)))) ym])))));
    REWRITE_TAC[ISUM_LMUL] THEN
    USE_THEN "c0" (fun th -> REWRITE_TAC[th; INT_MUL_RZERO])]);;


(* ------------------------------------------------------------------------- *)
(* The two maps are transposes of each other for the dot product on the      *)
(* crossings of the lower covering: both sums are the sum over the crossings *)
(* e of the upper covering of a (pe e) * n_be e * c (pf e).                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CROSSING_TRANSPOSE_DOT = prove
 (`!(fb:C ring) (fb':E ring) xs xs' m m' pe pf ps1 a c.
        (!e. e < m' ==> pe e < m /\ pf e < m)
        ==> isum {e | e < m}
              (\e. a e *
                   curve_cover_crossing_transpose (fb,fb') (xs,xs') (m,m')
                     (pe,pf) ps1 c e) =
            isum {e | e < m}
              (\e. curve_cover_crossing_correspondence
                     (fb,fb') (xs,xs') (m,m') (pe,pf) ps1 a e *
                   c e)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "bd") THEN
  REWRITE_TAC[curve_cover_crossing_transpose;
              curve_cover_crossing_correspondence] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
   `isum {e:num | e < m'}
         (\e. (a:num->int) ((pe:num->num) e) *
              &(ramification_index
                 (subring_generated fb ((xs:num->C->bool) ((pf:num->num) e)),
                  subring_generated fb' ((xs':num->E->bool) e)) (ps1:C->E)
                 {z | z IN xs' e /\
                      (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}) *
              (c:num->int) (pf e))` THEN
  CONJ_TAC THENL
   [W(fun (asl,w) -> MP_TAC(ISPECL
      [`pe:num->num`; rand(rand w); `{e:num | e < m'}`; `{e:num | e < m}`]
      ISUM_GROUP)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `e0:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
    X_GEN_TAC `e:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[];
    W(fun (asl,w) -> MP_TAC(ISPECL
      [`pf:num->num`; rand(lhand w); `{e:num | e < m'}`; `{e:num | e < m}`]
      ISUM_GROUP)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `e0:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM ISUM_RMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
    X_GEN_TAC `e:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    CONV_TAC(ALPHA_CANON_CONV 0) THEN CONV_TAC INT_RING]);;


(* ------------------------------------------------------------------------- *)
(* THE SECOND TERM OF THE FORMULA FOR TAU IS A GRAM FUNCTIONAL. For every    *)
(* integer D there is a vector z of the character lattice with               *)
(*   width_pairing z c = D * wd 0 * ((degree of ph2) * c 0 - Tt c 0)         *)
(* for all c: z = D * the sum over the crossings e of the upper covering     *)
(* with pe e = 0 of n_al e * ([0] - [pf e]); by the relation of the widths   *)
(* n_be e * wd 0 = n_al e * wd (pf e) at these crossings, and the n_al e     *)
(* add up to the degree of ph1, which is that of ph2.                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CORRESPONDENCE_GRAM = prove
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
     ==> !dz. ?z. z IN character_lattice {e | e < m} /\
                  !c. width_pairing {e | e < m} wd z c =
                      dz * &(wd 0) *
                      (&(extension_degree (fb,fb') ph2) * c 0 -
                       curve_cover_crossing_transpose (fb,fb') (xs,xs') (m,m')
                         (pe,pf) ps1 c 0)`,
  let isum_lemma = prove
   (`!(f:num->num) s. FINITE s ==> isum s (\x. &(f x)) = &(nsum s f)`,
    GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[ISUM_CLAUSES; NSUM_CLAUSES; INT_OF_NUM_ADD]) in
  let lemma_pt = prove
   (`!e p (n:int) (w:num->num) (c:num->int).
        &(w e) * (n * ((if e = 0 then &1 else &0) -
                       (if e = p then &1 else &0))) * c e =
        (if e = 0 then n * &(w 0) * c 0 else &0) -
        (if e = p then n * &(w p) * c p else &0)`,
    REPEAT GEN_TAC THEN ASM_CASES_TAC `e = 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN CONV_TAC INT_RING;
        CONV_TAC INT_RING];
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN CONV_TAC INT_RING;
        CONV_TAC INT_RING]]) in
  let lemma_g = prove
   (`!(pf:num->num) m (wd:num->num) (jx:num->bool) (na:num->num)
      (nb:num->num) nt dz.
        FINITE jx /\ 0 < m /\ (!e. e IN jx ==> pf e < m) /\
        (!e. e IN jx ==> nb e * wd 0 = na e * wd (pf e)) /\
        nsum jx na = nt
        ==> RESTRICTION {e | e < m}
             (\e. isum jx
                   (\e'. (dz * &(na e')) *
                         ((if e = 0 then &1 else &0) -
                          (if e = pf e' then &1 else &0)))) IN
            character_lattice {e | e < m} /\
            !c. width_pairing {e | e < m} wd
                 (RESTRICTION {e | e < m}
                   (\e. isum jx
                         (\e'. (dz * &(na e')) *
                               ((if e = 0 then &1 else &0) -
                                (if e = pf e' then &1 else &0))))) c =
                dz * &(wd 0) *
                (&nt * c 0 - isum jx (\e'. &(nb e') * c (pf e')))`,
    REPEAT GEN_TAC THEN INTRO_TAC "fj m0 pfb wr cnt" THEN CONJ_TAC THENL
     [SIMP_TAC[RESTRICTION_IN_CHARACTER_LATTICE; FINITE_NUMSEG_LT] THEN
      MP_TAC(ISPECL
       [`\(e:num) (e':num).
            ((dz:int) * &((na:num->num) e')) *
            ((if e = 0 then &1 else &0) -
             (if e = (pf:num->num) e' then &1 else &0))`;
        `{e:num | e < m}`; `jx:num->bool`] ISUM_SWAP) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[ISUM_LMUL] THEN
      SIMP_TAC[ISUM_SUB; FINITE_NUMSEG_LT] THEN
      REWRITE_TAC[ISUM_DELTA; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `c:num->int` THEN
    REWRITE_TAC[WIDTH_PAIRING_RESTRICTION; width_pairing] THEN
    REWRITE_TAC[GSYM ISUM_RMUL; GSYM ISUM_LMUL] THEN
    MP_TAC(ISPECL
     [`\(e:num) (e':num).
          &((wd:num->num) e) *
          (((dz:int) * &((na:num->num) e')) *
           ((if e = 0 then &1 else &0) -
            (if e = (pf:num->num) e' then &1 else &0))) *
          (c:num->int) e`;
      `{e:num | e < m}`; `jx:num->bool`] ISUM_SWAP) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
     `isum (jx:num->bool)
           (\j. dz * &((wd:num->num) 0) *
                (&((na:num->num) j) * (c:num->int) 0 -
                 &((nb:num->num) j) * c ((pf:num->num) j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[lemma_pt] THEN
      SIMP_TAC[ISUM_SUB; FINITE_NUMSEG_LT] THEN
      REWRITE_TAC[ISUM_DELTA; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "wr" (fun th -> FIRST_ASSUM(fun jm -> MP_TAC(REWRITE_RULE
       [GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL] (MATCH_MP th jm)))) THEN
      CONV_TAC INT_RING;
      REWRITE_TAC[ISUM_LMUL] THEN
      ASM_SIMP_TAC[ISUM_SUB] THEN
      REWRITE_TAC[ISUM_RMUL] THEN
      ASM_SIMP_TAC[isum_lemma]]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp corr" THEN X_GEN_TAC `dz:int` THEN
  USE_THEN "cov" (fun cv -> USE_THEN "covp" (fun cp ->
    USE_THEN "corr" (fun co ->
      let ms = MATCH_MP CURVE_COVER_CORRESPONDENCE_MORPHISMS co in
      let ma = CONJUNCT1 ms and mb = CONJUNCT2 ms in
      let ins = CONJUNCTS(MATCH_MP CURVE_COVER_CORRESPONDENCE_INPUTS co) in
      LABEL_TAC "m0"
       (CONJUNCT1(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES cv)) THEN
      LABEL_TAC "pfm" (el 0 (CONJUNCTS(MATCH_MP
        CURVE_COVER_MORPHISM_CROSSINGS mb))) THEN
      LABEL_TAC "wth" (MATCH_MP CURVE_COVER_CORRESPONDENCE_WIDTH
        (CONJ cv (CONJ cp co))) THEN
      LABEL_TAC "cnt" (MATCH_MP CURVE_COVER_MORPHISM_NODE_COUNT
        (CONJ cv (CONJ cp (CONJ ma (el 2 ins))))) THEN
      LABEL_TAC "deg" (MATCH_MP CURVE_COVER_MORPHISM_RESIDUE_DEGREES
        (CONJ cv (CONJ cp (CONJ ma (CONJ (el 2 ins) (el 3 ins))))))))) THEN
  REWRITE_TAC[curve_cover_crossing_transpose; RESTRICTION; IN_ELIM_THM] THEN
  USE_THEN "m0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "deg" (fun th -> REWRITE_TAC[SYM th]) THEN
  MP_TAC(ISPECL
   [`pf:num->num`; `m:num`; `wd:num->num`;
    `{e | e < m' /\ (pe:num->num) e = 0}`;
    `\e:num. ramification_index
              (subring_generated fb ((xs:num->C->bool) ((pe:num->num) e)),
               subring_generated fb' ((xs':num->E->bool) e)) (ph1:C->E)
              {z | z IN xs' e /\
                   (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}`;
    `\e:num. ramification_index
              (subring_generated fb ((xs:num->C->bool) ((pf:num->num) e)),
               subring_generated fb' ((xs':num->E->bool) e)) (ps1:C->E)
              {z | z IN xs' e /\
                   (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}`;
    `extension_degree (fb:C ring,fb':E ring) (ph1:C->E)`; `dz:int`]
   lemma_g) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{e:num | e < m'}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      USE_THEN "m0" ACCEPT_TAC;
      X_GEN_TAC `e:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(fun th -> USE_THEN "pfm" (fun pfm ->
        ACCEPT_TAC(MATCH_MP pfm (CONJUNCT1 th))));
      X_GEN_TAC `e:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "em") (LABEL_TAC "pe0")) THEN
      USE_THEN "wth" (fun th -> USE_THEN "em" (fun em ->
        MP_TAC(MATCH_MP th em))) THEN
      USE_THEN "pe0" (fun th -> REWRITE_TAC[th]);
      USE_THEN "cnt" (fun th -> USE_THEN "m0" (fun m0 ->
        ACCEPT_TAC(MATCH_MP th m0)))];
    DISCH_THEN(fun th ->
      EXISTS_TAC (lhand(lhand(concl th))) THEN ACCEPT_TAC th)]);;


(* ------------------------------------------------------------------------- *)
(* THE COMPONENT MAP UNDER A CORRESPONDENCE. Let d be a divisor of degree 0  *)
(* of the lower field whose tau is, on the character lattice, the dot        *)
(* product with an integer vector a (every linear form on the lattice is     *)
(* one). Then the component of the class of the image of d is the class of   *)
(* the dot product with the vector Ts a: by the formula for tau, tau of the  *)
(* image is c |-> a . Tt c plus a Gram functional, and a . Tt c = Ts a . c.  *)
(* The residue map ps1 of the push forward must have the fundamental         *)
(* identity (it does when it is separable).                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CORRESPONDENCE_COMPONENT = prove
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
       m' adom' (xs',xt') (ph1,ph2,pe) (ps1,ps2,pf) (al,be,tg) /\
     curve_fundamental_identity
      (subfield_generated fb (IMAGE s v),fb,fb') I ps1
     ==> !d a. d IN
             group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
               curve_divisor_degree (k,l) h d = &0 /\
               (!c. c IN character_lattice {e | e < m}
                    ==> curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                          (adom,t1,wd) d c =
                        real_of_int(isum {e | e < m} (\e. a e * c e)))
               ==> curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                     (adom,t1,wd)
                    (right_coset
                      (free_abelian_group {P | curve_place (k,l) h P})
                      (curve_principal_divisors (k,l) h INTER
                       {c | curve_divisor_degree (k,l) h c = &0})
                      (curve_divisor_pushforward (l,l') be
                        (curve_divisor_pullback (k,l,l') h al d))) =
                   character_component_proj {e | e < m} wd
                    (RESTRICTION (character_lattice {e | e < m})
                      (\c. isum {e | e < m}
                       (\e. curve_cover_crossing_correspondence
                              (fb,fb') (xs,xs') (m,m') (pe,pf) ps1 a e *
                            c e)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp corr fi" THEN
  MAP_EVERY X_GEN_TAC [`d:(B->bool)frag`; `a:num->int`] THEN
  INTRO_TAC "dc d0 ta" THEN
  USE_THEN "cov" (fun cv -> USE_THEN "covp" (fun cp ->
    USE_THEN "corr" (fun co -> USE_THEN "fi" (fun fi ->
      USE_THEN "dc" (fun dc ->
        let ms = MATCH_MP CURVE_COVER_CORRESPONDENCE_MORPHISMS co in
        let ma = CONJUNCT1 ms and mb = CONJUNCT2 ms in
        let fa = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                   (CONJ cv (CONJ cp ma)))
        and fbs = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_FACTS
                   (CONJ cv (CONJ cp mb)))
        and ins = CONJUNCTS(MATCH_MP CURVE_COVER_CORRESPONDENCE_INPUTS co) in
        let pem = el 0 (CONJUNCTS(MATCH_MP
                    CURVE_COVER_MORPHISM_CROSSINGS ma))
        and pfm = el 0 (CONJUNCTS(MATCH_MP
                    CURVE_COVER_MORPHISM_CROSSINGS mb)) in
        LABEL_TAC "tdd" (MATCH_MP CURVE_CORRESPONDENCE_DIVISOR_DEGREE
          (CONJ (el 0 fa) (CONJ (el 1 fa) (CONJ (el 3 fbs)
            (CONJ (TRANS (el 4 fbs) (SYM (el 4 fa)))
              (CONJ (TRANS (el 6 fbs) (SYM (el 6 fa)))
                (CONJ (el 0 ins) dc))))))) THEN
        LABEL_TAC "bd" (GEN `e:num` (DISCH `(e:num) < m'`
          (CONJ (UNDISCH(SPEC `e:num` pem))
                (UNDISCH(SPEC `e:num` pfm))))) THEN
        LABEL_TAC "lat" (MATCH_MP CURVE_COVER_CROSSING_TRANSPOSE_LATTICE
          (CONJ cv (CONJ cp (CONJ co fi)))) THEN
        LABEL_TAC "c2" (MATCH_MP (MATCH_MP CURVE_COVER_CORRESPONDENCE_TAU
          (CONJ cv (CONJ cp co))) dc) THEN
        LABEL_TAC "grm" (MATCH_MP CURVE_COVER_CORRESPONDENCE_GRAM
          (CONJ cv (CONJ cp co)))))))) THEN
  USE_THEN "grm" (X_CHOOSE_THEN `z:num->int`
    (CONJUNCTS_THEN2 (LABEL_TAC "zx") (LABEL_TAC "zg")) o SPEC
    `curve_divisor_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       (curve_chart_reduction (dom2,pm2:(B->bool)->(C->bool))
         (d:(B->bool)frag))`) THEN
  SUBGOAL_THEN
   `?b:num->int.
        !e. b e =
            curve_cover_crossing_correspondence (fb:C ring,fb':E ring)
              (xs:num->C->bool,xs':num->E->bool) (m:num,m':num)
              (pe:num->num,pf:num->num) (ps1:C->E) a e +
            &((wd:num->num) e) * (z:num->int) e`
  (X_CHOOSE_THEN `b:num->int` (LABEL_TAC "bdef")) THENL
   [EXISTS_TAC
     `\e:num.
        curve_cover_crossing_correspondence (fb:C ring,fb':E ring)
          (xs:num->C->bool,xs':num->E->bool) (m:num,m':num)
          (pe:num->num,pf:num->num) (ps1:C->E) a e +
        &((wd:num->num) e) * (z:num->int) e` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  (* tau of the image is the dot product with b on the lattice *)
  SUBGOAL_THEN
   `!c. c IN character_lattice {e | e < m}
        ==> curve_cover_tau (k,l) (h:A->B) (v,abv,pv) (fb:C ring,s)
              (dom2,pm2) m (adom,t1,wd)
              (curve_divisor_pushforward (l,l') (be:B->D)
                (curve_divisor_pullback (k,l,l') h (al:B->D) d)) c =
            real_of_int(isum {e | e < m} (\e. (b:num->int) e * c e))`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `c:num->int` THEN DISCH_THEN(LABEL_TAC "cx") THEN
    USE_THEN "c2" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "lat" (fun lat -> USE_THEN "cx" (fun cx ->
      USE_THEN "ta" (fun ta ->
        REWRITE_TAC[MATCH_MP ta (MATCH_MP lat cx)]))) THEN
    USE_THEN "bd" (fun bd -> REWRITE_TAC
     [MATCH_MP CURVE_COVER_CROSSING_TRANSPOSE_DOT bd]) THEN
    USE_THEN "zg" (fun zg -> REWRITE_TAC[GSYM zg]) THEN
    REWRITE_TAC[width_pairing; GSYM int_add_th] THEN AP_TERM_TAC THEN
    SIMP_TAC[GSYM ISUM_ADD; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "bdef" (fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  (* the component of the class of the image *)
  MP_TAC(ISPECL
   ([`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
     `pv:A`; `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
     `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
     `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
     `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
     `pm2:(B->bool)->(C->bool)`; `m:num`;
     `adom:num->(B->bool)->bool`; `t1:num->B`; `t2:num->B`;
     `q:num->A`; `wd:num->num`; `xs:num->C->bool`;
     `xt:num->C->bool`] @
    [`curve_divisor_pushforward (l,l') (be:B->D)
        (curve_divisor_pullback (k,l,l') (h:A->B) (al:B->D) d)`;
     `RESTRICTION (character_lattice {e | e < m})
        (\y. isum {e | e < m} (\i. (b:num->int) i * y i))`])
   CURVE_COVER_COMPONENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "cov" ACCEPT_TAC;
      USE_THEN "tdd" (ACCEPT_TAC o CONJUNCT1);
      USE_THEN "tdd" (fun th -> USE_THEN "d0" (fun d0 ->
        REWRITE_TAC[CONJUNCT2 th; d0; INT_MUL_RZERO]));
      MP_TAC(ISPECL [`{e:num | e < m}`; `b:num->int`]
        CHARACTER_LATTICE_DUAL_DOT) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT];
      X_GEN_TAC `c:num->int` THEN
      DISCH_THEN(fun cx ->
        REWRITE_TAC[MATCH_MP RESTRICTION_DEFINED cx] THEN
        USE_THEN "key" (fun ky -> REWRITE_TAC[MATCH_MP ky cx]))];
    DISCH_THEN SUBST1_TAC] THEN
  (* the two linear forms differ by the Gram functional of z *)
  W(fun (asl,w) -> MP_TAC(ISPECL
    [`{e:num | e < m}`; `wd:num->num`; rand(lhand w); rand(rand w)]
    CHARACTER_COMPONENT_PROJ_EQ)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`{e:num | e < m}`; `b:num->int`]
        CHARACTER_LATTICE_DUAL_DOT) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT];
      MP_TAC(ISPECL
       [`{e:num | e < m}`;
        `curve_cover_crossing_correspondence (fb:C ring,fb':E ring)
           (xs:num->C->bool,xs':num->E->bool) (m:num,m':num)
           (pe:num->num,pf:num->num) (ps1:C->E) (a:num->int)`]
        CHARACTER_LATTICE_DUAL_DOT) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT]];
    DISCH_THEN SUBST1_TAC] THEN
  EXISTS_TAC `z:num->int` THEN
  USE_THEN "zx" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `c:num->int` THEN
  DISCH_THEN(fun cx -> REWRITE_TAC[MATCH_MP RESTRICTION_DEFINED cx]) THEN
  REWRITE_TAC[width_pairing] THEN
  SIMP_TAC[GSYM ISUM_ADD; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  USE_THEN "bdef" (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC INT_RING);;


(* ------------------------------------------------------------------------- *)
(* READING OFF A POWER. If, on the character lattice, the dot product with   *)
(* Ts a is n times the dot product with a plus the Gram functional of a      *)
(* vector of the lattice (a statement on the crossings alone: the maps pe    *)
(* and pf, the node indices along ps1, the widths), then the component of    *)
(* the class of the image of d is the n-th power of the component of the     *)
(* class of d.                                                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CORRESPONDENCE_COMPONENT_POW = prove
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
       m' adom' (xs',xt') (ph1,ph2,pe) (ps1,ps2,pf) (al,be,tg) /\
     curve_fundamental_identity
      (subfield_generated fb (IMAGE s v),fb,fb') I ps1
     ==> !d a n.
           d IN
           group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
           curve_divisor_degree (k,l) h d = &0 /\
           (!c. c IN character_lattice {e | e < m}
                ==> curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                      (adom,t1,wd) d c =
                    real_of_int(isum {e | e < m} (\e. a e * c e))) /\
           (?z. z IN character_lattice {e | e < m} /\
                !c. c IN character_lattice {e | e < m}
                    ==> isum {e | e < m}
                         (\e. curve_cover_crossing_correspondence
                                (fb,fb') (xs,xs') (m,m') (pe,pf) ps1 a e *
                              c e) =
                        &n * isum {e | e < m} (\e. a e * c e) +
                        width_pairing {e | e < m} wd z c)
           ==> curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                 (adom,t1,wd)
                (right_coset
                  (free_abelian_group {P | curve_place (k,l) h P})
                  (curve_principal_divisors (k,l) h INTER
                   {c | curve_divisor_degree (k,l) h c = &0})
                  (curve_divisor_pushforward (l,l') be
                    (curve_divisor_pullback (k,l,l') h al d))) =
               group_pow (FST(character_component_group {e | e < m} wd))
                (curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                   (adom,t1,wd)
                  (right_coset
                    (free_abelian_group {P | curve_place (k,l) h P})
                    (curve_principal_divisors (k,l) h INTER
                     {c | curve_divisor_degree (k,l) h c = &0}) d)) n`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp corr fi" THEN
  MAP_EVERY X_GEN_TAC [`d:(B->bool)frag`; `a:num->int`; `n:num`] THEN
  INTRO_TAC "dc d0 ta zz" THEN
  USE_THEN "cov" (fun cv -> USE_THEN "covp" (fun cp ->
    USE_THEN "corr" (fun co -> USE_THEN "fi" (fun fi ->
      USE_THEN "dc" (fun dc -> USE_THEN "d0" (fun d0 ->
        USE_THEN "ta" (fun ta -> REWRITE_TAC[MATCH_MP
          (MATCH_MP CURVE_COVER_CORRESPONDENCE_COMPONENT
            (CONJ cv (CONJ cp (CONJ co fi))))
          (CONJ dc (CONJ d0 ta))]))))))) THEN
  (* the linear form of d and the component of its class *)
  LABEL_TAC "pad" (REWRITE_RULE[FINITE_NUMSEG_LT]
    (ISPECL [`{e:num | e < m}`; `a:num->int`] CHARACTER_LATTICE_DUAL_DOT)) THEN
  ABBREV_TAC
   `pa = RESTRICTION (character_lattice {e | e < m})
           (\y:num->int. isum {e | e < m} (\i. (a:num->int) i * y i))` THEN
  SUBGOAL_THEN
   `!c. c IN character_lattice {e | e < m}
        ==> (pa:(num->int)->int) c =
            isum {e | e < m} (\i. (a:num->int) i * c i)`
  (LABEL_TAC "pav") THENL
   [EXPAND_TAC "pa" THEN SIMP_TAC[RESTRICTION_DEFINED]; ALL_TAC] THEN
  MP_TAC(ISPECL
   ([`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
     `pv:A`; `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
     `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
     `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
     `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
     `pm2:(B->bool)->(C->bool)`; `m:num`;
     `adom:num->(B->bool)->bool`; `t1:num->B`; `t2:num->B`;
     `q:num->A`; `wd:num->num`; `xs:num->C->bool`;
     `xt:num->C->bool`] @
    [`d:(B->bool)frag`; `pa:(num->int)->int`])
   CURVE_COVER_COMPONENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "cov" ACCEPT_TAC;
      USE_THEN "dc" ACCEPT_TAC;
      USE_THEN "d0" ACCEPT_TAC;
      USE_THEN "pad" ACCEPT_TAC;
      X_GEN_TAC `c:num->int` THEN
      DISCH_THEN(fun cx -> USE_THEN "pav" (fun pv -> USE_THEN "ta" (fun ta ->
        REWRITE_TAC[MATCH_MP pv cx; MATCH_MP ta cx])))];
    DISCH_THEN SUBST1_TAC] THEN
  (* the quotient map is a homomorphism: the power moves inside *)
  USE_THEN "pad" (fun pad ->
    let epi = SPEC `wd:num->num` (MATCH_MP
               CHARACTER_COMPONENT_PROJ_EPIMORPHISM
               (ISPEC `m:num` FINITE_NUMSEG_LT)) in
    let hom = MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM epi in
    REWRITE_TAC[GSYM(MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW hom) pad)])
  THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
    [`{e:num | e < m}`; `wd:num->num`; rand(lhand w); rand(rand w)]
    CHARACTER_COMPONENT_PROJ_EQ)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`{e:num | e < m}`;
        `curve_cover_crossing_correspondence (fb:C ring,fb':E ring)
           (xs:num->C->bool,xs':num->E->bool) (m:num,m':num)
           (pe:num->num,pf:num->num) (ps1:C->E) (a:num->int)`]
        CHARACTER_LATTICE_DUAL_DOT) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT];
      MATCH_MP_TAC GROUP_POW THEN USE_THEN "pad" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "zz" (X_CHOOSE_THEN `z:num->int`
    (CONJUNCTS_THEN2 (LABEL_TAC "zx") (LABEL_TAC "zq"))) THEN
  EXISTS_TAC `z:num->int` THEN
  USE_THEN "zx" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `c:num->int` THEN DISCH_THEN(LABEL_TAC "cx") THEN
  USE_THEN "cx" (fun cx -> REWRITE_TAC[MATCH_MP RESTRICTION_DEFINED cx]) THEN
  USE_THEN "pad" (fun pad -> USE_THEN "cx" (fun cx -> REWRITE_TAC
   [MATCH_MP CHARACTER_LATTICE_DUAL_POW
     (CONJ (ISPEC `m:num` FINITE_NUMSEG_LT) (CONJ pad cx))])) THEN
  USE_THEN "pav" (fun pv -> USE_THEN "cx" (fun cx ->
    REWRITE_TAC[MATCH_MP pv cx])) THEN
  USE_THEN "zq" (fun zq -> USE_THEN "cx" (fun cx ->
    ACCEPT_TAC(MATCH_MP zq cx))));;


(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_corr_comp_saved_interface;;
type_invention_error := mg_cover_corr_comp_saved_tie;;
