(* ========================================================================= *)
(* THE COMPONENT MAP UNDER A CORRESPONDENCE OF COVERINGS WHEN THE CROSSINGS  *)
(* WITH TWO DIFFERENT IMAGES ARE FULLY RAMIFIED ALONG THE PUSH FORWARD.      *)
(*                                                                           *)
(* The setting is that of FLT/mg_cover_corr_comp.ml: two coverings by        *)
(* two charts with crossings xs e (e < m, widths wd e) and xs' e (e < m'),   *)
(* a correspondence T = (push forward along be) o (pull back along al) with  *)
(* the maps pe, pf of the crossings and the residue maps ph1 (of al) and     *)
(* ps1 (of be); n_al e and n_be e are the ramification indices of xs' e      *)
(* over xs (pe e) along ph1 and over xs (pf e) along ps1. The correspondence *)
(* acts on the coefficient vectors of the crossings by                       *)
(*   (Ts a) i = the sum over the e with pf e = i of n_be e * a (pe e),       *)
(* and on the component group through a |-> Ts a                             *)
(* (CURVE_COVER_CORRESPONDENCE_COMPONENT). There the correspondence is shown *)
(* to act as the degree N of ph1 when all widths are 1. Here the same is     *)
(* shown under a weaker condition that allows widths greater than 1:         *)
(*                                                                           *)
(*   (OFF) every crossing e of the upper covering with pe e <> pf e has      *)
(*         n_be e = wd (pf e),                                               *)
(*                                                                           *)
(* together with the fundamental identity of ps1 and equal degrees of ps1    *)
(* and ph1 (for the Hecke correspondence of a prime l both are l + 1, and    *)
(* (OFF) says that a crossing of the upper level with two different images   *)
(* is fully ramified over its image along the inclusion).                    *)
(*  - CURVE_COVER_CROSSING_OFFDIAG_LEMMA: the statement on numbers: with     *)
(*    z i = the sum over the e with pf e = i and pe e <> i of                *)
(*    a (pe e) - a i one has wd i * z i = (Ts a) i - N * a i, and the sum    *)
(*    of the z i is 0: the crossings with two different images over i along  *)
(*    pe and along pf are equally many, because the n_al e over i and the    *)
(*    n_be e over i both add up to N and agree on the crossings with one     *)
(*    image (the relation n_be e * wd (pe e) = n_al e * wd (pf e)).          *)
(*  - CURVE_COVER_CROSSING_CORRESPONDENCE_OFFDIAG: so Ts a - N * a is the    *)
(*    Gram functional of a vector of the character lattice.                  *)
(*  - CURVE_COVER_CORRESPONDENCE_COMPONENT_OFFDIAG: the component of the     *)
(*    class of T d is the N-th power of the component of the class of d.     *)
(*  - CURVE_COVER_CORRESPONDENCE_COMPONENT_FIXED_CLASS: for a set ig of maps *)
(*    with the descent of fixed classes and integral logarithmic sums (the   *)
(*    inertia subgroup of a group acting on the lower covering), the         *)
(*    component of the image under T of a class x fixed by ig is the N-th    *)
(*    power of the component of x.                                           *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_cover_corr_offdiag_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_corr_comp.ml";;
type_invention_error := true;;

let mg_cover_corr_offdiag_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* THE STATEMENT ON NUMBERS.                                                 *)
(* ========================================================================= *)

let CURVE_COVER_CROSSING_OFFDIAG_LEMMA = prove
 (`!m m' (pe:num->num) pf (nb:num->num) na (w:num->num) N (a:num->int).
        (!e. e < m' ==> pe e < m) /\
        (!e. e < m' ==> pf e < m) /\
        (!i. i < m ==> 0 < w i) /\
        (!e. e < m' ==> nb e * w (pe e) = na e * w (pf e)) /\
        (!i. i < m ==> nsum {e | e < m' /\ pe e = i} na = N) /\
        (!i. i < m ==> nsum {e | e < m' /\ pf e = i} nb = N) /\
        (!e. e < m' /\ ~(pe e = pf e) ==> nb e = w (pf e))
        ==> ?z. isum {i | i < m} z = &0 /\
                !i. i < m
                    ==> isum {e | e < m' /\ pf e = i}
                             (\e. &(nb e) * a (pe e)) =
                        &N * a i + &(w i) * z i`,
  let isum_num = prove
   (`!(f:num->num) s. FINITE s ==> isum s (\x. &(f x)) = &(nsum s f)`,
    GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[ISUM_CLAUSES; NSUM_CLAUSES; INT_OF_NUM_ADD])
  and fin = prove
   (`!(p:num->num) m' y. FINITE {x | x < m' /\ p x = y}`,
    REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{x:num | x < m'}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]) in
  let isum_fib = prove
   (`!(p:num->num) m' y (f:num->num).
        &(nsum {x | x < m' /\ p x = y} f):int =
        isum {x | x < m' /\ p x = y} (\x. &(f x))`,
    SIMP_TAC[isum_num; fin])
  and isum_sub_fib = prove
   (`!(p:num->num) m' y (f:num->int) g.
        isum {x | x < m' /\ p x = y} f - isum {x | x < m' /\ p x = y} g =
        isum {x | x < m' /\ p x = y} (\x. f x - g x)`,
    SIMP_TAC[ISUM_SUB; fin])
  and al1 = prove
   (`!x y p q:num. x * p = y * q /\ x = q /\ 0 < q ==> y = p`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN
    REWRITE_TAC[EQ_MULT_RCANCEL] THEN ASM_ARITH_TAC)
  and al2 = prove
   (`!x y q:num. x * q = y * q /\ 0 < q ==> x = y`,
    REWRITE_TAC[EQ_MULT_RCANCEL] THEN ARITH_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "pem pfm wp wth cna cnb off" THEN
  (* n_al at the crossings with two images, and n_be = n_al at the others    *)
  SUBGOAL_THEN
   `(!e. e < m' /\ ~((pe:num->num) e = pf e)
         ==> (na:num->num) e = w (pe e)) /\
    (!e. e < m' /\ pe e = pf e ==> (nb:num->num) e = na e)`
  (CONJUNCTS_THEN2 (LABEL_TAC "offa") (LABEL_TAC "dia")) THENL
   [CONJ_TAC THEN X_GEN_TAC `e:num` THEN STRIP_TAC THENL
     [MATCH_MP_TAC al1 THEN
      MAP_EVERY EXISTS_TAC
       [`(nb:num->num) e`; `(w:num->num) ((pf:num->num) e)`] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "wth" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "off" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "wp" MATCH_MP_TAC THEN USE_THEN "pfm" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC al2 THEN EXISTS_TAC `(w:num->num) ((pf:num->num) e)` THEN
      CONJ_TAC THENL
       [USE_THEN "wth" (MP_TAC o SPEC `e:num`) THEN
        ANTS_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "wp" MATCH_MP_TAC THEN USE_THEN "pfm" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  EXISTS_TAC
   `\i:num. isum {e | e < m' /\ (pf:num->num) e = i}
              (\e. (if (pe:num->num) e = pf e then &0 else &1) *
                   ((a:num->int) (pe e) - a (pf e)))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    (* the identity at a crossing i of the lower covering                    *)
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "cnb" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[GSYM isum_num; fin] THEN
    REWRITE_TAC[GSYM ISUM_RMUL; GSYM ISUM_LMUL] THEN
    SIMP_TAC[GSYM ISUM_ADD; fin] THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `e:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING;
      USE_THEN "off" (MP_TAC o SPEC `e:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_RING]] THEN
  (* the sum of z: first as a sum over the crossings of the upper covering   *)
  MP_TAC(ISPECL
   [`pf:num->num`;
    `\e:num. (if (pe:num->num) e = (pf:num->num) e then &0 else &1) *
             ((a:num->int) (pe e) - a (pf e))`;
    `{e:num | e < m'}`; `{i:num | i < m}`] ISUM_GROUP) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  USE_THEN "pfm" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_SUB_LDISTRIB] THEN
  SIMP_TAC[ISUM_SUB; FINITE_NUMSEG_LT] THEN REWRITE_TAC[INT_SUB_0] THEN
  (* both sums over the crossings of the lower covering                      *)
  MP_TAC(ISPECL
   [`pe:num->num`;
    `\e:num. (if (pe:num->num) e = (pf:num->num) e then &0 else &1) *
             (a:num->int) (pe e)`;
    `{e:num | e < m'}`; `{i:num | i < m}`] ISUM_GROUP) THEN
  MP_TAC(ISPECL
   [`pf:num->num`;
    `\e:num. (if (pe:num->num) e = (pf:num->num) e then &0 else &1) *
             (a:num->int) (pf e)`;
    `{e:num | e < m'}`; `{i:num | i < m}`] ISUM_GROUP) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  USE_THEN "pem" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "pfm" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `isum {x | x < m' /\ (pe:num->num) x = i}
         (\e. if pe e = (pf:num->num) e then &0 else &1) *
    (a:num->int) i` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM ISUM_RMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `isum {x | x < m' /\ (pf:num->num) x = i}
         (\e. if (pe:num->num) e = pf e then &0 else &1) *
    (a:num->int) i` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM ISUM_RMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  (* the crossings with two images over i: as many along pe as along pf      *)
  MATCH_MP_TAC(INT_RING
   `!x y z:int. ~(x = &0) /\ x * y = x * z ==> y = z`) THEN
  EXISTS_TAC `&((w:num->num) i):int` THEN CONJ_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN
    USE_THEN "wp" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ISUM_LMUL] THEN
  SUBGOAL_THEN
   `isum {x | x < m' /\ (pe:num->num) x = i}
         (\e. &((w:num->num) i) *
              (if pe e = (pf:num->num) e then &0 else &1)) =
    &N - isum {e | e < m'}
              (\e. if pe e = i
                   then (if pe e = pf e then &((na:num->num) e) else &0)
                   else &0) /\
    isum {x | x < m' /\ (pf:num->num) x = i}
         (\e. &((w:num->num) i) *
              (if (pe:num->num) e = pf e then &0 else &1)) =
    &N - isum {e | e < m'}
              (\e. if pf e = i
                   then (if pe e = pf e then &((nb:num->num) e) else &0)
                   else &0) /\
    isum {e | e < m'}
         (\e. if (pe:num->num) e = i
              then (if pe e = (pf:num->num) e then &((na:num->num) e) else &0)
              else &0) =
    isum {e | e < m'}
         (\e. if pf e = i
              then (if pe e = pf e then &((nb:num->num) e) else &0)
              else &0)`
  (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [(* the crossings over i along pe                                         *)
    USE_THEN "cna" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[isum_fib] THEN
    MP_TAC(ISPECL
     [`\e:num. (pe:num->num) e = i`; `{e:num | e < m'}`;
      `\e:num. if (pe:num->num) e = (pf:num->num) e
               then &((na:num->num) e):int else &0`]
     ISUM_RESTRICT_SET) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[isum_sub_fib] THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `e:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING;
      ASM_REWRITE_TAC[] THEN
      USE_THEN "offa" (MP_TAC o SPEC `e:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_RING];
    (* the crossings over i along pf                                         *)
    USE_THEN "cnb" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[isum_fib] THEN
    MP_TAC(ISPECL
     [`\e:num. (pf:num->num) e = i`; `{e:num | e < m'}`;
      `\e:num. if (pe:num->num) e = (pf:num->num) e
               then &((nb:num->num) e):int else &0`]
     ISUM_RESTRICT_SET) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[isum_sub_fib] THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `e:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING;
      ASM_REWRITE_TAC[] THEN
      USE_THEN "off" (MP_TAC o SPEC `e:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_RING];
    (* the crossings with one image: the same sum along pe and along pf      *)
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `e:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_CASES_TAC `(pe:num->num) e = (pf:num->num) e` THENL
     [USE_THEN "dia" (MP_TAC o SPEC `e:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[COND_ID]]]);;

(* ========================================================================= *)
(* THE CORRESPONDENCE ON THE COEFFICIENT VECTORS.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Under (OFF), with the fundamental identity of ps1 and equal degrees N of  *)
(* ps1 and ph1: for every vector a the difference Ts a - N * a is the Gram   *)
(* functional of a vector z of the character lattice.                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CROSSING_CORRESPONDENCE_OFFDIAG = prove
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
      (subfield_generated fb (IMAGE s v),fb,fb') I ps1 /\
     extension_degree (fb,fb') ps1 = extension_degree (fb,fb') ph1 /\
     (!e. e < m' /\ ~(pe e = pf e)
          ==> ramification_index
               (subring_generated fb (xs (pf e)),
                subring_generated fb' (xs' e)) ps1
               {z | z IN xs' e /\
                    (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))} =
              wd (pf e))
     ==> !a. ?z. z IN character_lattice {e | e < m} /\
                 !c. isum {e | e < m}
                      (\e. curve_cover_crossing_correspondence
                             (fb,fb') (xs,xs') (m,m') (pe,pf) ps1 a e *
                           c e) =
                     &(extension_degree (fb,fb') ph1) *
                     isum {e | e < m} (\e. a e * c e) +
                     width_pairing {e | e < m} wd z c`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp corr fi dg off" THEN
  X_GEN_TAC `a:num->int` THEN
  USE_THEN "cov" (fun cv -> USE_THEN "covp" (fun cp ->
    USE_THEN "corr" (fun co -> USE_THEN "fi" (fun fi ->
      let ms = MATCH_MP CURVE_COVER_CORRESPONDENCE_MORPHISMS co in
      let ma = CONJUNCT1 ms and mb = CONJUNCT2 ms in
      let ins = CONJUNCTS(MATCH_MP CURVE_COVER_CORRESPONDENCE_INPUTS co) in
      LABEL_TAC "pem" (el 0 (CONJUNCTS(MATCH_MP
        CURVE_COVER_MORPHISM_CROSSINGS ma))) THEN
      LABEL_TAC "pfm" (el 0 (CONJUNCTS(MATCH_MP
        CURVE_COVER_MORPHISM_CROSSINGS mb))) THEN
      LABEL_TAC "wth" (MATCH_MP CURVE_COVER_CORRESPONDENCE_WIDTH
        (CONJ cv (CONJ cp co))) THEN
      LABEL_TAC "cna" (MATCH_MP CURVE_COVER_MORPHISM_NODE_COUNT
        (CONJ cv (CONJ cp (CONJ ma (el 2 ins))))) THEN
      LABEL_TAC "cnb" (MATCH_MP CURVE_COVER_MORPHISM_NODE_COUNT
        (CONJ cv (CONJ cp (CONJ mb fi)))) THEN
      LABEL_TAC "wp" (el 3 (CONJUNCTS
        (MATCH_MP CURVE_COVER_WIDTH_LOG cv))))))) THEN
  MP_TAC(ISPECL
   [`m:num`; `m':num`; `pe:num->num`; `pf:num->num`;
    `\e:num. ramification_index
              (subring_generated (fb:C ring) ((xs:num->C->bool) (pf e)),
               subring_generated (fb':E ring) ((xs':num->E->bool) e))
              (ps1:C->E)
              {z | z IN xs' e /\
                   (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}`;
    `\e:num. ramification_index
              (subring_generated (fb:C ring) ((xs:num->C->bool) (pe e)),
               subring_generated (fb':E ring) ((xs':num->E->bool) e))
              (ph1:C->E)
              {z | z IN xs' e /\
                   (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}`;
    `wd:num->num`; `extension_degree (fb:C ring,fb':E ring) (ph1:C->E)`;
    `a:num->int`] CURVE_COVER_CROSSING_OFFDIAG_LEMMA) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "pem" ACCEPT_TAC;
      USE_THEN "pfm" ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "wp" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      USE_THEN "wth" ACCEPT_TAC;
      USE_THEN "cna" ACCEPT_TAC;
      USE_THEN "dg" (SUBST1_TAC o SYM) THEN USE_THEN "cnb" ACCEPT_TAC;
      USE_THEN "off" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->int`
   (CONJUNCTS_THEN2 (LABEL_TAC "z0") (LABEL_TAC "zi"))) THEN
  EXISTS_TAC `RESTRICTION {e:num | e < m} (z:num->int)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION_IN_CHARACTER_LATTICE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  X_GEN_TAC `c:num->int` THEN
  REWRITE_TAC[WIDTH_PAIRING_RESTRICTION; width_pairing; GSYM ISUM_LMUL] THEN
  SIMP_TAC[GSYM ISUM_ADD; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[curve_cover_crossing_correspondence] THEN
  ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
  USE_THEN "zi" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_RING);;

(* ========================================================================= *)
(* THE CORRESPONDENCE ON THE COMPONENT GROUP.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Under (OFF) the component of the class of the image of a divisor d of     *)
(* degree 0 with integral tau is the N-th power of the component of the      *)
(* class of d, N the common degree of the residue maps ps1 and ph1.          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CORRESPONDENCE_COMPONENT_OFFDIAG = prove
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
      (subfield_generated fb (IMAGE s v),fb,fb') I ps1 /\
     extension_degree (fb,fb') ps1 = extension_degree (fb,fb') ph1 /\
     (!e. e < m' /\ ~(pe e = pf e)
          ==> ramification_index
               (subring_generated fb (xs (pf e)),
                subring_generated fb' (xs' e)) ps1
               {z | z IN xs' e /\
                    (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))} =
              wd (pf e))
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
                   group_pow (FST(character_component_group {e | e < m} wd))
                  (curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                     (adom,t1,wd)
                    (right_coset
                      (free_abelian_group {P | curve_place (k,l) h P})
                      (curve_principal_divisors (k,l) h INTER
                       {c | curve_divisor_degree (k,l) h c = &0}) d))
                  (extension_degree (fb,fb') ph1)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp corr fi dg off" THEN
  MAP_EVERY X_GEN_TAC [`d:(B->bool)frag`; `a:num->int`] THEN
  INTRO_TAC "dc d0 ta" THEN
  USE_THEN "cov" (fun cv -> USE_THEN "covp" (fun cp ->
    USE_THEN "corr" (fun co -> USE_THEN "fi" (fun fi ->
      USE_THEN "dg" (fun dg -> USE_THEN "off" (fun off ->
        USE_THEN "dc" (fun dc -> USE_THEN "d0" (fun d0 ->
          USE_THEN "ta" (fun ta ->
            X_CHOOSE_THEN `z:num->int`
             (CONJUNCTS_THEN2 (LABEL_TAC "zx") (LABEL_TAC "zq"))
             (SPEC `a:num->int` (MATCH_MP
               CURVE_COVER_CROSSING_CORRESPONDENCE_OFFDIAG
               (CONJ cv (CONJ cp (CONJ co (CONJ fi (CONJ dg off))))))) THEN
            MATCH_MP_TAC(MATCH_MP CURVE_COVER_CORRESPONDENCE_COMPONENT_POW
              (CONJ cv (CONJ cp (CONJ co fi)))) THEN
            EXISTS_TAC `a:num->int` THEN
            REWRITE_TAC[dc; d0] THEN CONJ_TAC THENL
             [ACCEPT_TAC ta;
              EXISTS_TAC `z:num->int` THEN
              USE_THEN "zx" (fun th -> REWRITE_TAC[th]) THEN
              X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN
              USE_THEN "zq" (fun th ->
                ACCEPT_TAC(SPEC `c:num->int` th))]))))))))));;

(* ------------------------------------------------------------------------- *)
(* ON THE CLASSES FIXED BY A SET ig OF MAPS, with the two clauses of         *)
(* CURVE_COVER_FIXED_CLASS_TAU (for the inertia subgroup of a group acting   *)
(* on the lower covering they are CURVE_COVER_GROUP_DESCENT and              *)
(* CURVE_COVER_GROUP_ORBITS): a fixed class has a fixed divisor of degree 0, *)
(* and the logarithmic sums of a fixed divisor on the annuli are integral    *)
(* multiples of log abv pv. Then a class x of Pic0 fixed by ig contains a    *)
(* divisor of degree 0 with integral tau, the image of x under the           *)
(* correspondence is the class of the image of any of its divisors, and      *)
(* under (OFF) the component of the image of x is the N-th power of the      *)
(* component of x.                                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_CORRESPONDENCE_COMPONENT_FIXED_CLASS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe ps1 ps2 pf al be tg (ig:(B->B)#(A->A)->bool).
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
      (subfield_generated fb (IMAGE s v),fb,fb') I ps1 /\
     extension_degree (fb,fb') ps1 = extension_degree (fb,fb') ph1 /\
     (!e. e < m' /\ ~(pe e = pf e)
          ==> ramification_index
               (subring_generated fb (xs (pf e)),
                subring_generated fb' (xs' e)) ps1
               {z | z IN xs' e /\
                    (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))} =
              wd (pf e)) /\
     (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
          (!sg tg. (sg,tg) IN ig
                   ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
          ==> ?d. d IN group_carrier
                        (free_abelian_group {P | curve_place (k,l) h P}) /\
                  curve_divisor_degree (k,l) h d = &0 /\
                  (!sg tg. (sg,tg) IN ig
                           ==> frag_extend (frag_of o IMAGE sg) d = d) /\
                  x = right_coset
                        (free_abelian_group {w | curve_place (k,l) h w})
                        (curve_principal_divisors (k,l) h INTER
                         {c | curve_divisor_degree (k,l) h c = &0}) d) /\
     (!e d. e < m /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!sg tg. (sg,tg) IN ig
                     ==> frag_extend (frag_of o IMAGE sg) d = d)
            ==> ?j. sum {P | P IN frag_support d /\ P IN adom e}
                        (\P. real_of_int(dest_frag d P) *
                             log(abv(curve_eval (k,l) h P (t1 e)))) =
                    real_of_int j * log(abv pv))
     ==> !x. x IN group_carrier(curve_pic0 (k,l) h) /\
             (!sg tg. (sg,tg) IN ig
                      ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
             ==> curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                   (adom,t1,wd)
                  (right_coset
                    (free_abelian_group {P | curve_place (k,l) h P})
                    (curve_principal_divisors (k,l) h INTER
                     {c | curve_divisor_degree (k,l) h c = &0})
                    (curve_divisor_pushforward (l,l') be
                      (curve_divisor_pullback (k,l,l') h al (@d. d IN x)))) =
                 group_pow (FST(character_component_group {e | e < m} wd))
                  (curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2)
                     m (adom,t1,wd) x)
                  (extension_degree (fb,fb') ph1)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp corr fi dg off desc orb" THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN INTRO_TAC "xc xf" THEN
  (* a divisor of x of degree 0 with integral tau                            *)
  USE_THEN "cov" (fun cv -> USE_THEN "desc" (fun de ->
    USE_THEN "orb" (fun ob -> USE_THEN "xc" (fun xc ->
      USE_THEN "xf" (fun xf -> MP_TAC(MATCH_MP CURVE_COVER_FIXED_CLASS_TAU
        (CONJ cv (CONJ de (CONJ ob (CONJ xc xf)))))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (X_CHOOSE_THEN `ph:(num->int)->int`
    (CONJUNCTS_THEN2 (LABEL_TAC "dd") (CONJUNCTS_THEN2 (LABEL_TAC "dz")
      (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "xe")
        (CONJUNCTS_THEN2 (LABEL_TAC "phd") (LABEL_TAC "pht")))))))) THEN
  MP_TAC(ISPECL [`{e:num | e < m}`; `ph:(num->int)->int`]
    CHARACTER_LATTICE_DUAL_EQ_DOT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT] THEN USE_THEN "phd" ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `a:num->int` (LABEL_TAC "pa"))] THEN
  (* the component of the class of the image of d                            *)
  USE_THEN "cov" (fun cv -> USE_THEN "covp" (fun cp ->
    USE_THEN "corr" (fun co -> USE_THEN "fi" (fun fi ->
      USE_THEN "dg" (fun dg -> USE_THEN "off" (fun off ->
        MP_TAC(SPECL [`d:(B->bool)frag`; `a:num->int`]
         (MATCH_MP CURVE_COVER_CORRESPONDENCE_COMPONENT_OFFDIAG
           (CONJ cv (CONJ cp (CONJ co (CONJ fi (CONJ dg off))))))))))))) THEN
  ANTS_TAC THENL
   [USE_THEN "dd" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "dz" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN
    USE_THEN "pht" (fun th -> FIRST_ASSUM(fun cx ->
      REWRITE_TAC[GSYM(MATCH_MP th cx)])) THEN
    AP_TERM_TAC THEN USE_THEN "pa" SUBST1_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED];
    DISCH_THEN(LABEL_TAC "c3")] THEN
  (* the image of x is the class of the image of d                           *)
  USE_THEN "corr" (fun th ->
    let a,b = CONJ_PAIR(MATCH_MP CURVE_COVER_CORRESPONDENCE_MORPHISMS th) in
    LABEL_TAC "mora" a THEN LABEL_TAC "morb" b) THEN
  USE_THEN "cov" (fun c -> USE_THEN "covp" (fun cp ->
    USE_THEN "mora" (fun ma -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_MORPHISM_FACTS (CONJ c (CONJ cp ma)))) THEN
    USE_THEN "morb" (fun mb -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_MORPHISM_FACTS (CONJ c (CONJ cp mb)))))) THEN
  USE_THEN "mora" (fun th -> ASSUME_TAC
    (el 2 (CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_BASE th)))) THEN
  USE_THEN "morb" (fun th -> ASSUME_TAC
    (el 2 (CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_BASE th)))) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k ==> (be:B->D) ((h:A->B) c) = al (h c)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`;
                 `be:B->D`] CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL
   [USE_THEN "corr" (fun th ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_CORRESPONDENCE_INPUTS th) in
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] (el 0 ths);
                  REWRITE_RULE[curve_pushforward_principal] (el 1 ths)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [USE_THEN "dd" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "dz" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "xe" SUBST1_TAC THEN
  DISCH_THEN(SUBST1_TAC o CONV_RULE(LAND_CONV BETA_CONV)) THEN
  USE_THEN "c3" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_corr_offdiag_saved_interface;;
type_invention_error := mg_cover_corr_offdiag_saved_tie;;
