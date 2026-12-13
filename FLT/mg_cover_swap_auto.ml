(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: AN AUTOMORPHISM THAT        *)
(* EXCHANGES THE CHARTS, TOGETHER WITH ONE THAT KEEPS THEM.                  *)
(*                                                                           *)
(* For a two-component covering (curve_two_component_covering of FLT/        *)
(* mg_cover_defs.ml) let (ws,I) be an automorphism of the covering that      *)
(* exchanges the two charts (curve_cover_automorphism of FLT/                *)
(* mg_cover_group_defs.ml with the flag T) and fixes the constants, with the *)
(* map pe of the crossings, and let (sg,tg) be an automorphism of the        *)
(* covering that keeps the charts (the flag F), with the map pe' of the      *)
(* crossings. If both move the first node of every crossing in the same way  *)
(* (xs (pe' e) = xs (pe e)), then for EVERY class x of Pic0 the class        *)
(* ws x + sg x is good (CURVE_COVER_SWAP_AUTOMORPHISM_GOOD_CLASS).           *)
(*                                                                           *)
(* This is CURVE_COVER_SWAP_GOOD_CLASS_GEN of FLT/mg_cover_swap.ml with      *)
(* its antecedents on the domains, the annuli and the depths read off the    *)
(* two automorphisms:                                                        *)
(*  - the first nodes are pairwise distinct, so pe' = pe on the crossings;   *)
(*  - sg keeps the depth of the places of the annuli                         *)
(*    (CURVE_COVER_AUTOMORPHISM_DEPTH of FLT/mg_cover_group.ml), hence       *)
(*    the moduli of the crossings e and pe e have the same absolute value    *)
(*    (CURVE_COVER_ANNULUS_MODULUS_MAP);                                     *)
(*  - ws turns the annulus over: the second parameter at ws P has the        *)
(*    absolute value of the first parameter at P                             *)
(*    (CURVE_COVER_AUTOMORPHISM_DEPTH_SWAP), and the product of the two      *)
(*    parameters of an annulus is its modulus, so the absolute values of the *)
(*    first parameter at ws P and at P multiply to that of the modulus.      *)
(* (For X_0(N p) at p: the Atkin-Lehner involution and a Frobenius element.) *)
(* CURVE_COVER_SWAP_AUTOMORPHISM_FIN is the same for the classes killed by   *)
(* n: ws x + sg x lies in the finite part curve_cover_fin .. n of FLT/       *)
(* mg_cover_parts.ml (both maps are group homomorphisms of Pic0).            *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_cover_swap_auto_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_parts.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_swap.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_group.ml";;
type_invention_error := true;;

let mg_cover_swap_auto_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The class ws x + sg x is good.                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SWAP_AUTOMORPHISM_GOOD_CLASS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    ph1 ph2 pe ws ps1 ps2 pe' sg tg x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) T (ph1,ph2,pe) (ws,I) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (ps1,ps2,pe') (sg,tg) /\
     (!e. e < m ==> xs (pe' e) = xs (pe e)) /\
     x IN group_carrier(curve_pic0 (k,l) h)
     ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (group_mul (curve_pic0 (k,l) h)
              (IMAGE (frag_extend (frag_of o IMAGE ws)) x)
              (IMAGE (frag_extend (frag_of o IMAGE sg)) x))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov aw as pp xin" THEN
  (* the depths under the two automorphisms *)
  USE_THEN "cov" (fun c -> USE_THEN "aw" (fun a -> LABEL_TAC "dw"
    (MATCH_MP CURVE_COVER_AUTOMORPHISM_DEPTH_SWAP (CONJ c a)))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "as" (fun a -> LABEL_TAC "ds"
    (MATCH_MP CURVE_COVER_AUTOMORPHISM_DEPTH (CONJ c a)))) THEN
  (* the clauses of the two automorphisms *)
  USE_THEN "aw" (fun th ->
    let c = CONJUNCTS(GEN_REWRITE_RULE I [CURVE_COVER_AUTOMORPHISM_SWAP] th) in
    LABEL_TAC "wa" (el 0 c) THEN
    LABEL_TAC "wk" (REWRITE_RULE[I_THM] (el 2 c)) THEN
    LABEL_TAC "wm" (el 8 c) THEN LABEL_TAC "wad" (el 10 c) THEN
    LABEL_TAC "wd1" (el 13 c) THEN LABEL_TAC "wd2" (el 14 c)) THEN
  USE_THEN "as" (fun th ->
    let c = CONJUNCTS(GEN_REWRITE_RULE I [CURVE_COVER_AUTOMORPHISM_KEEP] th) in
    LABEL_TAC "sa" (el 0 c) THEN LABEL_TAC "ta" (el 1 c) THEN
    LABEL_TAC "sk" (el 2 c) THEN LABEL_TAC "tv" (el 3 c) THEN
    LABEL_TAC "sm" (el 8 c) THEN LABEL_TAC "sad" (el 10 c) THEN
    LABEL_TAC "sd1" (el 13 c) THEN LABEL_TAC "sd2" (el 14 c)) THEN
  (* the chart domains under ws and under sg *)
  SUBGOAL_THEN
   `(!P. P IN dom1 ==> IMAGE (ws:B->B) P IN dom2) /\
    (!P. P IN dom2 ==> IMAGE (ws:B->B) P IN dom1) /\
    (!P. P IN dom1 ==> IMAGE (sg:B->B) P IN dom1) /\
    (!P. P IN dom2 ==> IMAGE (sg:B->B) P IN dom2)`
  (CONJUNCTS_THEN2 (LABEL_TAC "w12") (CONJUNCTS_THEN2 (LABEL_TAC "w21")
    (CONJUNCTS_THEN2 (LABEL_TAC "p11") (LABEL_TAC "p22")))) THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THENL
     [USE_THEN "wd1" (fun th -> REWRITE_TAC
       [MATCH_MP th (ASSUME `(P:B->bool) IN dom1`)]);
      USE_THEN "wd2" (fun th -> REWRITE_TAC
       [MATCH_MP th (ASSUME `(P:B->bool) IN dom2`)]);
      USE_THEN "sd1" (fun th -> REWRITE_TAC
       [MATCH_MP th (ASSUME `(P:B->bool) IN dom1`)]);
      USE_THEN "sd2" (fun th -> REWRITE_TAC
       [MATCH_MP th (ASSUME `(P:B->bool) IN dom2`)])];
    ALL_TAC] THEN
  (* the two maps of the crossings agree *)
  SUBGOAL_THEN `!e. e < m ==> (pe':num->num) e = pe e` (LABEL_TAC "peq")
  THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "cov" (fun th -> MATCH_MP_TAC(el 3 (CONJUNCTS(MATCH_MP
      CURVE_TWO_COMPONENT_COVERING_NODES th)))) THEN
    USE_THEN "sm" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(e:num) < m`)])
    THEN
    USE_THEN "wm" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(e:num) < m`)])
    THEN
    USE_THEN "pp" (fun th -> ACCEPT_TAC(MATCH_MP th (ASSUME `(e:num) < m`)));
    ALL_TAC] THEN
  (* sg carries the annulus e into the annulus pe e at the same depth *)
  SUBGOAL_THEN
   `!e P. e < m /\ P IN adom e
          ==> IMAGE (sg:B->B) P IN adom ((pe:num->num) e) /\
              (abv:A->real)
                (curve_eval (k,l) (h:A->B) (IMAGE sg P) (t1 (pe e))) =
              abv(curve_eval (k,l) h P (t1 e))`
  (LABEL_TAC "pha") THENL
   [MAP_EVERY X_GEN_TAC [`e:num`; `P:B->bool`] THEN STRIP_TAC THEN
    USE_THEN "peq" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th (ASSUME `(e:num) < m`))]) THEN
    CONJ_TAC THENL
     [USE_THEN "sad" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "ds" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the moduli of the crossings e and pe e *)
  USE_THEN "cov" (fun c -> MP_TAC(ISPECL
   [`sg:B->B`; `tg:A->A`; `pe:num->num`]
   (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_ANNULUS_MODULUS_MAP)
             c))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN
    USE_THEN "p11" (MP_TAC o SPEC `P:B->bool`) THEN
    USE_THEN "p22" (MP_TAC o SPEC `P:B->bool`) THEN
    CONV_TAC TAUT;
    DISCH_THEN(LABEL_TAC "mq")] THEN
  (* ws carries the annulus e into the annulus pe e and turns it over *)
  SUBGOAL_THEN
   `!e P. e < m /\ P IN adom e
          ==> IMAGE (ws:B->B) P IN adom ((pe:num->num) e) /\
              (abv:A->real)
                (curve_eval (k,l) (h:A->B) (IMAGE ws P) (t1 (pe e))) *
              abv(curve_eval (k,l) h P (t1 e)) = abv((q:num->A) e)`
  (LABEL_TAC "wsa") THENL
   [MAP_EVERY X_GEN_TAC [`e:num`; `P:B->bool`] THEN STRIP_TAC THEN
    USE_THEN "wm" (ASSUME_TAC o C MP (ASSUME `(e:num) < m`) o SPEC `e:num`)
    THEN
    USE_THEN "wad" (ASSUME_TAC o C MP
     (CONJ (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`)) o
     SPECL [`e:num`; `P:B->bool`]) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "dw" (SUBST1_TAC o SYM o C MP
     (CONJ (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`)) o
     SPECL [`e:num`; `P:B->bool`]) THEN
    USE_THEN "mq" (SUBST1_TAC o SYM o C MP (ASSUME `(e:num) < m`) o
     SPEC `e:num`) THEN
    USE_THEN "cov" (fun th ->
      let bs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)
      and vk = el 13 (CONJUNCTS(MATCH_MP
                 CURVE_TWO_COMPONENT_COVERING_FACTS th))
      and cp = CONJUNCTS(MP (SPEC `(pe:num->num) e`
                 (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI th))
                 (ASSUME `(pe:num->num) e < m`))
      and qin = ASSUME `IMAGE (ws:B->B) P IN adom ((pe:num->num) e)` in
      let fe = el 0 bs and av = el 5 bs
      and c1 = CONJUNCTS(GEN_REWRITE_RULE I [curve_annulus] (el 0 cp))
      and c2 = CONJUNCTS(GEN_REWRITE_RULE I [curve_annulus] (el 1 cp)) in
      let pl = MP (SPEC `IMAGE (ws:B->B) P` (el 0 c1)) qin
      and f1 = CONJUNCTS(MP (SPEC `IMAGE (ws:B->B) P` (el 4 c1)) qin)
      and f2 = CONJUNCTS(MP (SPEC `IMAGE (ws:B->B) P` (el 4 c2)) qin) in
      let em = MATCH_MP CURVE_EVAL_MUL
                (end_itlist CONJ [fe; pl; el 0 f1; el 1 f2; el 1 f1])
      and ec = MATCH_MP CURVE_EVAL_CONST
                (CONJ fe (CONJ pl (MATCH_MP vk (el 2 c1)))) in
      let qeq = TRANS (SYM ec) (SUBS [el 3 cp] em) in
      let ev1 = ISPECL
                 [`k:A ring`; `l:B ring`; `h:A->B`; `IMAGE (ws:B->B) P`;
                  `(t1:num->B) ((pe:num->num) e)`] CURVE_EVAL_IN_CARRIER
      and ev2 = ISPECL
                 [`k:A ring`; `l:B ring`; `h:A->B`; `IMAGE (ws:B->B) P`;
                  `(t2:num->B) ((pe:num->num) e)`] CURVE_EVAL_IN_CARRIER in
      let avm = MATCH_MP ABSOLUTE_VALUE_MUL (CONJ av (CONJ ev2 ev1)) in
      SUBST1_TAC(TRANS (AP_TERM `abv:A->real` qeq) avm)) THEN
    MATCH_ACCEPT_TAC REAL_MUL_SYM;
    ALL_TAC] THEN
  (* the theorem on the chart swap *)
  USE_THEN "cov" (fun c -> MP_TAC(ISPECL
   [`ws:B->B`; `sg:B->B`; `tg:A->A`; `pe:num->num`;
    `x:(B->bool)frag->bool`]
   (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_SWAP_GOOD_CLASS_GEN)
             c))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* For a class x killed by n the class ws x + sg x lies in the finite part.  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SWAP_AUTOMORPHISM_FIN = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    ph1 ph2 pe ws ps1 ps2 pe' sg tg n x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) T (ph1,ph2,pe) (ws,I) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (ps1,ps2,pe') (sg,tg) /\
     (!e. e < m ==> xs (pe' e) = xs (pe e)) /\
     x IN group_carrier(curve_pic0 (k,l) h) /\
     group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h)
     ==> group_mul (curve_pic0 (k,l) h)
           (IMAGE (frag_extend (frag_of o IMAGE ws)) x)
           (IMAGE (frag_extend (frag_of o IMAGE sg)) x) IN
         curve_cover_fin (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) n`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov aw as pp xin xn" THEN
  REWRITE_TAC[IN_CURVE_COVER_FIN] THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "fe" (el 0 (CONJUNCTS(MATCH_MP
      CURVE_TWO_COMPONENT_COVERING_BASE th))) THEN
    LABEL_TAC "fl" (el 1 (CONJUNCTS(MATCH_MP
      CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  (* the two maps of classes: homomorphisms that keep the classes killed *)
  (* by n                                                                *)
  USE_THEN "fe" (fun fe -> USE_THEN "aw" (fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_COVER_AUTOMORPHISM_PAIR th) in
    let sl = end_itlist CONJ [fe; el 0 c; el 1 c; el 2 c] in
    LABEL_TAC "hw" (MATCH_MP CURVE_PIC0_IMAGE_HOMOMORPHISM sl) THEN
    USE_THEN "xin" (fun xi -> USE_THEN "xn" (fun xn -> LABEL_TAC "tw"
     (MATCH_MP CURVE_PIC0_TORSION_IMAGE
       (end_itlist CONJ [fe; el 0 c; el 1 c; el 2 c; xi; xn])))))) THEN
  USE_THEN "fe" (fun fe -> USE_THEN "as" (fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_COVER_AUTOMORPHISM_PAIR th) in
    let sl = end_itlist CONJ [fe; el 0 c; el 1 c; el 2 c] in
    LABEL_TAC "hs" (MATCH_MP CURVE_PIC0_IMAGE_HOMOMORPHISM sl) THEN
    USE_THEN "xin" (fun xi -> USE_THEN "xn" (fun xn -> LABEL_TAC "ts"
     (MATCH_MP CURVE_PIC0_TORSION_IMAGE
       (end_itlist CONJ [fe; el 0 c; el 1 c; el 2 c; xi; xn])))))) THEN
  SUBGOAL_THEN
   `IMAGE (frag_extend (frag_of o IMAGE (ws:B->B))) x IN
    group_carrier(curve_pic0 (k:A ring,l) (h:A->B)) /\
    IMAGE (frag_extend (frag_of o IMAGE (sg:B->B))) x IN
    group_carrier(curve_pic0 (k,l) h)`
  (CONJUNCTS_THEN2 (LABEL_TAC "cw") (LABEL_TAC "cs")) THENL
   [USE_THEN "hw" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    USE_THEN "hs" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(fun a -> DISCH_THEN(fun b -> USE_THEN "xin" (fun xi ->
      ACCEPT_TAC(CONJ (MATCH_MP b xi) (MATCH_MP a xi)))));
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
    USE_THEN "fl" (fun fl -> USE_THEN "cw" (fun cw -> USE_THEN "cs" (fun cs ->
      SUBST1_TAC(SPEC `n:num` (MATCH_MP ABELIAN_GROUP_MUL_POW
       (CONJ (ISPECL [`k:A ring`; `h:A->B`]
               (MATCH_MP ABELIAN_CURVE_PIC0 fl))
             (CONJ cw cs))))))) THEN
    USE_THEN "tw" SUBST1_TAC THEN USE_THEN "ts" SUBST1_TAC THEN
    SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
    USE_THEN "cov" (fun c -> USE_THEN "aw" (fun a -> USE_THEN "as" (fun b ->
     USE_THEN "pp" (fun p -> USE_THEN "xin" (fun xi ->
      ACCEPT_TAC(MATCH_MP CURVE_COVER_SWAP_AUTOMORPHISM_GOOD_CLASS
       (end_itlist CONJ [c; a; b; p; xi])))))))]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_swap_auto_saved_interface;;
type_invention_error := mg_cover_swap_auto_saved_tie;;
