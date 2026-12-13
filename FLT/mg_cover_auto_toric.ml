(* ========================================================================= *)
(* AN AUTOMORPHISM OF A COVERING BY TWO CHARTS: GOOD CLASSES AND THE TORIC   *)
(* PART.                                                                     *)
(*                                                                           *)
(* For a two-component covering (curve_two_component_covering of FLT/        *)
(* mg_cover_defs.ml) and an automorphism of it that does not exchange the    *)
(* charts (curve_cover_automorphism with the flag F: a ring automorphism sg  *)
(* of the function field over an automorphism of the base that keeps the     *)
(* absolute value, with residue maps ph1, ph2 and a map pe of the            *)
(* crossings; it may be semilinear on the residue curve):                    *)
(*  - CURVE_COVER_AUTOMORPHISM_KEEPS_GOOD: the image of a good class is a    *)
(*    good class (the transport of the specialization,                       *)
(*    CURVE_COVER_AUTOMORPHISM_SP_TRANSPORT, at the gluing data of an        *)
(*    admissible divisor of the class).                                      *)
(*  - CURVE_COVER_AUTOMORPHISM_TORIC: if moreover the specialization of the  *)
(*    class has the trivial pair of classes of the residue curve, so has the *)
(*    specialization of its image. The kernel of the pair map is the image   *)
(*    of the node units (CURVE_GLUED_TO_PIC0_PAIR_KERNEL), the               *)
(*    specialization of the image is the node unit of the transported units  *)
(*    (CURVE_COVER_AUTOMORPHISM_SP_NODE_UNIT), and these are units again:    *)
(*    the first residue map keeps the units of the constants of the residue  *)
(*    curve and the crossings are permuted.                                  *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_cover_auto_toric_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_corr_pull.ml";;
type_invention_error := true;;

let mg_cover_auto_toric_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* An automorphism of a covering maps good classes to good classes.          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_AUTOMORPHISM_KEEPS_GOOD = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    ph1 ph2 pe sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (ph1,ph2,pe) (sg,tg)
     ==> !x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
               (dom2,pm2) x
             ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                   (dom2,pm2)
                   (IMAGE (frag_extend (frag_of o IMAGE sg)) x)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov aut" THEN GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [curve_cover_good_class] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "ad") SUBST1_TAC)) THEN
  MP_TAC(SPEC_ALL CURVE_COVER_AUTOMORPHISM_SP_TRANSPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`right_coset
      (free_abelian_group {w | curve_place (k:A ring,l:B ring) h w})
      (curve_principal_divisors (k,l) h INTER
       {c | curve_divisor_degree (k,l) h c = &0}) d`;
    `curve_cover_glue (fb:C ring) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt)) (d:(B->bool)frag)`]) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[curve_cover_good_class] THEN
    EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[];
    USE_THEN "cov" (fun th -> MATCH_MP_TAC
      (MATCH_MP CURVE_COVER_GLUE_IN_ADMISSIBLE th)) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "cov" (fun th -> MATCH_MP_TAC(MATCH_MP CURVE_COVER_SP th)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An automorphism of a covering maps a good class whose specialization has  *)
(* the trivial pair of classes of the residue curve to such a class.         *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_AUTOMORPHISM_TORIC = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    ph1 ph2 pe sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt) F (ph1,ph2,pe) (sg,tg)
     ==> !x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
               (dom2,pm2) x /\
             curve_glued_to_pic0_pair
               (subfield_generated fb (IMAGE s v),fb) I
               (curve_cover_nodes m (xs,xt))
               (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                  (curve_cover_nodes m (xs,xt)) x) =
             (group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I),
              group_id (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I))
             ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                   (dom2,pm2)
                   (IMAGE (frag_extend (frag_of o IMAGE sg)) x) /\
                 curve_glued_to_pic0_pair
                   (subfield_generated fb (IMAGE s v),fb) I
                   (curve_cover_nodes m (xs,xt))
                   (curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                      (curve_cover_nodes m (xs,xt))
                      (IMAGE (frag_extend (frag_of o IMAGE sg)) x)) =
                 (group_id
                   (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I),
                  group_id
                   (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov aut" THEN GEN_TAC THEN
  INTRO_TAC "gx px" THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL CURVE_COVER_AUTOMORPHISM_KEEPS_GOOD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the kernel of the pair map is the image of the node units *)
  USE_THEN "cov" (fun cov ->
    let fe = el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov))
    and np = MATCH_MP CURVE_COVER_NODES_PLACES cov
    and fin = ISPECL [`m:num`; `xs:num->C->bool`; `xt:num->C->bool`]
                FINITE_CURVE_COVER_NODES in
    let ker = REWRITE_RULE
     [group_kernel; group_image; IN_ELIM_THM; IN_IMAGE; PROD_GROUP]
     (GEN_REWRITE_RULE I [EXTENSION]
       (MATCH_MP CURVE_GLUED_TO_PIC0_PAIR_KERNEL (CONJ fe (CONJ fin np)))) in
    let y = fst(dest_forall(concl ker)) in
    let k1,k2 = EQ_IMP_RULE(SPEC y ker) in
    LABEL_TAC "k1" (GEN y k1) THEN LABEL_TAC "k2" (GEN y k2)) THEN
  USE_THEN "k1" (MP_TAC o SPEC
   `curve_cover_sp (k:A ring,l:B ring) h v (fb:C ring,s) (dom1,pm1)
      (dom2,pm2) (curve_cover_nodes m (xs,xt)) x`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "cov" (fun cov -> MATCH_MP_TAC
      (MATCH_MP CURVE_COVER_SP_IN_GLUED_PIC0 cov)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(C->bool)#(C->bool)->C`
   (CONJUNCTS_THEN2 (LABEL_TAC "su") (LABEL_TAC "uu"))) THEN
  (* the specialization of the image is the node unit of the transport *)
  MP_TAC(SPEC_ALL CURVE_COVER_AUTOMORPHISM_SP_NODE_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`x:(B->bool)frag->bool`; `u:(C->bool)#(C->bool)->C`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "sgu" o CONJUNCT1) THEN
  USE_THEN "k2" (MP_TAC o SPEC
   `curve_cover_sp (k:A ring,l:B ring) h v (fb:C ring,s) (dom1,pm1)
      (dom2,pm2) (curve_cover_nodes m (xs,xt))
      (IMAGE (frag_extend (frag_of o IMAGE (sg:B->B))) x)`) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  EXISTS_TAC
   `curve_cover_unit_pullback (fb:C ring)
      (curve_cover_nodes m (xs:num->C->bool,xt))
      (ph1:C->C,ph2) (u:(C->bool)#(C->bool)->C)` THEN
  CONJ_TAC THENL [USE_THEN "sgu" ACCEPT_TAC; ALL_TAC] THEN
  (* the transported units are units: the crossings are permuted *)
  MP_TAC(SPEC_ALL CURVE_COVER_AUTOMORPHISM_MORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pq:num->num`
   (CONJUNCTS_THEN2 (LABEL_TAC "pq") (LABEL_TAC "mor"))) THEN
  USE_THEN "mor" (LABEL_TAC "un" o
    SPEC `u:(C->bool)#(C->bool)->C` o
    MATCH_MP CURVE_COVER_UNIT_PULLBACK_NODE) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "mor" (fun mor ->
    LABEL_TAC "pu" (el 1 (CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CONSTANTS
      (CONJ cov (CONJ cov mor))))))) THEN
  USE_THEN "uu" MP_TAC THEN
  REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; UNIT_GROUP; IN_ELIM_THM;
              FORALL_IN_CURVE_COVER_NODES] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[curve_cover_unit_pullback; EXTENSIONAL; IN_ELIM_THM;
                RESTRICTION] THEN
    SIMP_TAC[];
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "un" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "pu" MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[]]);;

the_interface := mg_cover_auto_toric_saved_interface;;
type_invention_error := mg_cover_auto_toric_saved_tie;;
