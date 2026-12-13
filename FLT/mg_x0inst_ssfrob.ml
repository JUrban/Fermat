(* ========================================================================= *)
(* THE SEMISTABLE SPECIALIZATION OF J_0(N q) AT A PRIME q NOT DIVIDING N:    *)
(* THE FROBENIUS MAP OF THE GLUED Pic0 OF THE RESIDUE CURVE, AND THE         *)
(* STRUCTURE.                                                                *)
(*                                                                           *)
(* In the setting x0nq_join_setting (FLT/mg_x0inst_setting.ml) every         *)
(* Frobenius element at (v,m) is an automorphism of the covering of          *)
(* X_0(N q) with the same residue maps, the coefficient map phi of the q-th  *)
(* power map of the residue field (X0NQ_FROBENIUS_AUTOMORPHISM).             *)
(*  - x0nq_glued_frobenius k q N v red mm xs: the map of the glued Pic0 of   *)
(*    the residue curve of X_0(N) at the supersingular places that sends the *)
(*    class of an admissible triple t to the class of the transport of t     *)
(*    along (phi,phi) (curve_cover_glue_pullback).                           *)
(*  - X0NQ_GLUED_FROBENIUS_SP: the specialization of the image of a good     *)
(*    class x under a Frobenius element is the image of the specialization   *)
(*    of x under this map (CURVE_COVER_AUTOMORPHISM_SP_TRANSPORT).           *)
(*  - X0NQ_GLUED_FROBENIUS_HOMOMORPHISM: the map is a homomorphism of the    *)
(*    glued Pic0: the specialization is an epimorphism of the good classes   *)
(*    onto the glued Pic0 (CURVE_COVER_SP_EPIMORPHISM) through which the     *)
(*    homomorphism "Frobenius element, then specialization" factors.         *)
(*  - X0NQ_GLUED_FROBENIUS_NODE_UNIT: the node unit of u goes to the node    *)
(*    unit of the q-th powers of u after the exchange of the two places of   *)
(*    a node (CURVE_COVER_AUTOMORPHISM_SP_NODE_UNIT; a Frobenius element     *)
(*    moves the crossing of a node to the crossing of the exchanged node,    *)
(*    because the square of the Frobenius map fixes a supersingular place).  *)
(*  - X0NQ_SS_ROW_FROBENIUS_GM: the row of the structure on the Frobenius    *)
(*    elements.                                                              *)
(*  - X0NQ_SS_INST: the structure of the semistable specialization for the   *)
(*    instance X_0(N q), for every k, with its two rings on the type of      *)
(*    the function field of the residue curve over the cosets of the         *)
(*    maximal ideal.                                                         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_ssfrob_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_ssopen.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_onto.ml";;
type_invention_error := true;;

let mg_x0inst_ssfrob_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The pull back of a family of units is a family on the upper nodes.        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_UNIT_PULLBACK_RESTRICTION = prove
 (`!(fb:C ring) (gs:(E->bool)#(E->bool)->bool) (ph1:C->E) (ph2:C->E) u.
        RESTRICTION gs (curve_cover_unit_pullback fb gs (ph1,ph2) u) =
        curve_cover_unit_pullback fb gs (ph1,ph2) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_cover_unit_pullback] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION_DEFINED]);;

(* ========================================================================= *)
(* THE FROBENIUS MAP OF THE GLUED Pic0.                                      *)
(* ========================================================================= *)

let x0nq_glued_frobenius = new_definition
 `x0nq_glued_frobenius (k:A ring) q N (v:B->bool) (red:B->A) mm xs c =
   right_coset
    (curve_gluing_group (x0nq_res_consts k N v red,x0_function_field k N) I
       (x0nq_res_nodes k q N mm xs))
    (curve_glued_principal
       (x0nq_res_consts k N v red,x0_function_field k N) I
       (x0nq_res_nodes k q N mm xs) INTER
     curve_glued_admissible
       (x0nq_res_consts k N v red,x0_function_field k N) I
       (x0nq_res_nodes k q N mm xs))
    (curve_cover_glue_pullback
       (x0_function_field k N,laurent_const k o red) v
       (x0_function_field k N) (x0nq_res_nodes k q N mm xs)
       (laurent_coeffmap (k,k) (\a. ring_pow k a q),
        laurent_coeffmap (k,k) (\a. ring_pow k a q))
       (@t. t IN curve_glued_admissible
                  (x0nq_res_consts k N v red,x0_function_field k N) I
                  (x0nq_res_nodes k q N mm xs) /\
            c = right_coset
                 (curve_gluing_group
                    (x0nq_res_consts k N v red,x0_function_field k N) I
                    (x0nq_res_nodes k q N mm xs))
                 (curve_glued_principal
                    (x0nq_res_consts k N v red,x0_function_field k N) I
                    (x0nq_res_nodes k q N mm xs) INTER
                  curve_glued_admissible
                    (x0nq_res_consts k N v red,x0_function_field k N) I
                    (x0nq_res_nodes k q N mm xs)) t))`;;

(* ------------------------------------------------------------------------- *)
(* In a goal whose assumptions are the clauses of the setting and the        *)
(* statement that the variable with the given name is a Frobenius element at *)
(* (v,m): the automorphism of the covering with its map of the crossings.    *)
(* ------------------------------------------------------------------------- *)

let (X0NQ_FROBENIUS_AUTOMORPHISM_TAC:string->thm_tactic->tactic) =
  fun s ttac ->
    MG_X8D_SPECL_TAC
     ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "abv"; "sp"; "sppic";
      "k"; "red"; "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "mm"; "adom";
      "t1"; "t2"; "qe"; "wd"; "xs"; s] X0NQ_FROBENIUS_AUTOMORPHISM THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN ttac;;

(* ------------------------------------------------------------------------- *)
(* The specialization of the image of a good class under a Frobenius         *)
(* element. The specialization of x lies in the glued Pic0, so it is the     *)
(* class of an admissible triple; for the chosen one the transport theorem   *)
(* of an automorphism of the covering is the statement.                      *)
(* ------------------------------------------------------------------------- *)

let X0NQ_GLUED_FROBENIUS_SP = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> !frb x. is_frobenius_at (rational_field,k0) hq (v,m) q frb /\
                x0nq_cover_good k k0 hq N q v red sp x
                ==> x0nq_cover_sp k k0 hq N q v red sp mm xs
                      (IMAGE (frag_extend
                         (frag_of o IMAGE (laurent_coeffmap (k0,k0) frb)))
                         x) =
                    x0nq_glued_frobenius k q N v red mm xs
                      (x0nq_cover_sp k k0 hq N q v red sp mm xs x)`,
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  X_GEN_TAC `frb:B->B` THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fr") (LABEL_TAC "gx")) THEN
  X0NQ_FROBENIUS_AUTOMORPHISM_TAC "frb"
   (X_CHOOSE_THEN `pe':num->num` (LABEL_TAC "afr" o CONJUNCT1)) THEN
  REWRITE_TAC[x0nq_glued_frobenius; x0nq_cover_sp; x0nq_res_consts;
              x0nq_res_nodes] THEN
  USE_THEN "cov" (fun cov -> USE_THEN "afr" (fun afr -> USE_THEN "gx"
   (fun gx0 ->
    let gx = REWRITE_RULE[x0nq_cover_good] gx0
    and fe = el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov))
    and pl = CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES cov) in
    (* SP x is the class of an admissible triple: the chosen one *)
    let car = MATCH_MP cgp_pic0_carrier (CONJ fe pl) in
    let ex = REWRITE_RULE[car; IN_ELIM_THM]
              (MATCH_MP (MATCH_MP CURVE_COVER_SP_IN_GLUED_PIC0 cov) gx) in
    let tr = MATCH_MP CURVE_COVER_AUTOMORPHISM_SP_TRANSPORT (CONJ cov afr) in
    ACCEPT_TAC(CONJUNCT2(MATCH_MP tr (CONJ gx (SELECT_RULE ex))))))));;

(* ------------------------------------------------------------------------- *)
(* The Frobenius map of the glued Pic0 is a homomorphism: after the          *)
(* specialization, an epimorphism of the good classes onto the glued Pic0,   *)
(* it is "a Frobenius element, then the specialization", a homomorphism of   *)
(* the good classes (GROUP_HOMOMORPHISM_EPIMORPHISM_FACTOR).                 *)
(* ------------------------------------------------------------------------- *)

let X0NQ_GLUED_FROBENIUS_HOMOMORPHISM = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> group_homomorphism
          (x0nq_res_glued k N q v red mm xs,
           x0nq_res_glued k N q v red mm xs)
          (x0nq_glued_frobenius k q N v red mm xs)`,
  let spf =
    let th = SPEC_ALL x0nq_cover_sp in
    CONV_RULE(BINOP_CONV ETA_CONV)
     (MATCH_MP EQ_EXT (GEN (rand(lhs(concl th))) th))
  and good = "subgroup_generated (jzero k0 hq (N * q)) \
                {x | x0nq_cover_good k k0 hq N q v red sp x}" in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN
  USE_THEN "set" (X_CHOOSE_THEN `fr:B->B` (LABEL_TAC "fr") o
    MATCH_MP X0NQ_FROBENIUS_EXISTS) THEN
  USE_THEN "set" (LABEL_TAC "gfs" o MATCH_MP X0NQ_GLUED_FROBENIUS_SP) THEN
  USE_THEN "set" (LABEL_TAC "fgd" o MATCH_MP X0NQ_SS_ROW_FROBENIUS_GOOD) THEN
  USE_THEN "set" (LABEL_TAC "gsub" o CONJUNCT1 o
    MATCH_MP X0NQ_COVER_GOOD_FACTS) THEN
  USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  MG_X8D_SPECL_TAC
   [good;
    "x0nq_res_glued k N q v red mm xs"; "x0nq_res_glued k N q v red mm xs";
    "x0nq_cover_sp k k0 hq N q v red sp mm xs";
    "x0nq_glued_frobenius k q N v red mm xs";
    "x0nq_cover_sp k k0 hq N q v red sp mm xs o \
     IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k0,k0) fr)))"]
   GROUP_HOMOMORPHISM_EPIMORPHISM_FACTOR THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [(* the specialization is an epimorphism *)
    REWRITE_TAC[spf; x0nq_cover_good; x0nq_res_glued; jzero] THEN
    USE_THEN "cov" (ACCEPT_TAC o MATCH_MP CURVE_COVER_SP_EPIMORPHISM);
    (* a Frobenius element, then the specialization *)
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    MG_X8D_EXISTS_TAC good THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN CONJ_TAC THENL
       [USE_THEN "gh" MATCH_MP_TAC THEN USE_THEN "dg" MATCH_MP_TAC THEN
        USE_THEN "fr" (ACCEPT_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [is_frobenius_at]);
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        GEN_TAC THEN DISCH_TAC THEN USE_THEN "fgd" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[spf; x0nq_cover_good; x0nq_res_glued; jzero] THEN
      USE_THEN "cov" (ACCEPT_TAC o MATCH_MP CURVE_COVER_SP_HOMOMORPHISM)];
    (* the two agree on the good classes *)
    USE_THEN "gsub" (fun th -> REWRITE_TAC
     [MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN GEN_TAC THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN USE_THEN "gfs" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius map on the node units. The node unit of u is the            *)
(* specialization of a good class x; the specialization of the image of x    *)
(* under a Frobenius element is the node unit of the pull back of u, whose   *)
(* value at the node of the crossing pe e is phi (u (node of e)); pe e is    *)
(* the crossing of the exchanged node, and phi is the q-th power on the      *)
(* constants of the residue curve.                                           *)
(* ------------------------------------------------------------------------- *)

let X0NQ_GLUED_FROBENIUS_NODE_UNIT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> !u. u IN group_carrier
                  (product_group (x0nq_res_nodes k q N mm xs)
                     (\s. unit_group (x0nq_res_consts k N v red)))
            ==> x0nq_glued_frobenius k q N v red mm xs
                  (curve_glued_node_unit
                    (x0nq_res_consts k N v red,x0_function_field k N) I
                    (x0nq_res_nodes k q N mm xs) u) =
                curve_glued_node_unit
                  (x0nq_res_consts k N v red,x0_function_field k N) I
                  (x0nq_res_nodes k q N mm xs)
                  (RESTRICTION (x0nq_res_nodes k q N mm xs)
                     (\s. ring_pow (x0nq_res_consts k N v red)
                            (u (SND s,FST s)) q))`,
  let unf = [x0nq_cover_good; x0nq_cover_sp; x0nq_res_consts;
             x0nq_res_nodes] in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  USE_THEN "set" (X_CHOOSE_THEN `fr:B->B` (LABEL_TAC "fr") o
    MATCH_MP X0NQ_FROBENIUS_EXISTS) THEN
  USE_THEN "set" (LABEL_TAC "gfs" o REWRITE_RULE unf o
    MATCH_MP X0NQ_GLUED_FROBENIUS_SP) THEN
  (* the exchange of a node is a node *)
  USE_THEN "set" (LABEL_TAC "exc" o
    REWRITE_RULE[IN_CURVE_COVER_NODES; PAIR_EQ] o
    REWRITE_RULE[FORALL_IN_CURVE_COVER_NODES] o
    REWRITE_RULE[x0nq_res_nodes] o
    last o CONJUNCTS o MATCH_MP X0NQ_SS_ROW_NODES) THEN
  USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  MG_X8D_SPECL_TAC ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"]
   X0N_BASE_FACTS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "chq")
     (CONJUNCTS_THEN2 (LABEL_TAC "ack") (K ALL_TAC))))) THEN
  X0NQ_FROBENIUS_AUTOMORPHISM_TAC "fr"
   (X_CHOOSE_THEN `pe':num->num`
     (CONJUNCTS_THEN2 (LABEL_TAC "afr") (LABEL_TAC "xfr"))) THEN
  (* phi is the q-th power on the constants of the residue curve *)
  MG_X8D_SUBGOAL_THEN
   "!c. c IN ring_carrier (x0nq_res_consts k N v red) \
        ==> laurent_coeffmap (k,k) (\\a. ring_pow k a q) c = \
            ring_pow (x0_function_field k N) c q"
   (LABEL_TAC "pw") THENL
   [REWRITE_TAC[x0nq_res_consts] THEN
    USE_THEN "cov" (fun cov -> REWRITE_TAC[el 10 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov))]) THEN
    REWRITE_TAC[FORALL_IN_IMAGE; o_THM] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(red:B->A) a IN ring_carrier k` ASSUME_TAC THENL
     [USE_THEN "im" (fun th -> REWRITE_TAC[GSYM th]) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
      X0_COEFFMAP_FROBENIUS_FACTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(red:B->A) a` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`]
      X0_FUNCTION_FIELD_LAURENT_CONST_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "uu" o
    REWRITE_RULE[x0nq_res_consts; x0nq_res_nodes]) THEN
  REWRITE_TAC[x0nq_res_consts; x0nq_res_nodes] THEN
  (* the node unit of u is the specialization of a good class x *)
  USE_THEN "cov" (fun cov -> USE_THEN "uu" (fun uu ->
    let fe = el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov))
    and pl = CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES cov) in
    let nuc = MATCH_MP
     (REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
       (CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism]
         (MATCH_MP CURVE_GLUED_NODE_UNIT_HOMOMORPHISM (CONJ fe pl))))) uu in
    CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "gx") (LABEL_TAC "sx"))
     (MATCH_MP (MATCH_MP CURVE_COVER_SP_SURJECTIVE cov) nuc))) THEN
  USE_THEN "sx" (SUBST1_TAC o SYM) THEN
  USE_THEN "gfs" (fun th -> USE_THEN "fr" (fun fr -> USE_THEN "gx" (fun gx ->
    SUBST1_TAC(SYM(MATCH_MP th (CONJ fr gx)))))) THEN
  (* the specialization of the Frobenius image of x *)
  USE_THEN "cov" (fun cov -> USE_THEN "afr" (fun afr ->
   USE_THEN "gx" (fun gx -> USE_THEN "uu" (fun uu -> USE_THEN "sx" (fun sx ->
    let th = MATCH_MP
     (MATCH_MP CURVE_COVER_AUTOMORPHISM_SP_NODE_UNIT (CONJ cov afr))
     (CONJ gx (CONJ uu sx)) in
    SUBST1_TAC(CONJUNCT1 th) THEN
    LABEL_TAC "upn" (REWRITE_RULE[] (CONJUNCT2 th))))))) THEN
  AP_TERM_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM CURVE_COVER_UNIT_PULLBACK_RESTRICTION] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; FORALL_IN_CURVE_COVER_NODES] THEN
  X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "em") THEN
  (* the crossing e' of the exchanged node: pe' e' is the crossing e *)
  USE_THEN "exc" (fun th -> USE_THEN "em" (fun em ->
    X_CHOOSE_THEN `e':num` (CONJUNCTS_THEN2 (LABEL_TAC "em'")
      (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")))
     (MATCH_MP th em))) THEN
  USE_THEN "e1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "upn" (fun th -> USE_THEN "em'" (fun em' ->
   USE_THEN "xfr" (fun xfr -> USE_THEN "e1" (fun e1 -> USE_THEN "e2" (fun e2 ->
    SUBST1_TAC
     (REWRITE_RULE[e1] (REWRITE_RULE[SYM e2]
       (REWRITE_RULE[MATCH_MP xfr em'] (MATCH_MP th em'))))))))) THEN
  (* phi on the unit u (exchanged node) *)
  REWRITE_TAC[RING_POW_SUBFIELD_GENERATED] THEN
  USE_THEN "pw" (MATCH_MP_TAC o REWRITE_RULE[x0nq_res_consts]) THEN
  MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
  USE_THEN "uu" (fun uu -> USE_THEN "em'" (fun em' -> USE_THEN "e2" (fun e2 ->
    ACCEPT_TAC(REWRITE_RULE[SYM e2] (MATCH_MP
     (CONJUNCT2(REWRITE_RULE
       [PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; UNIT_GROUP; IN_ELIM_THM;
        FORALL_IN_CURVE_COVER_NODES] uu)) em'))))));;

(* ========================================================================= *)
(* THE ROW ON THE FROBENIUS ELEMENTS AND THE STRUCTURE.                      *)
(* ========================================================================= *)

let X0NQ_SS_ROW_FROBENIUS_GM = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> ?gm. group_homomorphism
               (x0nq_res_glued k N q v red mm xs,
                x0nq_res_glued k N q v red mm xs) gm /\
             (!u. u IN group_carrier
                        (product_group (x0nq_res_nodes k q N mm xs)
                           (\s. unit_group (x0nq_res_consts k N v red)))
                  ==> gm (curve_glued_node_unit
                           (x0nq_res_consts k N v red,
                            x0_function_field k N) I
                           (x0nq_res_nodes k q N mm xs) u) =
                      curve_glued_node_unit
                        (x0nq_res_consts k N v red,x0_function_field k N)
                        I (x0nq_res_nodes k q N mm xs)
                        (RESTRICTION (x0nq_res_nodes k q N mm xs)
                           (\s. ring_pow (x0nq_res_consts k N v red)
                                  (u (SND s,FST s)) q))) /\
             (!frb x. is_frobenius_at (rational_field,k0) hq (v,m) q frb /\
                      x0nq_cover_good k k0 hq N q v red sp x
                      ==> x0nq_cover_sp k k0 hq N q v red sp mm xs
                            (IMAGE (frag_extend
                               (frag_of o
                                IMAGE (laurent_coeffmap (k0,k0) frb))) x) =
                          gm (x0nq_cover_sp k k0 hq N q v red sp mm xs x))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  MG_X8D_EXISTS_TAC "x0nq_glued_frobenius k q N v red mm xs" THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "set" (ACCEPT_TAC o MATCH_MP X0NQ_GLUED_FROBENIUS_HOMOMORPHISM);
    USE_THEN "set" (ACCEPT_TAC o MATCH_MP X0NQ_GLUED_FROBENIUS_NODE_UNIT);
    USE_THEN "set" (ACCEPT_TAC o MATCH_MP X0NQ_GLUED_FROBENIUS_SP)]);;

(* ------------------------------------------------------------------------- *)
(* The semistable specialization of J_0(N q) at q. For N <> 0, a prime q     *)
(* that does not divide N and every place (v,mm) of k over q: a field kr     *)
(* (the residue field), a function field lf over it with a Hecke action      *)
(* ep on its classes of degree 0, and the data gs, np, gm, wd, comp, sp,     *)
(* spN of jzero_semistable_specialization (FLT/toricdichotomy.ml)            *)
(* for J_0(N q) and J_0(N), with the inertia group and the Frobenius         *)
(* elements at (v,mm). The proof has three parts.                            *)
(* (1) In every setting: hecke_gen q keeps the good classes; the pair map    *)
(* under hecke_gen l, l prime not dividing N q, is given by a Hecke module   *)
(* on the residue curve for which the specialization of the covering by one  *)
(* chart is equivariant; the Hecke algebra keeps the good classes with       *)
(* trivial pair (the three theorems of FLT/mg_x0inst_ssopen.ml); and         *)
(* there is a map gm of the glued Pic0 with the two clauses of the Frobenius *)
(* transport (X0NQ_SS_ROW_FROBENIUS_GM).                                     *)
(* (2) Hence in every setting the rows x0nq_ss_rows hold for some ep, gm, io *)
(* and spx: the other rows are theorems (FLT/mg_x0inst_ssrows.ml and         *)
(* above; the Hecke module on the residue curve: FLT/                        *)
(* mg_x0inst_reshecke.ml; the component map under hecke_gen l: FLT/          *)
(* mg_x0inst_comphecke.ml; the prime torsion at a maximal ideal: FLT/        *)
(* mg_x0inst_primetorsion.ml).                                               *)
(* (3) The rows give the structure (FLT/mg_x0inst_ss.ml): the constants      *)
(* of the residue curve for kr, its function field for lf, the identity for  *)
(* hr, the exchange of the two places of a node for np, the width of the     *)
(* first place for wd, io after the component map for comp.                  *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SS_INST = prove
 (`!(k:B ring).
    !(h:real->B) (N:num) (q:num) v mm.
       qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
       ~(N = 0) /\ prime q /\ ~(q divides N) /\
       valuation_lies_over k (v,mm) q
       ==> ?(kr:(((1->num)->B->bool)#((1->num)->B->bool)->bool)ring)
            (lf:(((1->num)->B->bool)#((1->num)->B->bool)->bool)ring)
            hr ep gs np gm wd comp sp spN.
             field_extension (kr,lf) hr /\
             curve_has_principal_divisors (kr,lf) hr /\
             module hecke_alg (curve_pic0 (kr,lf) hr,ep) /\
             jzero_semistable_specialization
              (group_carrier
                (inertia_group (subfield_generated k {},k) I
                   (subring_generated k v) mm),
               is_frobenius_at (subfield_generated k {},k) I (v,mm) q,
               mg_jzero_act k) N q
              (jzero k h (N * q),hecke_module_bar k h (N * q))
              (jzero k h N,hecke_module_bar k h N)
              (kr,lf) hr ep (gs,np,gm,wd,comp,sp,spN)`,
  SUBGOAL_THEN
   `!(k:(B->bool) ring) (k0:B ring) (hq:real->B) N q v m (red:B->B->bool)
     abv sp sppic redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
      x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
        w2 r2 mm adom t1 t2 qe wd xs
      ==> ?ep gm io spx.
            x0nq_ss_rows k k0 hq N q v m red abv sp mm adom t1 wd xs
              ep gm io spx`
  MP_TAC THENL
   [SUBGOAL_THEN
     `!(k:(B->bool) ring) (k0:B ring) (hq:real->B) N q v m (red:B->B->bool)
       abv sp sppic redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
          w2 r2 mm adom t1 t2 qe wd xs
        ==> (!x. x0nq_cover_good k k0 hq N q v red sp x
                 ==> x0nq_cover_good k k0 hq N q v red sp
                       (hecke_module_bar k0 hq (N * q) (hecke_gen q) x)) /\
            (!ep. (!t y. t IN ring_carrier hecke_alg /\
                         y IN group_carrier (jzero k0 hq N)
                         ==> x0nq_chart_sp k0 hq N sp
                               (hecke_module_bar k0 hq N t y) =
                             ep t (x0nq_chart_sp k0 hq N sp y))
                  ==> !l x. prime l /\ ~(l divides N * q) /\
                            x0nq_cover_good k k0 hq N q v red sp x
                            ==> x0nq_cover_pair k k0 hq N q v red sp mm xs
                                  (hecke_module_bar k0 hq (N * q)
                                     (hecke_gen l) x) =
                                (ep (hecke_gen l)
                                   (FST (x0nq_cover_pair k k0 hq N q v red sp
                                           mm xs x)),
                                 ep (hecke_gen l)
                                   (SND (x0nq_cover_pair k k0 hq N q v red sp
                                           mm xs x)))) /\
            (!t x. t IN ring_carrier hecke_alg /\
                   x0nq_cover_good k k0 hq N q v red sp x /\
                   x0nq_cover_pair k k0 hq N q v red sp mm xs x =
                   (group_id (x0nq_res_pic0 k N v red),
                    group_id (x0nq_res_pic0 k N v red))
                   ==> x0nq_cover_pair k k0 hq N q v red sp mm xs
                         (hecke_module_bar k0 hq (N * q) t x) =
                       (group_id (x0nq_res_pic0 k N v red),
                        group_id (x0nq_res_pic0 k N v red))) /\
            (?gm. group_homomorphism
                    (x0nq_res_glued k N q v red mm xs,
                     x0nq_res_glued k N q v red mm xs) gm /\
                  (!u. u IN group_carrier
                             (product_group (x0nq_res_nodes k q N mm xs)
                                (\s. unit_group (x0nq_res_consts k N v red)))
                       ==> gm (curve_glued_node_unit
                                (x0nq_res_consts k N v red,
                                 x0_function_field k N) I
                                (x0nq_res_nodes k q N mm xs) u) =
                           curve_glued_node_unit
                             (x0nq_res_consts k N v red,x0_function_field k N)
                             I (x0nq_res_nodes k q N mm xs)
                             (RESTRICTION (x0nq_res_nodes k q N mm xs)
                                (\s. ring_pow (x0nq_res_consts k N v red)
                                       (u (SND s,FST s)) q))) /\
                  (!frb x. is_frobenius_at (rational_field,k0) hq (v,m) q
                             frb /\
                           x0nq_cover_good k k0 hq N q v red sp x
                           ==> x0nq_cover_sp k k0 hq N q v red sp mm xs
                                 (IMAGE (frag_extend
                                    (frag_of o
                                     IMAGE (laurent_coeffmap (k0,k0) frb)))
                                 x) =
                               gm (x0nq_cover_sp k k0 hq N q v red sp mm xs
                                     x)))`
    MP_TAC THENL
     [MP_TAC(INST_TYPE [`:B->bool`,`:A`] X0NQ_SS_ROW_FROBENIUS_GM) THEN
      DISCH_THEN(LABEL_TAC "frob") THEN
      REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "set" (ACCEPT_TAC o mg_x8d_at X0NQ_SS_ROW_GOOD_HECKE_ATQ);
        USE_THEN "set" (ACCEPT_TAC o mg_x8d_at X0NQ_SS_ROW_PAIR_HECKE_PRIME);
        USE_THEN "set" (fun th -> REPEAT GEN_TAC THEN
          DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o
            MATCH_MP (mg_x8d_at X0NQ_SS_ROW_TRIVIAL_PAIR_HECKE th)));
        USE_THEN "frob" (fun fr -> USE_THEN "set" (fun th ->
          ACCEPT_TAC(MATCH_MP fr th)))];
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "open") THEN
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
    USE_THEN "set" (fun th -> USE_THEN "open" (fun oth ->
      MP_TAC(MATCH_MP oth th))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "oq") (CONJUNCTS_THEN2
     (LABEL_TAC "oprl") (CONJUNCTS_THEN2 (LABEL_TAC "oprt")
       (CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "gmh")
         (CONJUNCTS_THEN2 (LABEL_TAC "gmu") (LABEL_TAC "gmf"))))))) THEN
    X0NQ_HECKE_FACTS_TAC THEN
    USE_THEN "set" (CHOOSE_THEN (LABEL_TAC "ioi") o
      mg_x8d_at X0NQ_SS_ROW_IO) THEN
    USE_THEN "set" (CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "sph")
      (LABEL_TAC "spg")) o mg_x8d_at X0NQ_SS_ROW_SP_EXTENSION) THEN
    (* the Hecke module on the residue curve *)
    MG_X8D_SUBGOAL_THEN "hecke_operators_commute_bar k0 hq N"
     (LABEL_TAC "cmn") THENL
     [MATCH_MP_TAC CB1_J0_COMM THEN USE_THEN "set" MP_TAC THEN
      X0NQ_JOIN_SETTING_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "set" (fun th -> USE_THEN "cmn" (fun a -> USE_THEN "cm" (fun b ->
      MP_TAC(MP (mg_x8d_inst X0NQ_RES_HECKE_MODULE th)
                (CONJ th (CONJ a b)))))) THEN
    DISCH_THEN(CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "epm")
      (LABEL_TAC "epe"))) THEN
    (* the Hecke algebra keeps the good classes *)
    MG_X8D_SUBGOAL_THEN
     "!t x. t IN ring_carrier hecke_alg /\\ \
            x0nq_cover_good k k0 hq N q v red sp x \
            ==> x0nq_cover_good k k0 hq N q v red sp \
                  (hecke_module_bar k0 hq (N * q) t x)"
     (LABEL_TAC "gdt") THENL
     [USE_THEN "set" (LABEL_TAC "gsub" o CONJUNCT1 o
        mg_x8d_at X0NQ_COVER_GOOD_FACTS) THEN
      USE_THEN "set" (LABEL_TAC "ghp" o
        mg_x8d_at X0NQ_SS_ROW_GOOD_HECKE_PRIME) THEN
      REPEAT STRIP_TAC THEN
      MG_X8D_SPECL_TAC
       ["jzero k0 hq (N * q)"; "hecke_module_bar k0 hq (N * q)";
        "{x | x0nq_cover_good k k0 hq N q v red sp x}"; "t"; "x"]
       HECKE_ALG_SMUL_SUBGROUP_OF_FORALL_GEN THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC
       [`l:num`;
        `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
      STRIP_TAC THEN ASM_CASES_TAC `l = q:num` THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "oq" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        USE_THEN "ghp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "gsub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    (* the rows *)
    MAP_EVERY MG_X8D_EXISTS_TAC ["ep"; "gm"; "io"; "spx"] THEN
    REWRITE_TAC[x0nq_ss_rows] THEN
    USE_THEN "set" (fun th -> REWRITE_TAC
     [mg_x8d_at X0NQ_SS_ROW_NODES th; mg_x8d_at X0NQ_SS_ROW_COMP th;
      mg_x8d_at X0NQ_SS_ROW_FROBENIUS_GOOD th;
      mg_x8d_at X0NQ_SS_ROW_ATQ_NODE_UNIT th;
      mg_x8d_at X0NQ_SS_ROW_TORSION th;
      mg_x8d_at X0NQ_SS_ROW_CHART_SP th]) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [(* the component map under hecke_gen l *)
      REWRITE_TAC[x0nq_cover_comp; x0nq_inertia_fixed; IN_ELIM_THM] THEN
      USE_THEN "set" (fun th -> USE_THEN "cm" (fun b ->
        ACCEPT_TAC(MP (mg_x8d_inst X0NQ_COMP_HECKE th) (CONJ th b))));
      (* the pair map under hecke_gen l *)
      USE_THEN "oprl" (fun th -> USE_THEN "epe" (fun a ->
        ACCEPT_TAC(MATCH_MP th a)));
      (* the torsion at a maximal ideal *)
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC EXISTS_PRIME_TORSION_OF_IS_MAXIMAL THEN
      MG_X8D_EXISTS_TAC "mi" THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
      ASM_REWRITE_TAC[MULT_EQ_0] THEN
      USE_THEN "pq" (fun th -> MESON_TAC[th; PRIME_0])];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "rows") THEN
  X_GEN_TAC `k0:B ring` THEN REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`hq:real->B`; `N:num`; `q:num`; `v:B->bool`; `m:B->bool`] THEN
  STRIP_TAC THEN
  (* over the rationals: algebraic, the Frobenius elements, the inertia *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`]
    QBAR_SETTING_RATIONAL_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `m:B->bool`;
                 `q:num`] QBAR_RATIONAL_IS_FROBENIUS_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`] QBAR_RATIONAL_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(last(CONJUNCTS th))]) THEN
  (* the setting and its rows *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
                 `m:B->bool`] X0NQ_JOIN_SETTING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (LABEL_TAC "set")) THEN
  USE_THEN "set" (fun th -> USE_THEN "rows" (fun r ->
    MP_TAC(MATCH_MP r th))) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN MP_TAC) THEN
  REWRITE_TAC[x0nq_ss_rows; X0NQ_COVER_PAIR_SP; x0nq_res_consts;
              x0nq_res_nodes; x0nq_res_glued; x0nq_res_pic0;
              x0nq_inertia_fixed; IN_ELIM_THM] THEN
  INTRO_TAC "h0a h0b epm fin pl dg1 sw gmh gmu cmh cmc cmk ioi c3 gdt gdf \
             sph spg prl prt gmf uq tor h9 s0h epe s0i s0s" THEN
  MAP_EVERY MG_X8D_ABBREV_TAC
   ["kbx = subfield_generated (x0_function_field k N) \
             (IMAGE (laurent_const k o red) v)";
    "fbx = x0_function_field k N";
    "gsx = curve_cover_nodes mm \
             (xs,(\\e. IMAGE (FST(arith_frob_c k q N)) (xs e)))";
    "cgx = FST (character_component_group {e | e < mm} wd)";
    "cgn = FST (character_component_group gsx \
                  (\\s. place_width_char k q N (FST s)))";
    "cmx = x0nq_cover_comp k k0 hq N q v red abv sp mm adom t1 wd";
    "jx = jzero k0 hq (N * q)";
    "gdx = x0nq_cover_good k k0 hq N q v red sp";
    "spc = x0nq_cover_sp k k0 hq N q v red sp mm xs"] THEN
  (* io is a homomorphism and reflects the identity *)
  USE_THEN "ioi" (fun th -> MP_TAC(REWRITE_RULE[GROUP_MONOMORPHISM_ALT]
    (MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ioh") (LABEL_TAC "iok")) THEN
  USE_THEN "ioh" (LABEL_TAC "ioid" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  (* on the classes fixed by inertia: io after the component map is the *)
  (* identity exactly on the good classes                               *)
  MG_X8D_SUBGOAL_THEN
   "!x. x IN group_carrier jx /\\ \
        (!sg. sg IN group_carrier \
                     (inertia_group (rational_field,k0) hq \
                        (subring_generated k0 v) m) \
              ==> IMAGE (frag_extend \
                    (frag_of o IMAGE (laurent_coeffmap (k0,k0) sg))) x = x) \
        ==> (io (cmx x) = group_id cgn <=> gdx x)"
   (LABEL_TAC "gdi") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "cmk" (fun th -> FIRST_ASSUM(fun a ->
      REWRITE_TAC[GSYM(MATCH_MP th a)])) THEN
    EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "iok" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "cmc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN USE_THEN "ioid" ACCEPT_TAC];
    ALL_TAC] THEN
  (* the witnesses *)
  MAP_EVERY MG_X8D_EXISTS_TAC
   ["kbx"; "fbx"; "I"; "ep"; "gsx"; "\\s. (SND s,FST s)"; "gm";
    "\\s. place_width_char k q N (FST s)"; "io o cmx"; "spx";
    "x0nq_chart_sp k0 hq N sp"] THEN
  REWRITE_TAC[jzero_semistable_specialization; smul_invariants;
              mg_jzero_act; IN_ELIM_THM; o_THM; PAIR] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [(* comp is a homomorphism on the classes fixed by inertia *)
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN MG_X8D_EXISTS_TAC "cgx" THEN
    ASM_REWRITE_TAC[];
    (* comp under hecke_gen l *)
    REPEAT GEN_TAC THEN INTRO_TAC "pl nd fx fy" THEN
    USE_THEN "c3" (fun th -> USE_THEN "pl" (fun a -> USE_THEN "nd" (fun b ->
      USE_THEN "fx" (fun c ->
        REWRITE_TAC[MATCH_MP th (CONJ a (CONJ b c))])))) THEN
    USE_THEN "ioh" (fun th ->
      MATCH_MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW th)) THEN
    USE_THEN "cmc" MATCH_MP_TAC THEN USE_THEN "fx" ACCEPT_TAC;
    (* the kernel of comp under the Hecke algebra *)
    REPEAT GEN_TAC THEN INTRO_TAC "tt fx fy cx" THEN
    USE_THEN "gdi" (fun th -> USE_THEN "fy" (fun a ->
      REWRITE_TAC[MATCH_MP th a])) THEN
    USE_THEN "gdt" MATCH_MP_TAC THEN
    USE_THEN "tt" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "gdi" (fun th -> USE_THEN "fx" (fun a ->
      REWRITE_TAC[GSYM(MATCH_MP th a)])) THEN
    USE_THEN "cx" ACCEPT_TAC;
    (* the kernel of comp under a Frobenius element *)
    REPEAT GEN_TAC THEN INTRO_TAC "ff fx fy cx" THEN
    USE_THEN "gdi" (fun th -> USE_THEN "fy" (fun a ->
      REWRITE_TAC[MATCH_MP th a])) THEN
    USE_THEN "gdf" MATCH_MP_TAC THEN
    USE_THEN "ff" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "gdi" (fun th -> USE_THEN "fx" (fun a ->
      REWRITE_TAC[GSYM(MATCH_MP th a)])) THEN
    USE_THEN "cx" ACCEPT_TAC;
    (* sp is a homomorphism on the classes fixed by inertia *)
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    USE_THEN "sph" ACCEPT_TAC;
    (* the pair of the specialization under hecke_gen l *)
    REPEAT GEN_TAC THEN INTRO_TAC "pl nd fx fy cx" THEN
    MG_X8D_SUBGOAL_THEN "gdx x" (LABEL_TAC "gx") THENL
     [USE_THEN "gdi" (fun th -> USE_THEN "fx" (fun a ->
        REWRITE_TAC[GSYM(MATCH_MP th a)])) THEN
      USE_THEN "cx" ACCEPT_TAC;
      ALL_TAC] THEN
    MG_X8D_SUBGOAL_THEN
     "gdx (hecke_module_bar k0 hq (N * q) (hecke_gen l) x)"
     (LABEL_TAC "gy") THENL
     [USE_THEN "gdt" MATCH_MP_TAC THEN
      USE_THEN "gx" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "pl" (fun th ->
        REWRITE_TAC[th; hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM]);
      ALL_TAC] THEN
    USE_THEN "spg" (fun th -> USE_THEN "gx" (fun a -> USE_THEN "gy" (fun b ->
      REWRITE_TAC[MATCH_MP th a; MATCH_MP th b]))) THEN
    USE_THEN "prl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    (* the trivial pair under the Hecke algebra *)
    REWRITE_TAC[PROD_GROUP] THEN
    REPEAT GEN_TAC THEN INTRO_TAC "tt fx fy cx px" THEN
    MG_X8D_SUBGOAL_THEN "gdx x" (LABEL_TAC "gx") THENL
     [USE_THEN "gdi" (fun th -> USE_THEN "fx" (fun a ->
        REWRITE_TAC[GSYM(MATCH_MP th a)])) THEN
      USE_THEN "cx" ACCEPT_TAC;
      ALL_TAC] THEN
    MG_X8D_SUBGOAL_THEN "gdx (hecke_module_bar k0 hq (N * q) t x)"
     (LABEL_TAC "gy") THENL
     [USE_THEN "gdt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "spg" (fun th -> USE_THEN "gy" (fun b ->
      REWRITE_TAC[MATCH_MP th b])) THEN
    USE_THEN "prt" MATCH_MP_TAC THEN
    USE_THEN "tt" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "gx" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "spg" (fun th -> USE_THEN "gx" (fun a ->
      REWRITE_TAC[GSYM(MATCH_MP th a)])) THEN
    USE_THEN "px" ACCEPT_TAC;
    (* the specialization under a Frobenius element *)
    REPEAT GEN_TAC THEN INTRO_TAC "ff fx fy cx" THEN
    MG_X8D_SUBGOAL_THEN "gdx x" (LABEL_TAC "gx") THENL
     [USE_THEN "gdi" (fun th -> USE_THEN "fx" (fun a ->
        REWRITE_TAC[GSYM(MATCH_MP th a)])) THEN
      USE_THEN "cx" ACCEPT_TAC;
      ALL_TAC] THEN
    MG_X8D_SUBGOAL_THEN
     "gdx (IMAGE (frag_extend \
            (frag_of o IMAGE (laurent_coeffmap (k0,k0) f))) x)"
     (LABEL_TAC "gy") THENL
     [USE_THEN "gdf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "spg" (fun th -> USE_THEN "gx" (fun a -> USE_THEN "gy" (fun b ->
      REWRITE_TAC[MATCH_MP th a; MATCH_MP th b]))) THEN
    USE_THEN "gmf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    (* the specialization under hecke_gen q on the node units *)
    REPEAT GEN_TAC THEN INTRO_TAC "fx fy cx uu sx" THEN
    MG_X8D_SUBGOAL_THEN "gdx x" (LABEL_TAC "gx") THENL
     [USE_THEN "gdi" (fun th -> USE_THEN "fx" (fun a ->
        REWRITE_TAC[GSYM(MATCH_MP th a)])) THEN
      USE_THEN "cx" ACCEPT_TAC;
      ALL_TAC] THEN
    MG_X8D_SUBGOAL_THEN
     "gdx (hecke_module_bar k0 hq (N * q) (hecke_gen q) x)"
     (LABEL_TAC "gy") THENL
     [USE_THEN "gdt" MATCH_MP_TAC THEN
      USE_THEN "gx" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "spg" (fun th -> USE_THEN "gy" (fun b ->
      REWRITE_TAC[MATCH_MP th b])) THEN
    USE_THEN "uq" MATCH_MP_TAC THEN
    USE_THEN "gx" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "uu" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "spg" (fun th -> USE_THEN "gx" (fun a ->
      REWRITE_TAC[GSYM(MATCH_MP th a)])) THEN
    USE_THEN "sx" ACCEPT_TAC;
    (* the torsion prime to q *)
    GEN_TAC THEN INTRO_TAC "fx pt cx sx" THEN
    MG_X8D_SUBGOAL_THEN "gdx x" (LABEL_TAC "gx") THENL
     [USE_THEN "gdi" (fun th -> USE_THEN "fx" (fun a ->
        REWRITE_TAC[GSYM(MATCH_MP th a)])) THEN
      USE_THEN "cx" ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "tor" MATCH_MP_TAC THEN
    USE_THEN "fx" (fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    USE_THEN "pt" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "gx" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "spg" (fun th -> USE_THEN "gx" (fun a ->
      REWRITE_TAC[GSYM(MATCH_MP th a)])) THEN
    USE_THEN "sx" ACCEPT_TAC]);;

the_interface := mg_x0inst_ssfrob_saved_interface;;
type_invention_error := mg_x0inst_ssfrob_saved_tie;;
