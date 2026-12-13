(* ========================================================================= *)
(* THE SEMISTABLE SPECIALIZATION OF J_0(N q) AT A PRIME q NOT DIVIDING N:    *)
(* THE ROWS ON THE HECKE OPERATORS AND THE FROBENIUS ELEMENTS.               *)
(*                                                                           *)
(* In the setting x0nq_join_setting (FLT/mg_x0inst_setting.ml), with         *)
(* U_l the image under hecke_gen l:                                          *)
(*  - X0NQ_SS_ROW_ATQ_NODE_UNIT: if the specialization of a good class x is  *)
(*    the node unit of u, the specialization of U_q x is the node unit of u  *)
(*    after the exchange of the two places of a node                         *)
(*    (CURVE_COVER_OPERATOR_NODE_UNIT_EXCHANGE at the Atkin-Lehner           *)
(*    involution, with X0NQ_HECKE_ATQ_SWAP_SP).                              *)
(*  - X0NQ_SS_ROW_FROBENIUS_GOOD: a Frobenius element at (v,m) maps good     *)
(*    classes to good classes (CURVE_COVER_AUTOMORPHISM_KEEPS_GOOD).         *)
(*  - X0NQ_SS_ROW_GOOD_HECKE_PRIME: for a prime l other than q, U_l maps     *)
(*    good classes to good classes (CURVE_COVER_CORRESPONDENCE_GOOD_CLASS at *)
(*    the correspondence of the tower).                                      *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_ssjoin_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_ssrows.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_reshecke.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_comphecke.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_primetorsion.ml";;
type_invention_error := true;;

let mg_x0inst_ssjoin_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A theorem "!k k0 .. xs. x0nq_join_setting k k0 .. xs ==> c" (or with more *)
(* antecedents beside the setting) at the data of a setting given as a       *)
(* theorem: the instance at the types of that setting.                       *)
(* ------------------------------------------------------------------------- *)

let mg_x8d_inst (th:thm) (set:thm) : thm =
  ISPECL (snd(strip_comb(concl set))) th;;

let mg_x8d_at (th:thm) (set:thm) : thm = MP (mg_x8d_inst th set) set;;

(* ------------------------------------------------------------------------- *)
(* The operator at q on a class whose specialization is a node unit.         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SS_ROW_ATQ_NODE_UNIT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> !x u. x0nq_cover_good k k0 hq N q v red sp x /\
              u IN group_carrier
                    (product_group (x0nq_res_nodes k q N mm xs)
                       (\s. unit_group (x0nq_res_consts k N v red))) /\
              x0nq_cover_sp k k0 hq N q v red sp mm xs x =
              curve_glued_node_unit
                (x0nq_res_consts k N v red,x0_function_field k N) I
                (x0nq_res_nodes k q N mm xs) u
              ==> x0nq_cover_sp k k0 hq N q v red sp mm xs
                    (hecke_module_bar k0 hq (N * q) (hecke_gen q) x) =
                  curve_glued_node_unit
                    (x0nq_res_consts k N v red,x0_function_field k N) I
                    (x0nq_res_nodes k q N mm xs)
                    (RESTRICTION (x0nq_res_nodes k q N mm xs)
                       (\s. u (SND s,FST s)))`,
  let op =
    let avs = fst(strip_forall
                (concl CURVE_COVER_OPERATOR_NODE_UNIT_EXCHANGE)) in
    GENL avs (MATCH_MP
      (TAUT `(a /\ b /\ c ==> d) ==> a /\ b ==> c ==> d`)
      (SPECL avs CURVE_COVER_OPERATOR_NODE_UNIT_EXCHANGE))
  and folds =
   [GSYM x0nq_cover_good; GSYM x0nq_cover_pair; GSYM x0nq_cover_sp;
    GSYM x0nq_res_glued; GSYM x0nq_res_pic0] in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  USE_THEN "set" (LABEL_TAC "rel" o MATCH_MP X0NQ_HECKE_ATQ_SWAP_SP) THEN
  USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  MG_X8D_SPECL_TAC
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "abv"; "sp"; "sppic";
    "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "mm"; "adom"; "t1"; "t2";
    "qe"; "wd"; "xs"] X0NQ_SWAP_AUTOMORPHISM THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pe:num->num` (LABEL_TAC "asw" o CONJUNCT1)) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "asw" (fun asw ->
    MP_TAC(MATCH_MP op (CONJ cov asw)))) THEN
  DISCH_THEN(MP_TAC o SPEC
   `hecke_module_bar (k0:B ring) (hq:real->B) (N * q) (hecke_gen q)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC folds THEN USE_THEN "rel" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[x0nq_cover_good; x0nq_cover_sp; x0nq_res_nodes;
              x0nq_res_consts] THEN
  DISCH_THEN(fun th -> REPEAT GEN_TAC THEN
    DISCH_THEN(fun h -> ACCEPT_TAC(CONJUNCT2(MATCH_MP th h)))));;

(* ------------------------------------------------------------------------- *)
(* A Frobenius element keeps the good classes.                               *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SS_ROW_FROBENIUS_GOOD = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> !frb x. is_frobenius_at (rational_field,k0) hq (v,m) q frb /\
                x0nq_cover_good k k0 hq N q v red sp x
                ==> x0nq_cover_good k k0 hq N q v red sp
                      (IMAGE (frag_extend
                         (frag_of o IMAGE (laurent_coeffmap (k0,k0) frb)))
                         x)`,
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  X_GEN_TAC `frb:B->B` THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fr") MP_TAC) THEN
  MG_X8D_SPECL_TAC ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"]
   X0N_BASE_FACTS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "chq")
     (CONJUNCTS_THEN2 (LABEL_TAC "ack") (K ALL_TAC))))) THEN
  MG_X8D_SPECL_TAC
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "abv"; "sp"; "sppic";
    "k"; "red"; "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "mm"; "adom";
    "t1"; "t2"; "qe"; "wd"; "xs"; "frb"] X0NQ_FROBENIUS_AUTOMORPHISM THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pe':num->num` (LABEL_TAC "afr" o CONJUNCT1)) THEN
  REWRITE_TAC[x0nq_cover_good] THEN
  USE_THEN "cov" (fun cov -> USE_THEN "afr" (fun afr ->
    MATCH_ACCEPT_TAC(MATCH_MP CURVE_COVER_AUTOMORPHISM_KEEPS_GOOD
      (CONJ cov afr)))));;

(* ------------------------------------------------------------------------- *)
(* For a prime l other than q (also l dividing N) hecke_gen l keeps the good *)
(* classes: the pull back along q -> q^l and the push forward along the      *)
(* inclusion are a correspondence of the coverings.                          *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SS_ROW_GOOD_HECKE_PRIME = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> !l x. prime l /\ ~(l = q) /\
              x IN group_carrier(jzero k0 hq (N * q)) /\
              x0nq_cover_good k k0 hq N q v red sp x
              ==> x0nq_cover_good k k0 hq N q v red sp
                    (hecke_module_bar k0 hq (N * q) (hecke_gen l) x)`,
  let e6 = REWRITE_RULE[curve_cover_correspondence]
             CURVE_COVER_CORRESPONDENCE_GOOD_CLASS in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pl") (CONJUNCTS_THEN2
   (LABEL_TAC "lq") (CONJUNCTS_THEN2 (LABEL_TAC "xj") (LABEL_TAC "gx")))) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`; `l:num`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   JZERO_HECKE_GEN_CLASS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "set" MP_TAC THEN
    X0NQ_JOIN_SETTING_TAC THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
    USE_THEN "pq" (fun th -> MESON_TAC[th; PRIME_0]);
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  X0NQ_TOWER_CORRESPONDENCE_TAC (fun corr ->
    MP_TAC(REWRITE_RULE[GSYM x0nq_cover_good] (MATCH_MP e6 corr))) THEN
  DISCH_THEN(MP_TAC o SPEC
   `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

the_interface := mg_x0inst_ssjoin_saved_interface;;
type_invention_error := mg_x0inst_ssjoin_saved_tie;;
