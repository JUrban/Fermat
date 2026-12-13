(* ========================================================================= *)
(* The poles of j on the q-expansion function field of Gamma_H(M) over an    *)
(* algebraically closed field k in which M is invertible are at most as      *)
(* many as the double cosets of Gamma_H(M) in SL2(Z) by the powers of T      *)
(* with -1 (CARD_POLES_JQ_QEXP_FIELD_GAMMAH_LE_CARD_DOUBLE_COSET): the       *)
(* third clause of the count of the places over 0, 1728 and infinity.        *)
(*                                                                           *)
(* The proof goes through the Tate curve in q^M over k((q)). Its M-torsion   *)
(* has a basis pb, pa and M^2 points (MODULAR_TATEBASE_TORSION_BASIS of      *)
(* FLT/mg_ram_poles_tate.ml), and the twist q -> zt q by a primitive         *)
(* M-th root of unity fixes pa and sends pb to pa + pb. The natural          *)
(* homomorphisms of the points of order M are the embeddings of the field    *)
(* into k((q)) with j going to j(q^M) (EXISTS_TATEBASE_EMBEDDINGS_QEXP_      *)
(* FIELD_GAMMAH: the theorem on the natural homomorphisms of a curve with    *)
(* transcendental j, read at the Tate curve over the Laurent series          *)
(* field). They are at least as many as the degree of the field over k(j)    *)
(* (FINRANK_ADJOIN_JQ_QEXP_FIELD_LE_CARD_EXTENSIONS_TATE: the degree is at   *)
(* most the index of the group with -1, which counts the classes of the      *)
(* points of order M modulo +-H), so every place at a pole of j is the       *)
(* place of an embedding (EXISTS_LAURENT_EMBEDDING_OF_POLE_PLACE_QEXP_       *)
(* FIELD_GAMMAH, by CURVE_POLE_PLACES_LAURENT_EMBEDDINGS). The place of the  *)
(* point pb^c pa^d of the bottom row (c,d) of a matrix does not change       *)
(* under Gamma_H(M) from the left, under -1, and under T from the right,     *)
(* where the twist acts; the count is GROUP_DOUBLE_COSETS_CARD_GE.           *)
(* ========================================================================= *)

let mg_ram_poles_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_mod_generic.ml";;
needs "FLT/mg_ram_poles_tate.ml";;
needs "FLT/mg_ram_poles_base.ml";;
needs "FLT/mg_ram_cosets.ml";;
needs "FLT/mg_ffk_index.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ram_classes.ml";;
type_invention_error := false;;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/coprimelift.ml";;
type_invention_error := false;;
needs "FLT/mg_good_orbcount.ml";;
needs "FLT/mg_mod_galois.ml";;
needs "FLT/modcurve_lambdasplit.ml";;
needs "FLT/modcurve_tatej.ml";;
needs "FLT/modcurve_jqprimeadjoin.ml";;
type_invention_error := false;;
needs "FLT/mg_mod_descent.ml";;
type_invention_error := false;;
needs "FLT/xhdrdiamondfrob.ml";;
type_invention_error := true;;

let mg_ram_poles_saved_interface = !the_interface;;
prioritize_real();; prioritize_num();; prioritize_int();;

(* Terms with the type of Laurent series written Z, and with qe, lc, lf, jq, *)
(* tw, lo for laurent_qexpand k M, laurent_const k, laurent_field k,         *)
(* modular_jq k, laurent_qtwist k zt, laurent_ord k.                         *)

let mgrp_lq tm =
  subst [`laurent_qexpand (k:A ring) M`,mgrpb_lz `qe:Z->Z`;
         `laurent_const (k:A ring)`,mgrpb_lz `lc:A->Z`;
         `laurent_field (k:A ring)`,mgrpb_lz `lf:Z ring`;
         `modular_jq (k:A ring)`,mgrpb_lz `jq:Z`;
         `laurent_qtwist (k:A ring) zt`,mgrpb_lz `tw:Z->Z`;
         `laurent_ord (k:A ring)`,mgrpb_lz `lo:Z->int`] (mgrpb_lz tm);;

(* ------------------------------------------------------------------------- *)
(* The embeddings of the field of Gamma_H(M) into k((q)) with j going to     *)
(* j(q^M): the natural homomorphisms of the points of order M of the Tate    *)
(* curve in q^M, which is the Tate curve in q carried along q -> q^M. They   *)
(* commute with the automorphisms of k((q)) over k((q^M)), do not change     *)
(* under the multiplication by +-h, h in H, are equal only for points that   *)
(* differ so, and every such embedding is one of them.                       *)
(* ------------------------------------------------------------------------- *)

let EXISTS_TATEBASE_EMBEDDINGS_QEXP_FIELD_GAMMAH = prove
 (`!(k:A ring) M (H:num->bool).
     algebraically_closed_field k /\ ~(M = 0) /\
     ~(ring_char k divides M) /\ zmod_unit_subgroup M H /\
     modular_jq k IN ring_carrier(qexp_function_field_c k (gammaH M H)) /\
     FINITE {P | P IN ec_points (modular_tatebase k M) /\
                 group_pow (ec_group (modular_tatebase k M)) P M = NONE} /\
     CARD {P | P IN ec_points (modular_tatebase k M) /\
               group_pow (ec_group (modular_tatebase k M)) P M = NONE} =
     M EXP 2
     ==> ?Ps.
          (!P. P IN ec_points (modular_tatebase k M) /\
               group_element_order (ec_group (modular_tatebase k M)) P = M
               ==> ring_homomorphism
                    (qexp_function_field_c k (gammaH M H),laurent_field k)
                    (Ps P) /\
                   (!c. c IN ring_carrier k
                        ==> Ps P (laurent_const k c) = laurent_const k c) /\
                   Ps P (modular_jq k) =
                   laurent_qexpand k M (modular_jq k)) /\
          (!sg P y.
               sg IN group_carrier
                      (galois_group (laurent_field k,laurent_field k)
                                    (laurent_qexpand k M)) /\
               P IN ec_points (modular_tatebase k M) /\
               group_element_order (ec_group (modular_tatebase k M)) P = M /\
               y IN ring_carrier(qexp_function_field_c k (gammaH M H))
               ==> Ps (ec_map sg P) y = sg (Ps P y)) /\
          (!u P y.
               (?h. h IN H /\
                    ((&u:int == &h) (mod &M) \/
                     (&u:int == -- &h) (mod &M))) /\
               P IN ec_points (modular_tatebase k M) /\
               group_element_order (ec_group (modular_tatebase k M)) P = M /\
               y IN ring_carrier(qexp_function_field_c k (gammaH M H))
               ==> Ps (group_pow (ec_group (modular_tatebase k M)) P u)
                      y =
                   Ps P y) /\
          (!P P'.
               P IN ec_points (modular_tatebase k M) /\
               group_element_order (ec_group (modular_tatebase k M)) P = M /\
               P' IN ec_points (modular_tatebase k M) /\
               group_element_order (ec_group (modular_tatebase k M)) P' =
               M /\
               (!y. y IN ring_carrier(qexp_function_field_c k (gammaH M H))
                    ==> Ps P' y = Ps P y)
               ==> ?u h. h IN H /\
                         ((&u:int == &h) (mod &M) \/
                          (&u:int == -- &h) (mod &M)) /\
                         P' = group_pow (ec_group (modular_tatebase k M))
                                        P u) /\
          (!psi. ring_homomorphism
                  (qexp_function_field_c k (gammaH M H),laurent_field k)
                  psi /\
                 (!c. c IN ring_carrier k
                      ==> psi (laurent_const k c) = laurent_const k c) /\
                 psi (modular_jq k) = laurent_qexpand k M (modular_jq k)
                 ==> ?P. P IN ec_points (modular_tatebase k M) /\
                         group_element_order
                          (ec_group (modular_tatebase k M)) P = M /\
                         !y. y IN ring_carrier
                                   (qexp_function_field_c k (gammaH M H))
                             ==> Ps P y = psi y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(REWRITE_RULE[GSYM modular_tatebase; GSYM modular_tatelaurent]
   (ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`;
      `laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
      `laurent_const (k:A ring)`; `laurent_qexpand (k:A ring) M`;
      `ring_1 (laurent_field (k:A ring))`;
      `ring_0 (laurent_field (k:A ring))`;
      `ring_0 (laurent_field (k:A ring))`;
      `laurent_ofint (k:A ring) modular_tatea4`;
      `laurent_ofint (k:A ring) modular_tatea6`]
     EXISTS_NATURAL_DIAMOND_ALGHOM_QEXP_FIELD_GAMMAH_OF_TRANSC_J)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM_EQ_0; LAURENT_FIELD; LAURENT_CONST;
                 RING_HOMOMORPHISM_LAURENT_QEXPAND; RING_1; RING_0;
                 LAURENT_OFINT_CARRIER; MODULAR_TATELAURENT_JINV] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPEC `k:A ring` MODULAR_TATELAURENT_ELLIPTIC) THEN
      ASM_SIMP_TAC[FIELD_UNIT; LAURENT_FIELD];
      ASM_SIMP_TAC[MODULAR_JQ_TRANSCENDENTAL]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i l))
     ["c1",0; "c2",1; "c4",3; "c5",4; "c6",5]) THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "c1" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    ASM_SIMP_TAC[MODULAR_TATELAURENT_JINV; LAURENT_QEXPAND_CONST];
    USE_THEN "c2" MATCH_ACCEPT_TAC;
    USE_THEN "c4" MATCH_ACCEPT_TAC;
    USE_THEN "c5" MATCH_ACCEPT_TAC;
    GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "c6" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULAR_TATELAURENT_JINV; LAURENT_QEXPAND_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* The field of Gamma_H(M) has at least as many embeddings into k((q)) over  *)
(* j -> j(q^M) as its degree over k(j): the degree is at most the index of   *)
(* the group with -1, which is the number of the classes of the points of    *)
(* order M modulo +-H, and points in different classes give different        *)
(* embeddings.                                                               *)
(* ------------------------------------------------------------------------- *)

let FINRANK_ADJOIN_JQ_QEXP_FIELD_LE_CARD_EXTENSIONS_TATE =
  prove
 (`!(k:A ring) M (H:num->bool).
     algebraically_closed_field k /\ ~(M = 0) /\
     ~(ring_char k divides M) /\ zmod_unit_subgroup M H /\
     modular_jq k IN ring_carrier(qexp_function_field_c k (gammaH M H))
     ==> finite_extension
          (subfield_generated (qexp_function_field_c k (gammaH M H))
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
           qexp_function_field_c k (gammaH M H)) I /\
         extension_degree
          (subfield_generated (qexp_function_field_c k (gammaH M H))
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
           qexp_function_field_c k (gammaH M H)) I <=
         CARD(ring_homomorphism_extensions
               (subfield_generated (qexp_function_field_c k (gammaH M H))
                 (modular_jq k INSERT
                  IMAGE (laurent_const k) (ring_carrier k)),
                qexp_function_field_c k (gammaH M H),laurent_field k)
               (I,laurent_qexpand k M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `zt:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `zt:A`]
    MODULAR_TATEBASE_TORSION_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [mgrpb_lz `pa:(Z#Z)option`; mgrpb_lz `pb:(Z#Z)option`] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i l))
     ["pac",0; "pbc",1; "pam",2; "pbm",3; "bas",4; "tfin",5; "tcard",6]) THEN
  MP_TAC(SPECL [`k:A ring`; `M:num`; `H:num->bool`]
    EXISTS_TATEBASE_EMBEDDINGS_QEXP_FIELD_GAMMAH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?hp. !u. (?t. t IN (H:num->bool) /\
                  ((&u:int == &t) (mod &M) \/ (&u:int == -- &t) (mod &M))) <=>
             u IN hp`
  (X_CHOOSE_THEN `hp:num->bool` (LABEL_TAC "hpd")) THENL
   [EXISTS_TAC
     `{u | ?t. t IN (H:num->bool) /\
               ((&u:int == &t) (mod &M) \/ (&u:int == -- &t) (mod &M))}` THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "hpd" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] MODULAR_TATEBASE_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] MODULAR_TATEBASE_ABELIAN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `gt = ec_group (modular_tatebase (k:A ring) M)` THEN
  DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car" o SYM)
   (CONJUNCTS_THEN2 (LABEL_TAC "idn") (K ALL_TAC))) THEN
  USE_THEN "car" (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th] THEN
    LABEL_TAC "carr" th) THEN
  DISCH_THEN(X_CHOOSE_THEN (mgrpb_lz `Ps:(Z#Z)option->Z->Z`) (fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i l))
     ["c1",0; "c4",2; "c5",3; "c6",4])) THEN
  MP_TAC(ISPECL [`k:A ring`; `gammaH M H`] QEXP_FIELD_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (qexp_function_field_c k (gammaH M H),laurent_field (k:A ring))
     (laurent_qexpand k M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `gammaH M H`;
    `{x | x IN gammaH M H \/ mat2_neg x IN gammaH M H}`]
   FINRANK_ADJOIN_JQ_QEXP_FIELD_LE_INDEX_OF_ALGCLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMAH_SL2Z_ARITHMETIC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[mg_good_orbcount_pm] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
    REWRITE_TAC[GSYM MAT2_TPOW_1] THEN
    MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN
    ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  ABBREV_TAC `fh = qexp_function_field_c (k:A ring) (gammaH M H)` THEN
  ABBREV_TAC
   `kx = subfield_generated fh
          (modular_jq (k:A ring) INSERT
           IMAGE (laurent_const k) (ring_carrier k))` THEN
  ABBREV_TAC
   `ext = ring_homomorphism_extensions
           (kx,fh,laurent_field (k:A ring)) (I,laurent_qexpand k M)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "degle")) THEN
  MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMAH_PLUS_MINUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL
   [mgrpb_lz `gt:((Z#Z)option)group`; `M:num`; `H:num->bool`;
    mgrpb_lz `pb:(Z#Z)option`; mgrpb_lz `pa:(Z#Z)option`]
   TORSION_CLASSES_CARD_INDEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   (mgrpb_lz
     `xs = {s | ?tq. tq IN group_carrier (gt:((Z#Z)option)group) /\
                     group_element_order gt tq = M /\
                     s = {group_pow gt tq u | u IN hp}}`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    USE_THEN "degle" (fun dl ->
      LABEL_TAC "degxs" (REWRITE_RULE[SYM th] dl)))) THEN
  MP_TAC(ISPECL [`M:num`; `H:num->bool`; `hp:num->bool`]
    ZMOD_UNIT_SUBGROUP_PM_CLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `field fh /\
    ring_homomorphism (k:A ring,fh) (laurent_const k) /\
    ring_homomorphism (kx,fh) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN ring_carrier kx /\
    (!c. c IN ring_carrier k ==> laurent_const k c IN ring_carrier kx)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kx" THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mgrp_lq
     `!P. P IN group_carrier (gt:((Z#Z)option)group) /\
          group_element_order gt P = M
          ==> !y. y IN ring_carrier (kx:Z ring)
                  ==> (Ps:(Z#Z)option->Z->Z) P y = (qe:Z->Z) y`)
  (LABEL_TAC "agr") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "c1" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    MP_TAC(ISPECL
     [mgrpb_lz `(Ps:(Z#Z)option->Z->Z) P`; `laurent_qexpand (k:A ring) M`;
      mgrpb_lz `fh:Z ring`; `laurent_field (k:A ring)`;
      `modular_jq (k:A ring) INSERT
       IMAGE (laurent_const k) (ring_carrier k)`]
     RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mgrpb_lz
     `!P. P IN group_carrier (gt:((Z#Z)option)group) /\
          group_element_order gt P = M
          ==> RESTRICTION (ring_carrier (fh:Z ring))
                          ((Ps:(Z#Z)option->Z->Z) P) IN
              (ext:(Z->Z)->bool)`)
  (LABEL_TAC "emb") THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "ext" THEN
    MATCH_MP_TAC RESTRICTION_IN_RING_HOMOMORPHISM_EXTENSIONS THEN
    ASM_REWRITE_TAC[I_THM] THEN CONJ_TAC THENL
     [USE_THEN "c1" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
      SIMP_TAC[];
      USE_THEN "agr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mgrpb_lz
     `!ps. ps IN (ext:(Z->Z)->bool)
           ==> ?P. P IN group_carrier (gt:((Z#Z)option)group) /\
                   group_element_order gt P = M /\
                   ps = RESTRICTION (ring_carrier (fh:Z ring))
                                    ((Ps:(Z#Z)option->Z->Z) P)`)
  (LABEL_TAC "allext") THENL
   [EXPAND_TAC "ext" THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM; IN_EXTENSIONAL;
                I_THM] THEN
    GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "c6" (MP_TAC o SPEC (mgrpb_lz `ps:Z->Z`)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    REWRITE_TAC[RESTRICTION] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (mgrpb_lz `FINITE (ext:(Z->Z)->bool)`) ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     (mgrpb_lz
       `IMAGE (\P. RESTRICTION (ring_carrier (fh:Z ring))
                               ((Ps:(Z#Z)option->Z->Z) P))
              {R | R IN group_carrier (gt:((Z#Z)option)group) /\
                   group_pow gt R M = NONE}`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC (mgrpb_lz `ps:Z->Z`) THEN DISCH_TAC THEN
    USE_THEN "allext" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (mgrpb_lz `P:(Z#Z)option`) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [mgrpb_lz `gt:((Z#Z)option)group`; mgrpb_lz `P:(Z#Z)option`; `M:num`]
     GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  ABBREV_TAC
   (mgrpb_lz
     `rp = \s. @tq. tq IN group_carrier (gt:((Z#Z)option)group) /\
                    group_element_order gt tq = M /\
                    s = {group_pow gt tq u | u IN hp}`) THEN
  SUBGOAL_THEN
   (mgrpb_lz
     `!s. s IN (xs:((Z#Z)option->bool)->bool)
          ==> rp s IN group_carrier (gt:((Z#Z)option)group) /\
              group_element_order gt (rp s) = M /\
              {group_pow gt (rp s) u | u IN hp} = s`)
  (LABEL_TAC "rpp") THENL
   [GEN_TAC THEN EXPAND_TAC "xs" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     (mgrpb_lz
       `rp s IN group_carrier (gt:((Z#Z)option)group) /\
        group_element_order gt (rp s) = M /\
        s = {group_pow gt (rp s) u | u IN hp}`)
    MP_TAC THENL
     [EXPAND_TAC "rp" THEN REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
      FIRST_ASSUM ACCEPT_TAC;
      SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mgrpb_lz
     `!s s'. s IN (xs:((Z#Z)option->bool)->bool) /\ s' IN xs /\
             RESTRICTION (ring_carrier (fh:Z ring))
                         ((Ps:(Z#Z)option->Z->Z) (rp s)) =
             RESTRICTION (ring_carrier fh) (Ps (rp s'))
             ==> s = s'`)
  (LABEL_TAC "inj") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "req"))) THEN
    USE_THEN "rpp" (fun th ->
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th) THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    USE_THEN "c5" (MP_TAC o SPECL
     [mgrpb_lz `(rp:((Z#Z)option->bool)->(Z#Z)option) s`;
      mgrpb_lz `(rp:((Z#Z)option->bool)->(Z#Z)option) s'`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "req" (MP_TAC o C AP_THM (mgrpb_lz `y:Z`)) THEN
      REWRITE_TAC[RESTRICTION] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `h:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "rps"))))) THEN
    SUBGOAL_THEN `(u:num) IN hp` ASSUME_TAC THENL
     [USE_THEN "hpd" (fun th -> REWRITE_TAC[GSYM th]) THEN
      EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mgrpb_lz
       `(rp:((Z#Z)option->bool)->(Z#Z)option) s' IN
        {group_pow (gt:((Z#Z)option)group) (rp s) u | u IN hp}`)
    MP_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `u:num` THEN
      REMOVE_THEN "rps" (fun th -> ASM_REWRITE_TAC[th]);
      REMOVE_THEN "rps" (K ALL_TAC)] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [mgrpb_lz `gt:((Z#Z)option)group`; `M:num`; `hp:num->bool`;
      mgrpb_lz `(rp:((Z#Z)option->bool)->(Z#Z)option) s`;
      mgrpb_lz `(rp:((Z#Z)option->bool)->(Z#Z)option) s'`]
     GROUP_POW_ORBIT_EQ) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mgrpb_lz
     `CARD (xs:((Z#Z)option->bool)->bool) <= CARD (ext:(Z->Z)->bool)`)
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [mgrpb_lz
       `\s. RESTRICTION (ring_carrier (fh:Z ring))
             ((Ps:(Z#Z)option->Z->Z)
              ((rp:((Z#Z)option->bool)->(Z#Z)option) s))`;
      mgrpb_lz `xs:((Z#Z)option->bool)->bool`] CARD_IMAGE_INJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "emb" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC (mgrpb_lz `CARD (xs:((Z#Z)option->bool)->bool)`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Every place of the field of Gamma_H(M) at which j has a pole is the       *)
(* place of an embedding into k((q)) over k with j going to j(q^M).          *)
(* ------------------------------------------------------------------------- *)

let EXISTS_LAURENT_EMBEDDING_OF_POLE_PLACE_QEXP_FIELD_GAMMAH =
  prove
 (`!(k:A ring) M (H:num->bool) w.
     algebraically_closed_field k /\ ~(M = 0) /\
     ~(ring_char k divides M) /\ zmod_unit_subgroup M H /\
     modular_jq k IN ring_carrier(qexp_function_field_c k (gammaH M H)) /\
     curve_place (k,qexp_function_field_c k (gammaH M H))
                 (laurent_const k) w /\
     curve_ord (qexp_function_field_c k (gammaH M H)) w (modular_jq k) < &0
     ==> ?ps. ring_homomorphism
               (qexp_function_field_c k (gammaH M H),laurent_field k) ps /\
              (!c. c IN ring_carrier k
                   ==> ps (laurent_const k c) = laurent_const k c) /\
              ps (modular_jq k) = laurent_qexpand k M (modular_jq k) /\
              w = {y | y IN ring_carrier
                             (qexp_function_field_c k (gammaH M H)) /\
                       (y = ring_0 (laurent_field k) \/
                        &0 <= laurent_ord k (ps y))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`k:A ring`; `M:num`; `H:num->bool`]
    FINRANK_ADJOIN_JQ_QEXP_FIELD_LE_CARD_EXTENSIONS_TATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `gammaH M H`] QEXP_FIELD_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (qexp_function_field_c k (gammaH M H),laurent_field (k:A ring))
     (laurent_qexpand k M) /\
    ring_0 (qexp_function_field_c k (gammaH M H)) =
    ring_0 (laurent_field (k:A ring))`
  MP_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; CONJUNCT2 SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  ABBREV_TAC `fh = qexp_function_field_c (k:A ring) (gammaH M H)` THEN
  ABBREV_TAC
   `kx = subfield_generated fh
          (modular_jq (k:A ring) INSERT
           IMAGE (laurent_const k) (ring_carrier k))` THEN
  STRIP_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN ring_carrier kx /\
    (!c. c IN ring_carrier k ==> laurent_const k c IN ring_carrier kx)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kx" THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
    ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; mgrpb_lz `fh:Z ring`; `laurent_const (k:A ring)`;
    `modular_jq (k:A ring)`; `laurent_qexpand (k:A ring) M`]
   CURVE_POLE_PLACES_LAURENT_EMBEDDINGS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "kx" THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
      MP_TAC(ISPEC `k:A ring` LAURENT_ORD_MODULAR_JQ) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[LAURENT_ORD_QEXPAND; MODULAR_JQ] THEN
      UNDISCH_TAC `~(M = 0)` THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      MP_TAC(SPEC `M:num` INT_POS) THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC (mgrpb_lz `w:Z->bool`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM; I_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]);;

(* ------------------------------------------------------------------------- *)
(* The poles of j. The place of a point P of order M of the Tate curve is    *)
(* the set of the elements whose image under the embedding of P is a power   *)
(* series. To a matrix x of SL2(Z) belongs the point pb^c pa^d of its        *)
(* bottom row. The place does not change under Gamma_H(M) from the left      *)
(* (the point is multiplied by an element of H), under -1 (the inverse       *)
(* point is a multiple by an element of +-H) and under T from the right      *)
(* (the point goes to its image under the twist q -> zt q, an automorphism   *)
(* of k((q)) over k((q^M)) that keeps the orders); every pole place is the   *)
(* place of an embedding, so of a point, so of a matrix.                     *)
(* ------------------------------------------------------------------------- *)

let CARD_POLES_JQ_QEXP_FIELD_GAMMAH_LE_CARD_DOUBLE_COSET =
  prove
 (`!M (H:num->bool) (k:A ring) sinf.
     ~(M = 0) /\ zmod_unit_subgroup M H /\
     algebraically_closed_field k /\ ~(ring_char k divides M) /\
     modular_jq k IN ring_carrier(qexp_function_field_c k (gammaH M H)) /\
     FINITE sinf /\
     (!w. w IN sinf <=>
          curve_place (k,qexp_function_field_c k (gammaH M H))
                      (laurent_const k) w /\
          curve_ord (qexp_function_field_c k (gammaH M H)) w
            (modular_jq k) < &0)
     ==> CARD sinf <=
         CARD {group_setmul modular_group
                 (right_coset modular_group (gammaH M H) x)
                 {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                  y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
               x IN group_carrier modular_group}`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "m0 hsub ac chr jq fin sdef" THEN
  USE_THEN "ac"
   (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `zt:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_pow k (zt:A) M = ring_1 k /\ ~(zt = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `zt:A`; `M:num`] RING_ORDER_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `M:num`) THEN
    REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow k (ring_0 k) M = ring_1 (k:A ring)` THEN
    ASM_SIMP_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `zt:A`]
    MODULAR_TATEBASE_TORSION_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [mgrpb_lz `pa:(Z#Z)option`; mgrpb_lz `pb:(Z#Z)option`] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i l))
     ["pac",0; "pbc",1; "pam",2; "pbm",3; "bas",4; "tfin",5; "tcard",6;
      "twa",7; "twb",8]) THEN
  MP_TAC(SPECL [`k:A ring`; `M:num`; `H:num->bool`]
    EXISTS_TATEBASE_EMBEDDINGS_QEXP_FIELD_GAMMAH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?hp. !u. (?t. t IN (H:num->bool) /\
                  ((&u:int == &t) (mod &M) \/ (&u:int == -- &t) (mod &M))) <=>
             u IN hp`
  (X_CHOOSE_THEN `hp:num->bool` (LABEL_TAC "hpd")) THENL
   [EXISTS_TAC
     `{u | ?t. t IN (H:num->bool) /\
               ((&u:int == &t) (mod &M) \/ (&u:int == -- &t) (mod &M))}` THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "hpd" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `zt:A`]
    MODULAR_TATEBASE_QTWIST_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] MODULAR_TATEBASE_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] MODULAR_TATEBASE_ABELIAN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `gt = ec_group (modular_tatebase (k:A ring) M)` THEN
  DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car" o SYM)
   (CONJUNCTS_THEN2 (LABEL_TAC "idn" o SYM) (K ALL_TAC))) THEN
  DISCH_THEN(LABEL_TAC "twhom") THEN
  USE_THEN "car" (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th] THEN
    LABEL_TAC "carr" th) THEN
  REMOVE_THEN "idn" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  DISCH_THEN(X_CHOOSE_THEN (mgrpb_lz `Ps:(Z#Z)option->Z->Z`) (fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i l))
     ["c1",0; "c2",1; "c4",2; "c6",4])) THEN
  ABBREV_TAC `fh = qexp_function_field_c (k:A ring) (gammaH M H)` THEN
  MP_TAC(ISPECL [`M:num`; `H:num->bool`; `hp:num->bool`]
    ZMOD_UNIT_SUBGROUP_PM_CLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "hneg")))) THEN
  SUBGOAL_THEN `!h:num. h IN H ==> h IN hp` (LABEL_TAC "hh") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "hpd" (fun th -> REWRITE_TAC[GSYM th]) THEN
    EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mgrpb_lz
     `!i j i' j'.
        group_mul gt (group_zpow gt (pb:(Z#Z)option) i)
                     (group_zpow gt pa j) =
        group_mul gt (group_zpow gt pb i') (group_zpow gt pa j') <=>
        (i == i') (mod &M) /\ (j == j') (mod &M)`)
  (LABEL_TAC "pl") THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC TORSION_BASIS_ZPOW_EQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [mgrpb_lz `gt:((Z#Z)option)group`; `M:num`;
    mgrpb_lz `pb:(Z#Z)option`; mgrpb_lz `pa:(Z#Z)option`]
   TORSION_BASIS_ZPOW_COORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "span" o last o CONJUNCTS) THEN
  SUBGOAL_THEN
   (mgrpb_lz
     `!x. x IN group_carrier modular_group
          ==> group_mul gt (group_zpow gt (pb:(Z#Z)option) (x$2$1))
                           (group_zpow gt pa (x$2$2)) IN
              group_carrier gt /\
              group_element_order gt
               (group_mul gt (group_zpow gt pb (x$2$1))
                             (group_zpow gt pa (x$2$2))) = M`)
  (LABEL_TAC "ptc") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW];
      MATCH_MP_TAC TORSION_PLANE_ROW_ORDER THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mgrpb_lz
     `!R. R IN group_carrier gt /\ group_element_order gt R = M
          ==> ?x. x IN group_carrier modular_group /\
                  R = group_mul gt
                       (group_zpow gt (pb:(Z#Z)option) (x$2$1))
                       (group_zpow gt pa (x$2$2))`)
  (LABEL_TAC "ptex") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TORSION_PLANE_ROW_EXISTS THEN
    EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mgrp_lq
     `!(x:mat2). ec_map (tw:Z->Z)
           (group_mul gt (group_zpow gt (pb:(Z#Z)option) (x$2$1))
                         (group_zpow gt pa (x$2$2))) =
          group_mul gt
              (group_zpow gt pb ((ring_matrix_mul integer_ring x sl2_t)$2$1))
                       (group_zpow gt pa
                        ((ring_matrix_mul integer_ring x sl2_t)$2$2))`)
  (LABEL_TAC "twpt") THENL
   [GEN_TAC THEN REWRITE_TAC[MAT2_MUL_T_BOTTOM_ROW] THEN
    MP_TAC(ISPECL
     [mgrpb_lz `gt:((Z#Z)option)group`; mgrpb_lz `pb:(Z#Z)option`;
      mgrpb_lz `pa:(Z#Z)option`; `ec_map (laurent_qtwist (k:A ring) zt)`;
      `&1:int`; `&0:int`; `&1:int`; `&1:int`] TORSION_PLANE_HOM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_ZPOW_1; GROUP_ZPOW_0; GROUP_MUL_LID] THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[INT_MUL_LID; INT_MUL_LZERO; INT_ADD_RID]];
    ALL_TAC] THEN
  ABBREV_TAC
   (mgrpb_lz
     `pt (x:mat2) =
      group_mul gt (group_zpow gt (pb:(Z#Z)option) (x$2$1))
                   (group_zpow gt pa (x$2$2))`) THEN
  SUBGOAL_THEN
   `ring_isomorphism (laurent_field k,laurent_field k)
                     (laurent_qtwist (k:A ring) zt)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
    EXISTS_TAC `laurent_qtwist (k:A ring) (ring_inv k zt)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QTWIST; RING_INV; FIELD_INV_EQ_0;
                 LAURENT_QTWIST_QTWIST; FIELD_MUL_LINV; FIELD_MUL_RINV;
                 LAURENT_QTWIST_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_qexpand (k:A ring) M`; `laurent_field (k:A ring)`;
    `laurent_field (k:A ring)`; `laurent_qtwist (k:A ring) zt`]
   GALOIS_GROUP_RESTRICTED_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MP_TAC(ISPECL [`k:A ring`; `M:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC LAURENT_QTWIST_QEXPAND_ROOT_OF_UNITY THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    DISCH_THEN(LABEL_TAC "twg")] THEN
  SUBGOAL_THEN
   (mgrp_lq
     `!P. P IN group_carrier (gt:((Z#Z)option)group)
          ==> ec_map (\x. if x IN ring_carrier (lf:Z ring)
                          then (tw:Z->Z) x else x) P =
              ec_map tw P`)
  (LABEL_TAC "ecm") THENL
   [USE_THEN "carr" (fun th -> REWRITE_TAC[GSYM th]) THEN
    GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV) [IN] THEN
    REWRITE_TAC[modular_tatebase] THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[ec_map; FORALL_PAIR_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   (mgrp_lq
     `plf = \P. {y | y IN ring_carrier (fh:Z ring) /\
                     (y = ring_0 (lf:Z ring) \/
                      &0 <= (lo:Z->int) ((Ps:(Z#Z)option->Z->Z) P y))}`) THEN
  SUBGOAL_THEN
   (mgrp_lq
     `!P P'. (!y. y IN ring_carrier (fh:Z ring)
                  ==> (lo:Z->int) ((Ps:(Z#Z)option->Z->Z) P' y) =
                      lo (Ps P y))
             ==> (plf:(Z#Z)option->Z->bool) P' = plf P`)
  (LABEL_TAC "plfeq") THENL
   [EXPAND_TAC "plf" THEN REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    DISCH_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mgrpb_lz
     `!am x. am IN gammaH M H /\ x IN group_carrier modular_group
             ==> (plf:(Z#Z)option->Z->bool)
                 (pt (ring_matrix_mul integer_ring am x)) =
                 plf (pt x)`)
  (LABEL_TAC "inv1") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "plfeq" MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [mgrpb_lz `gt:((Z#Z)option)group`; mgrpb_lz `pb:(Z#Z)option`;
      mgrpb_lz `pa:(Z#Z)option`; `M:num`; `H:num->bool`; `am:mat2`;
      `x:mat2`] TORSION_PLANE_ROW_GAMMAH) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:num`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    GEN_TAC THEN DISCH_TAC THEN AP_TERM_TAC THEN
    USE_THEN "c4" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mgrpb_lz
     `!x. x IN group_carrier modular_group
          ==> (plf:(Z#Z)option->Z->bool) (pt (mat2_neg x)) = plf (pt x)`)
  (LABEL_TAC "inv2") THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "plfeq" MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [mgrpb_lz `gt:((Z#Z)option)group`; mgrpb_lz `pb:(Z#Z)option`;
      mgrpb_lz `pa:(Z#Z)option`; `x:mat2`] TORSION_PLANE_ROW_NEG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [mgrpb_lz `gt:((Z#Z)option)group`; `M:num`; `hp:num->bool`;
      mgrpb_lz `(pt:mat2->(Z#Z)option) x`;
      mgrpb_lz `(pt:mat2->(Z#Z)option) x`] GROUP_POW_ORBIT_INV) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `1` THEN
      ASM_SIMP_TAC[GROUP_POW_1];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    GEN_TAC THEN DISCH_TAC THEN AP_TERM_TAC THEN
    USE_THEN "c4" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mgrpb_lz
     `!x. x IN group_carrier modular_group
          ==> (plf:(Z#Z)option->Z->bool)
              (pt (ring_matrix_mul integer_ring x sl2_t)) =
              plf (pt x)`)
  (LABEL_TAC "inv3") THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "plfeq" MATCH_MP_TAC THEN
    X_GEN_TAC (mgrpb_lz `y:Z`) THEN DISCH_TAC THEN
    USE_THEN "c1" (MP_TAC o SPEC (mgrpb_lz `(pt:mat2->(Z#Z)option) x`)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     (mgrp_lq
       `(Ps:(Z#Z)option->Z->Z) (pt (x:mat2)) y IN ring_carrier (lf:Z ring)`)
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     (mgrp_lq
       `ec_map (\x. if x IN ring_carrier (lf:Z ring) then (tw:Z->Z) x else x)
               ((pt:mat2->(Z#Z)option) x) =
        pt (ring_matrix_mul integer_ring x sl2_t)`)
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "c2" (MP_TAC o SPECL
     [mgrp_lq `\x. if x IN ring_carrier (lf:Z ring) then (tw:Z->Z) x else x`;
      mgrpb_lz `(pt:mat2->(Z#Z)option) x`; mgrpb_lz `y:Z`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC LAURENT_ORD_QTWIST THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`modular_group`; mgrpb_lz `\x:mat2. (plf:(Z#Z)option->Z->bool) (pt x)`;
    `sl2_t`] GROUP_MUL_ZPOW_INVARIANT) THEN
  REWRITE_TAC[SL2Z_GROUP; MODULAR_GROUP_ZPOW_T] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM MAT2_TPOW_1; MODULAR_GROUP_TRANSLATION];
      USE_THEN "inv3" MATCH_ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "inv3n")] THEN
  SUBGOAL_THEN
   (mgrpb_lz
     `!x z. x IN group_carrier modular_group /\
            z IN
                {y | ?n. y = (ring_mat2 (&1) n (&0) (&1):mat2) \/
                 y = mat2_neg (ring_mat2 (&1) n (&0) (&1):mat2)}
            ==> (plf:(Z#Z)option->Z->bool)
                (pt (ring_matrix_mul integer_ring x z)) =
                plf (pt x)`)
  (LABEL_TAC "inv4") THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `n:int` (DISJ_CASES_THEN SUBST1_TAC))) THENL
     [ASM_SIMP_TAC[];
      REWRITE_TAC[MAT2_NEG_MUL_RIGHT] THEN
      SUBGOAL_THEN `ring_matrix_mul integer_ring x
          (ring_mat2 (&1) n (&0) (&1):mat2)
          IN group_carrier modular_group` ASSUME_TAC THENL
       [ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MODULAR_GROUP_TRANSLATION]; ALL_TAC]
       THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mgrpb_lz
     `!w. w IN (sinf:(Z->bool)->bool)
          ==> ?x. x IN group_carrier modular_group /\
              (plf:(Z#Z)option->Z->bool) (pt x) = w`)
  (LABEL_TAC "onto") THENL
   [GEN_TAC THEN USE_THEN "sdef" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `M:num`; `H:num->bool`; mgrpb_lz `w:Z->bool`]
      EXISTS_LAURENT_EMBEDDING_OF_POLE_PLACE_QEXP_FIELD_GAMMAH) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN (mgrpb_lz `ps:Z->Z`)
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    USE_THEN "c6" (MP_TAC o SPEC (mgrpb_lz `ps:Z->Z`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN (mgrpb_lz `P:(Z#Z)option`)
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "pp")))) THEN
    USE_THEN "ptex" (MP_TAC o SPEC (mgrpb_lz `P:(Z#Z)option`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "plf" THEN REWRITE_TAC[] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC (mgrpb_lz `y:Z`) THEN
    ASM_CASES_TAC (mgrpb_lz `(y:Z) IN ring_carrier (fh:Z ring)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`modular_group`; `gammaH M H`;
    `{y | ?n. y = (ring_mat2 (&1) n (&0) (&1):mat2) \/
      y = mat2_neg (ring_mat2 (&1) n (&0) (&1):mat2)}`;
    mgrpb_lz `\x:mat2. (plf:(Z#Z)option->Z->bool) (pt x)`;
    mgrpb_lz `sinf:(Z->bool)->bool`] GROUP_DOUBLE_COSETS_CARD_GE) THEN
  REWRITE_TAC[MODULAR_GROUP_MUL] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GAMMAH_SUBGROUP];
    REWRITE_TAC[SL2Z_GROUP; IN_ELIM_THM] THEN EXISTS_TAC `&0:int` THEN
    REWRITE_TAC[MAT2_TPOW_0];
    MATCH_MP_TAC SL2Z_DOUBLE_COSETS_FINITE THEN
    MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMAH_SL2Z_ARITHMETIC) THEN
    ASM_SIMP_TAC[];
    USE_THEN "inv1" MATCH_ACCEPT_TAC;
    USE_THEN "inv4" MATCH_ACCEPT_TAC;
    USE_THEN "onto" MATCH_ACCEPT_TAC]);;

the_interface := mg_ram_poles_saved_interface;;
type_invention_error := mg_ram_poles_saved_tie;;
