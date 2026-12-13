(* ========================================================================= *)
(* The fixed field of the action of Gamma_0(M) on the q-expansion function   *)
(* field of Gamma_H(M) by a diamond pullback.                                *)
(*                                                                           *)
(* The image of a pullback rho is a finite group of automorphisms of the     *)
(* field of Gamma_H(M); its order is the index of the kernel in Gamma_0(M),  *)
(* and the degree of the field over k(j) is at most the index of the kernel  *)
(* in SL_2(Z). Since the field of X_0(M) has degree psi(M) over k(j) and     *)
(* psi(M) is at least the index of Gamma_0(M), the fixed field of the image  *)
(* is the field of X_0(M) (DIAMOND_PULLBACK_FIXED_FIELD). The two theorems   *)
(* follow: an element fixed by all rho gm lies in the field of X_0(M), and   *)
(* for the pullback of the trivial group the field of Gamma_H(M) is the set  *)
(* of the elements fixed by rho gm, gm in Gamma_H(M).                        *)
(*                                                                           *)
(* The degree psi(M) of the field of X_0(M) over k(j) is                     *)
(* FINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_FIELD_FULLC_DEDEKIND_PSI of        *)
(* FLT/modcurve_fullcpsi.ml.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

let mg_dia_field_x0_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_dia_field.ml";;
needs "FLT/mg_ffk_joins.ml";;
needs "FLT/mg_ffk_index.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/modcurve_jqnmulprime.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/curveabelthm.ml";;
needs "FLT/curvepic0finite.ml";;
needs "FLT/curvetaterank.ml";;
needs "FLT/modcurve_cuspinftybar.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/modcurve_sbmain.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x1.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fullcpsi.ml";;
type_invention_error := true;;

let mg_dia_field_x0_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The fixed field of the image of a pullback is the field of X_0(M), and    *)
(* the field of Gamma_H(M) is Galois over it with that image as its group.   *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_PULLBACK_FIXED_FIELD = prove
 (`!(k:A ring) M (H:num->bool) rho.
     field k /\ ~(M = 0) /\ ~(ring_of_num k M = ring_0 k) /\
     zmod_unit_subgroup M H /\
     (!gm. gm IN congruence_subgroup_0 M
           ==> rho gm IN group_carrier
                 (galois_group (k,qexp_function_field_c k (gammaH M H))
                               (laurent_const k))) /\
     (!gm gm'. gm IN congruence_subgroup_0 M /\ gm' IN congruence_subgroup_0 M
               ==> rho (ring_matrix_mul integer_ring gm gm') =
                   rho gm o rho gm') /\
     is_diamond_pullback_mod_l k M H rho
     ==> fixed_field (qexp_function_field_c k (gammaH M H))
                     (IMAGE rho (congruence_subgroup_0 M)) =
         ring_carrier(x0_function_field_full k M) /\
         galois_extension
          (subfield_generated (qexp_function_field_c k (gammaH M H))
             (fixed_field (qexp_function_field_c k (gammaH M H))
                          (IMAGE rho (congruence_subgroup_0 M))),
           qexp_function_field_c k (gammaH M H)) I /\
         group_carrier
          (galois_group
            (subfield_generated (qexp_function_field_c k (gammaH M H))
               (fixed_field (qexp_function_field_c k (gammaH M H))
                            (IMAGE rho (congruence_subgroup_0 M))),
             qexp_function_field_c k (gammaH M H)) I) =
         IMAGE rho (congruence_subgroup_0 M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "gal") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
     (LABEL_TAC "pb"))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `H:num->bool`]
    DIAMOND_FIELD_TOWER_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(CONJUNCT2
   (MP (ISPECL [`k:A ring`; `gammaH M H`] QEXP_FIELD_LAURENT_BASICS)
       (ASSUME `field (k:A ring)`)))) THEN
  MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMAH_SL2Z_ARITHMETIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `M:num` GAMMA0_SL2Z_ARITHMETIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_1 integer_ring IN congruence_subgroup_0 M /\
    (!gm. gm IN congruence_subgroup_0 M
     ==> mat2_adj gm IN congruence_subgroup_0 M /\
         gm IN group_carrier modular_group) /\
    (!gm gm'. gm IN congruence_subgroup_0 M /\ gm' IN congruence_subgroup_0 M
              ==> ring_matrix_mul integer_ring gm gm' IN
                  congruence_subgroup_0 M)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SUBGROUP_SL2Z
           (SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0)) THEN
    MESON_TAC[GAMMA0_IN_SL2Z];
    ALL_TAC] THEN
  SUBGOAL_THEN `sl2_t IN gammaH M H` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MAT2_TPOW_1] THEN MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN
    ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `H:num->bool`;
    `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`] DIAMOND_PULLBACK_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "one") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "k3")
   (CONJUNCTS_THEN2 (LABEL_TAC "sepk") (LABEL_TAC "cst")))))) THEN
  SUBGOAL_THEN
   `FINITE(group_cosets modular_group
      {gm | gm IN congruence_subgroup_0 M /\
            (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                 (((1->num)->A)#((1->num)->A)->bool)) gm = I})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SL2Z_COSETS_FINITE_SUPERGROUP THEN
    EXISTS_TAC `gammaH M H` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm x. gm IN congruence_subgroup_0 M /\
           x IN ring_carrier(x0_function_field_full (k:A ring) M)
           ==> rho gm x = x`
  (LABEL_TAC "fixX") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:num->bool`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`; `gm:mat2`;
           `congruence_subgroup_0 M`]
     DIAMOND_PULLBACK_FIXES_SUBFIELD) THEN
    ASM_SIMP_TAC[GAMMAH_SUBSET_GAMMA0] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `M:num`]
      X0_FULL_SUBSET_QEXP_FIELD_GAMMA0) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
               (((1->num)->A)#((1->num)->A)->bool)) (congruence_subgroup_0 M)
    subgroup_of
    symmetric_group
     (ring_carrier(qexp_function_field_c (k:A ring) (gammaH M H)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; SYMMETRIC_GROUP; SUBSET; FORALL_IN_IMAGE;
                FORALL_IN_IMAGE_2; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
      USE_THEN "gal" (fun th ->
        ACCEPT_TAC(MATCH_MP GALOIS_GROUP_PERMUTES
         (MATCH_MP th (ASSUME `gm IN congruence_subgroup_0 M`))));
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(ring_matrix_1 integer_ring:mat2)` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `mat2_adj gm IN congruence_subgroup_0 M /\
          gm IN group_carrier modular_group`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `inverse
         ((rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
               (((1->num)->A)#((1->num)->A)->bool)) gm) =
        rho (mat2_adj gm)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC INVERSE_UNIQUE_o THEN CONJ_TAC THENL
         [USE_THEN "mul" (MP_TAC o SPECL [`gm:mat2`; `mat2_adj gm`]) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
          SUBGOAL_THEN `ring_matrix_mul integer_ring gm (mat2_adj gm) =
              ring_matrix_1 integer_ring` SUBST1_TAC
          THENL
           [MATCH_MP_TAC MAT2_MUL_ADJ_RIGHT THEN ASM_SIMP_TAC[SL2Z_DET];
            USE_THEN "one" ACCEPT_TAC];
          USE_THEN "mul" (MP_TAC o SPECL [`mat2_adj gm`; `gm:mat2`]) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
          SUBGOAL_THEN `ring_matrix_mul integer_ring (mat2_adj gm) gm =
              ring_matrix_1 integer_ring` SUBST1_TAC
          THENL
           [MATCH_MP_TAC MAT2_MUL_ADJ_LEFT THEN ASM_SIMP_TAC[SL2Z_DET];
            USE_THEN "one" ACCEPT_TAC]];
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`gm:mat2`; `gm':mat2`] THEN STRIP_TAC THEN
      USE_THEN "mul" (MP_TAC o SPECL [`gm:mat2`; `gm':mat2`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                      (((1->num)->A)#((1->num)->A)->bool))
                          (congruence_subgroup_0 M))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE_OF_SL2Z_COSETS THEN
    EXISTS_TAC
     `{gm | gm IN congruence_subgroup_0 M /\
            (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                 (((1->num)->A)#((1->num)->A)->bool)) gm = I}` THEN
    ASM_REWRITE_TAC[SUBSET; GAMMA0_IN_SL2Z];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN IMAGE (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool))
                            (congruence_subgroup_0 M)
        ==> ring_automorphism
             (qexp_function_field_c (k:A ring) (gammaH M H)) f`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `gm:mat2` THEN
    DISCH_TAC THEN
    USE_THEN "gal" (fun th ->
      ACCEPT_TAC(MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM
       (MATCH_MP th (ASSUME `gm IN congruence_subgroup_0 M`))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN IMAGE (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                          (((1->num)->A)#((1->num)->A)->bool))
                              (congruence_subgroup_0 M) /\
          x IN ring_carrier(x0_function_field_full (k:A ring) M)
          ==> f x = x`
  ASSUME_TAC THENL
   [REWRITE_TAC[TAUT `p /\ q ==> r <=> p ==> q ==> r`;
                RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN USE_THEN "fixX" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `gammaH M H`;
    `{gm | gm IN congruence_subgroup_0 M /\
           (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                (((1->num)->A)#((1->num)->A)->bool)) gm = I}`]
   FINITE_AND_FINRANK_ADJOIN_JQ_QEXP_FIELD_LE_INDEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`]
    FINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_FIELD_FULLC_DEDEKIND_PSI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `M:num` CARD_QUOTIENT_GAMMA0_LE_DEDEKIND_PSI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_0 M`;
    `{gm | gm IN congruence_subgroup_0 M /\
           (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                (((1->num)->A)#((1->num)->A)->bool)) gm = I}`;
    `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`]
   SL2Z_INDEX_LE_INDEX_MUL_CARD_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`;
    `modular_jq (k:A ring) INSERT
     IMAGE (laurent_const k) (ring_carrier k)`;
    `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
     {x | ?d. ~(d = 0) /\ d divides M /\
              x = laurent_qexpand k d (modular_jq k)}`;
    `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
     int_form_ratios_c k (gammaH M H)`;
    `IMAGE (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                (((1->num)->A)#((1->num)->A)->bool))
                    (congruence_subgroup_0 M)`;
    `dedekind_psi M`; `CARD
        (group_cosets modular_group (congruence_subgroup_0 M))`;
    `CARD (group_cosets modular_group {gm | gm IN congruence_subgroup_0 M /\
                              (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                                   (((1->num)->A)#((1->num)->A)->bool)) gm =
                                       I})`]
   FIXED_FIELD_EQ_OF_DEGREE_BOUNDS) THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; GSYM x0_function_field_full] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The pullback of the trivial group: the field of Gamma_H(M) is the set of  *)
(* the elements of the field of Gamma_1(M) fixed by rho gm, gm in            *)
(* Gamma_H(M). The field of Gamma_1(M) is Galois over the field of X_0(M)    *)
(* with group the image of rho; an automorphism over the field of            *)
(* Gamma_H(M) is some rho gm, and gm has its lower right entry in +-H.       *)
(* ------------------------------------------------------------------------- *)

let EXISTS_DIAMOND_PULLBACK_MOD_L_BOT_FORALL_COE_MEM_GAMMAH_IFF =
 prove
 (`!(k:A ring) M.
     algebraically_closed_field k /\ ~(M = 0) /\
     ~(ring_of_num k M = ring_0 k)
     ==> ?rho. (!gm. gm IN congruence_subgroup_0 M
                     ==> rho gm IN group_carrier
                           (galois_group
                             (k,qexp_function_field_c k (gammaH M {1}))
                             (laurent_const k))) /\
               (!gm gm'. gm IN congruence_subgroup_0 M /\
                gm' IN congruence_subgroup_0 M
                         ==> rho (ring_matrix_mul integer_ring gm gm') =
                             rho gm o rho gm') /\
               is_diamond_pullback_mod_l k M {1} rho /\
               (!(H:num->bool) y.
                    zmod_unit_subgroup M H /\
                    y IN ring_carrier(qexp_function_field_c k (gammaH M {1}))
                    ==> (y IN ring_carrier
                               (qexp_function_field_c k (gammaH M H)) <=>
                         !gm. gm IN gammaH M H ==> rho gm y = y))`,
  let dneg = prove
   (`!x. (mat2_neg x)$2$2 = -- (x$2$2)`,
    REWRITE_TAC[FORALL_MAT2; mat2_neg; RING_MAT2_COMPONENT]) in
  let ants_tac =
    ASM_REWRITE_TAC[IMAGE_I] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`]
    EXISTS_DIAMOND_PULLBACK_MOD_L_BOT_OF_NATCAST_NE_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`
   (CONJUNCTS_THEN2 (LABEL_TAC "gal") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
     (LABEL_TAC "pb")))) THEN
  EXISTS_TAC
   `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "gal" ACCEPT_TAC; USE_THEN "mul" ACCEPT_TAC;
    USE_THEN "pb" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool))
             (mat2_neg (ring_matrix_1 integer_ring)) = I`
  (LABEL_TAC "negone") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `{1}`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`; `mat2_neg
               (ring_matrix_1 integer_ring)`]
     DIAMOND_PULLBACK_EQ_I) THEN
    ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; MAT2_NEG_ID_IN_GAMMA0] THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `1` THEN
    REWRITE_TAC[IN_SING; INTEGER_MATRIX_1_MAT2; mat2_neg; RING_MAT2_COMPONENT]
    THEN
    DISJ2_TAC THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm. gm IN congruence_subgroup_0 M
         ==> (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                  (((1->num)->A)#((1->num)->A)->bool)) (mat2_neg gm) =
             rho gm`
  (LABEL_TAC "negeq") THENL
   [X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
    USE_THEN "mul"
    (MP_TAC o SPECL [`mat2_neg (ring_matrix_1 integer_ring)`; `gm:mat2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[MAT2_NEG_ID_IN_GAMMA0]; ALL_TAC] THEN
    REWRITE_TAC[MAT2_NEG_MUL_LEFT; INTEGER_MATRIX_MUL_LID] THEN
    USE_THEN "negone" SUBST1_TAC THEN REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`H:num->bool`; `y:((1->num)->A)#((1->num)->A)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `gammaH M {1} SUBSET gammaH M H` ASSUME_TAC THENL
   [REWRITE_TAC[GAMMAH_TRIVIAL] THEN MATCH_MP_TAC GAMMA1_SUBSET_GAMMAH THEN
    ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c (k:A ring) (gammaH M H)) SUBSET
    ring_carrier(qexp_function_field_c k (gammaH M {1}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `gm IN congruence_subgroup_0 M` ASSUME_TAC THENL
     [MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMAH_SUBSET_GAMMA0) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `{1}`;
      `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`; `gm:mat2`; `gammaH M H`]
     DIAMOND_PULLBACK_FIXES_SUBFIELD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fixy") THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `H:num->bool`]
    DIAMOND_FIELD_TOWER_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `{1}`;
    `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`]
   DIAMOND_PULLBACK_FIXED_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM)
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "grp"))) THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c (k:A ring) (gammaH M H)) subfield_of
    laurent_field k`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c (k:A ring) (gammaH M H)) subfield_of
    qexp_function_field_c k (gammaH M {1})`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [QEXP_FUNCTION_FIELD_C] THEN
    REWRITE_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_EQ] THEN
    ASM_REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
    `subfield_generated (qexp_function_field_c (k:A ring) (gammaH M {1}))
      (fixed_field (qexp_function_field_c k (gammaH M {1}))
        (IMAGE (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                    (((1->num)->A)#((1->num)->A)->bool))
                        (congruence_subgroup_0 M)))`;
    `qexp_function_field_c (k:A ring) (gammaH M {1})`;
    `ring_carrier(qexp_function_field_c (k:A ring) (gammaH M H))`]
   FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE) THEN
  ANTS_TAC THENL
   [ants_tac; DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th])] THEN
  REWRITE_TAC[IN_FIXED_FIELD] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC
   `sg:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
    `subfield_generated (qexp_function_field_c (k:A ring) (gammaH M {1}))
      (fixed_field (qexp_function_field_c k (gammaH M {1}))
        (IMAGE (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
                    (((1->num)->A)#((1->num)->A)->bool))
                        (congruence_subgroup_0 M)))`;
    `qexp_function_field_c (k:A ring) (gammaH M {1})`;
    `ring_carrier(qexp_function_field_c (k:A ring) (gammaH M H))`]
   GALOIS_GROUP_INTERMEDIATE_SUBGROUP) THEN
  ANTS_TAC THENL [ants_tac; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "grp" SUBST1_TAC THEN REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC
   `sg:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(qexp_function_field_c (k:A ring) (gammaH M H))
        ==> rho (gm:mat2) x = x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`I:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`;
      `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
            (((1->num)->A)#((1->num)->A)->bool)) gm`;
      `subfield_generated (qexp_function_field_c (k:A ring) (gammaH M {1}))
        (ring_carrier(qexp_function_field_c k (gammaH M H)))`;
      `qexp_function_field_c (k:A ring) (gammaH M {1})`;
      `x:((1->num)->A)#((1->num)->A)->bool`] GALOIS_GROUP_FIXES) THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `{1}`; `H:num->bool`;
    `rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`; `gm:mat2`]
   DIAMOND_PULLBACK_SEPARATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num`
   (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC)) THENL
   [USE_THEN "fixy" MATCH_MP_TAC THEN REWRITE_TAC[gammaH; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[];
    USE_THEN "negeq" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV)
       [SYM(MATCH_MP th (ASSUME `gm IN congruence_subgroup_0 M`))]) THEN
    USE_THEN "fixy" MATCH_MP_TAC THEN
    REWRITE_TAC[gammaH; IN_ELIM_THM; dneg] THEN
    ASM_SIMP_TAC[GAMMA0_NEG] THEN EXISTS_TAC `h:num` THEN
    ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE]);;

the_interface := mg_dia_field_x0_saved_interface;;
type_invention_error := mg_dia_field_x0_saved_tie;;
