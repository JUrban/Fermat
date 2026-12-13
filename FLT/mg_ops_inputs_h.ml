(* ========================================================================= *)
(* The inputs of the Hecke and diamond correspondences of X_H(M).            *)
(*                                                                           *)
(* H is a set of integers read modulo M, a subgroup of the units by          *)
(* zmod_unit_subgroup M {n | &n IN H}. For a field k with a ring             *)
(* homomorphism h from the rationals, M nonzero and l nonzero, the two       *)
(* degeneracy maps from the function field of X_H(M) over k to the field of  *)
(* Gamma_H(M) INTER Gamma_0(M l) are finite, so the inputs of the Hecke      *)
(* correspondence along l hold (HECKE_INPUTS_H_ALONG_FIELD). For d coprime   *)
(* to M the slash by a matrix of Gamma_0(M) with upper left entry d is an    *)
(* automorphism of the rational function field of X_H(M)                     *)
(* (EXISTS_SLASH_AUT_XH), and its base change to k is a diamond automorphism *)
(* (EXISTS_IS_DIAMOND_AUT_H_BAR). Together: the inputs of all the operators  *)
(* on the Jacobian of X_H(M) (HECKE_DIAMOND_INPUTS_H_ALL).                   *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

let mg_ops_inputs_h_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ops_inputs.ml";;
type_invention_error := true;;

let mg_ops_inputs_h_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Gamma_H(M) and Gamma_H(M) INTER Gamma_0(M t) are of congruence type.      *)
(* ------------------------------------------------------------------------- *)

let GAMMAH_CONGRUENCE_TYPE = prove
 (`!M (H:num->bool).
     zmod_unit_subgroup M H
     ==> gammaH M H subgroup_of modular_group /\
         principal_congruence_subgroup M SUBSET gammaH M H /\
             sl2_t IN gammaH M H /\
         (!t. (gammaH M H INTER congruence_subgroup_0 (M * t)) subgroup_of
          modular_group /\
              principal_congruence_subgroup (M * t) SUBSET
                  gammaH M H INTER congruence_subgroup_0 (M * t) /\
              sl2_t IN gammaH M H INTER congruence_subgroup_0 (M * t))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `1 IN (H:num->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[zmod_unit_subgroup]; ALL_TAC] THEN
  ASM_SIMP_TAC[GAMMAH_SUBGROUP; SUBGROUP_OF_INTER;
               SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
               IN_INTER; GSYM MAT2_TPOW_1; MAT2_TPOW_IN_GAMMAH;
               CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
  MP_TAC(ISPECL [`M:num`; `H:num->bool`] GAMMA1_SUBSET_GAMMAH) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `M:num` GAMMAN_SUBSET_GAMMA1) THEN
  MP_TAC(SPEC `M:num` GAMMAN_SUBSET_GAMMA1_INTER_GAMMA0) THEN
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inputs of the Hecke correspondence of X_H(M) along l.                 *)
(* ------------------------------------------------------------------------- *)

(* The map q |-> q^l carries the function field of X_H(M) into the field of  *)
(* Gamma_H(M) INTER Gamma_0(M l).                                            *)

let HECKE_BETA_H_DEFINED_OF_NE_ZERO = prove
 (`!M (H:int->bool) l.
     zmod_unit_subgroup M {n | &n IN H} /\ ~(l = 0)
     ==> hecke_beta_h_defined M H l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 IN {n | &n IN (H:int->bool)}` ASSUME_TAC THENL
   [ASM_MESON_TAC[zmod_unit_subgroup]; ALL_TAC] THEN
  REWRITE_TAC[hecke_beta_h_defined; xh_function_field; xh_function_field_c;
              xh_top_function_field_c] THEN
  MP_TAC(ISPECL [`rational_field`; `gammaH M {n | &n IN (H:int->bool)}`;
                 `gammaH M {n | &n IN (H:int->bool)} INTER
                     congruence_subgroup_0 (M * l)`;
                 `l:num`]
    QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; GAMMAH_SUBSET_SL2Z;
                 MAT2_TPOW_IN_GAMMAH] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `gammaH M {n | &n IN (H:int->bool)}` THEN
      REWRITE_TAC[INTER_SUBSET; GAMMAH_SUBSET_SL2Z];
      X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
      MATCH_MP_TAC GAMMAH_INTER_GAMMA0_STRETCH THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]]);;

(* The inputs hold over every field k with a homomorphism from the           *)
(* rationals, at every nonzero l.                                            *)

let HECKE_INPUTS_H_ALONG_FIELD = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     zmod_unit_subgroup M {n | &n IN H} /\ ~(l = 0)
     ==> hecke_inputs_h_along k h M H l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_beta_h_defined M H l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HECKE_BETA_H_DEFINED_OF_NE_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_alpha_h_bar (k:B ring) M H l = I /\
    hecke_beta_h_bar (k:B ring) M H l = laurent_qexpand k l`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; hecke_alpha_h_bar; hecke_beta_h_bar;
                    hecke_beta_h_bar_of; hecke_beta_h_bar_ring_hom_of;
                    I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `{n | &n IN (H:int->bool)}`]
    GAMMAH_CONGRUENCE_TYPE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (qexp_function_field_c (k:B ring) (gammaH M {n | &n IN (H:int->bool)}),
      qexp_function_field_c k
       (gammaH M {n | &n IN (H:int->bool)} INTER
        congruence_subgroup_0 (M * l))) I /\
    finite_extension
     (qexp_function_field_c (k:B ring) (gammaH M {n | &n IN (H:int->bool)}),
      qexp_function_field_c k
       (gammaH M {n | &n IN (H:int->bool)} INTER
        congruence_subgroup_0 (M * l)))
     (laurent_qexpand k l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_FINITE_INCLUSION THEN
      MAP_EVERY EXISTS_TAC [`h:real->B`; `M:num`; `M * l:num`] THEN
      ASM_REWRITE_TAC[MULT_EQ_0; INTER_SUBSET];
      MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_FINITE_QEXPAND THEN
      MAP_EVERY EXISTS_TAC [`h:real->B`; `M:num`; `M * l:num`] THEN
      ASM_REWRITE_TAC[MULT_EQ_0] THEN
      X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
      MATCH_MP_TAC GAMMAH_INTER_GAMMA0_STRETCH THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (k:B ring,
      qexp_function_field_c k (gammaH M {n | &n IN (H:int->bool)}))
     (laurent_const k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `qexp_function_field_c (k:B ring) (gammaH M {n | &n IN (H:int->bool)})`;
    `qexp_function_field_c (k:B ring)
       (gammaH M {n | &n IN (H:int->bool)} INTER
        congruence_subgroup_0 (M * l))`;
    `laurent_const (k:B ring)`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `laurent_qexpand (k:B ring) l`]
   CURVE_CORRESPONDENCE_INPUTS_CHAR0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[hecke_inputs_h_along; xh_function_field; xh_function_field_c;
              xh_top_function_field_c] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
               FINITE_IMP_ALGEBRAIC_EXTENSION]);;

(* ------------------------------------------------------------------------- *)
(* The diamond automorphism of the function field of X_H(M).                 *)
(* ------------------------------------------------------------------------- *)

(* Over the rationals: for a matrix gd of Gamma_0(M) there is an             *)
(* automorphism of the q-expansion function field of Gamma_H(M) that acts on *)
(* the ratios of forms with integral q-expansions as the slash by gd.        *)

let EXISTS_SLASH_AUT_XH_RATIO = prove
 (`!M (H:num->bool) gd.
     ~(M = 0) /\ 1 IN H /\ gd IN congruence_subgroup_0 M
     ==> ?sg. sg IN group_carrier
                 (galois_group
                   (rational_field,
                    qexp_function_field_c rational_field (gammaH M H))
                   (laurent_const rational_field)) /\
              !w f gg pf pg.
                modular_form w (gammaH M H) f /\
                modular_form w (gammaH M H) gg /\
                is_integral_qexp f pf /\ is_integral_qexp gg pg /\
                ~(int_series_c rational_field pg =
                  ring_0 (laurent_field rational_field))
                ==> laurent_coeffmap (rational_field,complex_ring) Cx
                     (sg (ring_div (laurent_field rational_field)
                           (int_series_c rational_field pf)
                           (int_series_c rational_field pg))) =
                    ring_div (laurent_field complex_ring)
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) (modular_slash (&w) gd f)
                        (m one)))
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) (modular_slash (&w) gd gg)
                        (m one)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `gammaH M H INTER congruence_subgroup_0 M =
      gammaH M H` ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMAH_SUBSET_GAMMA0) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm w (f:complex->complex) (gg:complex->complex) pf pg.
       gm IN congruence_subgroup_0 M /\
       modular_form w (gammaH M H) f /\ modular_form w (gammaH M H) gg /\
       is_integral_qexp f pf /\ is_integral_qexp gg pg /\
       ~(int_series_c rational_field pg =
         ring_0 (laurent_field rational_field))
       ==> ?y. y IN ring_carrier
                     (qexp_function_field_c rational_field (gammaH M H)) /\
               laurent_coeffmap (rational_field,complex_ring) Cx y =
               ring_div (laurent_field complex_ring)
                (laurent_embed complex_ring
                  (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                   (m one)))
                (laurent_embed complex_ring
                  (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm gg)
                   (m one)))`
  (LABEL_TAC "rat") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`M:num`; `H:num->bool`; `M:num`; `gm:mat2`; `w:num`;
                   `f:complex->complex`; `gg:complex->complex`;
                   `pf:(1->num)->int`; `pg:(1->num)->int`]
      GAMMAH_INTER_GAMMA0_SLASH_RATIO_RATIONAL) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_SLASH_AUTOMORPHISM THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[MAT2_TPOW_IN_GAMMAH];
    ASM_SMT_TAC[GAMMA0_IN_SL2Z];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_GAMMAH_SLASH_GAMMA0 THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_GAMMAH_SLASH_GAMMA0 THEN
    ASM_SIMP_TAC[GAMMA0_ADJ];
    REPEAT STRIP_TAC THEN USE_THEN "rat" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`pf:(1->num)->int`; `pg:(1->num)->int`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN USE_THEN "rat" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`pf:(1->num)->int`; `pg:(1->num)->int`] THEN
    ASM_SIMP_TAC[GAMMA0_ADJ]]);;

(* Over the rationals: for d coprime to M there is an automorphism of the    *)
(* q-expansion function field of Gamma_H(M) that acts on the ratios of forms *)
(* with integral q-expansions as the slash by any matrix of Gamma_0(M) with  *)
(* upper left entry d modulo M.                                              *)

let EXISTS_SLASH_AUT_XH = prove
 (`!M (H:num->bool) d.
     ~(M = 0) /\ 1 IN H /\ coprime(d,M)
     ==> ?sg. sg IN group_carrier
                 (galois_group
                   (rational_field,
                    qexp_function_field_c rational_field (gammaH M H))
                   (laurent_const rational_field)) /\
              !w f gg (pf:(1->num)->int) (pg:(1->num)->int) gm.
                modular_form w (gammaH M H) f /\
                modular_form w (gammaH M H) gg /\
                is_integral_qexp f pf /\ is_integral_qexp gg pg /\
                ~(int_series_c rational_field pg =
                  ring_0 (laurent_field rational_field)) /\
                gm IN congruence_subgroup_0 M /\ (gm$1$1 == &d) (mod &M)
                ==> ring_mul (laurent_field complex_ring)
                     (laurent_coeffmap (rational_field,complex_ring) Cx
                       (sg (ring_div (laurent_field rational_field)
                             (int_series_c rational_field pf)
                             (int_series_c rational_field pg))))
                     (slash_qexp_c w gg gm) =
                    slash_qexp_c w f gm`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `d:num`] GAMMA0_EXISTS_MAT2_A_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gd:mat2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`M:num`; `H:num->bool`; `gd:mat2`]
    EXISTS_SLASH_AUT_XH_RATIO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sgf"))) THEN
  EXISTS_TAC
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`w:num`; `f:complex->complex`; `gg:complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`; `gm:mat2`] THEN
  STRIP_TAC THEN
  USE_THEN "sgf" (MP_TAC o SPECL [`w:num`; `f:complex->complex`;
    `gg:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[slash_qexp_c] THEN
  SUBGOAL_THEN
   `modular_form w (congruence_subgroup_1 M) (f:complex->complex) /\
    modular_form w (congruence_subgroup_1 M) (gg:complex->complex)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_ALT] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `gammaH M H` THEN
    ASM_SIMP_TAC[GAMMA1_SUBSET_GAMMAH; GSYM MODULAR_FORM_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (modular_slash (&w) gm (f:complex->complex)) =
    qcoefficient (&1) (modular_slash (&w) gd f) /\
    qcoefficient (&1) (modular_slash (&w) gm (gg:complex->complex)) =
    qcoefficient (&1) (modular_slash (&w) gd gg)` (fun th -> REWRITE_TAC[th])
    THENL
   [CONJ_TAC THEN MATCH_MP_TAC GAMMA1_FORM_SLASH_GAMMA0_A_CONG THEN
    EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `((gm:mat2)$1$1 == &d) (mod &M)` THEN
    UNDISCH_TAC `((gd:mat2)$1$1 == &d) (mod &M)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`w:num`; `M:num`; `gg:complex->complex`; `pg:(1->num)->int`;
                 `gd:mat2`] SLASH_QEXP_C_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[slash_qexp_c] THEN DISCH_TAC]
  THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
               RING_MUL_RID; LAURENT_EMBED_QCOEFF_IN]);;

(* Over k: the base change of that automorphism is a diamond automorphism    *)
(* of the function field of X_H(M) over k.                                   *)

let EXISTS_IS_DIAMOND_AUT_H_BAR = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) d.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     zmod_unit_subgroup M {n | &n IN H} /\ coprime(d,M)
     ==> ?s. s IN group_carrier
                   (galois_group
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k)) /\
             is_diamond_aut_h_bar k h M H d s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 IN {n | &n IN (H:int->bool)}` ASSUME_TAC THENL
   [ASM_SMT_TAC[zmod_unit_subgroup]; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `{n | &n IN (H:int->bool)}`; `d:num`]
    EXISTS_SLASH_AUT_XH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sgf"))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`;
                 `gammaH M {n | &n IN (H:int->bool)}`;
                 `sg:(((1->num)->real)#((1->num)->real)->bool)->
                     (((1->num)->real)#((1->num)->real)->bool)`]
    QEXP_FUNCTION_FIELD_C_BASE_CHANGE_AUT_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[is_base_change_aut_of] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `tb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tbf"))) THEN
  EXISTS_TAC
    `tb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)` THEN
  ASM_REWRITE_TAC[xh_function_field; xh_function_field_c;
                  is_diamond_aut_h_bar] THEN
  MAP_EVERY X_GEN_TAC [`w:num`; `f:complex->complex`; `gg:complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`; `gm:mat2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div (laurent_field rational_field)
      (int_series_c rational_field pf) (int_series_c rational_field pg) IN
    ring_carrier
     (qexp_function_field_c rational_field
        (gammaH M {n | &n IN (H:int->bool)}))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `gammaH M {n | &n IN (H:int->bool)}`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET; INT_FORM_RATIOS_C] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `f:complex->complex`;
      `gg:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `(sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool))
    (ring_div (laurent_field rational_field)
      (int_series_c rational_field pf) (int_series_c rational_field pg))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER];
    USE_THEN "tbf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "sgf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* Conversely an automorphism over k with the diamond property covers the    *)
(* rational slash automorphism of every matrix of Gamma_0(M) with upper left *)
(* entry d modulo M.                                                         *)

let DIAMOND_AUT_H_BAR_COVERS_SLASH_AUT = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) d gd
    (sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool))
    (s:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)).
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     1 IN {n | &n IN H} /\ gd IN congruence_subgroup_0 M /\
     (gd$1$1 == &d) (mod &M) /\
     sg IN group_carrier
            (galois_group
              (rational_field,
               qexp_function_field_c rational_field
                 (gammaH M {n | &n IN H}))
              (laurent_const rational_field)) /\
     (!w f gg pf pg.
        modular_form w (gammaH M {n | &n IN H}) f /\
        modular_form w (gammaH M {n | &n IN H}) gg /\
        is_integral_qexp f pf /\ is_integral_qexp gg pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> laurent_coeffmap (rational_field,complex_ring) Cx
             (sg (ring_div (laurent_field rational_field)
                   (int_series_c rational_field pf)
                   (int_series_c rational_field pg))) =
            ring_div (laurent_field complex_ring)
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1) (modular_slash (&w) gd f)
                (m one)))
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1) (modular_slash (&w) gd gg)
                (m one)))) /\
     s IN group_carrier
           (galois_group
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) /\
     is_diamond_aut_h_bar k h M H d s
     ==> is_base_change_aut_of k h (xh_function_field M H) sg s`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sgf") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `gammaH M {n | &n IN (H:int->bool)} INTER congruence_subgroup_0 M =
    gammaH M {n | &n IN H}`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:num`; `{n | &n IN (H:int->bool)}`]
      GAMMAH_SUBSET_GAMMA0) THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `1`; `d:num`;
    `gd:mat2`;
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`;
    `s:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`]
   DIAMOND_AUT_H_BAR_EQ_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_EQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN USE_THEN "sgf" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The inputs of all the Hecke and diamond operators on the Jacobian of      *)
(* X_H(M).                                                                   *)
(* ------------------------------------------------------------------------- *)

let HECKE_DIAMOND_INPUTS_H_ALL = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H}
     ==> hecke_diamond_inputs_h_all k h M H`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_diamond_inputs_h_all] THEN CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC HECKE_INPUTS_H_ALONG_FIELD THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[PRIME_0];
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EXISTS_IS_DIAMOND_AUT_H_BAR THEN ASM_REWRITE_TAC[]]);;

the_interface := mg_ops_inputs_h_saved_interface;;
type_invention_error := mg_ops_inputs_h_saved_tie;;
