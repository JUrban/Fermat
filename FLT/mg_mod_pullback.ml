(* ========================================================================= *)
(* Diamond pullbacks on the q-expansion function fields of Gamma_H(M) for    *)
(* two groups H0 inside H: general lemmas.                                   *)
(*                                                                           *)
(* A generated subfield inside another one is generated there by its own     *)
(* carrier. The field of a larger set of matrices as a subfield of the field *)
(* of a smaller one; restriction of homomorphisms. Gamma_H(M) has a matrix   *)
(* with a given upper left entry in H, and all its upper left entries are    *)
(* congruent to elements of H modulo M. The image under a pullback of a      *)
(* subgroup of Gamma_0(M) is a finite group of automorphisms; a power of M   *)
(* times a form with integral q-expansion; and the main statement: a         *)
(* pullback for H0 and a pullback for H agree on the field of Gamma_H(M),    *)
(* because both send the ratio of M^n a and M^n b to the ratio of M^n a|g'   *)
(* and M^n b|g' for the inverse g' of the matrix, and these ratios with the  *)
(* constants generate.                                                       *)
(*                                                                           *)
(* Numeral priorities: complex, real, num, int from the top, pinned after    *)
(* the needs lines; the interface is restored at the end.                    *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/mg_dia_field.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "100/perfect.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_cusps.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigen.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jfibres.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0degree.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_ffk_deg.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_mod_basics.ml";;

let mg_mod_pullback_saved_interface = !the_interface;;
let mg_mod_pullback_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A generated subfield inside another one is generated there by its own     *)
(* carrier.                                                                  *)
(* ------------------------------------------------------------------------- *)

let SUBFIELD_GENERATED_CARRIER_IN_SUBFIELD_GENERATED = prove
 (`!r (s:A->bool) t.
        ring_carrier(subfield_generated r s) SUBSET
        ring_carrier(subfield_generated r t)
        ==> subfield_generated (subfield_generated r t)
              (ring_carrier(subfield_generated r s)) =
            subfield_generated r s`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN] THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion function field of a larger set of matrices inside that    *)
(* of a smaller one, and the restriction of a homomorphism to it.            *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_SUBFIELD_GENERATED_CARRIER = prove
 (`!(k:A ring) G G'.
        G' SUBSET G
        ==> subfield_generated (qexp_function_field_c k G')
              (ring_carrier(qexp_function_field_c k G)) =
            qexp_function_field_c k G`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_CARRIER_IN_SUBFIELD_GENERATED THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN ASM_REWRITE_TAC[]);;

let QEXP_FIELD_HOMOMORPHISM_RESTRICT = prove
 (`!(k:A ring) G G' (r:B ring) f.
        G' SUBSET G /\ ring_homomorphism (qexp_function_field_c k G',r) f
        ==> ring_homomorphism (qexp_function_field_c k G,r) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`; `G':mat2->bool`]
    QEXP_FIELD_SUBFIELD_GENERATED_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Gamma_H(M) has a matrix with any given upper left entry h in H, and       *)
(* the upper left entry of each of its matrices is congruent to an           *)
(* element of H modulo M.                                                    *)
(* ------------------------------------------------------------------------- *)

let GAMMAH_EXISTS_UPPER_LEFT = prove
 (`!M (H:num->bool) h.
        zmod_unit_subgroup M H /\ h IN H
        ==> ?gm. gm IN gammaH M H /\ gm$1$1 = &h`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:num` o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [zmod_unit_subgroup]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h':num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [int_congruent]) THEN
  DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  EXISTS_TAC `(ring_mat2 (&h) b (&M) (&h'):mat2)` THEN
  REWRITE_TAC[IN_GAMMAH; RING_MAT2_COMPONENT] THEN REPEAT CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INT_RING;
    CONV_TAC INTEGER_RULE;
    EXISTS_TAC `h':num` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INTEGER_RULE]);;

let GAMMAH_UPPER_LEFT_CONG = prove
 (`!M (H:num->bool) gm.
        zmod_unit_subgroup M H /\ gm IN gammaH M H
        ==> ?h. h IN H /\ (gm$1$1 == &h) (mod &M)`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; IN_GAMMAH; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `hq:num` STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `hq:num` o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [zmod_unit_subgroup]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `h:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`(&hq * &h:int == &1) (mod &M)`; `(d:int == &hq) (mod &M)`;
    `(&M:int) divides c`; `a * d - b * c:int = &1`] THEN
  SPEC_TAC(`&M:int`,`m:int`) THEN SPEC_TAC(`&h:int`,`x:int`) THEN
  SPEC_TAC(`&hq:int`,`y:int`) THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* h (M - 1) is -h modulo M.                                                 *)
(* ------------------------------------------------------------------------- *)

let INT_OF_NUM_MUL_PRED_CONG_NEG = prove
 (`!M h. ~(M = 0) ==> (&(h * (M - 1)):int == -- &h) (mod &M)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_SUB;
               ARITH_RULE `~(M = 0) ==> 1 <= M`] THEN
  SPEC_TAC(`&M:int`,`m:int`) THEN SPEC_TAC(`&h:int`,`x:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The image under a diamond pullback of a subgroup of Gamma_0(M) is a       *)
(* finite group of automorphisms of the field: finite because the pullback   *)
(* is constant on the cosets of its kernel, which has finite index.          *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_PULLBACK_IMAGE_GROUP = prove
 (`!(k:A ring) M (H:num->bool) rho G1.
     field k /\ ~(M = 0) /\ zmod_unit_subgroup M H /\
     (!gm. gm IN congruence_subgroup_0 M
           ==> rho gm IN group_carrier
                 (galois_group (k,qexp_function_field_c k (gammaH M H))
                               (laurent_const k))) /\
     (!gm gm'. gm IN congruence_subgroup_0 M /\ gm' IN congruence_subgroup_0 M
               ==> rho (ring_matrix_mul integer_ring gm gm') =
                   rho gm o rho gm') /\
     is_diamond_pullback_mod_l k M H rho /\
     G1 subgroup_of modular_group /\ G1 SUBSET congruence_subgroup_0 M
     ==> FINITE(IMAGE rho G1) /\
         IMAGE rho G1 subgroup_of
         symmetric_group
          (ring_carrier(qexp_function_field_c k (gammaH M H))) /\
         (!f. f IN IMAGE rho G1
              ==> ring_automorphism
                   (qexp_function_field_c k (gammaH M H)) f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "gal")
   (CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "pb")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sub")))))))) THEN
  MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMAH_SL2Z_ARITHMETIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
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
  SUBGOAL_THEN
   `ring_matrix_1 integer_ring IN G1 /\
    (!gm. gm IN G1 ==> mat2_adj gm IN G1 /\ gm IN congruence_subgroup_0 M) /\
    (!gm gm'. gm IN G1 /\ gm' IN G1
     ==> ring_matrix_mul integer_ring gm gm' IN G1)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SUBGROUP_SL2Z
     (ASSUME `(G1:mat2->bool) subgroup_of modular_group`)) THEN
    USE_THEN "sub" MP_TAC THEN REWRITE_TAC[SUBSET] THEN MESON_TAC[];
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
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))
            (congruence_subgroup_0 M)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
    USE_THEN "sub" ACCEPT_TAC;
    REWRITE_TAC[subgroup_of; SYMMETRIC_GROUP; SUBSET; FORALL_IN_IMAGE;
                FORALL_IN_IMAGE_2; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `gm IN congruence_subgroup_0 M` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "gal" (fun th ->
        ACCEPT_TAC(MATCH_MP GALOIS_GROUP_PERMUTES
         (MATCH_MP th (ASSUME `gm IN congruence_subgroup_0 M`))));
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(ring_matrix_1 integer_ring:mat2)` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `mat2_adj gm IN G1 /\ gm IN congruence_subgroup_0 M`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `mat2_adj gm IN congruence_subgroup_0 M /\
          gm IN group_carrier modular_group`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `inverse ((rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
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
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `gm:mat2` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `gm IN congruence_subgroup_0 M` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "gal" (fun th ->
      ACCEPT_TAC(MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM
       (MATCH_MP th (ASSUME `gm IN congruence_subgroup_0 M`))))]);;

(* ------------------------------------------------------------------------- *)
(* A power of M times a form on Gamma_H(M) with integral q-expansion: again  *)
(* such a form, and the reduction of its q-expansion is the reduction of     *)
(* the old one times a nonzero constant when M is invertible.                *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_SCALED_INTEGRAL_FORM = prove
 (`!(k:A ring) M (H:num->bool) w u (p:(1->num)->int) n.
        field k /\ ~(ring_of_num k M = ring_0 k) /\ 1 IN H /\
        modular_form w (gammaH M H) u /\ is_integral_qexp u p
        ==> modular_form w (gammaH M H)
              (\z. Cx(real_of_int(&M pow n)) * u z) /\
            is_integral_qexp (\z. Cx(real_of_int(&M pow n)) * u z)
                             (\m. &M pow n * p m) /\
            int_series_c k (\m. &M pow n * p m) =
            ring_mul (laurent_field k)
              (ring_of_int (laurent_field k) (&M pow n))
              (int_series_c k p) /\
            ring_of_int (laurent_field k) (&M pow n) IN
            ring_carrier(laurent_field k) /\
            ~(ring_of_int (laurent_field k) (&M pow n) =
              ring_0 (laurent_field k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `qexp1 (u:complex->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `gammaH M H`] THEN
    ASM_SIMP_TAC[MAT2_TPOW_IN_GAMMAH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_FORM_CMUL; IS_INTEGRAL_QEXP_INT_CMUL;
               INT_SERIES_C_INT_CMUL; RING_OF_INT] THEN
  MP_TAC(ISPECL [`k:A ring`; `gammaH M H`] QEXP_FIELD_LAURENT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `laurent_field (k:A ring)`; `laurent_const (k:A ring)`;
    `M:num`] RING_OF_NUM_NONZERO_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[LAURENT_CONST; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_OF_INT_POW; RING_OF_INT_OF_NUM; FIELD_POW_EQ_0;
               RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Two pullbacks, one for H0 and one for H with Gamma_H0(M) inside           *)
(* Gamma_H(M), agree on the field of Gamma_H(M): they fix the constants,     *)
(* and on the ratio of the reductions of two forms a, b both give the ratio  *)
(* of the reductions of M^n a|g', M^n b|g' for the inverse g' of the matrix. *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_PULLBACKS_AGREE = prove
 (`!(k:A ring) M (H0:num->bool) (H:num->bool) rho0 rho gm.
     field k /\ ~(M = 0) /\ ~(ring_of_num k M = ring_0 k) /\
     zmod_unit_subgroup M H /\ gammaH M H0 SUBSET gammaH M H /\
     is_diamond_pullback_mod_l k M H0 rho0 /\
     is_diamond_pullback_mod_l k M H rho /\ gm IN congruence_subgroup_0 M /\
     rho0 gm IN group_carrier
       (galois_group (k,qexp_function_field_c k (gammaH M H0))
                     (laurent_const k)) /\
     rho gm IN group_carrier
       (galois_group (k,qexp_function_field_c k (gammaH M H))
                     (laurent_const k))
     ==> !x. x IN ring_carrier(qexp_function_field_c k (gammaH M H))
             ==> rho0 gm x = rho gm x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pb0")
   (CONJUNCTS_THEN2 (LABEL_TAC "pb") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "gal0") (LABEL_TAC "gal")))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `gammaH M H0`] QEXP_FIELD_LAURENT_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `gammaH M H`] QEXP_FIELD_LAURENT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c (k:A ring) (gammaH M H)) SUBSET
    ring_carrier(qexp_function_field_c k (gammaH M H0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (qexp_function_field_c (k:A ring) (gammaH M H),laurent_field k)
     ((rho0:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)) gm) /\
    ring_homomorphism
     (qexp_function_field_c k (gammaH M H),laurent_field k)
     ((rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)) gm)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`laurent_field (k:A ring)`;
        `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
         int_form_ratios_c k (gammaH M H)`;
        `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
         int_form_ratios_c k (gammaH M H0)`;
        `(rho0:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)) gm`]
       RING_HOMOMORPHISM_SUBFIELD_GENERATED_RESTRICT) THEN
      REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "gal0" (ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
      MP_TAC(ISPECL
       [`laurent_field (k:A ring)`;
        `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
         int_form_ratios_c k (gammaH M H)`;
        `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
         int_form_ratios_c k (gammaH M H)`;
        `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)) gm`]
       RING_HOMOMORPHISM_SUBFIELD_GENERATED_RESTRICT) THEN
      REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
      USE_THEN "gal" (ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`;
    `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
     int_form_ratios_c k (gammaH M H)`;
    `laurent_field (k:A ring)`;
    `(rho0:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)) gm`;
    `(rho:mat2->(((1->num)->A)#((1->num)->A)->bool)->
      (((1->num)->A)#((1->num)->A)->bool)) gm`]
   RING_HOMOMORPHISMS_EQ_ON_SUBFIELD_GENERATED) THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_UNION; TAUT `p \/ q ==> r <=> (p ==> r) /\ (q ==> r)`;
              FORALL_AND_THM; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    USE_THEN "gal0" (fun th -> REWRITE_TAC[MATCH_MP GALOIS_GROUP_FIXES
     (CONJ th (ASSUME `(c:A) IN ring_carrier k`))]) THEN
    USE_THEN "gal" (fun th -> REWRITE_TAC[MATCH_MP GALOIS_GROUP_FIXES
     (CONJ th (ASSUME `(c:A) IN ring_carrier k`))]);
    ALL_TAC] THEN
  X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(qexp_function_field_c k (gammaH M H))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `int_form_ratios_c (k:A ring) (gammaH M H) SUBSET
      ring_carrier(qexp_function_field_c k (gammaH M H))` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(qexp_function_field_c k (gammaH M H0))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_carrier(qexp_function_field_c (k:A ring) (gammaH M H)) SUBSET
      ring_carrier(qexp_function_field_c k (gammaH M H0))` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(x:((1->num)->A)#((1->num)->A)->bool) IN
    int_form_ratios_c k (gammaH M H)` THEN
  REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `fa:complex->complex`
   (X_CHOOSE_THEN `fb:complex->complex` (X_CHOOSE_THEN `pa:(1->num)->int`
   (X_CHOOSE_THEN `pb:(1->num)->int`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))))))))) THEN
  SUBGOAL_THEN
   `mat2_adj gm IN congruence_subgroup_0 M /\
       gm IN group_carrier modular_group /\
           mat2_adj gm IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SUBGROUP_SL2Z
           (SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0)) THEN
    UNDISCH_TAC `gm IN congruence_subgroup_0 M` THEN MESON_TAC[GAMMA0_IN_SL2Z];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 IN (H:num->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `zmod_unit_subgroup M H` THEN
    SIMP_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `H:num->bool`; `mat2_adj gm`; `w:num`;
    `fa:complex->complex`; `fb:complex->complex`; `pa:(1->num)->int`;
    `pb:(1->num)->int`] DIAMOND_PULL_REP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fu:complex->complex`
   (X_CHOOSE_THEN `fv:complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
   (X_CHOOSE_THEN `pg:(1->num)->int` (X_CHOOSE_THEN `n:num`
     STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `H:num->bool`; `w:num`; `fa:complex->complex`;
    `pa:(1->num)->int`; `n:num`] DIAMOND_SCALED_INTEGRAL_FORM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `H:num->bool`; `w:num`; `fb:complex->complex`;
    `pb:(1->num)->int`; `n:num`] DIAMOND_SCALED_INTEGRAL_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `(!z. z IN upper_halfplane
         ==> Cx(real_of_int(&M pow n)) * (fa:complex->complex) z =
             modular_slash (&w) gm fu z) /\
    (!z. z IN upper_halfplane
         ==> Cx(real_of_int(&M pow n)) * (fb:complex->complex) z =
             modular_slash (&w) gm fv z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`M:num`; `mat2_adj gm`; `gm:mat2`; `w:num`; `n:num`; `0`;
        `fa:complex->complex`; `fu:complex->complex`;
        `\z. modular_slash (&w) gm (fu:complex->complex) z`]
       DIAMOND_SLASH_COMPOSE);
      MP_TAC(ISPECL
       [`M:num`; `mat2_adj gm`; `gm:mat2`; `w:num`; `n:num`; `0`;
        `fb:complex->complex`; `fv:complex->complex`;
        `\z. modular_slash (&w) gm (fv:complex->complex) z`]
       DIAMOND_SLASH_COMPOSE)] THEN
    ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; ADD_CLAUSES] THEN
    ASM_SIMP_TAC[MAT2_MUL_ADJ_LEFT; SL2Z_DET; SLASH_ID] THEN
    REWRITE_TAC[int_pow_th; int_of_num_th; CX_POW] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form w (gammaH M H0) fu /\ modular_form w (gammaH M H0) fv /\
    modular_form w (gammaH M H0)
     (\z. Cx(real_of_int(&M pow n)) * (fa:complex->complex) z) /\
    modular_form w (gammaH M H0)
     (\z. Cx(real_of_int(&M pow n)) * (fb:complex->complex) z)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_ALT] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `gammaH M H` THEN ASM_REWRITE_TAC[GSYM MODULAR_FORM_ALT];
    ALL_TAC] THEN
  USE_THEN "pb" (MP_TAC o SPECL
   [`gm:mat2`; `w:num`; `fu:complex->complex`; `fv:complex->complex`;
    `\z. Cx(real_of_int(&M pow n)) * (fa:complex->complex) z`;
    `\z. Cx(real_of_int(&M pow n)) * (fb:complex->complex) z`;
    `pf:(1->num)->int`; `pg:(1->num)->int`;
    `\m. &M pow n * (pa:(1->num)->int) m`;
    `\m. &M pow n * (pb:(1->num)->int) m`;
    `ring_div (laurent_field (k:A ring)) (int_series_c k pa)
              (int_series_c k pb)`] o
   GEN_REWRITE_RULE I [IS_DIAMOND_PULLBACK_MOD_L]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FIELD_DIV_MUL_LCANCEL THEN
    ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "pb0" (MP_TAC o SPECL
   [`gm:mat2`; `w:num`; `fu:complex->complex`; `fv:complex->complex`;
    `\z. Cx(real_of_int(&M pow n)) * (fa:complex->complex) z`;
    `\z. Cx(real_of_int(&M pow n)) * (fb:complex->complex) z`;
    `pf:(1->num)->int`; `pg:(1->num)->int`;
    `\m. &M pow n * (pa:(1->num)->int) m`;
    `\m. &M pow n * (pb:(1->num)->int) m`;
    `ring_div (laurent_field (k:A ring)) (int_series_c k pa)
              (int_series_c k pb)`] o
   GEN_REWRITE_RULE I [IS_DIAMOND_PULLBACK_MOD_L]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FIELD_DIV_MUL_LCANCEL THEN
    ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_mod_pullback_saved_interface;;
type_invention_error := mg_mod_pullback_saved_tie;;
