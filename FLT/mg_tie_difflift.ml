(* ========================================================================= *)
(* The differentials of X_1(M) under the constant field extension to the     *)
(* complex numbers: lifts, regular differentials and q-expansions.           *)
(*                                                                           *)
(* Let k be an algebraically closed field with a homomorphism h from the     *)
(* rationals and sg : k -> C a homomorphism. The function field of X_1(M)    *)
(* over C is a constant field extension of the one over k along the          *)
(* coefficient map of sg (QEXP_FIELD_CONSTANT_EXTENSION), and a differential *)
(* om of the field over k has a lift to the field over C: the image under    *)
(* kahler_lift of z |-> d(sg z).                                             *)
(*                                                                           *)
(*   X1_REGULAR_DIFFERENTIALS_COMPLEX_LIFT: the lift of a regular            *)
(*     differential is regular, and the regular differentials over C are     *)
(*     spanned over C by the lifts of the regular differentials over k (the  *)
(*     theorem on differentials under a constant field extension, used for   *)
(*     the identity correspondence).                                         *)
(*   X1_DIFF_QEXP_COMPLEX_LIFT: the q-expansion of the lift of om is the     *)
(*     image of the q-expansion of om under the coefficient map (for         *)
(*     om = x dj the lift is sg(x) dj, and theta(j) goes to theta(j)).       *)
(*                                                                           *)
(* With the description of the regular differentials over k by cusp forms    *)
(* these give the regular differentials of X_1(M) over C as the cusp forms   *)
(* of weight two on Gamma_1(M). No new definitions.                          *)
(* ========================================================================= *)

let mg_tie_difflift_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_compare.ml";;
type_invention_error := false;;
needs "FLT/curvepic0diff.ml";;
type_invention_error := false;;
needs "FLT/mg_diff_diamond.ml";;

let mg_tie_difflift_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The lift of a regular differential of X_1(M) over k to C is regular, and  *)
(* the lifts span the regular differentials over C.                          *)
(* ------------------------------------------------------------------------- *)

let X1_REGULAR_DIFFERENTIALS_COMPLEX_LIFT = prove
 (`!(k:B ring) (h:real->B) (sg:B->complex) M.
        algebraically_closed_field k /\
        ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,complex_ring) sg /\ ~(M = 0)
        ==> (!om. om IN curve_regular_differentials
                         (k,x1_function_field_bar k h M) (laurent_const k)
                  ==> kahler_lift (k,x1_function_field_bar k h M)
                       (laurent_const k)
                       (FST(kahler_module
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring)),
                        \a y. SND(kahler_module
                                   (complex_ring,
                                    x1_function_field_bar complex_ring Cx M)
                                   (laurent_const complex_ring))
                                (laurent_coeffmap (k,complex_ring) sg a) y)
                       (\z. kahler_d
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring)
                             (laurent_coeffmap (k,complex_ring) sg z)) om IN
                      curve_regular_differentials
                       (complex_ring,x1_function_field_bar complex_ring Cx M)
                       (laurent_const complex_ring)) /\
            (!et. et IN curve_regular_differentials
                           (complex_ring,
                            x1_function_field_bar complex_ring Cx M)
                           (laurent_const complex_ring)
                   ==> et IN group_carrier(FST(submodule_generated
                        complex_ring
                        (FST(kahler_module
                              (complex_ring,
                               x1_function_field_bar complex_ring Cx M)
                              (laurent_const complex_ring)),
                         \c y. SND(kahler_module
                                    (complex_ring,
                                     x1_function_field_bar complex_ring Cx M)
                                    (laurent_const complex_ring))
                                 (laurent_const complex_ring c) y)
                        (IMAGE
                          (kahler_lift (k,x1_function_field_bar k h M)
                            (laurent_const k)
                            (FST(kahler_module
                                  (complex_ring,
                                   x1_function_field_bar complex_ring Cx M)
                                  (laurent_const complex_ring)),
                             \a y. SND(kahler_module
                                        (complex_ring,
                                         x1_function_field_bar
                                          complex_ring Cx M)
                                        (laurent_const complex_ring))
                                     (laurent_coeffmap (k,complex_ring) sg a)
                                     y)
                            (\z. kahler_d
                                  (complex_ring,
                                   x1_function_field_bar complex_ring Cx M)
                                  (laurent_const complex_ring)
                                  (laurent_coeffmap (k,complex_ring) sg z)))
                          (curve_regular_differentials
                            (k,x1_function_field_bar k h M)
                            (laurent_const k))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `field complex_ring /\
    ring_homomorphism (rational_field,complex_ring) Cx /\
    algebraically_closed_field complex_ring`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_COMPLEX_RING;
                ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `h:real->B`; `Cx`;
                 `sg:B->complex`; `congruence_subgroup_1 M`; `M:num`]
    QEXP_FIELD_CONSTANT_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GAMMAN_SUBSET_GAMMA1;
                    SL2_T_IN_CONGRUENCE_SUBGROUP_1];
    DISCH_THEN(LABEL_TAC "set1")] THEN
  ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR] THEN
  REWRITE_TAC[curve_regular_differentials; IN_ELIM_THM] THEN
  USE_THEN "set1" (fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    ASSUME_TAC(el 3 ths)) THEN
  SUBGOAL_THEN
   `field (qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)) /\
    field (qexp_function_field_c complex_ring (congruence_subgroup_1 M))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `field_extension
           (k:B ring,qexp_function_field_c k (congruence_subgroup_1 M))
                        (laurent_const k)`;
      UNDISCH_TAC
       `field_extension
         (complex_ring,qexp_function_field_c complex_ring
          (congruence_subgroup_1 M))
         (laurent_const complex_ring)`] THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
    `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
    `complex_ring`; `qexp_function_field_c complex_ring
        (congruence_subgroup_1 M)`;
    `qexp_function_field_c complex_ring (congruence_subgroup_1 M)`;
    `laurent_const (k:B ring)`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `sg:B->complex`; `laurent_const complex_ring`;
    `laurent_coeffmap (k:B ring,complex_ring) sg`;
    `I:(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)`;
    `I:(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)`;
    `laurent_coeffmap (k:B ring,complex_ring) sg`]
   CURVE_DIFFERENTIAL_CORRESPONDENCE_CONSTANT_FIELD_EXTENSION) THEN
  REWRITE_TAC[I_O_ID; I_THM] THEN
  ANTS_TAC THENL
   [USE_THEN "set1" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[ALGEBRAIC_EXTENSION_REFL;
                 FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
    REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "reg" (el 2 ths) THEN LABEL_TAC "span" (el 3 ths)) THEN
  CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:B ring`; `qexp_function_field_c (k:B ring)
        (congruence_subgroup_1 M)`;
        `complex_ring`; `qexp_function_field_c complex_ring
            (congruence_subgroup_1 M)`;
        `laurent_const (k:B ring)`; `laurent_const complex_ring`;
        `sg:B->complex`; `laurent_coeffmap (k:B ring,complex_ring) sg`]
       KAHLER_BASE_CHANGE_MAP_GEN) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
        USE_THEN "set1" (fun th -> REWRITE_TAC[th]);
        DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
          CONJUNCT1) THEN
        REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "reg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "span" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of the lift of a differential is the image of its         *)
(* q-expansion under the coefficient map: for om = x dj the lift is          *)
(* sg(x) dj, and theta(j) goes to theta(j).                                  *)
(* ------------------------------------------------------------------------- *)

let X1_DIFF_QEXP_COMPLEX_LIFT = prove
 (`!(k:B ring) (h:real->B) (sg:B->complex) M om.
        algebraically_closed_field k /\
        ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,complex_ring) sg /\ ~(M = 0) /\
        om IN group_carrier
               (FST(kahler_module (k,x1_function_field_bar k h M)
                                  (laurent_const k)))
        ==> modular_diff_qexp complex_ring
              (x1_function_field_bar complex_ring Cx M)
              (kahler_lift (k,x1_function_field_bar k h M)
                (laurent_const k)
                (FST(kahler_module
                      (complex_ring,x1_function_field_bar complex_ring Cx M)
                      (laurent_const complex_ring)),
                 \a y. SND(kahler_module
                            (complex_ring,
                             x1_function_field_bar complex_ring Cx M)
                            (laurent_const complex_ring))
                         (laurent_coeffmap (k,complex_ring) sg a) y)
                (\z. kahler_d
                      (complex_ring,x1_function_field_bar complex_ring Cx M)
                      (laurent_const complex_ring)
                      (laurent_coeffmap (k,complex_ring) sg z)) om) =
            laurent_coeffmap (k,complex_ring) sg
             (modular_diff_qexp k (x1_function_field_bar k h M) om)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `field complex_ring /\
    ring_homomorphism (rational_field,complex_ring) Cx /\
    algebraically_closed_field complex_ring`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_COMPLEX_RING;
                ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `h:real->B`; `Cx`;
                 `sg:B->complex`; `congruence_subgroup_1 M`; `M:num`]
    QEXP_FIELD_CONSTANT_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GAMMAN_SUBSET_GAMMA1;
                    SL2_T_IN_CONGRUENCE_SUBGROUP_1];
    DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      ASSUME_TAC(MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM (el 3 ths)) THEN
      ASSUME_TAC(el 4 ths))] THEN
  UNDISCH_TAC
   `om IN group_carrier
           (FST(kahler_module (k:B ring,x1_function_field_bar k h M)
                              (laurent_const k)))` THEN
  ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `congruence_subgroup_1 M`]
         QEXP_FIELD_DIFF_QEXP_SETTING) THEN
  MP_TAC(ISPECL [`complex_ring`; `congruence_subgroup_1 M`]
         QEXP_FIELD_DIFF_QEXP_SETTING) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_jq (k:B ring) IN
    ring_carrier(qexp_function_field_c k (congruence_subgroup_1 M)) /\
    laurent_coeffmap (k,complex_ring) sg (modular_jq (k:B ring)) =
    modular_jq complex_ring`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[TRANSCENDENTAL_OVER_IN_CARRIER];
      MATCH_MP_TAC MODULAR_JQ_COEFFMAP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
    `laurent_const (k:B ring)`; `modular_jq (k:B ring)`]
   CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC
    `om:((((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool))->bool`) (LABEL_TAC "ck")) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `x =
       curve_kahler_coeff
           (k:B ring,qexp_function_field_c k (congruence_subgroup_1 M))
          (laurent_const k) (modular_jq k) om` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL
   [`complex_ring`; `qexp_function_field_c complex_ring
    (congruence_subgroup_1 M)`;
    `laurent_const complex_ring`; `modular_jq complex_ring`]
   CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cc" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k,complex_ring) sg
      (x:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier(qexp_function_field_c complex_ring (congruence_subgroup_1 M))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism
       (qexp_function_field_c (k:B ring) (congruence_subgroup_1 M),
        qexp_function_field_c complex_ring (congruence_subgroup_1 M))
       (laurent_coeffmap (k,complex_ring) sg)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
    `complex_ring`; `qexp_function_field_c complex_ring
        (congruence_subgroup_1 M)`;
    `laurent_const (k:B ring)`; `laurent_const complex_ring`;
    `sg:B->complex`; `laurent_coeffmap (k:B ring,complex_ring) sg`;
    `x:((1->num)->B)#((1->num)->B)->bool`; `modular_jq (k:B ring)`]
   KAHLER_PULLBACK_SQUARE_SMUL_D) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[modular_diff_qexp] THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(x:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier(laurent_field k) /\
    modular_jq (k:B ring) IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism
       (qexp_function_field_c (k:B ring)
        (congruence_subgroup_1 M),laurent_field k) I` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; I_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `sg:B->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                    LAURENT_THETA]) THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `sg:B->complex`;
                 `modular_jq (k:B ring)`] LAURENT_COEFFMAP_LAURENT_THETA) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface is restored.                                                *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_tie_difflift_saved_interface;;
type_invention_error := mg_tie_difflift_saved_tie;;
