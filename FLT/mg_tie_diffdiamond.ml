(* ========================================================================= *)
(* The diamond correspondences of X_1(M) on the lifts of differentials from  *)
(* an algebraically closed field k to the complex numbers.                   *)
(*                                                                           *)
(* Let sg : k -> C be a homomorphism. For a differential om = x dj of the    *)
(* function field of X_1(M) over k the diamond correspondence at d is        *)
(* (s^-1 x) dj with the diamond automorphism s, which fixes j                *)
(* (CURVE_DIFFERENTIAL_CORRESPONDENCE_AUTOMORPHISM), the lift of om to C is  *)
(* sg(x) dj, and the diamond automorphisms over k and over C commute with    *)
(* the coefficient map of sg (X1_DIAMOND_AUT_BAR_COEFFMAP). So the           *)
(* q-expansion of the diamond correspondence over C applied to the lift of   *)
(* om is the image under sg of the q-expansion of the diamond correspondence *)
(* over k applied to om (X1_DIAMOND_DIFF_QEXP_COMPLEX_LIFT).                 *)
(*                                                                           *)
(* No new definitions.                                                       *)
(* ========================================================================= *)

let mg_tie_diffdiamond_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_tie_difflift.ml";;
type_invention_error := false;;
needs "FLT/mg_lat_diff_real.ml";;

let mg_tie_diffdiamond_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

new_type_abbrev("mgtd_lb",`:((1->num)->B)#((1->num)->B)->bool`);;
new_type_abbrev("mgtd_lc",
  `:((1->num)->complex)#((1->num)->complex)->bool`);;
new_type_abbrev("mgtd_lq",`:((1->num)->real)#((1->num)->real)->bool`);;

(* The lift of a differential of X_1(M) from k to C along sg, as a term with *)
(* the free variables k, h, sg and M; lf stands for it in the statement.     *)

let mg_tie_diffdiamond_lift =
 `kahler_lift (k:B ring,x1_function_field_bar k h M) (laurent_const k)
   (FST(kahler_module
         (complex_ring,x1_function_field_bar complex_ring Cx M)
         (laurent_const complex_ring)),
    \a y. SND(kahler_module
               (complex_ring,x1_function_field_bar complex_ring Cx M)
               (laurent_const complex_ring))
            (laurent_coeffmap (k,complex_ring) (sg:B->complex) a) y)
   (\z. kahler_d (complex_ring,x1_function_field_bar complex_ring Cx M)
          (laurent_const complex_ring)
          (laurent_coeffmap (k,complex_ring) sg z))`;;

let mg_tie_diffdiamond_closed tm =
  list_mk_forall([`k:B ring`; `h:real->B`; `sg:B->complex`; `M:num`],
    subst [mg_tie_diffdiamond_lift,
           `lf:((mgtd_lb->mgtd_lb)->bool)->((mgtd_lc->mgtd_lc)->bool)`] tm);;

let X1_DIAMOND_DIFF_QEXP_COMPLEX_LIFT = prove
 (mg_tie_diffdiamond_closed
  `!d (om:(mgtd_lb->mgtd_lb)->bool).
        algebraically_closed_field (k:B ring) /\
        ring_homomorphism (rational_field,k) (h:real->B) /\
        ring_homomorphism (k,complex_ring) (sg:B->complex) /\ ~(M = 0) /\
        om IN group_carrier
               (FST(kahler_module (k,x1_function_field_bar k h M)
                                  (laurent_const k)))
        ==> modular_diff_qexp complex_ring
             (x1_function_field_bar complex_ring Cx M)
             (curve_differential_correspondence
               (complex_ring,x1_function_field_bar complex_ring Cx M,
                x1_function_field_bar complex_ring Cx M)
               (laurent_const complex_ring) (laurent_const complex_ring)
               (diamond_aut_bar complex_ring Cx M d) I
               ((lf:((mgtd_lb->mgtd_lb)->bool)->((mgtd_lc->mgtd_lc)->bool))
                om)) =
            laurent_coeffmap (k,complex_ring) sg
             (modular_diff_qexp k (x1_function_field_bar k h M)
               (curve_differential_correspondence
                 (k,x1_function_field_bar k h M,x1_function_field_bar k h M)
                 (laurent_const k) (laurent_const k)
                 (diamond_aut_bar k h M d) I om))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASSUME_TAC FIELD_COMPLEX_RING THEN
  ASSUME_TAC RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_JQ_SETTING) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`]
    X1_FUNCTION_FIELD_BAR_JQ_SETTING) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FINITE_OVER_JQ) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FINITE_OVER_JQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `h:real->B`; `Cx`;
                 `sg:B->complex`; `congruence_subgroup_1 M`; `M:num`]
    QEXP_FIELD_CONSTANT_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GAMMAN_SUBSET_GAMMA1;
                    SL2_T_IN_CONGRUENCE_SUBGROUP_1;
                    ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`] X1_FUNCTION_FIELD_BAR) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`] X1_FUNCTION_FIELD_BAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM (el 3 ths)) THEN
    ASSUME_TAC(el 4 ths)) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(x1_function_field_bar (k:B ring) h M)
        ==> diamond_aut_bar complex_ring Cx M d
             (laurent_coeffmap (k,complex_ring) sg x) =
            laurent_coeffmap (k,complex_ring) sg (diamond_aut_bar k h M d x)`
  (LABEL_TAC "comm") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC X1_DIAMOND_AUT_BAR_COEFFMAP THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD] THEN
    MP_TAC(ISPECL [`complex_ring`; `(sg:B->complex) o (h:real->B)`; `Cx`]
      RATIONAL_FIELD_HOMOMORPHISMS_EQ) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `k:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`]
    DIAMOND_AUT_BAR_IN_GALOIS_GROUP) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `d:num`]
    DIAMOND_AUT_BAR_IN_GALOIS_GROUP) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`]
    DIAMOND_AUT_BAR_MODULAR_JQ) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `d:num`]
    DIAMOND_AUT_BAR_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `sk = diamond_aut_bar (k:B ring) h M d` THEN
  ABBREV_TAC `sc = diamond_aut_bar complex_ring Cx M d` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "galc") THEN DISCH_THEN(LABEL_TAC "galk") THEN
  USE_THEN "galc" (LABEL_TAC "pc" o CONJUNCT1 o
    REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM]) THEN
  USE_THEN "galk" (LABEL_TAC "pk" o CONJUNCT1 o
    REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM]) THEN
  USE_THEN "pk" (STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  USE_THEN "pc" (STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
    `laurent_const (k:B ring)`; `modular_jq (k:B ring)`]
   CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC `om:(mgtd_lb->mgtd_lb)->bool`) (K ALL_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `x = curve_kahler_coeff (k:B ring,x1_function_field_bar k h M)
          (laurent_const k) (modular_jq k) om` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "omx")) THEN
  SUBGOAL_THEN
   `inverse (sk:mgtd_lb->mgtd_lb) x IN
    ring_carrier(x1_function_field_bar (k:B ring) h M)`
  ASSUME_TAC THENL
   [USE_THEN "pk" (MP_TAC o SPEC `inverse (sk:mgtd_lb->mgtd_lb) x` o
      MATCH_MP PERMUTES_IN_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
    `laurent_const (k:B ring)`; `modular_jq (k:B ring)`;
    `sk:mgtd_lb->mgtd_lb`; `om:(mgtd_lb->mgtd_lb)->bool`]
   CURVE_DIFFERENTIAL_CORRESPONDENCE_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
    `inverse (sk:mgtd_lb->mgtd_lb) x`; `modular_jq (k:B ring)`]
   MODULAR_DIFF_QEXP_SMUL_D) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "omx" (SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
    `complex_ring`; `x1_function_field_bar complex_ring Cx M`;
    `laurent_const (k:B ring)`; `laurent_const complex_ring`;
    `sg:B->complex`; `laurent_coeffmap (k:B ring,complex_ring) sg`;
    `x:mgtd_lb`; `modular_jq (k:B ring)`]
   KAHLER_PULLBACK_SQUARE_SMUL_D) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k,complex_ring) sg (modular_jq (k:B ring)) =
    modular_jq complex_ring`
  (fun th -> ASSUME_TAC th THEN SUBST1_TAC th) THENL
   [MATCH_MP_TAC MODULAR_JQ_COEFFMAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `y = laurent_coeffmap (k:B ring,complex_ring) sg x` THEN
  SUBGOAL_THEN
   `(y:mgtd_lc) IN ring_carrier(x1_function_field_bar complex_ring Cx M) /\
    laurent_coeffmap (k:B ring,complex_ring) sg
      (inverse (sk:mgtd_lb->mgtd_lb) x) IN
    ring_carrier(x1_function_field_bar complex_ring Cx M)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    UNDISCH_TAC
     `ring_homomorphism
       (x1_function_field_bar (k:B ring) h M,
        x1_function_field_bar complex_ring Cx M)
       (laurent_coeffmap (k,complex_ring) sg)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(kahler_module
         (complex_ring,x1_function_field_bar complex_ring Cx M)
         (laurent_const complex_ring)) (y:mgtd_lc)
      (kahler_d (complex_ring,x1_function_field_bar complex_ring Cx M)
         (laurent_const complex_ring) (modular_jq complex_ring)) IN
    group_carrier
     (FST(kahler_module
           (complex_ring,x1_function_field_bar complex_ring Cx M)
           (laurent_const complex_ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC KAHLER_MODULE_SMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC KAHLER_D_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `x1_function_field_bar complex_ring Cx M`;
    `laurent_const complex_ring`; `modular_jq complex_ring`;
    `sc:mgtd_lc->mgtd_lc`;
    `SND(kahler_module
          (complex_ring,x1_function_field_bar complex_ring Cx M)
          (laurent_const complex_ring)) (y:mgtd_lc)
       (kahler_d (complex_ring,x1_function_field_bar complex_ring Cx M)
          (laurent_const complex_ring) (modular_jq complex_ring))`]
   CURVE_DIFFERENTIAL_CORRESPONDENCE_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `x1_function_field_bar complex_ring Cx M`;
    `laurent_const complex_ring`; `modular_jq complex_ring`]
   CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `y:mgtd_lc` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `inverse (sc:mgtd_lc->mgtd_lc) y =
    laurent_coeffmap (k:B ring,complex_ring) sg
      (inverse (sk:mgtd_lb->mgtd_lb) x)`
  SUBST1_TAC THENL
   [USE_THEN "comm" (MP_TAC o SPEC `inverse (sk:mgtd_lb->mgtd_lb) x`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `inverse (sc:mgtd_lc->mgtd_lc)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `x1_function_field_bar complex_ring Cx M`;
    `laurent_coeffmap (k:B ring,complex_ring) sg
       (inverse (sk:mgtd_lb->mgtd_lb) x)`;
    `modular_jq complex_ring`] MODULAR_DIFF_QEXP_SMUL_D) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `inverse (sk:mgtd_lb->mgtd_lb) x IN
    ring_carrier(laurent_field (k:B ring)) /\
    modular_jq (k:B ring) IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism
       (x1_function_field_bar (k:B ring) h M,laurent_field k) I` THEN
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
(* Hence, for a differential om over k whose q-expansion goes to the         *)
(* q-expansion of a cusp form f under sg, and d with a diamond automorphism  *)
(* over the rationals and its base change to k: the diamond correspondence   *)
(* over C applied to the lift of om has the q-expansion of the diamond       *)
(* operator applied to f.                                                    *)
(* ------------------------------------------------------------------------- *)

let X1_DIAMOND_DIFF_QEXP_COMPLEX_LIFT_CUSP_FORM = prove
 (mg_tie_diffdiamond_closed
  `!d (om:(mgtd_lb->mgtd_lb)->bool) (f:complex->complex).
        algebraically_closed_field (k:B ring) /\
        algebraic_extension (rational_field,k) (h:real->B) /\
        ring_homomorphism (k,complex_ring) (sg:B->complex) /\ ~(M = 0) /\
        (?s. s IN group_carrier
                   (galois_group (rational_field,x1_function_field M)
                                 (laurent_const rational_field)) /\
             is_diamond_aut M d s) /\
        (?s'. s' IN group_carrier
                     (galois_group (k,x1_function_field_bar k h M)
                                   (laurent_const k)) /\
              is_base_change_aut_of k h (x1_function_field M)
                (diamond_aut M d) s') /\
        om IN group_carrier
               (FST(kahler_module (k,x1_function_field_bar k h M)
                                  (laurent_const k))) /\
        cusp_form 2 (congruence_subgroup_1 M) f /\
        laurent_coeffmap (k,complex_ring) sg
          (modular_diff_qexp k (x1_function_field_bar k h M) om) =
        laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one))
        ==> modular_diff_qexp complex_ring
             (x1_function_field_bar complex_ring Cx M)
             (curve_differential_correspondence
               (complex_ring,x1_function_field_bar complex_ring Cx M,
                x1_function_field_bar complex_ring Cx M)
               (laurent_const complex_ring) (laurent_const complex_ring)
               (diamond_aut_bar complex_ring Cx M d) I
               ((lf:((mgtd_lb->mgtd_lb)->bool)->((mgtd_lc->mgtd_lc)->bool))
                om)) =
            laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1) (diamond M 2 (&d) f) (m one))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `sg:B->complex`; `M:num`; `d:num`;
    `om:(mgtd_lb->mgtd_lb)->bool`] X1_DIAMOND_DIFF_QEXP_COMPLEX_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC COEFFMAP_DIFF_QEXP_CORRESPONDENCE_DIAMOND_AUT_BAR THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `s:mgtd_lq->mgtd_lq` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `s':mgtd_lb->mgtd_lb` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations are removed and the interface is restored.         *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "mgtd_lb";;
remove_type_abbrev "mgtd_lc";;
remove_type_abbrev "mgtd_lq";;
the_interface := mg_tie_diffdiamond_saved_interface;;
type_invention_error := mg_tie_diffdiamond_saved_tie;;
