(* ========================================================================= *)
(* The regular differentials of X_1(M) over the complex numbers are the      *)
(* cusp forms of weight two on Gamma_1(M).                                   *)
(*                                                                           *)
(* The q-expansion om = x dj |-> x * theta(j) (modular_diff_qexp) maps the   *)
(* regular differentials of the function field of X_1(M) over the complex    *)
(* numbers onto the q-expansions of the cusp forms of weight two on          *)
(* Gamma_1(M): every regular differential has the q-expansion of a cusp      *)
(* form, and every cusp form has the q-expansion of a regular differential   *)
(* (REGULAR_DIFFERENTIALS_X1_COMPLEX_CUSP_FORMS).                            *)
(*                                                                           *)
(* The proof. Over an algebraically closed field k of algebraic numbers with *)
(* an embedding sg into C the statement is known in the form: the image      *)
(* under sg of the q-expansion of a regular differential over k is the       *)
(* q-expansion of a cusp form, and these images span the q-expansions of the *)
(* cusp forms over C (REGULAR_DIFFERENTIALS_X1_FUNCTION_FIELD_BAR_CUSP_FORM).*)
(* The regular differentials over C are spanned by the lifts of those over k *)
(* and the q-expansion of a lift is the image of the q-expansion             *)
(* (FLT/mg_tie_difflift.ml). So a regular differential over C is a           *)
(* finite combination of lifts, its q-expansion is the same combination of   *)
(* q-expansions of cusp forms, and that is the q-expansion of the            *)
(* combination of the forms; conversely for a cusp form.                     *)
(*                                                                           *)
(* The first section holds general lemmas. No new definitions.               *)
(* ========================================================================= *)

let mg_tie_diffcusp_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_tie_difflift.ml";;
type_invention_error := false;;
needs "FLT/mg_diff_end.ml";;
type_invention_error := false;;
needs "FLT/mg_lat_diff_basis.ml";;
type_invention_error := false;;
needs "FLT/mf_xhqexpratio.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_transport.ml";;
type_invention_error := false;;
needs "FLT/mf_modular_bridge.ml";;

let mg_tie_diffcusp_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

new_type_abbrev("mgtc_lb",`:((1->num)->B)#((1->num)->B)->bool`);;
new_type_abbrev("mgtc_lc",
  `:((1->num)->complex)#((1->num)->complex)->bool`);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The q-coefficients of a finite combination of cusp forms on Gamma_1(N).   *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_VSUM_CUSP_FORM_GAMMA1 = prove
 (`!k N (fam:A->complex->complex) (c:A->complex) J n.
        FINITE J /\
            (!j. j IN J ==> cusp_form k (congruence_subgroup_1 N) (fam j))
        ==> qcoefficient (&1) (\z. vsum J (\j. c j * fam j z)) n =
            vsum J (\j. c j * qcoefficient (&1) (fam j) n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cusp_form k (congruence_subgroup_1 N)
     (\z. vsum J (\j. (c:A->complex) j * (fam:A->complex->complex) j z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_VSUM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&k:int`; `congruence_subgroup_1 N`;
    `\j z. (c:A->complex) j * (fam:A->complex->complex) j z`;
    `J:A->bool`; `n:num`] QCOEFFICIENT_MODULAR_FORMS_VSUM) THEN
  REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN MATCH_MP_TAC MODULAR_FORMS_CMUL THEN
    MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
    REWRITE_TAC[GSYM MF_BRIDGE_CUSP_FORM_GAMMA1; ETA_AX] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_CMUL THEN
  MAP_EVERY EXISTS_TAC [`&k:int`; `congruence_subgroup_1 N`] THEN
  REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
  REWRITE_TAC[GSYM MF_BRIDGE_CUSP_FORM_GAMMA1; ETA_AX] THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Combinations of lifts.                                                    *)
(* ========================================================================= *)

(* The lift of a differential of X_1(M) from k to C along sg, as a term with *)
(* the free variables k, h, sg and M. In the terms of the tactics below the  *)
(* variable lf stands for it.                                                *)

let mg_tie_diffcusp_lift =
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

let mg_tie_diffcusp_tm tm =
  subst [mg_tie_diffcusp_lift,
         `lf:((mgtc_lb->mgtc_lb)->bool)->((mgtc_lc->mgtc_lc)->bool)`] tm;;

(* A statement with k, h, sg and M free and lf for the lift, closed.         *)

let mg_tie_diffcusp_closed tm =
  list_mk_forall([`k:B ring`; `h:real->B`; `sg:B->complex`; `M:num`],
                 mg_tie_diffcusp_tm tm);;

(* ------------------------------------------------------------------------- *)
(* A combination with complex coefficients c i of the lifts of regular       *)
(* differentials om i over k is a regular differential over C, and its       *)
(* q-expansion is the combination of the images of the q-expansions.         *)
(* ------------------------------------------------------------------------- *)

let X1_DIFF_QEXP_COMPLEX_LIFT_SUM = prove
 (mg_tie_diffcusp_closed
  `!n (c:num->complex) (om:num->(mgtc_lb->mgtc_lb)->bool).
        algebraically_closed_field (k:B ring) /\
        ring_homomorphism (rational_field,k) (h:real->B) /\
        ring_homomorphism (k,complex_ring) (sg:B->complex) /\ ~(M = 0) /\
        (!i. i < n
             ==> om i IN curve_regular_differentials
                          (k,x1_function_field_bar k h M) (laurent_const k))
        ==> group_sum
             (FST(kahler_module
                   (complex_ring,x1_function_field_bar complex_ring Cx M)
                   (laurent_const complex_ring)))
             {i | i < n}
             (\i. SND(kahler_module
                       (complex_ring,x1_function_field_bar complex_ring Cx M)
                       (laurent_const complex_ring))
                    (laurent_const complex_ring (c i))
                    ((lf:((mgtc_lb->mgtc_lb)->bool)->
                         ((mgtc_lc->mgtc_lc)->bool)) (om i))) IN
            curve_regular_differentials
             (complex_ring,x1_function_field_bar complex_ring Cx M)
             (laurent_const complex_ring) /\
            modular_diff_qexp complex_ring
             (x1_function_field_bar complex_ring Cx M)
             (group_sum
               (FST(kahler_module
                     (complex_ring,x1_function_field_bar complex_ring Cx M)
                     (laurent_const complex_ring)))
               {i | i < n}
               (\i. SND(kahler_module
                         (complex_ring,
                          x1_function_field_bar complex_ring Cx M)
                         (laurent_const complex_ring))
                      (laurent_const complex_ring (c i))
                      ((lf:((mgtc_lb->mgtc_lb)->bool)->
                           ((mgtc_lc->mgtc_lc)->bool)) (om i)))) =
            ring_sum (laurent_field complex_ring) {i | i < n}
             (\i. ring_mul (laurent_field complex_ring)
                    (laurent_const complex_ring (c i))
                    (laurent_coeffmap (k,complex_ring) sg
                      (modular_diff_qexp k (x1_function_field_bar k h M)
                        (om i))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "om"))))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `sg:B->complex`; `M:num`]
    X1_REGULAR_DIFFERENTIALS_COMPLEX_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "reg" o CONJUNCT1) THEN
  MP_TAC(SPEC `M:num` REGULAR_DIFFERENTIALS_X1_COMPLEX_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[submodule] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (LABEL_TAC "smul")) THEN
  SUBGOAL_THEN (mg_tie_diffcusp_tm
   `!i. i < n
        ==> (lf:((mgtc_lb->mgtc_lb)->bool)->((mgtc_lc->mgtc_lc)->bool))
             ((om:num->(mgtc_lb->mgtc_lb)->bool) i) IN
            group_carrier
             (FST(kahler_module
                   (complex_ring,x1_function_field_bar complex_ring Cx M)
                   (laurent_const complex_ring)))`)
  (LABEL_TAC "car") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "reg" (MP_TAC o SPEC `(om:num->(mgtc_lb->mgtc_lb)->bool) i`) THEN
    ANTS_TAC THENL
     [USE_THEN "om" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[curve_regular_differentials; IN_ELIM_THM]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_SUM THEN
    CONJ_TAC THENL [USE_THEN "sub" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "smul" MATCH_MP_TAC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    USE_THEN "reg" MATCH_MP_TAC THEN USE_THEN "om" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `M:num` X1_FUNCTION_FIELD_BAR_COMPLEX_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `x1_function_field_bar complex_ring Cx M`; `n:num`;
    `c:num->complex`;
    mg_tie_diffcusp_tm
     `\i:num. (lf:((mgtc_lb->mgtc_lb)->bool)->((mgtc_lc->mgtc_lc)->bool))
              ((om:num->(mgtc_lb->mgtc_lb)->bool) i)`]
   MODULAR_DIFF_QEXP_GROUP_SUM_SMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    BETA_TAC THEN DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC X1_DIFF_QEXP_COMPLEX_LIFT THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "om" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    SIMP_TAC[curve_regular_differentials; IN_ELIM_THM]]);;

(* ========================================================================= *)
(* The two directions, for a given field k of algebraic numbers.             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Every cusp form of weight two on Gamma_1(M) has the q-expansion of a      *)
(* regular differential of X_1(M) over C.                                    *)
(* ------------------------------------------------------------------------- *)

let X1_CUSP_FORM_QEXP_REGULAR_DIFFERENTIAL_COMPLEX = prove
 (`!(k:B ring) (h:real->B) (sg:B->complex) M f.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ring_homomorphism (k,complex_ring) sg /\ ~(M = 0) /\
        cusp_form 2 (congruence_subgroup_1 M) f
        ==> ?et. et IN curve_regular_differentials
                        (complex_ring,x1_function_field_bar complex_ring Cx M)
                        (laurent_const complex_ring) /\
                 modular_diff_qexp complex_ring
                   (x1_function_field_bar complex_ring Cx M) et =
                 laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) f (m one))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `sg:B->complex`]
    REGULAR_DIFFERENTIALS_X1_FUNCTION_FIELD_BAR_CUSP_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `f:complex->complex` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN
    `om:num->(mgtc_lb->mgtc_lb)->bool` (X_CHOOSE_THEN `c:num->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `sg:B->complex`; `M:num`; `n:num`;
    `c:num->complex`; `om:num->(mgtc_lb->mgtc_lb)->bool`]
   X1_DIFF_QEXP_COMPLEX_LIFT_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    EXISTS_TAC (rand(rator(concl(CONJUNCT1 th)))) THEN ACCEPT_TAC th));;

(* ------------------------------------------------------------------------- *)
(* Every regular differential of X_1(M) over C has the q-expansion of a cusp *)
(* form of weight two on Gamma_1(M): it is a combination of finitely many    *)
(* lifts.                                                                    *)
(* ------------------------------------------------------------------------- *)

let X1_REGULAR_DIFFERENTIALS_COMPLEX_QEXP_CUSP_FORM = prove
 (`!(k:B ring) (h:real->B) (sg:B->complex) M et.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ring_homomorphism (k,complex_ring) sg /\ ~(M = 0) /\
        et IN curve_regular_differentials
               (complex_ring,x1_function_field_bar complex_ring Cx M)
               (laurent_const complex_ring)
        ==> ?f. cusp_form 2 (congruence_subgroup_1 M) f /\
                modular_diff_qexp complex_ring
                  (x1_function_field_bar complex_ring Cx M) et =
                laurent_embed complex_ring
                  (\m:1->num. qcoefficient (&1) f (m one))`,
  let lemma = prove
   (`!(gm:P->Q) (om:num->P) s n.
        (!m. m < n ==> om m IN s) /\
        (!x. x IN s ==> ?m. m < n /\ om m = x)
        ==> IMAGE gm s = IMAGE (\i. gm (om i)) {i | i < n}`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `sg:B->complex`; `M:num`]
    X1_REGULAR_DIFFERENTIALS_COMPLEX_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "reg")
   (MP_TAC o SPEC `et:(mgtc_lc->mgtc_lc)->bool`)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `M:num` REGULAR_DIFFERENTIALS_X1_COMPLEX_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[CARRIER_SUBMODULE_GENERATED] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] MODULE_SPAN_FINITARY)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:((mgtc_lc->mgtc_lc)->bool)->bool`
   (fun th ->
      MP_TAC(CONJUNCT2(CONJUNCT2 th)) THEN
      MP_TAC(GEN_REWRITE_RULE I [FINITE_SUBSET_IMAGE]
              (CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th)))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `s':((mgtc_lb->mgtc_lb)->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL
   [`s':((mgtc_lb->mgtc_lb)->bool)->bool`;
    `CARD(s':((mgtc_lb->mgtc_lb)->bool)->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  ABBREV_TAC `n = CARD(s':((mgtc_lb->mgtc_lb)->bool)->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `om:num->(mgtc_lb->mgtc_lb)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "oms")
     (LABEL_TAC "sur" o REWRITE_RULE[EXISTS_UNIQUE_THM]))) THEN
  SUBGOAL_THEN (mg_tie_diffcusp_tm
   `IMAGE (lf:((mgtc_lb->mgtc_lb)->bool)->((mgtc_lc->mgtc_lc)->bool))
          (s':((mgtc_lb->mgtc_lb)->bool)->bool) =
    IMAGE (\i. lf ((om:num->(mgtc_lb->mgtc_lb)->bool) i)) {i | i < n}`)
  SUBST1_TAC THENL
   [MATCH_MP_TAC lemma THEN
    USE_THEN "oms" (fun th1 -> USE_THEN "sur" (fun th2 ->
      MESON_TAC[th1; th2]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (om:num->(mgtc_lb->mgtc_lb)->bool) i IN
            curve_regular_differentials
             (k:B ring,x1_function_field_bar k h M) (laurent_const k)`
  (LABEL_TAC "omr") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "oms" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c ==> d <=> c ==> a /\ b ==> d`]
   MODULE_SPAN_IMAGE_GROUP_SUM_TOTAL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "reg" (MP_TAC o SPEC `(om:num->(mgtc_lb->mgtc_lb)->bool) i`) THEN
    ANTS_TAC THENL
     [USE_THEN "omr" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[curve_regular_differentials; IN_ELIM_THM]];
    ALL_TAC] THEN
  BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` (SUBST1_TAC o CONJUNCT2)) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `sg:B->complex`; `M:num`; `n:num`;
    `c:num->complex`; `om:num->(mgtc_lb->mgtc_lb)->bool`]
   X1_DIFF_QEXP_COMPLEX_LIFT_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `?fam. !i. i < n
              ==> cusp_form 2 (congruence_subgroup_1 M) (fam i) /\
                  laurent_coeffmap (k:B ring,complex_ring) sg
                   (modular_diff_qexp k (x1_function_field_bar k h M)
                     ((om:num->(mgtc_lb->mgtc_lb)->bool) i)) =
                  laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1)
                    ((fam:num->complex->complex) i)
                                      (m one))`
  (X_CHOOSE_THEN `fam:num->complex->complex` (LABEL_TAC "fam")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `sg:B->complex`]
      REGULAR_DIFFERENTIALS_X1_FUNCTION_FIELD_BAR_CUSP_FORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    USE_THEN "omr" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `\z:complex. vsum {i:num | i < n}
                 (\i. (c:num->complex) i *
                      (fam:num->complex->complex) i z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "fam" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. qcoefficient (&1)
         (\z. vsum {i | i < n}
               (\i. (c:num->complex) i *
                    (fam:num->complex->complex) i z)) j =
        vsum {i | i < n} (\i. c i * qcoefficient (&1) (fam i) j)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC QCOEFF_VSUM_CUSP_FORM_GAMMA1 THEN
    MAP_EVERY EXISTS_TAC [`2`; `M:num`] THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "fam" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`c:num->complex`;
    `\(i:num) (m:1->num). qcoefficient (&1) ((fam:num->complex->complex) i)
                                 (m one)`;
    `{i:num | i < n}`] LAURENT_EMBED_COMPLEX_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
  USE_THEN "fam" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);;

(* ========================================================================= *)
(* The regular differentials over C and the cusp forms.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The q-expansions of the regular differentials of X_1(M) over the complex  *)
(* numbers are the q-expansions of the cusp forms of weight two on           *)
(* Gamma_1(M). (An algebraic closure k of the rationals with an embedding    *)
(* into C exists; the statements above are used for it.)                     *)
(* ------------------------------------------------------------------------- *)

let REGULAR_DIFFERENTIALS_X1_COMPLEX_CUSP_FORMS = prove
 (`!M. ~(M = 0)
       ==> (!et. et IN curve_regular_differentials
                        (complex_ring,x1_function_field_bar complex_ring Cx M)
                        (laurent_const complex_ring)
                 ==> ?f. cusp_form 2 (congruence_subgroup_1 M) f /\
                         modular_diff_qexp complex_ring
                           (x1_function_field_bar complex_ring Cx M) et =
                         laurent_embed complex_ring
                           (\m:1->num. qcoefficient (&1) f (m one))) /\
           (!f. cusp_form 2 (congruence_subgroup_1 M) f
                ==> ?et. et IN curve_regular_differentials
                                (complex_ring,
                                 x1_function_field_bar complex_ring Cx M)
                                (laurent_const complex_ring) /\
                         modular_diff_qexp complex_ring
                           (x1_function_field_bar complex_ring Cx M) et =
                         laurent_embed complex_ring
                           (\m:1->num. qcoefficient (&1) f (m one)))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `rational_field` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(real#num)ring` (X_CHOOSE_THEN
    `h:real->real#num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`rational_field`; `k:(real#num)ring`; `complex_ring`;
    `h:real->real#num`; `Cx`] ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL];
    DISCH_THEN(X_CHOOSE_THEN `sg:real#num->complex` STRIP_ASSUME_TAC)] THEN
  CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:real#num`,`:B`]
      X1_REGULAR_DIFFERENTIALS_COMPLEX_QEXP_CUSP_FORM);
    MATCH_MP_TAC(INST_TYPE [`:real#num`,`:B`]
      X1_CUSP_FORM_QEXP_REGULAR_DIFFERENTIAL_COMPLEX)] THEN
  MAP_EVERY EXISTS_TAC
   [`k:(real#num)ring`; `h:real->real#num`; `sg:real#num->complex`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations are removed and the interface is restored.         *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "mgtc_lb";;
remove_type_abbrev "mgtc_lc";;
the_interface := mg_tie_diffcusp_saved_interface;;
type_invention_error := mg_tie_diffcusp_saved_tie;;
