(* ========================================================================= *)
(* The diamond correspondences of X_1(M) over the complex numbers and the    *)
(* diamond operators on cusp forms.                                          *)
(*                                                                           *)
(*   RING_SUM_LAURENT_EMBED_QCOEFF_CUSP_FORMS: a combination with complex    *)
(*     coefficients of the q-series of cusp forms on Gamma_1(N) is the       *)
(*     q-series of the combination of the cusp forms.                        *)
(*   DIAMOND_VSUM_UHP: the diamond operator at d coprime to N of a function  *)
(*     that agrees on the upper half-plane with a combination of functions   *)
(*     is the combination of their images.                                   *)
(*   X1_DIAMOND_DIFF_QEXP_COMPLEX_CUSP_FORM: if a regular differential et    *)
(*     of X_1(M) over C has the q-expansion of the cusp form f of weight 2   *)
(*     on Gamma_1(M), then its image under the diamond correspondence at d   *)
(*     has the q-expansion of the cusp form <d> f. The field k,              *)
(*     algebraically closed and algebraic over Q, enters through the two     *)
(*     facts on the diamond automorphism at d over Q and over k, which       *)
(*     are antecedents, and through a homomorphism sg of k into C.           *)
(*                                                                           *)
(* The proof writes et as a combination of lifts of regular differentials    *)
(* over k (FLT/mg_tie_diffdiamondc.ml), where the correspondence is          *)
(* known (FLT/mg_tie_diffdiamond.ml), and uses that the diamond              *)
(* correspondence over C maps a combination to the combination of the        *)
(* images. No new definitions.                                               *)
(* ========================================================================= *)
let mg_tie_diamondcusp_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_tie_diffdiamondc.ml";;

let mg_tie_diamondcusp_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

new_type_abbrev("mgtf_lb",`:((1->num)->B)#((1->num)->B)->bool`);;
new_type_abbrev("mgtf_lc",
  `:((1->num)->complex)#((1->num)->complex)->bool`);;
new_type_abbrev("mgtf_om",`:(mgtf_lc->mgtf_lc)->bool`);;

(* ------------------------------------------------------------------------- *)
(* Combinations of q-series of cusp forms.                                   *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_LAURENT_EMBED_QCOEFF_CUSP_FORMS = prove
 (`!k N n (c:num->complex) t (fam:num->complex->complex).
        (!i. i < n
             ==> cusp_form k (congruence_subgroup_1 N) (fam i) /\
                 t i = laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) (fam i) (m one)))
        ==> ring_sum (laurent_field complex_ring) {i | i < n}
             (\i. ring_mul (laurent_field complex_ring)
                    (laurent_const complex_ring (c i)) (t i)) =
            laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1)
                (\z. vsum {i | i < n} (\i. c i * fam i z)) (m one))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "fam") THEN
  SUBGOAL_THEN
   `!j. qcoefficient (&1)
         (\z. vsum {i | i < n}
               (\i. (c:num->complex) i *
                    (fam:num->complex->complex) i z)) j =
        vsum {i | i < n} (\i. c i * qcoefficient (&1) (fam i) j)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC QCOEFF_VSUM_CUSP_FORM_GAMMA1 THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN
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

(* ------------------------------------------------------------------------- *)
(* The diamond operator on a combination.                                    *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_VSUM_UHP = prove
 (`!N k d n (c:num->complex) (fam:num->complex->complex) f.
        coprime(d,N) /\
        (!z. z IN upper_halfplane
         ==> vsum {i | i < n} (\i. c i * fam i z) = f z)
        ==> !z. z IN upper_halfplane
                ==> vsum {i | i < n}
                         (\i. c i * diamond N k (&d) (fam i) z) =
                    diamond N k (&d) f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[diamond] THEN
  MP_TAC(SPECL [`N:num`; `&d:int`] GAMMA0D) THEN
  ASM_REWRITE_TAC[GSYM num_coprime] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET] GAMMA0_SUBSET_SL2Z)) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SL2Z_DET_POS) THEN
  TRANS_TAC EQ_TRANS
   `modular_slash (&k) (gamma0d N (&d)) (\w. Cx(&1) * vsum {i | i < n}
                                         (\i. (c:num->complex) i *
                                              (fam:num->complex->complex) i w))
                                                  z` THEN
  CONJ_TAC THENL
   [SIMP_TAC[SLASH_CMUL_VSUM; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[COMPLEX_MUL_LID];
    MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_REWRITE_TAC[COMPLEX_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The diamond correspondence over C on a regular differential.              *)
(* ------------------------------------------------------------------------- *)

(* The lift of a differential of X_1(M) from k to C along sg, as a term with *)
(* the free variables k, h, sg and M; lf stands for it in the terms below.   *)

let mg_tie_diamondcusp_lift =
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

let mg_tie_diamondcusp_tm tm =
  subst [mg_tie_diamondcusp_lift,
         `lf:((mgtf_lb->mgtf_lb)->bool)->mgtf_om`] tm;;

(* The diamond correspondence at d over C, and the q-expansion over C.       *)

let mg_tie_diamondcusp_dc tm =
  mk_comb(`curve_differential_correspondence
            (complex_ring,x1_function_field_bar complex_ring Cx M,
             x1_function_field_bar complex_ring Cx M)
            (laurent_const complex_ring) (laurent_const complex_ring)
            (diamond_aut_bar complex_ring Cx M d) I`,tm);;

let mg_tie_diamondcusp_qe tm =
  mk_comb(`modular_diff_qexp complex_ring
            (x1_function_field_bar complex_ring Cx M)`,tm);;

let X1_DIAMOND_DIFF_QEXP_COMPLEX_CUSP_FORM = prove
 (`!(k:B ring) (h:real->B) (sg:B->complex) M d (et:mgtf_om)
    (f:complex->complex).
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ring_homomorphism (k,complex_ring) sg /\ ~(M = 0) /\ coprime(d,M) /\
        (?s. s IN group_carrier
                   (galois_group (rational_field,x1_function_field M)
                                 (laurent_const rational_field)) /\
             is_diamond_aut M d s) /\
        (?s'. s' IN group_carrier
                     (galois_group (k,x1_function_field_bar k h M)
                                   (laurent_const k)) /\
              is_base_change_aut_of k h (x1_function_field M)
                (diamond_aut M d) s') /\
        et IN curve_regular_differentials
               (complex_ring,x1_function_field_bar complex_ring Cx M)
               (laurent_const complex_ring) /\
        cusp_form 2 (congruence_subgroup_1 M) f /\
        modular_diff_qexp complex_ring
          (x1_function_field_bar complex_ring Cx M) et =
        laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one))
        ==> modular_diff_qexp complex_ring
             (x1_function_field_bar complex_ring Cx M)
             (curve_differential_correspondence
               (complex_ring,x1_function_field_bar complex_ring Cx M,
                x1_function_field_bar complex_ring Cx M)
               (laurent_const complex_ring) (laurent_const complex_ring)
               (diamond_aut_bar complex_ring Cx M d) I et) =
            laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1) (diamond M 2 (&d) f) (m one))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "in1")
       (CONJUNCTS_THEN2 (LABEL_TAC "in2") (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `sg:B->complex`; `M:num`; `et:mgtf_om`]
   X1_REGULAR_DIFFERENTIALS_COMPLEX_LIFT_COMBINATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->complex`
   (X_CHOOSE_THEN `om:num->(mgtf_lb->mgtf_lb)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "omr") SUBST1_TAC)))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `sg:B->complex`; `M:num`]
    X1_REGULAR_DIFFERENTIALS_COMPLEX_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "reg" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (om:num->(mgtf_lb->mgtf_lb)->bool) i IN
            group_carrier
             (FST(kahler_module (k:B ring,x1_function_field_bar k h M)
                                (laurent_const k)))`
  (LABEL_TAC "omc") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "omr" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[curve_regular_differentials; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN (mg_tie_diamondcusp_tm
   `!i. i < n
        ==> (lf:((mgtf_lb->mgtf_lb)->bool)->mgtf_om)
             ((om:num->(mgtf_lb->mgtf_lb)->bool) i) IN
            group_carrier
             (FST(kahler_module
                   (complex_ring,x1_function_field_bar complex_ring Cx M)
                   (laurent_const complex_ring)))`)
  (LABEL_TAC "car") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "reg" (MP_TAC o SPEC
     `(om:num->(mgtf_lb->mgtf_lb)->bool) i`) THEN
    ANTS_TAC THENL
     [USE_THEN "omr" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[curve_regular_differentials; IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `d:num`; `n:num`; `c:num->complex`;
    mg_tie_diamondcusp_tm
     `\i:num. (lf:((mgtf_lb->mgtf_lb)->bool)->mgtf_om)
              ((om:num->(mgtf_lb->mgtf_lb)->bool) i)`]
   X1_DIAMOND_DIFFERENTIAL_CORRESPONDENCE_COMPLEX_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dcar") SUBST1_TAC)] THEN
  MP_TAC(SPEC `M:num` X1_FUNCTION_FIELD_BAR_COMPLEX_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `x1_function_field_bar complex_ring Cx M`; `n:num`;
    `c:num->complex`;
    mk_abs(`i:num`,mg_tie_diamondcusp_dc(mg_tie_diamondcusp_tm
     `(lf:((mgtf_lb->mgtf_lb)->bool)->mgtf_om)
      ((om:num->(mgtf_lb->mgtf_lb)->bool) i)`))]
   MODULAR_DIFF_QEXP_GROUP_SUM_SMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    BETA_TAC THEN DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `sg:B->complex`; `M:num`; `n:num`;
    `c:num->complex`; `om:num->(mgtf_lb->mgtf_lb)->bool`]
   X1_DIFF_QEXP_COMPLEX_LIFT_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `?fam. !i. i < n
              ==> cusp_form 2 (congruence_subgroup_1 M) (fam i) /\
                  laurent_coeffmap (k:B ring,complex_ring) sg
                   (modular_diff_qexp k (x1_function_field_bar k h M)
                     ((om:num->(mgtf_lb->mgtf_lb)->bool) i)) =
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
  SUBGOAL_THEN
   `!i. i < n
        ==> cusp_form 2 (congruence_subgroup_1 M)
             (diamond M 2 (&d) ((fam:num->complex->complex) i))`
  (LABEL_TAC "dcusp") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`M:num`; `{1}`; `2`; `(fam:num->complex->complex) i`;
                  `d:num`] GAMMAH_DIAMOND_CUSP_FORM) THEN
    ASM_REWRITE_TAC[GAMMAH_TRIVIAL; ZMOD_UNIT_SUBGROUP_TRIVIAL] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "fam" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_forall(`i:num`,mk_imp(`i:num < n`,
     mk_eq(mg_tie_diamondcusp_qe(mg_tie_diamondcusp_dc(mg_tie_diamondcusp_tm
            `(lf:((mgtf_lb->mgtf_lb)->bool)->mgtf_om)
             ((om:num->(mgtf_lb->mgtf_lb)->bool) i)`)),
           `laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1)
                (diamond M 2 (&d) ((fam:num->complex->complex) i))
                (m one))`))))
  (LABEL_TAC "dq") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC X1_DIAMOND_DIFF_QEXP_COMPLEX_LIFT_CUSP_FORM THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [USE_THEN "omc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "fam" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`2`; `M:num`; `n:num`; `c:num->complex`;
    `\i:num. laurent_coeffmap (k:B ring,complex_ring) sg
              (modular_diff_qexp k (x1_function_field_bar k h M)
                ((om:num->(mgtf_lb->mgtf_lb)->bool) i))`;
    `fam:num->complex->complex`]
   RING_SUM_LAURENT_EMBED_QCOEFF_CUSP_FORMS)) THEN
  ANTS_TAC THENL
   [USE_THEN "fam" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`2`; `M:num`; `n:num`; `c:num->complex`;
    mk_abs(`i:num`,mg_tie_diamondcusp_qe(mg_tie_diamondcusp_dc(
      mg_tie_diamondcusp_tm
       `(lf:((mgtf_lb->mgtf_lb)->bool)->mgtf_om)
        ((om:num->(mgtf_lb->mgtf_lb)->bool) i)`)));
    `\i:num. diamond M 2 (&d) ((fam:num->complex->complex) i)`]
   RING_SUM_LAURENT_EMBED_QCOEFF_CUSP_FORMS)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "dcusp" MATCH_MP_TAC; USE_THEN "dq" MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\z. vsum {i | i < n}
          (\i. (c:num->complex) i * (fam:num->complex->complex) i z)`;
    `f:complex->complex`] LAURENT_EMBED_QCOEFF_EQ_IMP)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC QEXP1_GAMMA1 THEN
    MAP_EVERY EXISTS_TAC [`2`; `M:num`] THEN
    MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CUSP_FORM_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "fam" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "ff")] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_THM_TAC THEN
  MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN BETA_TAC THEN
  MATCH_MP_TAC DIAMOND_VSUM_UHP THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations are removed and the interface is restored.         *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "mgtf_lb";;
remove_type_abbrev "mgtf_lc";;
remove_type_abbrev "mgtf_om";;
the_interface := mg_tie_diamondcusp_saved_interface;;
type_invention_error := mg_tie_diamondcusp_saved_tie;;
