(* ========================================================================= *)
(* The Hecke correspondences of X_1(M) over the complex numbers and the      *)
(* Hecke operators on cusp forms of weight 2.                                *)
(*                                                                           *)
(*   X1_HECKE_DIFF_QEXP_COEFF_COMPLEX_CUSP_FORM_DIVIDES, .._CUSP_FORM: if a  *)
(*     regular differential et of X_1(M) over C has the q-expansion of       *)
(*     the cusp form f, then the coefficient at m of the q-expansion of      *)
(*     its image under the Hecke correspondence at a prime l is the m-th     *)
(*     q-coefficient of T_l f (for l dividing M, and for l not dividing      *)
(*     M, where the diamond correspondence at l enters).                     *)
(*   X1_DIFF_QEXP_COMPLEX_GROUP_SUM_CUSP_FORMS: the q-expansion of a         *)
(*     combination of differentials with the q-expansions of cusp forms      *)
(*     is that of the combination of the cusp forms.                         *)
(*   X1_HECKE_CORRESPONDENCE_COMPLEX_CUSP_FORMS_VSUM, X1_DIAMOND_            *)
(*     CORRESPONDENCE_COMPLEX_CUSP_FORMS_VSUM: if the image of et under      *)
(*     the Hecke correspondence at l (the diamond correspondence at d) is    *)
(*     a combination of regular differentials w i with the q-expansions      *)
(*     of cusp forms fam i, then T_l f (<d> f) is the same combination of    *)
(*     the fam i on the upper half-plane. So a matrix of the                 *)
(*     correspondence on a basis of the regular differentials is the         *)
(*     matrix of the operator on the cusp forms.                             *)
(*                                                                           *)
(* The Hecke and diamond operators are those of Modular/                     *)
(* (hecke_operator_level, diamond_operator). No new definitions.             *)
(* ========================================================================= *)
let mg_tie_heckecusp_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_tie_diamondcusp.ml";;

let mg_tie_heckecusp_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

new_type_abbrev("mgtg_lc",
  `:((1->num)->complex)#((1->num)->complex)->bool`);;
new_type_abbrev("mgtg_om",`:(mgtg_lc->mgtg_lc)->bool`);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of the Hecke correspondence at a prime dividing M.       *)
(* ------------------------------------------------------------------------- *)

let X1_HECKE_DIFF_QEXP_COEFF_COMPLEX_CUSP_FORM_DIVIDES = prove
 (`!M l (et:mgtg_om) (f:complex->complex) m.
        ~(M = 0) /\ prime l /\ l divides M /\
        et IN curve_regular_differentials
               (complex_ring,x1_function_field_bar complex_ring Cx M)
               (laurent_const complex_ring) /\
        cusp_form 2 (congruence_subgroup_1 M) f /\
        modular_diff_qexp complex_ring
          (x1_function_field_bar complex_ring Cx M) et =
        laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one))
        ==> laurent_coeff complex_ring (&m)
             (modular_diff_qexp complex_ring
               (x1_function_field_bar complex_ring Cx M)
               (curve_differential_correspondence
                 (complex_ring,x1_function_field_bar complex_ring Cx M,
                  laurent_base_change (rational_field,complex_ring) Cx
                    (x1x0_function_field_c rational_field M (M * l)))
                 (laurent_const complex_ring) (laurent_const complex_ring)
                 (hecke_beta_one_bar complex_ring M l)
                 (hecke_alpha_one_bar complex_ring M l) et)) =
            qcoefficient (&1) (hecke_operator_level M l (&2) f) m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `Cx`; `M:num`; `l:num`; `et:mgtg_om`; `&m:int`]
   COEFF_DIFF_QEXP_CORRESPONDENCE_HECKE_ONE_BAR_OF_DVD_ALGCLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                    RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
    UNDISCH_TAC
     `(et:mgtg_om) IN
      curve_regular_differentials
       (complex_ring,x1_function_field_bar complex_ring Cx M)
       (laurent_const complex_ring)` THEN
    SIMP_TAC[curve_regular_differentials; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[LAURENT_COEFF_EMBED_QCOEFF] THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_POS; NUM_OF_INT_OF_NUM] THEN
  MP_TAC(SPECL [`M:num`; `l:num`; `&2:int`; `f:complex->complex`; `m:num`]
    QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME_DIVIDES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
    ASM_REWRITE_TAC[GSYM MF_BRIDGE_CUSP_FORM_GAMMA1];
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MATCH_ACCEPT_TAC MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The same at a prime that does not divide M.                               *)
(* ------------------------------------------------------------------------- *)

let X1_HECKE_DIFF_QEXP_COEFF_COMPLEX_CUSP_FORM = prove
 (`!(k:B ring) (h:real->B) (sg:B->complex) M l (et:mgtg_om)
    (f:complex->complex) m.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ring_homomorphism (k,complex_ring) sg /\ ~(M = 0) /\
        prime l /\ ~(l divides M) /\
        (?s. s IN group_carrier
                   (galois_group (rational_field,x1_function_field M)
                                 (laurent_const rational_field)) /\
             is_diamond_aut M l s) /\
        (?s'. s' IN group_carrier
                     (galois_group (k,x1_function_field_bar k h M)
                                   (laurent_const k)) /\
              is_base_change_aut_of k h (x1_function_field M)
                (diamond_aut M l) s') /\
        et IN curve_regular_differentials
               (complex_ring,x1_function_field_bar complex_ring Cx M)
               (laurent_const complex_ring) /\
        cusp_form 2 (congruence_subgroup_1 M) f /\
        modular_diff_qexp complex_ring
          (x1_function_field_bar complex_ring Cx M) et =
        laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one))
        ==> laurent_coeff complex_ring (&m)
             (modular_diff_qexp complex_ring
               (x1_function_field_bar complex_ring Cx M)
               (curve_differential_correspondence
                 (complex_ring,x1_function_field_bar complex_ring Cx M,
                  laurent_base_change (rational_field,complex_ring) Cx
                    (x1x0_function_field_c rational_field M (M * l)))
                 (laurent_const complex_ring) (laurent_const complex_ring)
                 (hecke_beta_one_bar complex_ring M l)
                 (hecke_alpha_one_bar complex_ring M l) et)) =
            qcoefficient (&1) (hecke_operator_level M l (&2) f) m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "in1") (CONJUNCTS_THEN2 (LABEL_TAC "in2")
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           ASSUME_TAC)))))))))) THEN
  SUBGOAL_THEN `coprime(l:num,M)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`l:num`; `M:num`] PRIME_COPRIME_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `sg:B->complex`; `M:num`; `l:num`;
    `et:mgtg_om`; `f:complex->complex`]
   X1_DIAMOND_DIFF_QEXP_COMPLEX_CUSP_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "dq")] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `Cx`; `M:num`; `l:num`; `et:mgtg_om`; `&m:int`]
   COEFF_DIFF_QEXP_CORRESPONDENCE_HECKE_ONE_BAR_OF_NOT_DVD_ALGCLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                    RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
    UNDISCH_TAC
     `(et:mgtg_om) IN
      curve_regular_differentials
       (complex_ring,x1_function_field_bar complex_ring Cx M)
       (laurent_const complex_ring)` THEN
    SIMP_TAC[curve_regular_differentials; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[LAURENT_COEFF_EMBED_QCOEFF; COMPLEX_RING_CLAUSES;
                  COMPLEX_RING_OF_NUM] THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_DIV; INT_POS; NUM_OF_INT_OF_NUM;
              GSYM num_divides] THEN
  MP_TAC(SPECL [`M:num`; `l:num`; `&2:int`; `f:complex->complex`; `m:num`]
    QCOEFFICIENT_HECKE_OPERATOR_LEVEL_PRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
    ASM_REWRITE_TAC[GSYM MF_BRIDGE_CUSP_FORM_GAMMA1];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (diamond M 2 (&l) f) =
    qcoefficient (&1) (diamond_operator M (&2) l f)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC MF_BRIDGE_DIAMOND THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `cusp_form 2 (congruence_subgroup_1 M) f` THEN
    REWRITE_TAC[MF_BRIDGE_CUSP_FORM_GAMMA1; IN_CUSP_FORMS] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
    ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `&2 - &1:int = &1`; COMPLEX_ZPOW_1] THEN
  SUBST1_TAC(SPECL [`m:num`; `l:num`] MULT_SYM) THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of a combination of differentials with the                *)
(* q-expansions of cusp forms.                                               *)
(* ------------------------------------------------------------------------- *)

let X1_DIFF_QEXP_COMPLEX_GROUP_SUM_CUSP_FORMS = prove
 (`!M n (c:num->complex) (w:num->mgtg_om) (fam:num->complex->complex).
        ~(M = 0) /\
        (!i. i < n
             ==> w i IN curve_regular_differentials
                         (complex_ring,x1_function_field_bar complex_ring Cx M)
                         (laurent_const complex_ring) /\
                 cusp_form 2 (congruence_subgroup_1 M) (fam i) /\
                 modular_diff_qexp complex_ring
                   (x1_function_field_bar complex_ring Cx M) (w i) =
                 laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) (fam i) (m one)))
        ==> modular_diff_qexp complex_ring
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
                        (laurent_const complex_ring (c i)) (w i))) =
            laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1)
                (\z. vsum {i | i < n} (\i. c i * fam i z)) (m one))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fam")) THEN
  MP_TAC(SPEC `M:num` X1_FUNCTION_FIELD_BAR_COMPLEX_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `x1_function_field_bar complex_ring Cx M`; `n:num`;
    `c:num->complex`; `w:num->mgtg_om`]
   MODULAR_DIFF_QEXP_GROUP_SUM_SMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "fam" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[curve_regular_differentials; IN_ELIM_THM]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_LAURENT_EMBED_QCOEFF_CUSP_FORMS THEN
  MAP_EVERY EXISTS_TAC [`2`; `M:num`] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "fam" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The matrix of the Hecke correspondence at a prime is the matrix of        *)
(* the Hecke operator.                                                       *)
(* ------------------------------------------------------------------------- *)

let X1_HECKE_CORRESPONDENCE_COMPLEX_CUSP_FORMS_VSUM = prove
 (`!(k:B ring) (h:real->B) (sg:B->complex) M l (et:mgtg_om)
    (f:complex->complex) n (c:num->complex) (w:num->mgtg_om)
    (fam:num->complex->complex).
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ring_homomorphism (k,complex_ring) sg /\ ~(M = 0) /\ prime l /\
        (~(l divides M)
         ==> (?s. s IN group_carrier
                        (galois_group (rational_field,x1_function_field M)
                                      (laurent_const rational_field)) /\
                  is_diamond_aut M l s) /\
             (?s'. s' IN group_carrier
                          (galois_group (k,x1_function_field_bar k h M)
                                        (laurent_const k)) /\
                   is_base_change_aut_of k h (x1_function_field M)
                     (diamond_aut M l) s')) /\
        et IN curve_regular_differentials
               (complex_ring,x1_function_field_bar complex_ring Cx M)
               (laurent_const complex_ring) /\
        cusp_form 2 (congruence_subgroup_1 M) f /\
        modular_diff_qexp complex_ring
          (x1_function_field_bar complex_ring Cx M) et =
        laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)) /\
        (!i. i < n
             ==> w i IN curve_regular_differentials
                         (complex_ring,x1_function_field_bar complex_ring Cx M)
                         (laurent_const complex_ring) /\
                 cusp_form 2 (congruence_subgroup_1 M) (fam i) /\
                 modular_diff_qexp complex_ring
                   (x1_function_field_bar complex_ring Cx M) (w i) =
                 laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) (fam i) (m one))) /\
        curve_differential_correspondence
          (complex_ring,x1_function_field_bar complex_ring Cx M,
           laurent_base_change (rational_field,complex_ring) Cx
             (x1x0_function_field_c rational_field M (M * l)))
          (laurent_const complex_ring) (laurent_const complex_ring)
          (hecke_beta_one_bar complex_ring M l)
          (hecke_alpha_one_bar complex_ring M l) et =
        group_sum
          (FST(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring)))
          {i | i < n}
          (\i. SND(kahler_module
                    (complex_ring,x1_function_field_bar complex_ring Cx M)
                    (laurent_const complex_ring))
                  (laurent_const complex_ring (c i)) (w i))
        ==> !z. z IN upper_halfplane
                ==> hecke_operator_level M l (&2) f z =
                    vsum {i | i < n} (\i. c i * fam i z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inp")
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fam")
           (LABEL_TAC "sum"))))))))))) THEN
  SUBGOAL_THEN
   `cusp_form 2 (congruence_subgroup_1 M)
     (\z. vsum {i | i < n}
           (\i. (c:num->complex) i * (fam:num->complex->complex) i z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "fam" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&2:int`; `congruence_subgroup_1 M`;
    `hecke_operator_level M l (&2) f`;
    `\z. vsum {i | i < n}
          (\i. (c:num->complex) i * (fam:num->complex->complex) i z)`]
   MODULAR_FORMS_EQ_QCOEFFICIENT) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  SUBGOAL_THEN
   `f IN cusp_forms (&2) (congruence_subgroup_1 M) /\
    (\z. vsum {i | i < n}
          (\i. (c:num->complex) i * (fam:num->complex->complex) i z)) IN
    cusp_forms (&2) (congruence_subgroup_1 M)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM MF_BRIDGE_CUSP_FORM_GAMMA1]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_MODULAR_FORMS THEN
    ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS; PRIME_IMP_NZ];
    ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL
   [`M:num`; `n:num`; `c:num->complex`; `w:num->mgtg_om`;
    `fam:num->complex->complex`]
   X1_DIFF_QEXP_COMPLEX_GROUP_SUM_CUSP_FORMS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "fam" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "sum" (SUBST1_TAC o SYM) THEN
  DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff complex_ring (&m)`) THEN
  REWRITE_TAC[LAURENT_COEFF_EMBED_QCOEFF; INT_POS; NUM_OF_INT_OF_NUM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  ASM_CASES_TAC `(l:num) divides M` THENL
   [MATCH_MP_TAC X1_HECKE_DIFF_QEXP_COEFF_COMPLEX_CUSP_FORM_DIVIDES THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC X1_HECKE_DIFF_QEXP_COEFF_COMPLEX_CUSP_FORM THEN
    MAP_EVERY EXISTS_TAC [`k:B ring`; `h:real->B`; `sg:B->complex`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "inp" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The matrix of the diamond correspondence is the matrix of the diamond     *)
(* operator.                                                                 *)
(* ------------------------------------------------------------------------- *)

let X1_DIAMOND_CORRESPONDENCE_COMPLEX_CUSP_FORMS_VSUM = prove
 (`!(k:B ring) (h:real->B) (sg:B->complex) M d (et:mgtg_om)
    (f:complex->complex) n (c:num->complex) (w:num->mgtg_om)
    (fam:num->complex->complex).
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
        laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)) /\
        (!i. i < n
             ==> w i IN curve_regular_differentials
                         (complex_ring,x1_function_field_bar complex_ring Cx M)
                         (laurent_const complex_ring) /\
                 cusp_form 2 (congruence_subgroup_1 M) (fam i) /\
                 modular_diff_qexp complex_ring
                   (x1_function_field_bar complex_ring Cx M) (w i) =
                 laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) (fam i) (m one))) /\
        curve_differential_correspondence
          (complex_ring,x1_function_field_bar complex_ring Cx M,
           x1_function_field_bar complex_ring Cx M)
          (laurent_const complex_ring) (laurent_const complex_ring)
          (diamond_aut_bar complex_ring Cx M d) I et =
        group_sum
          (FST(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring)))
          {i | i < n}
          (\i. SND(kahler_module
                    (complex_ring,x1_function_field_bar complex_ring Cx M)
                    (laurent_const complex_ring))
                  (laurent_const complex_ring (c i)) (w i))
        ==> !z. z IN upper_halfplane
                ==> diamond_operator M (&2) d f z =
                    vsum {i | i < n} (\i. c i * fam i z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "in1")
       (CONJUNCTS_THEN2 (LABEL_TAC "in2") (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 (LABEL_TAC "fam")
             (LABEL_TAC "sum")))))))))))) THEN
  SUBGOAL_THEN
   `cusp_form 2 (congruence_subgroup_1 M)
     (\z. vsum {i | i < n}
           (\i. (c:num->complex) i * (fam:num->complex->complex) i z)) /\
    cusp_form 2 (congruence_subgroup_1 M) (diamond M 2 (&d) f)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORM_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "fam" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      MP_TAC(SPECL [`M:num`; `{1}`; `2`; `f:complex->complex`; `d:num`]
        GAMMAH_DIAMOND_CUSP_FORM) THEN
      ASM_REWRITE_TAC[GAMMAH_TRIVIAL; ZMOD_UNIT_SUBGROUP_TRIVIAL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `sg:B->complex`; `M:num`; `d:num`;
    `et:mgtg_om`; `f:complex->complex`]
   X1_DIAMOND_DIFF_QEXP_COMPLEX_CUSP_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "sum" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `n:num`; `c:num->complex`; `w:num->mgtg_om`;
    `fam:num->complex->complex`]
   X1_DIFF_QEXP_COMPLEX_GROUP_SUM_CUSP_FORMS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "fam" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\z. vsum {i | i < n}
          (\i. (c:num->complex) i * (fam:num->complex->complex) i z)`;
    `diamond M 2 (&d) (f:complex->complex)`]
   LAURENT_EMBED_QCOEFF_EQ_IMP)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC QEXP1_GAMMA1 THEN
    MAP_EVERY EXISTS_TAC [`2`; `M:num`] THEN
    MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "eq")] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`M:num`; `2`; `d:num`; `f:complex->complex`; `z:complex`]
    MF_BRIDGE_DIAMOND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `cusp_form 2 (congruence_subgroup_1 M) f` THEN
    REWRITE_TAC[MF_BRIDGE_CUSP_FORM_GAMMA1; IN_CUSP_FORMS] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  CONV_TAC SYM_CONV THEN USE_THEN "eq" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations are removed and the interface is restored.         *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "mgtg_lc";;
remove_type_abbrev "mgtg_om";;
the_interface := mg_tie_heckecusp_saved_interface;;
type_invention_error := mg_tie_heckecusp_saved_tie;;
