(* ========================================================================= *)
(* A cusp form of weight two with rational q-coefficients is the q-expansion *)
(* of a differential: for a group G between Gamma_1(M) and Gamma_0(M), a     *)
(* cusp form f of weight 2 on G with rational q-coefficients, a field k      *)
(* that is algebraically closed and algebraic over the rationals, and a      *)
(* complex embedding io of k, there is a differential om of the q-expansion  *)
(* function field of G over k whose q-expansion is carried by io to the      *)
(* q-expansion of f.                                                         *)
(*                                                                           *)
(* The quotient of the q-expansion F of f by theta(J) (theta = q d/dq, J     *)
(* the series of the j-invariant) is a ratio of q-expansions of forms on G:  *)
(* theta(J) = E(R) / E(D) for two forms D, R of level one, so F / theta(J)   *)
(* = E(f D) / E(R), which lies in the complex base change of the field of G  *)
(* over the rationals (QEXP_RATIO_IN_LAURENT_BASE_CHANGE_XH_FIELD); having   *)
(* rational coefficients, it lies in that field itself                       *)
(* (MEM_OF_COEFF_EMB_MEM_LAURENT_BASE_CHANGE). The differential is y dJ for  *)
(* this series y.                                                            *)
(*                                                                           *)
(*   RATIONAL_QCOEFF_SERIES                                                  *)
(*   CUSP_FORM_RATIONAL_QEXP_DIV_THETA_IN_QEXP_FIELD                         *)
(*   EXISTS_COEFFMAP_QEXPANSION_DIFF_ALONG_LBC_QEXP_FIELD_EQ_QEXP            *)
(*   EXISTS_COEFFMAP_DIFF_QEXP_X1_FUNCTION_FIELD_BAR_EQ_QEXP                 *)
(* Here the q-coefficients are rational (the case of the forms of a rational *)
(* basis).                                                                   *)
(* ========================================================================= *)

let mg_diff_exist_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_diff_regular.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_coeffdescent.ml";;
type_invention_error := true;;

let mg_diff_exist_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgd_lb",`:((1->num)->B)#((1->num)->B)->bool`);;
new_type_abbrev("mgd_lq",`:((1->num)->real)#((1->num)->real)->bool`);;
new_type_abbrev("mgd_lc",
  `:((1->num)->complex)#((1->num)->complex)->bool`);;

(* ------------------------------------------------------------------------- *)
(* The coefficient map on a power series and on a subfield (the lemmas       *)
(* LAURENT_COEFFMAP_EMBED of FLT/modcurve_cuspmap.ml and                     *)
(* LAURENT_COEFFMAP_IN_LAURENT_BASE_CHANGE of FLT/modcurve_galoisslot.ml).   *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_EMBED_POWSER = prove
 (`!(k:A ring) (k':B ring) (h:A->B) s.
     field k /\ field k' /\ ring_homomorphism(k,k') h /\
     s IN ring_carrier(powser_ring k (:1))
     ==> laurent_coeffmap (k,k') h (laurent_embed k s) =
         laurent_embed k' (\m. h(s m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\m. (h:A->B)(s m)) IN ring_carrier(powser_ring k' (:1))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(s:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV] THEN
    REWRITE_TAC[ring_powerseries] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`] RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `k':B ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LRF_EMBED; LAURENT_COEFFMAP; LAURENT_COEFF_EMBED] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[coeff] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_0]);;


let LAURENT_COEFFMAP_IN_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) f0 x.
        field k /\ field l /\ ring_homomorphism(k,l) h /\
        ring_carrier f0 SUBSET ring_carrier(laurent_field k) /\
        x IN ring_carrier f0
        ==> laurent_coeffmap (k,l) h x IN
            ring_carrier(laurent_base_change (k,l) h f0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[laurent_base_change] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    ASM SET_TAC[];
    REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A q-expansion with rational coefficients is the complex image of a        *)
(* rational Laurent series.                                                  *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_QCOEFF_SERIES = prove
 (`!(f:complex->complex).
     (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r)
     ==> ?e. e IN ring_carrier(laurent_field rational_field) /\
             laurent_coeffmap (rational_field,complex_ring) Cx e =
             laurent_embed complex_ring
                 (\m:1->num. qcoefficient (&1) f (m one))`,
  GEN_TAC THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM; FORALL_AND_THM] THEN
  X_GEN_TAC `r:num->real` THEN STRIP_TAC THEN
  EXISTS_TAC
   `laurent_embed rational_field (\m:1->num. (r:num->real) (m one))` THEN
  SUBGOAL_THEN
   `(\m:1->num. (r:num->real) (m one)) IN
    ring_carrier(powser_ring rational_field (:1))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                 RATIONAL_FIELD_CLAUSES; INFINITE; FINITE_MONOMIAL_VARS_1];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1(MATCH_MP LRF_EMBED FIELD_RATIONAL_FIELD)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rational_field`; `complex_ring`; `Cx`;
    `\m:1->num. (r:num->real) (m one)`] LAURENT_COEFFMAP_EMBED_POWSER) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
                  RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]);;

let FIELD_DIV_MUL_MUL_LEMMA = prove
 (`!(r:A ring) a t d.
        field r /\ a IN ring_carrier r /\ t IN ring_carrier r /\
        d IN ring_carrier r /\ ~(t = ring_0 r)
        ==> ring_mul r (ring_div r a t) (ring_mul r t d) = ring_mul r a d`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* The quotient of a rational q-expansion of a cusp form of weight 2 on      *)
(* Gamma_H(M) by theta(J) lies in the q-expansion field over the rationals.  *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_RATIONAL_QEXP_DIV_THETA_IN_QEXP_FIELD = prove
 (`!M (H:int->bool) (f:complex->complex).
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     cusp_form 2 (gammaH M {n | &n IN H}) f /\
     (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r)
     ==> ?y. y IN ring_carrier
                   (qexp_function_field_c rational_field
                      (gammaH M {n | &n IN H})) /\
             ring_mul (laurent_field complex_ring)
               (laurent_coeffmap (rational_field,complex_ring) Cx y)
               (laurent_theta complex_ring (modular_jq complex_ring)) =
             laurent_embed complex_ring
                 (\m:1->num. qcoefficient (&1) f (m one))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `H:int->bool`]
    QEXP_RATIO_IN_LAURENT_BASE_CHANGE_XH_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = gammaH M {n | &n IN (H:int->bool)}` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):mat2) IN (G:mat2->bool) /\
      G SUBSET group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GAMMAH_SUBSET_SL2Z] THEN
    MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [zmod_unit_subgroup]);
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_form 2 G (f:complex->complex)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CUSP_FORM_IMP_MODULAR_FORM]; ALL_TAC] THEN
  X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `D:complex->complex`
    (X_CHOOSE_THEN `R:complex->complex` STRIP_ASSUME_TAC))
    LAURENT_THETA_JQ_LEVEL_ONE THEN
  SUBGOAL_THEN
   `qexp1 (f:complex->complex) /\ qexp1 (D:complex->complex) /\
    qexp1 (R:complex->complex) /\
    modular_form w G D /\ modular_form (w + 2) G R`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[QEXP1_MODULAR_FORM_TPOW; QEXP1_LEVEL_ONE;
                  MODULAR_FORM_LEVEL_ONE_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form (w + 2) G (\z. (f:complex->complex) z * D z)`
  ASSUME_TAC THENL
   [SUBST1_TAC(ARITH_RULE `w + 2 = 2 + w`) THEN
    MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`f:complex->complex`; `D:complex->complex`]
    QEXP1_LAURENT_SERIES_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `D:complex->complex` LAURENT_EMBED_QCOEFF_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun t -> MP_TAC(SPEC t LAURENT_EMBED_QCOEFF_IN))
   [`f:complex->complex`; `D:complex->complex`; `R:complex->complex`;
    `\z. (f:complex->complex) z * D z`] THEN
  ABBREV_TAC
   `ef = laurent_embed complex_ring
          (\m:1->num. qcoefficient (&1) (f:complex->complex) (m one))` THEN
  ABBREV_TAC
   `ed = laurent_embed complex_ring
          (\m:1->num. qcoefficient (&1) (D:complex->complex) (m one))` THEN
  ABBREV_TAC
   `er = laurent_embed complex_ring
          (\m:1->num. qcoefficient (&1) (R:complex->complex) (m one))` THEN
  ABBREV_TAC
   `efd = laurent_embed complex_ring
           (\m:1->num. qcoefficient (&1) (\z. (f:complex->complex) z * D z)
                         (m one))` THEN
  ABBREV_TAC `th = laurent_theta complex_ring (modular_jq complex_ring)` THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(CONJUNCT1(MATCH_MP LAURENT_FIELD FIELD_COMPLEX_RING)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `th IN ring_carrier(laurent_field complex_ring) /\
    ~(th = ring_0(laurent_field complex_ring))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN
    SIMP_TAC[LAURENT_THETA; MODULAR_JQ; FIELD_COMPLEX_RING;
             LAURENT_THETA_MODULAR_JQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(er = ring_0(laurent_field complex_ring))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field complex_ring`; `th:mgd_lc`; `ed:mgd_lc`]
      FIELD_MUL_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
  `~(!z. z IN upper_halfplane ==> (R:complex->complex) z = Cx(&0))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `R:complex->complex` LAURENT_EMBED_QCOEFF_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SMT_TAC[QEXP1_QCOEFF_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring)
      (ring_div (laurent_field complex_ring) ef th) er = efd`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field complex_ring`; `ef:mgd_lc`; `th:mgd_lc`;
                   `ed:mgd_lc`] FIELD_DIV_MUL_MUL_LEMMA) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field complex_ring) ef th IN
    ring_carrier(laurent_base_change (rational_field,complex_ring) Cx
                   (xh_function_field M H))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_div (laurent_field complex_ring) ef th =
      ring_div (laurent_field complex_ring) efd er`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_DIV; RING_MUL];
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`w + 2`; `\z. (f:complex->complex) z * D z`;
        `R:complex->complex`]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC `f:complex->complex` RATIONAL_QCOEFF_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:mgd_lq` STRIP_ASSUME_TAC) THEN
  MP_TAC(CONJUNCT1(MATCH_MP LAURENT_FIELD FIELD_RATIONAL_FIELD)) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
              RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
  DISCH_TAC THEN
  ABBREV_TAC `tq = laurent_theta rational_field (modular_jq rational_field)`
  THEN
  SUBGOAL_THEN
   `tq IN ring_carrier(laurent_field rational_field) /\
    laurent_coeffmap (rational_field,complex_ring) Cx tq = th`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tq" THEN EXPAND_TAC "th" THEN
    SIMP_TAC[LAURENT_THETA; MODULAR_JQ; FIELD_RATIONAL_FIELD;
             LAURENT_COEFFMAP_LAURENT_THETA; FIELD_COMPLEX_RING;
             RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX; MODULAR_JQ_COEFFMAP];
    ALL_TAC] THEN
  EXISTS_TAC `ring_div (laurent_field rational_field) e tq` THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,complex_ring) Cx
      (ring_div (laurent_field rational_field) e tq) =
    ring_div (laurent_field complex_ring) ef th`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field rational_field`; `laurent_field complex_ring`;
      `laurent_coeffmap (rational_field,complex_ring) Cx`]
     FIELD_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`e:mgd_lq`; `tq:mgd_lq`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `Cx`; `xh_function_field M H`;
      `ring_div (laurent_field rational_field) e tq`]
     MEM_OF_COEFF_EMB_MEM_LAURENT_BASE_CHANGE) THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX;
                 RING_DIV] THEN
    REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[FIELD_DIV_RMUL]]);;

(* ------------------------------------------------------------------------- *)
(* The differential y dJ, for G between Gamma_1(M) and Gamma_0(M).           *)
(* ------------------------------------------------------------------------- *)

let EXISTS_COEFFMAP_QEXPANSION_DIFF_ALONG_LBC_QEXP_FIELD_EQ_QEXP = prove
 (`!(k:B ring) (h:real->B) M G (io:B->complex) (f:complex->complex).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
     ring_homomorphism (k,complex_ring) io /\
     G subgroup_of modular_group /\ congruence_subgroup_1 M SUBSET G /\
         G SUBSET congruence_subgroup_0 M /\
     cusp_form 2 G f /\
     (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r)
     ==> ?om. om IN group_carrier
                     (FST(kahler_module
                           (k,laurent_base_change (rational_field,k) h
                                (qexp_function_field_c rational_field G))
                           (laurent_const k))) /\
              laurent_coeffmap (k,complex_ring) io
                (qexpansion_diff_along
                  (k,laurent_base_change (rational_field,k) h
                       (qexp_function_field_c rational_field G))
                  (laurent_const k) k I om) =
              laurent_embed complex_ring
                  (\m:1->num. qcoefficient (&1) f (m one))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `FINITE(group_cosets modular_group G) /\
      sl2_t IN (G:mat2->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SL2Z_COSETS_FINITE_SUPERGROUP THEN
      EXISTS_TAC `congruence_subgroup_1 M` THEN
      ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                   FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
      ASM_MESON_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?y0. y0 IN ring_carrier(qexp_function_field_c rational_field G) /\
         ring_mul (laurent_field complex_ring)
           (laurent_coeffmap (rational_field,complex_ring) Cx y0)
           (laurent_theta complex_ring (modular_jq complex_ring)) =
         laurent_embed complex_ring
           (\m:1->num. qcoefficient (&1) (f:complex->complex) (m one))`
  (X_CHOOSE_THEN `y0:mgd_lq` STRIP_ASSUME_TAC) THENL
   [MP_TAC(SPECL [`M:num`; `G:mat2->bool`]
      EXISTS_EQ_GAMMAH_OF_GAMMA1_LE_OF_LE_GAMMA0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `H:int->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MATCH_MP_TAC CUSP_FORM_RATIONAL_QEXP_DIV_THETA_IN_QEXP_FIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `G:mat2->bool`]
    LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `G:mat2->bool`] QEXP_FIELD_DIFF_QEXP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `G:mat2->bool`] QEXP_FIELD_LAURENT_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `y0 IN ring_carrier(laurent_field rational_field) /\
    laurent_coeffmap (rational_field,k) (h:real->B) y0 IN
    ring_carrier(qexp_function_field_c k G)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`rational_field`; `k:B ring`; `h:real->B`;
      `qexp_function_field_c rational_field G`; `y0:mgd_lq`]
     LAURENT_COEFFMAP_IN_BASE_CHANGE) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD;
                 LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
    SUBGOAL_THEN
     `ring_carrier(qexp_function_field_c rational_field G) SUBSET
      ring_carrier(laurent_field rational_field)`
    ASSUME_TAC THENL
     [REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
                  RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `io:B->complex`; `y0:mgd_lq`]
    LAURENT_COEFFMAP_RATIONAL_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `y = laurent_coeffmap (rational_field,k) (h:real->B) y0` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(y:mgd_lb) IN ring_carrier(laurent_field k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_SUBFIELD_INCLUSION_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC
   `om = SND(kahler_module (k:B ring,qexp_function_field_c k G)
                           (laurent_const k)) y
           (kahler_d (k,qexp_function_field_c k G) (laurent_const k)
                     (modular_jq k))` THEN
  EXISTS_TAC `om:(mgd_lb->mgd_lb)->bool` THEN
  SUBGOAL_THEN
   `(om:(mgd_lb->mgd_lb)->bool) IN
    group_carrier(FST(kahler_module (k,qexp_function_field_c k G)
                                    (laurent_const k)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "om" THEN MATCH_MP_TAC KAHLER_MODULE_SMUL THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`;
    `om:(mgd_lb->mgd_lb)->bool`] QEXPANSION_DIFF_ALONG_VAL_EQ_DIFF_QEXP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`; `y:mgd_lb`;
    `modular_jq (k:B ring)`] MODULAR_DIFF_QEXP_SMUL_D) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `io:B->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`y:mgd_lb`; `laurent_theta k (modular_jq (k:B ring))`] o
   MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[LAURENT_THETA; MODULAR_JQ] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_LAURENT_THETA; MODULAR_JQ_COEFFMAP;
               MODULAR_JQ; FIELD_COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The case of X_1(M), with the q-expansion f * theta(J) of om = f dJ.       *)
(* ------------------------------------------------------------------------- *)

let EXISTS_COEFFMAP_DIFF_QEXP_X1_FUNCTION_FIELD_BAR_EQ_QEXP = prove
 (`!(k:B ring) (h:real->B) M (io:B->complex) (f:complex->complex).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
     ring_homomorphism (k,complex_ring) io /\
     cusp_form 2 (congruence_subgroup_1 M) f /\
     (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r)
     ==> ?om. om IN group_carrier
                     (FST(kahler_module (k,x1_function_field_bar k h M)
                                        (laurent_const k))) /\
              laurent_coeffmap (k,complex_ring) io
                (modular_diff_qexp k (x1_function_field_bar k h M) om) =
              laurent_embed complex_ring
                  (\m:1->num. qcoefficient (&1) f (m one))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `congruence_subgroup_1 M`;
    `io:B->complex`;
    `f:complex->complex`]
   EXISTS_COEFFMAP_QEXPANSION_DIFF_ALONG_LBC_QEXP_FIELD_EQ_QEXP) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SUBSET_REFL;
                  GAMMA1_SUBSET_GAMMA0] THEN
  REWRITE_TAC[GSYM x1_function_field_c; GSYM x1_function_field;
              GSYM x1_function_field_bar] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `om:(mgd_lb->mgd_lb)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC QEXPANSION_DIFF_ALONG_VAL_EQ_DIFF_QEXP THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_DIFF_QEXP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

remove_type_abbrev "mgd_lb";;
remove_type_abbrev "mgd_lq";;
remove_type_abbrev "mgd_lc";;
the_interface := mg_diff_exist_saved_interface;;
type_invention_error := mg_diff_exist_saved_tie;;
