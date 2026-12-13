(* ========================================================================= *)
(* A diamond automorphism of X_H(M) on the ratios of integral forms.         *)
(*                                                                           *)
(* k a field with a homomorphism from the rationals, s a diamond             *)
(* automorphism <d> of the function field of X_H(M) over k, gm a matrix of   *)
(* Gamma_0(M) with upper left entry d modulo M. For forms f, f' of one       *)
(* weight on Gamma_H(M) with integral q-expansions pf, pg and forms          *)
(* f1 = c f|gm, g1 = c f'|gm (c a nonzero constant) with integral            *)
(* q-expansions pf1, pg1:                                                    *)
(*   s (pf / pg) = pf1 / pg1                                                 *)
(* in the Laurent series over k (DIAMOND_AUT_H_BAR_INT_RATIO). The defining  *)
(* property of s gives a rational series y with s (pf / pg) = y over k and   *)
(* y * (f'|gm) = f|gm in the q-expansions over the complex numbers; there    *)
(* pf1 / pg1 has the same property, and the coefficient map from the         *)
(* rationals to the complex numbers is injective.                            *)
(* ========================================================================= *)

let mg_red_diaratio_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ops_diamond.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_eisgn.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma1eisint.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/modcurve_gamma0unitsfaith.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/finflat.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/integralextend.ml";;
type_invention_error := false;;
needs "FLT/hopfpointcount.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeconj.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeconj2.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/mf_frickesum.ml";;
type_invention_error := false;;
needs "FLT/modcurve_basechangegal.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_dazlevel.ml";;
type_invention_error := true;;

let mg_red_diaratio_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

let DIAMOND_AUT_H_BAR_INT_RATIO = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) d s gm w
    (f:complex->complex) (f':complex->complex)
    (f1:complex->complex) (g1:complex->complex)
    (pf:(1->num)->int) (pg:(1->num)->int)
    (pf1:(1->num)->int) (pg1:(1->num)->int) c.
     field k /\ ring_homomorphism (rational_field,k) h /\
     zmod_unit_subgroup M {n | &n IN H} /\
     is_diamond_aut_h_bar k h M H d s /\
     gm IN congruence_subgroup_0 M /\ (gm$1$1 == &d) (mod &M) /\
         ~(c = Cx(&0)) /\
     modular_form w (gammaH M {n | &n IN H}) f /\
     modular_form w (gammaH M {n | &n IN H}) f' /\
     modular_form w (gammaH M {n | &n IN H}) f1 /\
     modular_form w (gammaH M {n | &n IN H}) g1 /\
     is_integral_qexp f pf /\ is_integral_qexp f' pg /\
     is_integral_qexp f1 pf1 /\ is_integral_qexp g1 pg1 /\
     (!z. z IN upper_halfplane ==> f1 z = c * modular_slash (&w) gm f z) /\
     (!z. z IN upper_halfplane ==> g1 z = c * modular_slash (&w) gm f' z) /\
     ~(int_series_c rational_field pg =
       ring_0 (laurent_field rational_field)) /\
     ~(int_series_c rational_field pg1 =
       ring_0 (laurent_field rational_field))
     ==> s (ring_div (laurent_field k) (int_series_c k pf)
                     (int_series_c k pg)) =
         ring_div (laurent_field k) (int_series_c k pf1)
                  (int_series_c k pg1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,complex_ring) Cx`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_field complex_ring) /\ field(laurent_field rational_field) /\
       field(laurent_field (k:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):mat2) IN
      gammaH M {n | &n IN (H:int->bool)} /\ congruence_subgroup_1 M
      SUBSET gammaH M {n | &n IN (H:int->bool)}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH;
      MATCH_MP_TAC GAMMA1_SUBSET_GAMMAH] THEN
    UNDISCH_TAC `zmod_unit_subgroup M {n | &n IN (H:int->bool)}` THEN
    REWRITE_TAC[zmod_unit_subgroup] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 (f1:complex->complex) /\ qexp1 (g1:complex->complex)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `gammaH M {n | &n IN (H:int->bool)}`] THEN
        ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_form w (congruence_subgroup_1 M) (f':complex->complex)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `gammaH M {n | &n IN (H:int->bool)}` THEN ASM_REWRITE_TAC[GSYM
        MODULAR_FORM_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (modular_slash (&w) gm (f:complex->complex)) =
    qcoefficient (&1) (\z. inv c * (f1:complex->complex) z) /\
    qcoefficient (&1) (modular_slash (&w) gm (f':complex->complex)) =
    qcoefficient (&1) (\z. inv c * (g1:complex->complex) z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`w:num`; `M:num`; `f':complex->complex`;
                 `pg:(1->num)->int`; `gm:mat2`] SLASH_QEXP_C_NZ) THEN
  ASM_REWRITE_TAC[slash_qexp_c] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f1:complex->complex`; `g1:complex->complex`;
                 `pf1:(1->num)->int`; `pg1:(1->num)->int`]
    LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`inv c:complex`; `f1:complex->complex`;
                 `g1:complex->complex`] LAURENT_EMBED_QCOEFF_RATIO_CMUL) THEN
  ASM_REWRITE_TAC[COMPLEX_INV_EQ_0] THEN DISCH_THEN(LABEL_TAC "cm") THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`w:num`; `f:complex->complex`; `f':complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`; `gm:mat2`] o CONJUNCT2 o
    GEN_REWRITE_RULE I [is_diamond_aut_h_bar]) THEN
  ASM_REWRITE_TAC[slash_qexp_c] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:((1->num)->real)#((1->num)->real)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "y3")))) THEN
  SUBGOAL_THEN `(y:((1->num)->real)#((1->num)->real)->bool) IN
      ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:((1->num)->real)#((1->num)->real)->bool) IN ring_carrier
       (xh_function_field M H)` THEN
    REWRITE_TAC[xh_function_field; xh_function_field_c;
                QEXP_FUNCTION_FIELD_C] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_coeffmap (rational_field,complex_ring) Cx
      (y:((1->num)->real)#((1->num)->real)->bool) IN ring_carrier(laurent_field
      complex_ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`;
       `y:((1->num)->real)#((1->num)->real)->bool`]
      LAURENT_COEFFMAP) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. laurent_coeffmap (rational_field,k) (h:real->B)
            (ring_div (laurent_field rational_field) (int_series_c
                rational_field p) (int_series_c rational_field q)) =
          ring_div (laurent_field k) (int_series_c k p) (int_series_c k q)`
  (fun th -> REWRITE_TAC[GSYM th]) THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field (k:B ring)`;
                   `laurent_coeffmap (rational_field,k) (h:real->B)`]
      FIELD_HOMOMORPHISM_DIV) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`int_series_c rational_field p`; `int_series_c rational_field q`]) THEN
    ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER; FIELD_RATIONAL_FIELD;
                 LAURENT_COEFFMAP_INT_SERIES_C];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_DIV; INT_SERIES_C_IN_CARRIER;
               FIELD_RATIONAL_FIELD] THEN
  REMOVE_THEN "cm" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  REMOVE_THEN "y3" (fun th ->
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
  ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
               RING_MUL_RID; LAURENT_EMBED_QCOEFF_IN]);;

the_interface := mg_red_diaratio_saved_interface;;
type_invention_error := mg_red_diaratio_saved_tie;;
