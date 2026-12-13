(* ========================================================================= *)
(* The q-expansion function field of Gamma_1(M) over an algebraically closed *)
(* field k is separable over k(j): an instance of                            *)
(* LAURENT_SUBFIELD_SEPARABLE_OVER_JQ (FLT/modcurve_laurentsep.ml), with     *)
(* the finiteness over k(j) of FLT/mg_ffk_index.ml.                          *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/mg_ffk_index.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "100/sqrt.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "100/fourier.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_jqcoeff.ml";;
type_invention_error := false;;
needs "FLT/modcurve_galdescent.ml";;
type_invention_error := false;;
needs "FLT/modcurve_coeffaut.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_theta.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_thetaeta.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_sixsq.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_periods.ml";;
type_invention_error := false;;
needs "FLT/mf_perinj.ml";;
type_invention_error := false;;
needs "FLT/mf_g0gens.ml";;
type_invention_error := false;;
needs "FLT/mf_heckering.ml";;
type_invention_error := false;;
needs "FLT/mf_heckecomm.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgebra.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeproj.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eisannihil.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eigenideal.ml";;
type_invention_error := false;;
needs "FLT/heckedata.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/modcurve_basechangeauto.ml";;
type_invention_error := false;;
needs "FLT/jonediamondcomm.ml";;
type_invention_error := false;;
needs "FLT/curveconstext.ml";;
type_invention_error := false;;
needs "FLT/curveconstaut.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_basechangegal.ml";;
type_invention_error := false;;
needs "FLT/modcurve_mazurff.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckefinite.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_laurentsep.ml";;

let mg_ffk_sep_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

let SEPARABLE_ADJOIN_JQ_QEXP_FIELD_GAMMA1 = prove
 (`!(k:A ring) M.
      algebraically_closed_field k /\ ~(M = 0) /\
      modular_jq k IN
          ring_carrier(qexp_function_field_c k (congruence_subgroup_1 M))
      ==> separable_extension
           (subfield_generated
            (qexp_function_field_c k (congruence_subgroup_1 M))
              (modular_jq k INSERT
               IMAGE (laurent_const k) (ring_carrier k)),
            qexp_function_field_c k (congruence_subgroup_1 M)) I`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_carrier
    (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M))`]
   LAURENT_SUBFIELD_SEPARABLE_OVER_JQ) THEN
  SUBGOAL_THEN
   `subfield_generated (laurent_field (k:A ring))
     (ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))) =
    qexp_function_field_c k (congruence_subgroup_1 M)`
  SUBST1_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
                SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `congruence_subgroup_1 M`]
           QEXP_FIELD_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[field_extension; ring_monomorphism;
                    ring_homomorphism] THEN
    SIMP_TAC[];
    MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
    SUBGOAL_THEN `sl2_t IN congruence_subgroup_1 M` ASSUME_TAC THENL
     [REWRITE_TAC[sl2_t; IN_GAMMA1] THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `congruence_subgroup_1 M`]
      EXISTS_TRANSCENDENTAL_FINITE_QEXP_FIELD_OF_ALGCLOSED) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1]
    THEN
    SIMP_TAC[]]);;

the_interface := mg_ffk_sep_saved_interface;;
