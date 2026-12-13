(* ========================================================================= *)
(* The q-expansion of differentials of a subfield of the Laurent series      *)
(* over a field k: the map om = f dj |-> f * theta(j) (modular_diff_qexp)    *)
(* is the q-expansion along the inclusion (qexpansion_diff_along of          *)
(* FLT/modcurve_qexpdiff.ml), hence additive, linear over the field, with    *)
(* d x |-> theta(x), and injective. Instances: the q-expansion function      *)
(* field of a subgroup of finite index of SL2(Z) over an algebraically       *)
(* closed field, and the function field of X_1(M) over an algebraically      *)
(* closed field of characteristic zero, which also has a canonical divisor.  *)
(*                                                                           *)
(* The hypotheses on a subfield l: l is a field extension of k by the        *)
(* constants, the inclusion into laurent_field k is a ring homomorphism,     *)
(* j = modular_jq k is transcendental in l over k and l is separable over    *)
(* k(j).                                                                     *)
(*                                                                           *)
(*   QEXPANSION_DIFF_ALONG_VAL_EQ_DIFF_QEXP   the two q-expansions agree     *)
(*   MODULAR_DIFF_QEXP_D, _SMUL, _SMUL_D, _ADD, _ZERO, _IN_CARRIER           *)
(*   MODULAR_DIFF_QEXP_INJECTIVE                                             *)
(*   QEXP_FIELD_DIFF_QEXP_SETTING   the hypotheses hold for                  *)
(*       qexp_function_field_c k G, k algebraically closed                   *)
(*   DIFF_QEXP_X1_FUNCTION_FIELD_BAR_INJECTIVE,                              *)
(*   HAS_CANONICAL_DIVISOR_X1_FUNCTION_FIELD_BAR                             *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 13 theorems of this file are kept.  *)

let mg_diff_basic_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g1_defs.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_g0ptrace.ml";;
type_invention_error := false;;
needs "FLT/jonefinite_alg.ml";;
type_invention_error := false;;
needs "FLT/jonefinite.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_joins.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_relrank.ml";;
type_invention_error := false;;
needs "FLT/modcurve_basechangediv.ml";;
type_invention_error := false;;
needs "FLT/modcurve_degreebc.ml";;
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
needs "FLT/mf_gamma0funfield.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jfibres.ml";;
type_invention_error := false;;
needs "FLT/modcurve_laurentindep.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0degree.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_fieldgen.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_ffk_deg.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_bc.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/powserspansat.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_alg.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_red.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_laurentfamily.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_finrank.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "Algebra/hopf.ml";;
type_invention_error := false;;
needs "FLT/integralfinite.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/fibreproducts.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/exterior.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/twochart.ml";;
type_invention_error := false;;
needs "FLT/curveintmodel.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/freebasischarpoly_state.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/dvrclosure.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/valuationsuptop.ml";;
type_invention_error := false;;
needs "FLT/valuationroots_state.ml";;
type_invention_error := false;;
needs "FLT/dvrcharpolyslope.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jinvadjoin.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_index.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_qexpdiff.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqcoeff.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeproj.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eisannihil.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eigenideal.ml";;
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
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/ratfuncreduction.ml";;
type_invention_error := false;;
needs "FLT/ratfuncordinfty.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvebcreduction.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "100/green.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvepathintegral.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curveperiods.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/fieldcomplexembed.ml";;
type_invention_error := false;;
needs "FLT/tensorfield.ml";;
type_invention_error := false;;
needs "FLT/curvecfext.ml";;
type_invention_error := false;;
needs "FLT/curvecfdescent.ml";;
type_invention_error := false;;
needs "FLT/curvebcprincipal.ml";;
type_invention_error := false;;
needs "FLT/curvefrobdivisor.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsion.ml";;
type_invention_error := false;;
needs "FLT/curvebcembed.ml";;
type_invention_error := false;;
needs "FLT/curvebcderiv.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsiongen.ml";;
type_invention_error := false;;
needs "FLT/curveprolong.ml";;
type_invention_error := false;;
needs "FLT/curveprolongord.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvereduction.ml";;
type_invention_error := false;;
needs "FLT/curvebcdivisible.ml";;
type_invention_error := false;;
needs "FLT/curveabelthm.ml";;
type_invention_error := false;;
needs "FLT/curvetaterank.ml";;
type_invention_error := false;;
needs "FLT/jonetorsion.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x1bar.ml";;
type_invention_error := true;;

let mg_diff_basic_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgd_la",`:((1->num)->A)#((1->num)->A)->bool`);;
new_type_abbrev("mgd_lb",`:((1->num)->B)#((1->num)->B)->bool`);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion f * theta(j) of om = f dj is the q-expansion along the    *)
(* inclusion of the subfield.                                                *)
(* ------------------------------------------------------------------------- *)

let QEXPANSION_DIFF_ALONG_VAL_EQ_DIFF_QEXP = prove
 (`!(k:A ring) l om.
        field_extension (k,l) (laurent_const k) /\
        ring_homomorphism (l,laurent_field k) I /\
        transcendental_over (k,l) (laurent_const k) (modular_jq k) /\
        separable_extension
         (subfield_generated l
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          l) I /\
        om IN group_carrier(FST(kahler_module (k,l) (laurent_const k)))
        ==> qexpansion_diff_along (k,l) (laurent_const k) k I om =
            modular_diff_qexp k l om`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [transcendental_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:mgd_la ring`; `laurent_const (k:A ring)`;
                 `modular_jq (k:A ring)`] CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `om:(mgd_la->mgd_la)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[modular_diff_qexp] THEN
  ABBREV_TAC
   `c = curve_kahler_coeff (k:A ring,l:mgd_la ring) (laurent_const k)
          (modular_jq k) om` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:mgd_la ring`; `k:A ring`;
                 `laurent_const (k:A ring)`; `I:A->A`; `I:mgd_la->mgd_la`;
                 `c:mgd_la`;
                 `kahler_d (k:A ring,l:mgd_la ring) (laurent_const k)
                    (modular_jq k)`] QEXPANSION_DIFF_ALONG_SMUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:mgd_la ring`; `k:A ring`;
                 `laurent_const (k:A ring)`; `I:A->A`; `I:mgd_la->mgd_la`;
                 `modular_jq (k:A ring)`] QEXPANSION_DIFF_ALONG_D) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_REFL; I_THM] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[KAHLER_D_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The rules of the q-expansion of differentials.                            *)
(* ------------------------------------------------------------------------- *)

let mgd_setting_tac =
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [transcendental_over]);;

let LAURENT_SUBFIELD_INCLUSION_CARRIER = prove
 (`!(k:A ring) (l:mgd_la ring) x.
        ring_homomorphism (l,laurent_field k) I /\ x IN ring_carrier l
        ==> x IN ring_carrier(laurent_field k)`,
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; I_THM] THEN
  MESON_TAC[]);;

let MODULAR_DIFF_QEXP_D = prove
 (`!(k:A ring) l x.
        field_extension (k,l) (laurent_const k) /\
        ring_homomorphism (l,laurent_field k) I /\
        transcendental_over (k,l) (laurent_const k) (modular_jq k) /\
        separable_extension
         (subfield_generated l
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          l) I /\
        x IN ring_carrier l
        ==> modular_diff_qexp k l (kahler_d (k,l) (laurent_const k) x) =
            laurent_theta k x`,
  REPEAT STRIP_TAC THEN mgd_setting_tac THEN
  MP_TAC(ISPECL [`k:A ring`; `l:mgd_la ring`;
                 `kahler_d (k:A ring,l:mgd_la ring) (laurent_const k) x`]
    QEXPANSION_DIFF_ALONG_VAL_EQ_DIFF_QEXP) THEN
  ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:mgd_la ring`; `k:A ring`;
                 `laurent_const (k:A ring)`; `I:A->A`; `I:mgd_la->mgd_la`;
                 `x:mgd_la`] QEXPANSION_DIFF_ALONG_D) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_REFL; I_THM]);;

let MODULAR_DIFF_QEXP_SMUL = prove
 (`!(k:A ring) l c om.
        field_extension (k,l) (laurent_const k) /\
        ring_homomorphism (l,laurent_field k) I /\
        transcendental_over (k,l) (laurent_const k) (modular_jq k) /\
        separable_extension
         (subfield_generated l
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          l) I /\
        c IN ring_carrier l /\
        om IN group_carrier(FST(kahler_module (k,l) (laurent_const k)))
        ==> modular_diff_qexp k l
              (SND(kahler_module (k,l) (laurent_const k)) c om) =
            ring_mul (laurent_field k) c (modular_diff_qexp k l om)`,
  REPEAT STRIP_TAC THEN mgd_setting_tac THEN
  MP_TAC(ISPECL [`k:A ring`; `l:mgd_la ring`]
    QEXPANSION_DIFF_ALONG_VAL_EQ_DIFF_QEXP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; KAHLER_MODULE_SMUL]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:mgd_la ring`; `k:A ring`;
                 `laurent_const (k:A ring)`; `I:A->A`; `I:mgd_la->mgd_la`;
                 `c:mgd_la`; `om:(mgd_la->mgd_la)->bool`]
    QEXPANSION_DIFF_ALONG_SMUL) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_REFL; I_THM]);;

let MODULAR_DIFF_QEXP_SMUL_D = prove
 (`!(k:A ring) l c x.
        field_extension (k,l) (laurent_const k) /\
        ring_homomorphism (l,laurent_field k) I /\
        transcendental_over (k,l) (laurent_const k) (modular_jq k) /\
        separable_extension
         (subfield_generated l
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          l) I /\
        c IN ring_carrier l /\ x IN ring_carrier l
        ==> modular_diff_qexp k l
              (SND(kahler_module (k,l) (laurent_const k)) c
                 (kahler_d (k,l) (laurent_const k) x)) =
            ring_mul (laurent_field k) c (laurent_theta k x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_DIFF_QEXP_SMUL; MODULAR_DIFF_QEXP_D;
               KAHLER_D_IN_CARRIER]);;

let MODULAR_DIFF_QEXP_ADD = prove
 (`!(k:A ring) l om om'.
        field_extension (k,l) (laurent_const k) /\
        ring_homomorphism (l,laurent_field k) I /\
        transcendental_over (k,l) (laurent_const k) (modular_jq k) /\
        separable_extension
         (subfield_generated l
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          l) I /\
        om IN group_carrier(FST(kahler_module (k,l) (laurent_const k))) /\
        om' IN group_carrier(FST(kahler_module (k,l) (laurent_const k)))
        ==> modular_diff_qexp k l
              (group_mul (FST(kahler_module (k,l) (laurent_const k)))
                         om om') =
            ring_add (laurent_field k)
              (modular_diff_qexp k l om) (modular_diff_qexp k l om')`,
  REPEAT STRIP_TAC THEN mgd_setting_tac THEN
  MP_TAC(ISPECL [`k:A ring`; `l:mgd_la ring`]
    QEXPANSION_DIFF_ALONG_VAL_EQ_DIFF_QEXP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; GROUP_MUL]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:mgd_la ring`; `k:A ring`;
                 `laurent_const (k:A ring)`; `I:A->A`; `I:mgd_la->mgd_la`]
    IS_QEXPANSION_DIFF_ALONG_QEXPANSION_DIFF_ALONG) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_REFL; I_THM] THEN
  REWRITE_TAC[is_qexpansion_diff_along; group_homomorphism;
              RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[]);;

let MODULAR_DIFF_QEXP_ZERO = prove
 (`!(k:A ring) l.
        field_extension (k,l) (laurent_const k) /\
        ring_homomorphism (l,laurent_field k) I /\
        transcendental_over (k,l) (laurent_const k) (modular_jq k) /\
        separable_extension
         (subfield_generated l
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          l) I
        ==> modular_diff_qexp k l
              (group_id (FST(kahler_module (k,l) (laurent_const k)))) =
            ring_0 (laurent_field k)`,
  REPEAT STRIP_TAC THEN mgd_setting_tac THEN
  MP_TAC(ISPECL [`k:A ring`; `l:mgd_la ring`]
    QEXPANSION_DIFF_ALONG_VAL_EQ_DIFF_QEXP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; GROUP_ID]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:mgd_la ring`; `k:A ring`;
                 `laurent_const (k:A ring)`; `I:A->A`; `I:mgd_la->mgd_la`]
    IS_QEXPANSION_DIFF_ALONG_QEXPANSION_DIFF_ALONG) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_REFL; I_THM] THEN
  REWRITE_TAC[is_qexpansion_diff_along; group_homomorphism;
              RING_ADDITIVE_GROUP] THEN
  SIMP_TAC[]);;

let MODULAR_DIFF_QEXP_IN_CARRIER = prove
 (`!(k:A ring) l om.
        field_extension (k,l) (laurent_const k) /\
        ring_homomorphism (l,laurent_field k) I /\
        transcendental_over (k,l) (laurent_const k) (modular_jq k) /\
        separable_extension
         (subfield_generated l
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          l) I /\
        om IN group_carrier(FST(kahler_module (k,l) (laurent_const k)))
        ==> modular_diff_qexp k l om IN ring_carrier(laurent_field k)`,
  REPEAT STRIP_TAC THEN mgd_setting_tac THEN
  REWRITE_TAC[modular_diff_qexp] THEN MATCH_MP_TAC RING_MUL THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[LAURENT_THETA; MODULAR_JQ]] THEN
  MATCH_MP_TAC LAURENT_SUBFIELD_INCLUSION_CARRIER THEN
  EXISTS_TAC `l:mgd_la ring` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:mgd_la ring`; `laurent_const (k:A ring)`;
                 `modular_jq (k:A ring)`] CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_SIMP_TAC[]);;

let MODULAR_DIFF_QEXP_INJECTIVE = prove
 (`!(k:A ring) l om om'.
        field_extension (k,l) (laurent_const k) /\
        ring_homomorphism (l,laurent_field k) I /\
        transcendental_over (k,l) (laurent_const k) (modular_jq k) /\
        separable_extension
         (subfield_generated l
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          l) I /\
        om IN group_carrier(FST(kahler_module (k,l) (laurent_const k))) /\
        om' IN group_carrier(FST(kahler_module (k,l) (laurent_const k))) /\
        modular_diff_qexp k l om = modular_diff_qexp k l om'
        ==> om = om'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_diff_qexp] THEN STRIP_TAC THEN
  mgd_setting_tac THEN
  MP_TAC(ISPECL [`k:A ring`; `l:mgd_la ring`; `laurent_const (k:A ring)`;
                 `modular_jq (k:A ring)`] CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (l:mgd_la ring)
        ==> x IN ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_SUBFIELD_INCLUSION_CARRIER]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_RCANCEL_EQ; FIELD_IMP_INTEGRAL_DOMAIN;
               LAURENT_FIELD; LAURENT_THETA; MODULAR_JQ;
               LAURENT_THETA_MODULAR_JQ] THEN
  DISCH_TAC THEN
  W(fun (_,w) ->
      let om,om' = dest_eq w in
      FIRST_X_ASSUM(fun th ->
        MP_TAC(SPEC om th) THEN MP_TAC(SPEC om' th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The hypotheses hold for the q-expansion function field of a subgroup of   *)
(* finite index that contains the translation, over an algebraically closed  *)
(* field.                                                                    *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_DIFF_QEXP_SETTING = prove
 (`!(k:A ring) G.
        algebraically_closed_field k /\
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
            sl2_t IN G
        ==> field_extension (k,qexp_function_field_c k G) (laurent_const k) /\
            ring_homomorphism (qexp_function_field_c k G,laurent_field k) I /\
            transcendental_over (k,qexp_function_field_c k G)
              (laurent_const k) (modular_jq k) /\
            separable_extension
             (subfield_generated (qexp_function_field_c k G)
                (modular_jq k INSERT
                 IMAGE (laurent_const k) (ring_carrier k)),
              qexp_function_field_c k G) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`]
    EXISTS_TRANSCENDENTAL_FINITE_QEXP_FIELD_OF_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[QEXP_FIELD_FIELD_EXTENSION] THEN CONJ_TAC THENL
   [REWRITE_TAC[I_DEF] THEN
    MP_TAC(ISPECL
     [`laurent_field (k:A ring)`;
      `ring_carrier(qexp_function_field_c (k:A ring) G)`]
     RING_HOMOMORPHISM_INCLUSION) THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
                SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_carrier (qexp_function_field_c (k:A ring) G)`]
   LAURENT_SUBFIELD_SEPARABLE_OVER_JQ) THEN
  SUBGOAL_THEN
   `subfield_generated (laurent_field (k:A ring))
     (ring_carrier (qexp_function_field_c k G)) =
    qexp_function_field_c k G`
  SUBST1_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
                SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT;
               FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`] QEXP_FIELD_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The function field of X_1(M) over an algebraically closed field that is   *)
(* algebraic over the rationals.                                             *)
(* ------------------------------------------------------------------------- *)

let X1_FUNCTION_FIELD_BAR_DIFF_QEXP_SETTING = prove
 (`!(k:B ring) (h:real->B) M.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0)
        ==> x1_function_field_bar k h M =
            qexp_function_field_c k (congruence_subgroup_1 M) /\
            field_extension (k,x1_function_field_bar k h M)
              (laurent_const k) /\
            ring_homomorphism
              (x1_function_field_bar k h M,laurent_field k) I /\
            transcendental_over (k,x1_function_field_bar k h M)
              (laurent_const k) (modular_jq k) /\
            separable_extension
             (subfield_generated (x1_function_field_bar k h M)
                (modular_jq k INSERT
                 IMAGE (laurent_const k) (ring_carrier k)),
              x1_function_field_bar k h M) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR] THEN
  MATCH_MP_TAC QEXP_FIELD_DIFF_QEXP_SETTING THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               SL2_T_IN_CONGRUENCE_SUBGROUP_1]);;

let HAS_CANONICAL_DIVISOR_X1_FUNCTION_FIELD_BAR = prove
 (`!(k:B ring) (h:real->B) M.
        field k /\ ring_homomorphism (rational_field,k) h /\ ~(M = 0)
        ==> curve_has_canonical_divisor
              (k,x1_function_field_bar k h M) (laurent_const k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_HAS_CANONICAL_DIVISOR THEN
  ASM_SIMP_TAC[IS_CURVE_OVER_X1_FUNCTION_FIELD_BAR;
               ESS_FINITE_TYPE_X1_FUNCTION_FIELD_BAR] THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]]);;

remove_type_abbrev "mgd_la";;
remove_type_abbrev "mgd_lb";;
the_interface := mg_diff_basic_saved_interface;;
type_invention_error := mg_diff_basic_saved_tie;;
