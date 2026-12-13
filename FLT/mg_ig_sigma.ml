(* ========================================================================= *)
(* The automorphism of the field of X_1(M p) over Q(zeta_p) that sends j to  *)
(* j(q^p), with its clauses on the chart algebra at j and on the Gauss ring  *)
(* of a discrete valuation ring wa of Q(zeta_p) at p.                        *)
(*                                                                           *)
(* The automorphism and its two clauses on the Gauss ring are                *)
(* EXISTS_ALGEQUIV_MAP_J_EQ_QEXPAND_X1_MUL_GAUSS of                          *)
(* FLT/mg_ig_sigma_gauss.ml. That membership in the chart algebra at j       *)
(* (the integral closure of wa[j] in the field) is kept by every             *)
(* automorphism sg over the constants with sg j = j(q^p) is an instance of   *)
(* CHART_ALG_FIN_IFF_AND_COMAP_NE_OF_AUT_J_QEXPAND of                        *)
(* FLT/modcurve_chartalgqexp.ml (j and j(q^p) are integral over each         *)
(* other by the modular equation), with the valuation ring wa as the         *)
(* discrete valuation ring, its nonunits as the maximal ideal and the        *)
(* inclusion as the map into its field of fractions                          *)
(* (X1_SIGMA_CHART_ALG_IFF).                                                 *)
(*                                                                           *)
(* The file needs FLT/mg_ig_sigma_gauss.ml and                               *)
(* FLT/modcurve_chartalgqexp.ml; the needs block names the files that        *)
(* the second brings, each with the numeral priorities under which it is     *)
(* read. The texts are read under prioritize_num with type_invention_error   *)
(* on; the interface is restored at the end.                                 *)
(* ========================================================================= *)

let mg_ig_sigma_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_sigma_gauss.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_integraldescent.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_basechangefix.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/chartringspan.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/laurentpowserresidue.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_laurentintfrob.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_jqdvrpres.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "100/perfect.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_phigen.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_jfibres.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_x0degree.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_jqcoeff.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_heckeproj.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_eisannihil.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_eigenideal.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_mazurff.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_heckefinite.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_chartalgqexp.ml";;
type_invention_error := mg_ig_sigma_saved_tie;;

let mg_ig_sigma_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The chart algebra at j is kept by every automorphism over the constants   *)
(* with sg j = j(q^p) (any level N).                                         *)
(* ------------------------------------------------------------------------- *)

let X1_SIGMA_CHART_ALG_IFF = prove
 (`!p N (lz:B ring) (h:real->B) wa sg b.
     prime p /\ field lz /\ ring_char lz = 0 /\
     ring_homomorphism (rational_field,lz) h /\
     valuation_subring lz wa /\ DVR(subring_generated lz wa) /\
     ring_of_num lz p IN valuation_nonunits lz wa /\
     sg IN group_carrier
            (galois_group (lz,x1_function_field_bar lz h N)
                          (laurent_const lz)) /\
     sg (modular_jq lz) = laurent_qexpand lz p (modular_jq lz) /\
     b IN ring_carrier(x1_function_field_bar lz h N)
     ==> (b IN ring_carrier
                (two_chart_chart_alg
                  (subring_generated lz wa,x1_function_field_bar lz h N)
                  (laurent_const lz) {modular_jq lz}) <=>
          sg b IN ring_carrier
                (two_chart_chart_alg
                  (subring_generated lz wa,x1_function_field_bar lz h N)
                  (laurent_const lz) {modular_jq lz}))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  ABBREV_TAC `fb = x1_function_field_bar (lz:B ring) h N` THEN
  SUBGOAL_THEN `qexp_function_field_c (lz:B ring) (congruence_subgroup_1 N) =
      fb`
  (LABEL_TAC "qf") THENL
   [EXPAND_TAC "fb" THEN
    REWRITE_TAC[x1_function_field_bar; x1_function_field;
                x1_function_field_c] THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (laurent_field (lz:B ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (fb:ig8_lb ring) subfield_of laurent_field lz /\
    subring_generated (laurent_field lz) (ring_carrier fb) = fb /\
    IMAGE (laurent_const (lz:B ring)) (ring_carrier lz) SUBSET
    ring_carrier fb /\
    modular_jq lz IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "qf" (fun th -> REWRITE_TAC[SYM th]) THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
                SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:B` THEN
      DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      CONJ_TAC THENL
       [MP_TAC(ISPEC `lz:B ring` LAURENT_CONST) THEN ASM_SIMP_TAC[];
        REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ1_TAC THEN
        EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
      MP_TAC(ISPECL [`lz:B ring`; `congruence_subgroup_1 N`]
        QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC MODULAR_JQ_IN_INT_FORM_RATIOS_C THEN
      ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `lz:B ring`; `subring_generated (lz:B ring) wa`; `I:B->B`;
    `h:real->B`; `valuation_nonunits (lz:B ring) wa`;
    `ring_carrier (fb:ig8_lb ring)`; `sg:ig8_lb->ig8_lb`;
    `modular_jq (lz:B ring)`]
    CHART_ALG_FIN_IFF_AND_COMAP_NE_OF_AUT_J_QEXPAND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_FIELD_OF_FRACTIONS;
                 VALUATION_NONUNITS_MAXIMAL_IDEAL;
                 RING_OF_NUM_SUBRING_GENERATED; MODULAR_JQ_COEFFEMB;
                 MODULAR_JQ_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `b:ig8_lb` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[I_O_ID]);;

(* ------------------------------------------------------------------------- *)
(* The automorphism with all its clauses.                                    *)
(* ------------------------------------------------------------------------- *)

let EXISTS_ALGEQUIV_MAP_J_EQ_QEXPAND_X1_MUL = prove
 (`!p M (lz:B ring) (h:real->B) zt wa.
     cyclotomic_dvr_setting p (lz,h) zt wa /\
     ~(M = 0) /\ 5 <= M /\ ~(p divides M)
     ==> let fb = laurent_base_change (rational_field,lz) h
                   (x1_function_field (M * p))
         and jf = modular_jq lz in
         let w0 = laurent_gauss_ring (lz,wa) fb
         and af = ring_carrier
                   (two_chart_chart_alg (subring_generated lz wa,fb)
                     (laurent_const lz) {jf}) in
         ?sg. sg IN group_carrier(galois_group (lz,fb) (laurent_const lz)) /\
              sg jf = laurent_qexpand lz p jf /\
              (!b. b IN ring_carrier fb ==> (b IN af <=> sg b IN af)) /\
              ~({z | z IN ring_carrier fb /\ sg z IN w0} = w0) /\
              (!t. t IN ring_carrier(poly_ring lz (:1)) /\
                   (!n. coeff n t IN wa) /\
                   (?n. ~(coeff n t IN valuation_nonunits lz wa))
                   ==> sg (poly_extend (lz,laurent_field lz)
                             (laurent_const lz) (\i:1. jf) t) IN w0 /\
                       sg (ring_inv fb
                            (poly_extend (lz,laurent_field lz)
                              (laurent_const lz) (\i:1. jf) t)) IN w0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `M:num`; `lz:B ring`; `h:real->B`; `zt:B`;
                 `wa:B->bool`]
    EXISTS_ALGEQUIV_MAP_J_EQ_QEXPAND_X1_MUL_GAUSS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cyclotomic_dvr_setting]) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:ig8_lb->ig8_lb` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `sg:ig8_lb->ig8_lb` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:ig8_lb` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[x1_function_field_bar] X1_SIGMA_CHART_ALG_IFF) THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ig_sigma_saved_interface;;
type_invention_error := mg_ig_sigma_saved_tie;;
