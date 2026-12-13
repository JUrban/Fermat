(* ========================================================================= *)
(* The discriminant modular_discriminant and the Hecke diagonal matrix       *)
(* diag(N,1), which acts by z |-> N z. For g in Gamma0(N) and z in the upper *)
(* half plane, Delta(g z) / Delta(N g z) = Delta(z) / Delta(N z); for p <> 0 *)
(* the function z |-> p^11 Delta(p z) (the slash of Delta in weight 12 by    *)
(* diag(p,1) with the factor det^(k - 1)) is a modular form of weight 12 for *)
(* Gamma0(p).                                                                *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   DISCRIMINANT_DIV_DISCRIMINANT_HECKE_DIAG_MATRIX_SMUL                    *)
(*   EXISTS_MODULAR_FORM_COE_EQ_DISCRIMINANT_SLASH_HECKE_DIAG_MATRIX         *)
(*                                                                           *)
(* Route: z |-> Delta(N z) = eta(N z)^24 is a cusp form of weight 12 for     *)
(* Gamma0(N) (CUSP_FORM_GAMMA0_DEDEKIND_ETA_POW_24, FLT/mf_thetaeta.ml, and  *)
(* MODULAR_ETA_POW_24, Modular/discriminant.ml). With                        *)
(* MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR, Delta(g z) and Delta(N g z) both  *)
(* pick up the factor automorphy_factor g z pow 12, which cancels            *)
(* (AUTOMORPHY_FACTOR_NONZERO, MODULAR_DISCRIMINANT_NONZERO);                *)
(* CUSP_FORM_IMP_MODULAR_FORM and MODULAR_FORM_CMUL give the second theorem. *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "FLT/mf_leancore.ml";;
needs "FLT/mf_thetaeta.ml";;

let DISCRIMINANT_DIV_DISCRIMINANT_HECKE_DIAG_MATRIX_SMUL = prove
 (`!N (g:mat2) z.
        ~(N = 0) /\ g IN congruence_subgroup_0 N /\ z IN upper_halfplane
        ==> modular_discriminant(fractional_linear g z) /
            modular_discriminant(fractional_linear
                                 (ring_mat2 (&N) (&0) (&0) (&1))
                     (fractional_linear g z)) =
            modular_discriminant z /
                modular_discriminant(fractional_linear
                                     (ring_mat2 (&N) (&0) (&0) (&1)) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MOEBIUS_HECKE_DIAG_MATRIX] THEN
  SUBGOAL_THEN `(g:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(automorphy_factor g z = Cx(&0))` ASSUME_TAC THENL
   [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                                IN_UPPER_HALFPLANE]) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `N:num` CUSP_FORM_GAMMA0_DEDEKIND_ETA_POW_24) THEN
  ASM_REWRITE_TAC[MODULAR_ETA_POW_24; CUSP_FORM_ALT; cusp_form_mult] THEN
  DISCH_THEN(MP_TAC o SPECL [`g:mat2`; `z:complex`] o CONJUNCT1 o
             CONJUNCT2) THEN
  ASM_REWRITE_TAC[SLASH_APPLY; COMPLEX_MUL_LID] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR] THEN
  SUBGOAL_THEN
   `modular_discriminant(Cx(&N) * fractional_linear g z) =
    automorphy_factor g z pow 12 *
        modular_discriminant(Cx(&N) * z)` SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `~(automorphy_factor g z = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPEC `Cx(&N) * z` MODULAR_DISCRIMINANT_NONZERO) THEN
  UNDISCH_TAC `~(automorphy_factor g z = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;
