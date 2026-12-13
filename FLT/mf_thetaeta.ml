(* ========================================================================= *)
(* The Dedekind eta function                                                 *)
(* modular_eta z = nome 24 z * cexp(ldelta(nome 1 z)), that is               *)
(* eta = q^(1/24) prod_n (1 - q^n) with the ldelta of mf_level1.ml, so that  *)
(* eta^24 = Delta (MODULAR_ETA_POW_24).                                      *)
(*                                                                           *)
(* eta. It has no zeros (MODULAR_ETA_NONZERO) and is holomorphic on the      *)
(* upper half-plane, since ldelta is holomorphic on the unit ball            *)
(* (LDELTA_HOLOMORPHIC, LDELTA_CEXP_HOLOMORPHIC, DEDEKIND_ETA_HOLOMORPHIC).  *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 7 theorems of this file is kept.     *)

needs "FLT/mf_theta.ml";;
let mf_thetaeta_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Dedekind eta function.                                                *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_GAMMA0_DEDEKIND_ETA_POW_24 = prove
 (`!N. ~(N = 0)
      ==> cusp_form 12 (congruence_subgroup_0 N)
          (\z. modular_eta(Cx(&N) * z) pow 24)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_ETA_POW_24] THEN
  MP_TAC(SPECL [`12`; `1`; `N:num`; `modular_discriminant`]
         MODULAR_FORM_LEVEL_RAISE) THEN
  ASM_REWRITE_TAC[GAMMA0_1; DELTA_CUSP_FORM; MULT_CLAUSES] THEN MESON_TAC[]);;

the_interface := mf_thetaeta_saved_interface;;
