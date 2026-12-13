(* ========================================================================= *)
(* THE TWO DEGENERACY MAPS OF X_0(n p) TO X_0(n) ON FUNCTION FIELDS: THE     *)
(* DEGREE OF THE FIRST, AND THE SECOND ON RESIDUE FIELDS.                    *)
(*                                                                           *)
(* FINRANK_ALONG_HECKE_ALPHA_BAR: the function field of X_0(n p) over an     *)
(* extension l of the rationals has degree p + 1 over that of X_0(n) along   *)
(* hecke_alpha_bar (the inclusion) when the prime p does not divide n, and   *)
(* p when it does: by base change (LAURENT_BASE_CHANGE_EXTENSION_DEGREE of   *)
(* FLT/modcurve_degreebc.ml) from the rationals                              *)
(* (FINRANK_X0_FUNCTION_FIELD_FULL_MUL_PRIME of                              *)
(* FLT/modcurve_fullmulprime.ml). The second map hecke_beta_bar has          *)
(* FINRANK_ALONG_HECKE_BETA_BAR of FLT/modcurve_bcconstants.ml.              *)
(*                                                                           *)
(* X0_FUNCTION_FIELD_QEXPAND_PURELY_INSEPARABLE: over an algebraically       *)
(* closed field of characteristic q the substitution of q^q for q on the     *)
(* function field of X_0(N) is purely inseparable (it is finite of degree q  *)
(* by X0_FUNCTION_FIELD_QEXPAND_FROBENIUS_INPUTS of                          *)
(* FLT/mg_x0res_frobenius.ml).                                               *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_degen_degrees_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0res_frobenius.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_fullmulprime.ml";;

let mg_degen_degrees_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The degree of the first degeneracy map (the inclusion of the function     *)
(* field of X_0(n) in that of X_0(n p)) after base change: p + 1 when p does *)
(* not divide n. (As FINRANK_ALONG_HECKE_BETA_BAR of                         *)
(* FLT/modcurve_bcconstants.ml for the second map.)                          *)
(* ------------------------------------------------------------------------- *)

let FINRANK_ALONG_HECKE_ALPHA_BAR = prove
 (`!(l:B ring) (h:real->B) n p.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0) /\
     prime p
     ==> extension_degree
          (modular_function_field_bar l h n,
           modular_function_field_bar l h (n * p))
          (hecke_alpha_bar l n p) =
         if p divides n then p else p + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `hecke_alpha_bar (l:B ring) n p = I` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; hecke_alpha_bar; I_THM]; ALL_TAC] THEN
  REWRITE_TAC[modular_function_field_bar] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:real->B`;
    `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
     {x | ?d. ~(d = 0) /\ d divides n /\
              x = laurent_qexpand rational_field d
                    (modular_jq rational_field)}`;
    `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
     {x | ?d. ~(d = 0) /\ d divides (n * p) /\
              x = laurent_qexpand rational_field d
                    (modular_jq rational_field)}`]
    LAURENT_BASE_CHANGE_EXTENSION_DEGREE) THEN
  REWRITE_TAC[GSYM x0_function_field_full] THEN
  ASM_SIMP_TAC[MC_X0_FULL_GENS; FIELD_RATIONAL_FIELD;
               X0_FUNCTION_FIELD_FULL_MONO;
               NUMBER_RULE `!n p:num. n divides n * p`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC FINRANK_X0_FUNCTION_FIELD_FULL_MUL_PRIME THEN
  ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ; I_THM] THEN
  REWRITE_TAC[ring_homomorphism; I_THM; IMAGE_I] THEN
  REWRITE_TAC[x0_function_field_full; CONJUNCT2 SUBFIELD_GENERATED] THEN
  REWRITE_TAC[GSYM x0_function_field_full] THEN
  MATCH_MP_TAC X0_FUNCTION_FIELD_FULL_MONO THEN
  CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* In characteristic q the substitution of q^q for q on the function field   *)
(* of X_0(N) over an algebraically closed field is purely inseparable (its   *)
(* image holds the q-th powers).                                             *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_QEXPAND_PURELY_INSEPARABLE = prove
 (`!(k:A ring) q N.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0)
        ==> purely_inseparable_extension
             (x0_function_field k N,x0_function_field k N)
             (laurent_qexpand k q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    X0_FUNCTION_FIELD_QEXPAND_FROBENIUS_INPUTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_char (x0_function_field (k:A ring) N) = q` ASSUME_TAC
  THENL
   [MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[field_extension] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_qexpand (k:A ring) q`; `x0_function_field (k:A ring) N`;
    `x0_function_field (k:A ring) N`]
    PURELY_INSEPARABLE_EXTENSION_EQ_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  EXISTS_TAC `1` THEN REWRITE_TAC[EXP_1; IN_IMAGE] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N:num`; `x:((1->num)->A)#((1->num)->A)->bool`]
    X0_FUNCTION_FIELD_LAURENT_QEXPAND_POW_MEM_RANGE) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

the_interface := mg_degen_degrees_saved_interface;;
type_invention_error := mg_degen_degrees_saved_tie;;
