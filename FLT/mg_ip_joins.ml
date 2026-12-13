(* ========================================================================= *)
(* The step at p of level lowering at the level 2 p: a field that is         *)
(* algebraic over its prime subfield is algebraic over the rational field    *)
(* through any homomorphism.                                                 *)
(*                                                                           *)
(*   MG_IP_ALGEBRAIC_RATIONAL                                                *)
(*                                                                           *)
(* The statements on the parts of the torsion of J_0(N p) at a prime p that  *)
(* divides the level once are in the form with k algebraically closed and    *)
(* algebraic over the rational field through h; the Neron data at p of J_0(2 *)
(* p) (MG_IP_CORE2, FLT/mg_ip_core2.ml) are stated in the form with          *)
(* qbar_setting k and the prime subfield. The lemma passes from the second   *)
(* form to the first.                                                        *)
(*                                                                           *)
(* The needs lines are those of the files on the parts (FLT/                 *)
(* mg_ip_defs.ml, FLT/mg_ribet_jzero.ml, Elliptic/ecgalq.ml,                 *)
(* FLT/mg_ip_hecke.ml, FLT/mg_ip_dual.ml): the files that load               *)
(* this one read their theorems through them. Each of the first three lines  *)
(* is read under the numeral priorities of its own fresh load. The           *)
(* file reads its text under prioritize_int, _real, _num, with               *)
(* type_invention_error on, and restores the interface and the flag at its   *)
(* end.                                                                      *)
(* ========================================================================= *)

let mg_ip_joins_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_ribet_jzero.ml";;
type_invention_error := false;;
needs "Elliptic/ecgalq.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_dual.ml";;
type_invention_error := mg_ip_joins_saved_tie;;

let mg_ip_joins_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A field that is algebraic over its prime subfield is algebraic over the   *)
(* rational field through any homomorphism h (the proof of                   *)
(* ALGEBRAIC_EXTENSION_RATIONAL_OF_PRIME_SUBFIELD, FLT/rds_residual.ml,      *)
(* which this file does not load).                                           *)
(* ------------------------------------------------------------------------- *)

let MG_IP_ALGEBRAIC_RATIONAL = prove
 (`!(k:A ring) (h:real->A).
        field k /\ ring_homomorphism (rational_field,k) h /\
        algebraic_extension (subfield_generated k {},k) I
        ==> algebraic_extension (rational_field,k) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [algebraic_extension]) THEN
  ASM_REWRITE_TAC[algebraic_extension; field_extension;
                  FIELD_RATIONAL_FIELD] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real->A`; `rational_field`; `k:A ring`; `x:A`]
    ALGEBRAIC_OVER_RANGE) THEN
  ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES;
                  SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_joins_saved_interface;;
type_invention_error := mg_ip_joins_saved_tie;;
