(* ========================================================================= *)
(* The genus of the full function field of X_0(N) over an algebraically      *)
(* closed field k in which N is not 0 is its genus over an algebraic         *)
(* closure of the rationals.                                                 *)
(*                                                                           *)
(* The full field of level N over k is the q-expansion function field of     *)
(* Gamma_0(N) over k, the field of the curve of Gamma_H(N) at H = all        *)
(* units (FLT/mg_bridge_field.ml, mg_bridge_field_l.ml). In prime            *)
(* characteristic l, which does not divide N, the genus of the field of      *)
(* Gamma_H(N) over k is the genus over the algebraic closure of the          *)
(* rationals (GENUS_XH_FUNCTION_FIELD_C_EQ_GENUS_XH_FUNCTION_FIELD_BAR:      *)
(* good reduction at l). In characteristic 0 the algebraic closure of the    *)
(* rationals embeds into k (ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) and the   *)
(* genus of a q-expansion function field does not change along a             *)
(* homomorphism of algebraically closed fields of constants                  *)
(* (GENUS_QEXP_FIELD_EQ_OF_RINGHOM).                                         *)
(* ========================================================================= *)

let mg_genus_level_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_good_end.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_genus_fibres.ml";;
type_invention_error := false;;
needs "FLT/mg_genus_qexp_gamma0.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_field_l.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma0counts.ml";;
type_invention_error := false;;
needs "FLT/mf_fldefs.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_field.ml";;

let mg_genus_level_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Prime characteristic: good reduction of the curve of Gamma_H(N) at        *)
(* H = all units.                                                            *)
(* ------------------------------------------------------------------------- *)

let GENUS_X0_FULL_EQ_GENUS_BAR_OF_PRIME_CHAR = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N l.
    algebraically_closed_field k /\ ~(N = 0) /\
    prime l /\ ring_char k = l /\ ~(l divides N) /\
    algebraically_closed_field k0 /\
    algebraic_extension(rational_field,k0) hq
    ==> curve_genus (k,x0_function_field_full k N) (laurent_const k) =
        curve_genus (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `N:num`] CB1_QEXP_GAMMA0_OF_NONZERO) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `modular_function_field_bar (k0:B ring) hq N =
    laurent_base_change (rational_field,k0) hq
      (xh_function_field N {x:int | coprime(x,&N)})`
  SUBST1_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; xh_function_field;
                xh_function_field_c] THEN
    MP_TAC(SPEC `N:num` CB1_UNITS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MP_TAC(SPEC `N:num` CB1_QEXP_GAMMA0_RAT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `N:num` CB1_UNITS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[GSYM xh_function_field_c] THEN
  MATCH_MP_TAC GENUS_XH_FUNCTION_FIELD_C_EQ_GENUS_XH_FUNCTION_FIELD_BAR THEN
  EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Characteristic 0: the algebraic closure of the rationals embeds into k.   *)
(* ------------------------------------------------------------------------- *)

let GENUS_X0_FULL_EQ_GENUS_BAR_OF_CHAR_0 = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N.
    algebraically_closed_field k /\ ~(N = 0) /\ ring_char k = 0 /\
    algebraically_closed_field k0 /\
    algebraic_extension(rational_field,k0) hq
    ==> curve_genus (k,x0_function_field_full k N) (laurent_const k) =
        curve_genus (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (k0:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k0:B ring) (hq:real->B)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `?g:real->A. ring_homomorphism(rational_field,k) g`
  STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
    MATCH_MP_TAC PRIME_SUBFIELD_HOMOMORPHISM_EXISTS THEN
    ASM_REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rational_field`; `k0:B ring`; `k:A ring`; `hq:real->B`; `g:real->A`]
   ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->A` (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(SPECL [`k:A ring`; `N:num`] CB1_QEXP_GAMMA0_OF_NONZERO) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `modular_function_field_bar (k0:B ring) hq N =
    qexp_function_field_c k0 (congruence_subgroup_0 N)`
  SUBST1_TAC THENL
   [REWRITE_TAC[modular_function_field_bar] THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CB1_QEXP_GAMMA0_CHAR_0 THEN
    EXISTS_TAC `hq:real->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC GENUS_QEXP_FIELD_EQ_OF_RINGHOM THEN
  EXISTS_TAC `f:B->A` THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
  EXISTS_TAC `modular_jq (k0:B ring)` THEN
  MP_TAC(ISPECL [`k0:B ring`; `congruence_subgroup_0 N`]
    EXISTS_TRANSCENDENTAL_FINITE_QEXP_FIELD_OF_ALGCLOSED) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[sl2_t; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    CONV_TAC INTEGER_RULE;
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The genus of the full field of level N.                                   *)
(* ------------------------------------------------------------------------- *)

let GENUS_X0_FUNCTION_FIELD_FULL_EQ_GENUS_BAR = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N.
    field k /\ algebraically_closed_field k /\ ~(N = 0) /\
    ~(ring_of_num k N = ring_0 k) /\
    field k0 /\ algebraically_closed_field k0 /\
    algebraic_extension(rational_field,k0) hq
    ==> curve_genus (k,x0_function_field_full k N) (laurent_const k) =
        curve_genus (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THENL
   [MATCH_MP_TAC GENUS_X0_FULL_EQ_GENUS_BAR_OF_CHAR_0 THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC GENUS_X0_FULL_EQ_GENUS_BAR_OF_PRIME_CHAR THEN
    EXISTS_TAC `ring_char (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0]]);;

the_interface := mg_genus_level_saved_interface;;
type_invention_error := mg_genus_level_saved_tie;;
