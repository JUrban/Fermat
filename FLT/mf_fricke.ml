(* ========================================================================= *)
(* Fricke functions. For a = (a1, a2) in R^2,                                *)
(*                                                                           *)
(*   fricke_function a t = (g2 g3 / (g2^3 - 27 g3^2))(t) wp t (a1 t + a2),   *)
(*                                                                           *)
(* of weight 0, since g2 g3 / Delta has weight -2 and wp has weight 2.       *)
(*                                                                           *)
(*   FRICKE_FUNCTION_SL2Z:                                                   *)
(*   f_a(A t) = f_(a A)(t) for A in SL2(Z), with a A the row vector a times  *)
(*   A (fricke_index_act).                                                   *)
(*                                                                           *)
(*   FRICKE_FUNCTION_NEG and FRICKE_FUNCTION_SHIFT: f_(-a) = f_a, and        *)
(*   f_(a + n) = f_a for n in Z^2 when a is not in Z^2; hence                *)
(*   FRICKE_FUNCTION_GAMMAN: for a in (1/N) Z^2 not in Z^2, f_a is           *)
(*   invariant under Gamma(N).                                               *)
(*                                                                           *)
(*   WP_SL2Z, WG2_SL2Z, WG3_SL2Z: wp (A t) w = j(A,t)^2 wp t (j(A,t) w), and *)
(*   g2, g3 have weights 4 and 6; PERIOD_PAIR_WP_UNIMODULAR: the Weierstrass *)
(*   function of a period pair depends only on its lattice.                  *)
(*                                                                           *)
(* Proofs. WP_SL2Z restates WP_MOEBIUS, and g2, g3 are multiples of E4, E6   *)
(* (MODULAR_FORM_LEVEL_ONE_TRANSFORM). In f_a(A t) the factors j(A,t)        *)
(* cancel, and j(A,t) (a1 A t + a2) = (a A)_1 t + (a A)_2. The point a1 t +  *)
(* a2 is in the lattice iff a1 and a2 are integers (LATTICE_REAL_COORDS), so *)
(* WP_PERIODIC and WP_EVEN give the shifts and signs; for A = I mod N, a A - *)
(* a lies in Z^2.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

needs "FLT/mf_eis2.ml";;
needs "FLT/mf_ecclass.ml";;
let mf_fricke_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The transformation of wp under SL2(Z): the Weierstrass function of a      *)
(* period pair depends only on the lattice, so wp (A t) w = j(A,t)^2 wp t    *)
(* (j(A,t) w); g2 and g3 have weights 4 and 6.                               *)
(* ------------------------------------------------------------------------- *)

let WP_SL2Z = prove
 (`!A t w. A IN group_carrier modular_group /\ t IN upper_halfplane
           ==> wp (fractional_linear A t) w =
               automorphy_factor A t pow 2 * wp t (automorphy_factor A t * w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`A:mat2`; `t:complex`; `automorphy_factor A t * w`] WP_MOEBIUS)
  THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN
  MP_TAC(SPECL [`A:mat2`; `t:complex`] AUTOMORPHY_FACTOR_NONZERO_MODULAR) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

let WG2_SL2Z = prove
 (`!A t. A IN group_carrier modular_group /\ t IN upper_halfplane
  ==> wg2(fractional_linear A t) = automorphy_factor A t pow 4 * wg2 t`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[WG2_EISNORM; FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE] THEN
  MP_TAC(SPECL [`4`; `eisenstein_e 4`; `A:mat2`; `t:complex`]
         MODULAR_FORM_LEVEL_ONE_TRANSFORM) THEN
  ASM_SIMP_TAC[EISNORM_MODULAR_FORM; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_RING);;

let WG3_SL2Z = prove
 (`!A t. A IN group_carrier modular_group /\ t IN upper_halfplane
  ==> wg3(fractional_linear A t) = automorphy_factor A t pow 6 * wg3 t`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[WG3_EISNORM; FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE] THEN
  MP_TAC(SPECL [`6`; `eisenstein_e 6`; `A:mat2`; `t:complex`]
         MODULAR_FORM_LEVEL_ONE_TRANSFORM) THEN
  ASM_SIMP_TAC[EISNORM_MODULAR_FORM; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The Fricke functions f_a(t) = (g2 g3 / (g2^3 - 27 g3^2))(t) wp t (a1 t +  *)
(* a2), of weight 0, and their modularity: f_a(A t) = f_(a A)(t).            *)
(* ------------------------------------------------------------------------- *)

let fricke_function = new_definition
 `fricke_function (a:real#real) t =
    (wg2 t * wg3 t) / (wg2 t pow 3 - Cx(&27) * wg3 t pow 2) *
    wp t (Cx(FST a) * t + Cx(SND a))`;;

let fricke_index_act = new_definition
 `fricke_index_act (a:real#real) (A:mat2) =
    (FST a * real_of_int(A$1$1) + SND a * real_of_int(A$2$1),
     FST a * real_of_int(A$1$2) + SND a * real_of_int(A$2$2))`;;

let FRICKE_FUNCTION_SL2Z = prove
 (`!a A t. A IN group_carrier modular_group /\ t IN upper_halfplane
           ==> fricke_function a (fractional_linear A t) =
               fricke_function (fricke_index_act a A) t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fricke_function] THEN
  ASM_SIMP_TAC[WG2_SL2Z; WG3_SL2Z; WP_SL2Z] THEN
  SUBGOAL_THEN `~(automorphy_factor A t = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `automorphy_factor A t * (Cx(FST a) * fractional_linear A t + Cx(SND a)) =
    Cx(FST(fricke_index_act a A)) * t + Cx(SND(fricke_index_act a A))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(automorphy_factor A t = Cx(&0))` THEN
    SPEC_TAC(`A:mat2`,`A:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
                fricke_index_act; RING_MAT2_COMPONENT;
                CX_ADD; CX_MUL] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPEC `t:complex` WEIERSTRASS_DISCRIMINANT_NZ) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(automorphy_factor A t = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* f_a depends on a up to sign and modulo Z^2, so for a in (1/N) Z^2 not in  *)
(* Z^2 it is invariant under Gamma(N).                                       *)
(* ------------------------------------------------------------------------- *)

let LATTICE_REAL_COORDS = prove
 (`!t a1 a2. t IN upper_halfplane
             ==> (Cx a1 * t + Cx a2 IN lattice t <=>
                  integer a1 /\ integer a2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_LATTICE; EXISTS_PAIR_THM; mf_lat] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_TAC `n:int`)) THEN
    SUBGOAL_THEN `a1 = real_of_int m /\ a2 = real_of_int n`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o AP_TERM `\w. Im w, Re w`) THEN
      REWRITE_TAC[PAIR_EQ; IM_ADD; RE_ADD; IM_MUL_CX; RE_MUL_CX; IM_CX; RE_CX;
                  REAL_ADD_RID] THEN
      UNDISCH_TAC `t IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
      STRIP_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `a1 = real_of_int m` SUBST_ALL_TAC THENL
       [MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN EXISTS_TAC `Im t` THEN
        ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ASM_REWRITE_TAC[INTEGER_REAL_OF_INT]];
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`int_of_real a1`; `int_of_real a2`] THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [int_rep])) THEN
    REFL_TAC]);;

let FRICKE_FUNCTION_SHIFT = prove
 (`!a1 a2 m n t.
        t IN upper_halfplane /\ ~(integer a1 /\ integer a2) /\ integer m /\
            integer n
        ==> fricke_function (a1 + m,a2 + n) t = fricke_function (a1,a2) t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fricke_function] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `Cx(a1 + m) * t + Cx(a2 + n) = (Cx a1 * t + Cx a2) + (Cx m * t + Cx n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_ADD] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC WP_PERIODIC THEN
  ASM_SIMP_TAC[LATTICE_REAL_COORDS]);;

let FRICKE_FUNCTION_GAMMAN = prove
 (`!N r s A t.
        ~(N = 0) /\ A IN principal_congruence_subgroup N /\
            t IN upper_halfplane /\
        ~(integer(real_of_int r / &N) /\ integer(real_of_int s / &N))
        ==> fricke_function (real_of_int r / &N,real_of_int s / &N)
                            (fractional_linear A t) =
            fricke_function (real_of_int r / &N,real_of_int s / &N) t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMAN_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[FRICKE_FUNCTION_SL2Z] THEN
  UNDISCH_TAC `(A:mat2) IN principal_congruence_subgroup N` THEN
  SPEC_TAC(`A:mat2`,`A:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_GAMMAN; fricke_index_act; RING_MAT2_COMPONENT;
              int_congruent] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `al:int`) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `be:int`) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `ga:int`)
   (X_CHOOSE_TAC `de:int`)) THEN
  MP_TAC(SPECL [`real_of_int r / &N`; `real_of_int s / &N`;
                `real_of_int(r * al + s * ga)`; `real_of_int(r * be + s * de)`;
                `t:complex`] FRICKE_FUNCTION_SHIFT) THEN
  ASM_REWRITE_TAC[INTEGER_REAL_OF_INT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o AP_TERM `real_of_int`)) THEN
  REWRITE_TAC[int_sub_th; int_mul_th; int_add_th; int_of_num_th] THEN
  UNDISCH_TAC `~(N = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  CONV_TAC REAL_FIELD);;
the_interface := mf_fricke_saved_interface;;
