(* ========================================================================= *)
(* Level N modular functions are integral and algebraic over C(j): if        *)
(* N <> 0, G is holomorphic on the upper half plane and invariant under      *)
(* Gamma(N), and G(B z) * Delta^m is bounded at infinity for every           *)
(* B in SL2(Z), then G is a root of a monic polynomial of degree d whose     *)
(* coefficients are polynomials in j, with 1 <= d <= the index of Gamma(N)   *)
(* in SL2(Z).                                                                *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   GAMMAN_MODFUN_INTEGRAL_J                                                *)
(*   GAMMAN_MODFUN_ALGEBRAIC_J_INDEX                                         *)
(*     (G stands for g / Delta^m, resp. g / h, as a function on the upper    *)
(*     half plane, with Delta = modular_discriminant, j = klein_j and        *)
(*     Gamma(N) = principal_congruence_subgroup N; the q-expansion is        *)
(*     injective, so the monic relation is an identity on the upper half     *)
(*     plane; the index is the number CARD(group_cosets modular_group        *)
(*     (principal_congruence_subgroup N)) of right cosets of Gamma(N))       *)
(*                                                                           *)
(* Route: LEVEL_FRACTION_OF_STABLE_FAMILY writes G as a quotient a / b of    *)
(* functions in every class holding the constants, j and the level N Fricke  *)
(* functions, and LEVEL_FRACTION_MONIC_J gives the monic relation            *)
(* (GAMMAN_MODFUN_INTEGRAL_J). For GAMMAN_MODFUN_ALGEBRAIC_J_INDEX the local *)
(* copy QE2_MONICJ_CARD of LEVEL_FRACTION_MONIC_J also returns the degree,   *)
(* the size of the image of SL2(Z) under reduction mod N, and                *)
(* QE2_COSETS_CARD shows that this size is the number of right cosets of     *)
(* Gamma(N) in SL2(Z) (QE2_RED, QE2_RED_GAMMAN). All helpers are local lets  *)
(* of the theorem (prefix QE2_).                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "FLT/modcurve_levelfraction.ml";;
needs "FLT/mf_frickeorbit.ml";;
needs "FLT/mf_qcoeffwidth.ml";;
needs "FLT/uhp_monicrel.ml";;
needs "FLT/mf_levelfracstable.ml";;
needs "FLT/mf_cyclorational.ml";;
needs "FLT/mf_parhoms.ml";;

let GAMMAN_MODFUN_INTEGRAL_J = prove
 (`!N m (G:complex->complex).
     ~(N = 0) /\ G holomorphic_on upper_halfplane /\
     (!C z. C IN principal_congruence_subgroup N /\ z IN upper_halfplane
      ==> G(fractional_linear C z) = G z) /\
     (!B. B IN group_carrier modular_group
      ==> bounded_at_infinity (\z. G(fractional_linear B z) *
       modular_discriminant z pow m))
     ==> ?d n (c:num->num->complex).
           1 <= d /\
           !z. z IN upper_halfplane
               ==> G z pow d +
                   vsum (0..d - 1)
                        (\i. vsum (0..n) (\k. c i k * klein_j z pow k) *
                          G z pow i) =
                   Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `G:complex->complex`]
    LEVEL_FRACTION_OF_STABLE_FAMILY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `m:num` THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:complex->complex`
     (X_CHOOSE_THEN `b:complex->complex` ASSUME_TAC))] THEN
  MP_TAC(ISPECL [`N:num`; `a:complex->complex`; `b:complex->complex`;
    `G:complex->complex`]
                LEVEL_FRACTION_MONIC_J) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `m:num` THEN
    ASM_SIMP_TAC[];
    DISCH_THEN ACCEPT_TAC]);;
