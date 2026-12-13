(* ========================================================================= *)
(* Changing the level of a modular or residually modular model               *)
(*                                                                           *)
(* Three statements over the notions ec_modular_model_of_level and           *)
(* ec_residually_modular_of_level of FLT/mfnotions.ml. A normalized          *)
(* eigenform of weight 2 and level M gives one of every level N divisible    *)
(* by M with the same coefficients at the n prime to N                       *)
(* (GAMMA0_NORMALIZED_EIGENFORM_LEVEL_DIVIDES, FLT/mf_heckeintegral.ml),     *)
(* so a good prime l not dividing N, which does not divide M either, keeps   *)
(* its coefficient.                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

needs "FLT/mf_heckeintegral.ml";;
needs "FLT/mfnotions.ml";;

(* If w is residually modular at p of level M                                *)
(* (ec_residually_modular_of_level) and M divides N /= 0, then the same      *)
(* holds at level N.                                                         *)
let EC_RESIDUALLY_MODULAR_OF_LEVEL_DIVIDES = prove
 (`!(w:int#int#int#int#int) (p:num) (M:num) (N:num).
     ~(N = 0) /\ M divides N /\ ec_residually_modular_of_level w p M
     ==> ec_residually_modular_of_level w p N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_residually_modular_of_level] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `f:complex->complex`
      (X_CHOOSE_THEN `m:complex->bool` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`M:num`; `N:num`; `2:num`; `f:complex->complex`]
    GAMMA0_NORMALIZED_EIGENFORM_LEVEL_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`g:complex->complex`; `m:complex->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(l:num,N)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `~((l:num) divides M)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;
