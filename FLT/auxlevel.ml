(* ========================================================================= *)
(* The auxiliary-level Hecke modules on the carriers H1, with theta given by *)
(* its values theta(T_l), and the criterion AUXLEVEL_IS_EIS_OF_I_DEG for     *)
(* Eisenstein classes, with Ihara's kernel lemma as a hypothesis. The file   *)
(* needs FLT/heckering.ml.                                                   *)
(*                                                                           *)
(*   auxlevel_gens, auxlevel_subgroup, auxlevel_ml, auxlevel_base_ml and     *)
(*   auxlevel_mid_ml: the modules.                                           *)
(*                                                                           *)
(*   AUXLEVEL_H1_EQ_ZERO_OF_RESTRICTION: restriction to Gamma_H(Nr,          *)
(*   subgroup).                                                              *)
(*                                                                           *)
(*   AUXLEVEL_IS_EIS_OF_I_DEG: the criterion.                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 11 theorems of this file is kept.    *)

needs "FLT/heckering.ml";;

(* ------------------------------------------------------------------------- *)
(* Restriction to Gamma_H(Nr, subgroup).                                     *)
(* Gamma_H(Nr, subgroup) lies in Gamma_0(Nr) (AUXLEVEL_GAMMA_H_SUBSET), and  *)
(* g^(r-1) lies in it for g in Gamma_0(Nr), by Fermat (AUXLEVEL_INT_FERMAT,  *)
(* AUXLEVEL_POW_SUB_ONE_IN).                                                 *)
(* So a class of H1(Nr, all units) that vanishes on Gamma_H(Nr, subgroup) is *)
(* 0 when A has no (r-1)-torsion (AUXLEVEL_H1_EQ_ZERO_OF_RESTRICTION).       *)
(* AUXLEVEL_LEVEL_LE_TOP: the level relation from N to Nr for all units,     *)
(* with d = 1 or d = r.                                                      *)
(* ------------------------------------------------------------------------- *)

let AUXLEVEL_LEVEL_LE_TOP = prove
 (`!N r d. ~(N = 0) /\ (d = 1 \/ d = r)
           ==> cohcarrier_level_le N (N * r)
                (group_carrier(unit_group(integer_mod_ring N)))
                (group_carrier(unit_group(integer_mod_ring (N * r)))) d`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[cohcarrier_level_le] THEN REPEAT CONJ_TAC THENL
   [CONV_TAC NUMBER_RULE;
    ASM_SIMP_TAC[DIV_MULT] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC NUMBER_RULE;
    X_GEN_TAC `u:int` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT] THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM; INT_REM_POS;
                 INT_OF_NUM_EQ; INT_COPRIME_LREM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`u:int`; `&N:int`] INT_DIVISION) THEN
      ASM_SIMP_TAC[INT_OF_NUM_EQ; INT_ABS_NUM];
      UNDISCH_TAC `coprime(u:int,&(N * r))` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE]]);;
