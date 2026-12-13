(* ========================================================================= *)
(* Degeneracy table III: the degeneracy table on H1 at a prime q not         *)
(* dividing N, and its descent to corners, in the shape of the leg and table *)
(* antecedents of the rung at p (RUNG_AT_RESIDUE_CHAR_OF_DEGENERACY_LEGS).   *)
(* The file needs FLT/cohlower.ml, FLT/cohcarrier_index.ml and               *)
(* FLT/cohcarrier_base.ml.                                                   *)
(*                                                                           *)
(*   COHCARRIER_DEGENERACY_TABLE_PRIME: the table on H1.                     *)
(*                                                                           *)
(*   COHCARRIER_DEGENERACY_DESCENT_TWO and                                   *)
(*   COHCARRIER_DEGENERACY_DESCENT_PRIME: the descent to corners.            *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 5 theorems of this file are kept.    *)

needs "FLT/cohlower.ml";;
needs "FLT/cohcarrier_index.ml";;
needs "FLT/cohcarrier_base.ml";;

(* ------------------------------------------------------------------------- *)
(* The table on H1 at a prime. For q prime not dividing N and the preimage   *)
(* level Nq, with the legs i_1, i_q and j_q, j_1 (cohcarrier_i_deg and       *)
(* cohcarrier_j_deg at 1 and q) between H1(N,H) and H1(Nq, preimage of H):   *)
(* j_q o i_1 = T_q, j_q o i_q = j_1 o i_1 = q + 1 and j_1 o i_q is the lower *)
(* operator (COHCARRIER_DEGENERACY_TABLE_PRIME), from the relations          *)
(* COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_T,                                     *)
(* COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_LOWER and COHCARRIER_J_DEG_I_DEG_SELF  *)
(* and the indices q + 1, q + 1, 1 and 1 of                                  *)
(* COHCARRIER_INDEX_RANGE_IOTA_DEG_PRIME_COMAP. COHCARRIER_H1_SMUL_1: the    *)
(* scalar 1 acts trivially on H1.                                            *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_H1_SMUL_1 = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B) f.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> SND(cohcarrier_h1 M H (V,e)) (ring_of_num r 1) f = f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `(V:B group,e:R->B->B)`]
    MODULE_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM PAIR] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_1_SMUL) THEN
  ASM_SIMP_TAC[RING_OF_NUM_1]);;

let COHCARRIER_DEGENERACY_TABLE_PRIME = prove
 (`!r N q (H:int->bool) (V:B group) (e:R->B->B) f.
        prime q /\ ~(q divides N) /\
        H subgroup_of unit_group(integer_mod_ring N) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 N H (V,e)))
        ==> cohcarrier_j_deg N H (N * q) (cohcarrier_pre_h N q H) q (V,e)
              (cohcarrier_i_deg (N * q) (cohcarrier_pre_h N q H) 1 f) =
            cohcarrier_hecke_t N H q (V,e) f /\
            cohcarrier_j_deg N H (N * q) (cohcarrier_pre_h N q H) q (V,e)
              (cohcarrier_i_deg (N * q) (cohcarrier_pre_h N q H) q f) =
            SND(cohcarrier_h1 N H (V,e)) (ring_of_num r (q + 1)) f /\
            cohcarrier_j_deg N H (N * q) (cohcarrier_pre_h N q H) 1 (V,e)
              (cohcarrier_i_deg (N * q) (cohcarrier_pre_h N q H) 1 f) =
            SND(cohcarrier_h1 N H (V,e)) (ring_of_num r (q + 1)) f /\
            cohcarrier_j_deg N H (N * q) (cohcarrier_pre_h N q H) 1 (V,e)
              (cohcarrier_i_deg (N * q) (cohcarrier_pre_h N q H) q f) =
            cohcarrier_hecke_lower N H q (V,e) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0) /\ ~(q = 0) /\ ~(N * q = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; MULT_EQ_0] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((q:num) divides 0)` THEN REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `H:int->bool`]
    COHCARRIER_LEVEL_LE_PRE_H) THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `H:int->bool`]
    COHCARRIER_PRE_H_SUBGROUP) THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `H:int->bool`]
    COHCARRIER_INDEX_RANGE_IOTA_DEG_PRIME_COMAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`r:R ring`; `N:num`; `H:int->bool`; `N * q:num`;
      `cohcarrier_pre_h N q H`; `q:num`; `1`; `q:num`; `V:B group`;
      `e:R->B->B`; `f:int^2^2->B`] COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_T) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC COHCARRIER_H1_SMUL_1 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC COHCARRIER_HECKE_T_IN_H1 THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`r:R ring`; `N:num`; `H:int->bool`; `N * q:num`;
      `cohcarrier_pre_h N q H`; `q:num`; `V:B group`;
      `e:R->B->B`; `f:int^2^2->B`] COHCARRIER_J_DEG_I_DEG_SELF) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`r:R ring`; `N:num`; `H:int->bool`; `N * q:num`;
      `cohcarrier_pre_h N q H`; `1`; `V:B group`;
      `e:R->B->B`; `f:int^2^2->B`] COHCARRIER_J_DEG_I_DEG_SELF) THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    MP_TAC(ISPECL
     [`r:R ring`; `N:num`; `H:int->bool`; `N * q:num`;
      `cohcarrier_pre_h N q H`; `1`; `q:num`; `q:num`; `V:B group`;
      `e:R->B->B`; `f:int^2^2->B`]
     COHCARRIER_J_DEG_I_DEG_CROSS_HECKE_LOWER) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_EQ] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM num_divides] THEN CONV_TAC NUMBER_RULE;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC COHCARRIER_H1_SMUL_1 THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`; `H:int->bool`; `q:num`;
                   `V:B group`; `e:R->B->B`]
      COHCARRIER_HECKE_LOWER_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[]]);;
