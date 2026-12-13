(* ========================================================================= *)
(* The TW diamonds: the diamond operators on H1 and on the Taylor-Wiles      *)
(* module ML that the TW Hecke ring needs, through endomorphisms commuting   *)
(* with Hecke data. The file needs FLT/twlevel.ml.                           *)
(*                                                                           *)
(*   COHCARRIER_DIAMOND_MUL, COHCARRIER_DIAMOND_ONE and                      *)
(*   COHCARRIER_DIAMOND_OF_MEM: the diamonds on H1.                          *)
(*                                                                           *)
(*   COHCARRIER_HECKEDATA_LOCALIZATION_MAP: commuting endomorphisms on ML.   *)
(*                                                                           *)
(*   twlevel_op_comm, twlevel_dia_comm, twlevel_dia_ml and twlevel_op_ml:    *)
(*   the TW diamonds on ML.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 26 theorems of this file are kept.   *)

needs "FLT/auxlevel.ml";;

(* ------------------------------------------------------------------------- *)
(* The diamonds on H1. For M nonzero and units u, v of Z/M, on H1 M H A:     *)
(* <uv> = <u><v> (COHCARRIER_DIAMOND_MUL; both sides are                     *)
(* cohcarrier_diamond_raw of products of matrices of Gamma_0(M),             *)
(* COHCARRIER_DIAMOND_RAW_MUL), <1> is the identity                          *)
(* (COHCARRIER_DIAMOND_ONE), the diamonds commute (COHCARRIER_DIAMOND_COMM), *)
(* and <u> is the identity for u in H (COHCARRIER_DIAMOND_OF_MEM: a lift of  *)
(* u lies in Gamma_H(M), where cohcarrier_diamond_raw is the identity). They *)
(* map H1 into itself (COHCARRIER_DIAMOND_RAW_IN_H1,                         *)
(* COHCARRIER_DIAMOND_IN_H1).                                                *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_DIAMOND_RAW_IN_H1 = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B) s f.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        s IN congruence_subgroup_0 M /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_diamond_raw M H s f IN
            group_carrier(FST(cohcarrier_h1 M H (V,e)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `s:int^2^2`]
    COHCARRIER_DIAMOND_RAW_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
    THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let COHCARRIER_DIAMOND_IN_H1 = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B) u f.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\
        u IN group_carrier(unit_group(integer_mod_ring M)) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_diamond M H u f IN
            group_carrier(FST(cohcarrier_h1 M H (V,e)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `u:int`]
    COHCARRIER_DIAMOND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
    THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let COHCARRIER_DIAMOND_MUL = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B) u v f.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\
        u IN group_carrier(unit_group(integer_mod_ring M)) /\
        v IN group_carrier(unit_group(integer_mod_ring M)) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_diamond M H (ring_mul (integer_mod_ring M) u v) f =
            cohcarrier_diamond M H u (cohcarrier_diamond M H v f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `u:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`M:num`; `v:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `cohcarrier_diamond M H v f = cohcarrier_diamond_raw M H t (f:int^2^2->B)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ISPEC `r:R ring` COHCARRIER_DIAMOND_EQ_RAW) THEN
    MAP_EVERY EXISTS_TAC [`V:B group`; `e:R->B->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_diamond_raw M H t (f:int^2^2->B) IN
    group_carrier(FST(cohcarrier_h1 M H (V:B group,e:R->B->B)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `r:R ring` COHCARRIER_DIAMOND_RAW_IN_H1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_diamond M H u (cohcarrier_diamond_raw M H t (f:int^2^2->B)) =
    cohcarrier_diamond_raw M H s (cohcarrier_diamond_raw M H t f)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ISPEC `r:R ring` COHCARRIER_DIAMOND_EQ_RAW) THEN
    MAP_EVERY EXISTS_TAC [`V:B group`; `e:R->B->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM COHCARRIER_DIAMOND_RAW_MUL] THEN
  MATCH_MP_TAC(ISPEC `r:R ring` COHCARRIER_DIAMOND_EQ_RAW) THEN
  MAP_EVERY EXISTS_TAC [`V:B group`; `e:R->B->B`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `M:num` COHCARRIER_GAMMA0_UNITS) THEN
  SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
           CONGRUENCE_SUBGROUP_0; CONJUNCT2 SUBGROUP_GENERATED] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPEC `M:num` CONGRUENCE_SUBGROUP_0) THEN
    REWRITE_TAC[subgroup_of] THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[UNIT_GROUP] THEN MATCH_MP_TAC RING_MUL_SYM THEN
    UNDISCH_TAC `u IN group_carrier(unit_group(integer_mod_ring M))` THEN
    UNDISCH_TAC `v IN group_carrier(unit_group(integer_mod_ring M))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; ring_unit] THEN MESON_TAC[]]);;

let COHCARRIER_DIAMOND_OF_MEM = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B) u f.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\ u IN H /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_diamond M H u f = f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `u IN group_carrier(unit_group(integer_mod_ring M))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `u:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS `cohcarrier_diamond_raw M H s (f:int^2^2->B)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `r:R ring` COHCARRIER_DIAMOND_EQ_RAW) THEN
    MAP_EVERY EXISTS_TAC [`V:B group`; `e:R->B->B`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPEC `r:R ring` COHCARRIER_DIAMOND_RAW_TRIVIAL) THEN
    MAP_EVERY EXISTS_TAC [`V:B group`; `e:R->B->B`] THEN
    ASM_REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM]]);;

let COHCARRIER_DIAMOND_ONE = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B) f.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_diamond M H (ring_1(integer_mod_ring M)) f = f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `r:R ring` COHCARRIER_DIAMOND_OF_MEM) THEN
  MAP_EVERY EXISTS_TAC [`V:B group`; `e:R->B->B`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN REWRITE_TAC[UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Endomorphisms commuting with Hecke data (any data). A module endomorphism *)
(* d of V that commutes with every op g commutes with every element of their *)
(* bicommutant, so with cohcarrier_heckedata_op_alg_hom r (V,e) gens op p    *)
(* for p in the free algebra (COHCARRIER_HECKEDATA_OP_ALG_HOM_COMM), and so  *)
(* it is linear over the free algebra                                        *)
(* (COHCARRIER_HECKEDATA_MODULE_HOMOMORPHISM_COMM). Its localization         *)
(* (module_localization_map) is an endomorphism of ML with d(v/a) = (d v)/a  *)
(* and d(cohcarrier_heckedata_to_ml v) = cohcarrier_heckedata_to_ml(d v)     *)
(* (COHCARRIER_HECKEDATA_LOCALIZATION_MAP, with                              *)
(* COHCARRIER_HECKEDATA_LOCALIZATION_MAP_LOCALEQUIV); the localization of d1 *)
(* d2 is that of d1 after that of d2                                         *)
(* (COHCARRIER_HECKEDATA_LOCALIZATION_MAP_COMPOSE), and that of the identity *)
(* is the identity (COHCARRIER_HECKEDATA_LOCALIZATION_MAP_ID).               *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKEDATA_MODULE_FST = prove
 (`!r (V:B group) (e:A->B->B) (gens:G->bool) op.
        FST(cohcarrier_heckedata_module r (V,e) gens op) = V`,
  REWRITE_TAC[cohcarrier_heckedata_module]);;
