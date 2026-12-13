(* ========================================================================= *)
(* The action of a ring on the Tate module of a module, and its p-power      *)
(* torsion.                                                                  *)
(*                                                                           *)
(* Let (G,e) be a module over a ring r (of the type of hecke_alg, the type   *)
(* at which tate_hecke_rep is defined), p a number, t an element of r.       *)
(*                                                                           *)
(*  - tate_hecke_rep e t, the componentwise action of t, carries the Tate    *)
(*    module of G at p into itself (TATE_HECKE_REP_IN_TATE_MODULE).          *)
(*  - If every element of G has a p-th root and t acts as zero on the Tate   *)
(*    module, then t kills every element of G that is killed by a power of   *)
(*    p (TATE_HECKE_REP_ZERO_KILLS_TORSION): such an element is a component  *)
(*    of an element of the Tate module (TATE_MODULE_LIFT). This is the       *)
(*    converse, on the torsion, of: an element that kills G acts as zero on  *)
(*    the Tate module.                                                       *)
(*  - General lemmas: an element of a group                                  *)
(*    that is killed by a power of a prime p and by a number m other than    *)
(*    zero is killed by p^m; the same for an integer c other than zero,      *)
(*    with the exponent |c| (GROUP_POW_PRIME_POWER_OF_POW_EQ_ID,             *)
(*    GROUP_POW_PRIME_POWER_OF_ZPOW_EQ_ID): its order is a power p^i that    *)
(*    divides m, and i < 2^i <= p^i <= m.                                    *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs; the    *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

let mg_tate_hecke_torsion_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_jzero_tatehecke.ml";;

let mg_tate_hecke_torsion_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Elements of p-power order that are killed by a nonzero number.            *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_PRIME_POWER_OF_POW_EQ_ID = prove
 (`!G (y:A) p j m.
        prime p /\ y IN group_carrier G /\
        group_pow G y (p EXP j) = group_id G /\
        ~(m = 0) /\ group_pow G y m = group_id G
        ==> group_pow G y (p EXP m) = group_id G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[GROUP_POW_EQ_ID; DIVIDES_PRIMEPOW] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `group_element_order G (y:A) divides m` THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN TRANS_TAC LE_TRANS `p EXP i` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS `2 EXP i` THEN
  SIMP_TAC[LT_IMP_LE; LT_POW2_REFL] THEN
  MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_SIMP_TAC[PRIME_GE_2]);;

let GROUP_POW_PRIME_POWER_OF_ZPOW_EQ_ID = prove
 (`!G (y:A) p j (c:int).
        prime p /\ y IN group_carrier G /\
        group_pow G y (p EXP j) = group_id G /\
        ~(c = &0) /\ group_zpow G y c = group_id G
        ==> group_pow G y (p EXP (num_of_int(abs c))) = group_id G`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_POW_PRIME_POWER_OF_POW_EQ_ID THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&(num_of_int(abs c)):int = abs c` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN REWRITE_TAC[INT_ABS_POS];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `&(num_of_int(abs c)):int = abs c` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(c:int = &0)` THEN
    INT_ARITH_TAC;
    ASM_SIMP_TAC[GSYM GROUP_NPOW; GROUP_ZPOW_ABS_EQ_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The componentwise action of an element of the ring carries the Tate       *)
(* module into itself.                                                       *)
(* ------------------------------------------------------------------------- *)

let TATE_HECKE_REP_IN_TATE_MODULE = prove
 (`!(r:((num->num)->int)ring) (G:A group) e p t x.
        module r (G,e) /\ t IN ring_carrier r /\
        x IN group_carrier(tate_module G p)
        ==> tate_hecke_rep e t x IN group_carrier(tate_module G p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  ASM_SIMP_TAC[IN_TATE_MODULE; tate_hecke_rep] THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  FIRST_X_ASSUM(ASSUME_TAC o CONJUNCT1 o SPEC `SUC n`) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th;
                 GSYM(MATCH_MP MODULE_SMUL_POW th);
                 MATCH_MP MODULE_SMUL_ID th]));;

(* ------------------------------------------------------------------------- *)
(* If every element of G has a p-th root and t acts as zero on the Tate      *)
(* module of G at p, then t kills the elements of G killed by a power of p.  *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_tate_hecke_torsion_saved_interface;;
type_invention_error := mg_tate_hecke_torsion_saved_tie;;
