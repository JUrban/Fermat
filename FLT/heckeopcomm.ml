(* ========================================================================= *)
(* Commuting Hecke operators: all operators of the Hecke data on H1 commute, *)
(* and T_l commutes with a change of coefficients, with the commutation      *)
(* hypotheses of FLT/heckeinst.ml (cohcarrier_ml_at and                      *)
(* cohcarrier_ml_sub_at) and of the Taylor-Wiles level (twlevel_op_comm and  *)
(* twlevel_dia_comm) discharged. The file needs FLT/heckediacomm.ml,         *)
(* FLT/heckeinst.ml and FLT/twdiamond.ml.                                    *)
(*                                                                           *)
(*   COHCARRIER_OP_FAMILY_COMM, MODULE_COHCARRIER_ML_SUB_AT_GENS and         *)
(*   MODULE_COHCARRIER_ML_AT_GENS: the operator family.                      *)
(*                                                                           *)
(*   TWLEVEL_OP_COMM_OF_PRIME and TWLEVEL_DIA_COMM_OF_PRIME: the             *)
(*   Taylor-Wiles level.                                                     *)
(*                                                                           *)
(*   COHCARRIER_HECKE_T_COMP_COEFF: change of coefficients.                  *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 6 theorems of this file are kept.    *)

needs "FLT/heckediacomm.ml";;
needs "FLT/heckeinst.ml";;
needs "FLT/twdiamond.ml";;

(* ------------------------------------------------------------------------- *)
(* The operator family (COHCARRIER_OP_FAMILY_COMM): for M nonzero any two    *)
(* members of cohcarrier_op_family M H (V,e) indexed by cohcarrier_gens M S  *)
(* commute on                                                                *)
(* H1. The generators are T_l for primes l and the diamond operators of      *)
(* units d of Z/M: T_l and T_l' commute (COHCARRIER_HECKE_T_COMM_OF_PRIME, l *)
(* and l' distinct primes being coprime), T_l commutes with the diamonds     *)
(* (COHCARRIER_HECKE_T_DIAMOND_COMM) and the diamonds commute                *)
(* (COHCARRIER_DIAMOND_COMM). So no commutation hypothesis is needed:        *)
(* MODULE_COHCARRIER_ML_SUB_AT_GENS and MODULE_COHCARRIER_ML_AT_GENS are     *)
(* MODULE_COHCARRIER_ML_SUB_AT and MODULE_COHCARRIER_ML_AT without it.       *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_OP_FAMILY_COMM = prove
 (`!r M (H:int->bool) S (V:B group) (e:R->B->B) g g' f.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\
        g IN cohcarrier_gens M S /\ g' IN cohcarrier_gens M S /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_op_family M H (V,e) g
              (cohcarrier_op_family M H (V,e) g' f) =
            cohcarrier_op_family M H (V,e) g'
              (cohcarrier_op_family M H (V,e) g f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
      (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `(!l l'. prime l /\ prime l'
            ==> cohcarrier_hecke_t M H l (V,e)
                  (cohcarrier_hecke_t M H l' (V,e) f) =
                cohcarrier_hecke_t M H l' (V,e)
                  (cohcarrier_hecke_t M H l (V:B group,e:R->B->B) f)) /\
    (!l d. prime l /\ d IN group_carrier(unit_group(integer_mod_ring M))
           ==> cohcarrier_hecke_t M H l (V,e) (cohcarrier_diamond M H d f) =
               cohcarrier_diamond M H d
                 (cohcarrier_hecke_t M H l (V:B group,e:R->B->B) f)) /\
    (!d d'. d IN group_carrier(unit_group(integer_mod_ring M)) /\
            d' IN group_carrier(unit_group(integer_mod_ring M))
            ==> cohcarrier_diamond M H d (cohcarrier_diamond M H d' f) =
                cohcarrier_diamond M H d'
                  (cohcarrier_diamond M H d (f:int^2^2->B)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [ASM_CASES_TAC `l:num = l'` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC COHCARRIER_HECKE_T_COMM_OF_PRIME THEN
      EXISTS_TAC `r:R ring` THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ; DISTINCT_PRIME_COPRIME];
      MATCH_MP_TAC COHCARRIER_HECKE_T_DIAMOND_COMM THEN
      EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC COHCARRIER_DIAMOND_COMM THEN
      MAP_EVERY EXISTS_TAC [`r:R ring`; `V:B group`; `e:R->B->B`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
  FIRST [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
         ASM_REWRITE_TAC[]]);;

let MODULE_COHCARRIER_ML_AT_GENS = prove
 (`!r M (H:int->bool) S (k:K ring) (alg:R->K) thetabar.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!g. g IN cohcarrier_gens M S ==> thetabar g IN ring_carrier k)
        ==> module (ring_localization (poly_ring r (cohcarrier_gens M S))
                     (ring_carrier(poly_ring r (cohcarrier_gens M S)) DIFF
                      cohcarrier_heckedata_mtheta r (cohcarrier_gens M S)
                        k alg thetabar))
                   (cohcarrier_ml_at r M H S k alg thetabar)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_COHCARRIER_ML_AT THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ring_module] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COHCARRIER_OP_FAMILY_COMM THEN
  MAP_EVERY EXISTS_TAC [`r:R ring`; `S:num->bool`] THEN
  ASM_SIMP_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* Change of coefficients (COHCARRIER_HECKE_T_COMP_COEFF): for l nonzero, a  *)
(* group homomorphism g between abelian groups FST A and FST A' and f        *)
(* mapping Gamma_H(M) into FST A, T_l (g o f) = g o T_l f on Gamma_H(M). For *)
(* phi in H1 M H A the composite with g is RESTRICTION (cohcarrier_gamma_h M *)
(* H) (g o f), as elements of H1 are extensional on Gamma_H(M), and A, A'    *)
(* carry any scalar actions (T_l uses only FST A). The sum over the cosets   *)
(* is finite (COHCARRIER_HECKE_T_COSETS), and g commutes with finite sums    *)
(* (GROUP_SUM_HOMOMORPHIC_IMAGE).                                            *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKE_T_COMP_COEFF = prove
 (`!M (H:int->bool) l (A:B group#(R->B->B)) (A':C group#(S->C->C)) g f.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        abelian_group(FST A) /\ abelian_group(FST A') /\
        group_homomorphism (FST A,FST A') g /\
        (!y. y IN cohcarrier_gamma_h M H ==> f y IN group_carrier(FST A))
        ==> cohcarrier_hecke_t M H l A'
              (RESTRICTION (cohcarrier_gamma_h M H) (g o f)) =
            RESTRICTION (cohcarrier_gamma_h M H)
              (g o cohcarrier_hecke_t M H l A f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`]
    COHCARRIER_HECKE_T_COSETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(k:(int^2^2->bool)->bool) (c:(int^2^2->bool)->int^2^2).
        FINITE k /\ (!X. X IN k ==> c X IN cohcarrier_gamma_h M H)
        ==> group_sum (FST(A':C group#(S->C->C))) k
              (\X. if c X IN cohcarrier_gamma_h M H
                    then (g:B->C) (f (c X)) else ARB) =
            g(group_sum (FST(A:B group#(R->B->B))) k
                (\X. (f:int^2^2->B) (c X)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum (FST(A':C group#(S->C->C))) k
        ((g:B->C) o (\X. (f:int^2^2->B)
           ((c:(int^2^2->bool)->int^2^2) X)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[o_THM];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_HOMOMORPHIC_IMAGE THEN
      ASM_SIMP_TAC[FINITE_RESTRICT]];
    ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_hecke_t; FUN_EQ_THM; RESTRICTION; o_THM] THEN
  X_GEN_TAC `x:int^2^2` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;
