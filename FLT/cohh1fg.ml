(* ========================================================================= *)
(* Finitely generated H1. Over a noetherian ring O, for V a finitely         *)
(* generated O-module and M nonzero, H1 = cohcarrier_h1 M H (V,e) is         *)
(* finitely generated: restriction to a finite generating set u of           *)
(* Gamma_H(M) is an injective O-linear map from H1 into the product of       *)
(* copies of V over u, which is noetherian. The file needs                   *)
(* FLT/gammahfg.ml.                                                          *)
(*                                                                           *)
(*   COHCARRIER_H1_EVALUATION and COHCARRIER_H1_FINITELY_GENERATED: the      *)
(*   two theorems.                                                           *)
(* ========================================================================= *)

needs "FLT/gammahfg.ml";;

(* ------------------------------------------------------------------------- *)
(* Finitely generated H1. Evaluation at g in Gamma_H(M) is O-linear from H1  *)
(* to V, the operations of H1 being pointwise on Gamma_H(M)                  *)
(* (COHCARRIER_H1_EVALUATION). For a finite set u generating Gamma_H(M),     *)
(* the map f |-> RESTRICTION u f into the product module of copies of V      *)
(* over u is O-linear (MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) and          *)
(* injective, as homomorphisms agreeing on generators agree                  *)
(* (GROUP_HOMOMORPHISMS_EQ_ON_GENERATORS) and the elements of H1 are         *)
(* extensional on Gamma_H(M). The product is noetherian                      *)
(* (NOETHERIAN_PRODUCT_MODULE), hence so is H1                               *)
(* (NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE), and over a noetherian ring      *)
(* noetherian modules are the finitely generated ones                        *)
(* (COHCARRIER_H1_FINITELY_GENERATED).                                       *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_H1_EVALUATION = prove
 (`!(l:R ring) M (H:int->bool) (V:B group) e g.
        H subgroup_of unit_group(integer_mod_ring M) /\ module l (V,e) /\
        g IN cohcarrier_gamma_h M H
        ==> module_homomorphism l (cohcarrier_h1 M H (V,e),(V,e))
              (\f:int^2^2->B. f g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:R ring`; `M:num`; `H:int->bool`;
                 `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h M (H:int->bool))) =
    cohcarrier_gamma_h M H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC COHCARRIER_GAMMA_H_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; FST; SND] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[cohcarrier_h1; product_module; CONJUNCT2 SUBGROUP_GENERATED;
              PRODUCT_GROUP; FST; SND; RESTRICTION] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `f:int^2^2->B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET;
    FORALL_IN_IMAGE] o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
  ASM_SIMP_TAC[]);;

let COHCARRIER_H1_FINITELY_GENERATED = prove
 (`!(l:R ring) M (H:int->bool) (V:B group) e.
        noetherian_ring l /\ ~(M = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\ module l (V,e) /\
        finitely_generated_module l (V,e)
        ==> finitely_generated_module l (cohcarrier_h1 M H (V,e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`]
    COHCARRIER_GAMMA_H_FINITELY_GENERATED) THEN
  ASM_REWRITE_TAC[finitely_generated_group] THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h M (H:int->bool))) =
    cohcarrier_gamma_h M H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC COHCARRIER_GAMMA_H_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `u = cohcarrier_gamma_h M (H:int->bool) INTER u0` THEN
  SUBGOAL_THEN `FINITE(u:int^2^2->bool) /\ u SUBSET cohcarrier_gamma_h M H`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[FINITE_INTER; INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `module (l:R ring) (cohcarrier_h1 M H (V:B group,e:R->B->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:R ring`; `cohcarrier_h1 M H (V:B group,e:R->B->B)`]
    NOETHERIAN_MODULE_EQ_FINITELY_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(ISPECL
   [`l:R ring`; `cohcarrier_h1 M H (V:B group,e:R->B->B)`;
    `product_module u (\g:int^2^2. (V:B group,e:R->B->B))`]
   NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE) THEN
  EXISTS_TAC `\f:int^2^2->B. RESTRICTION u (\g. f g)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE THEN
      X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC COHCARRIER_H1_EVALUATION THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `(u:int^2^2->bool) SUBSET cohcarrier_gamma_h M H`)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:R ring`; `M:num`; `H:int->bool`;
                   `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[FST] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_EXTENSIONAL] THEN
    MAP_EVERY X_GEN_TAC [`f:int^2^2->B`; `f':int^2^2->B`] THEN
    STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:int^2^2` THEN
    ASM_CASES_TAC `(x:int^2^2) IN cohcarrier_gamma_h M H` THENL
     [ALL_TAC; ASM_SMT_TAC[]] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h M (H:int->bool))`;
      `V:B group`; `u:int^2^2->bool`; `f:int^2^2->B`; `f':int^2^2->B`]
     GROUP_HOMOMORPHISMS_EQ_ON_GENERATORS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `y:int^2^2` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `y:int^2^2` o check (fun th ->
        is_eq(concl th) && is_comb(lhs(concl th)) &&
        can (find_term ((=) `u:int^2^2->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[RESTRICTION];
      DISCH_THEN MATCH_MP_TAC] THEN
    SUBGOAL_THEN
     `subgroup_generated
        (subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma_h M (H:int->bool))) u =
      subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma_h M H)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma_h M (H:int->bool))`;
        `u0:int^2^2->bool`] SUBGROUP_GENERATED_RESTRICT) THEN
      REWRITE_TAC[ASSUME
       `group_carrier(subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h M (H:int->bool))) =
        cohcarrier_gamma_h M H`] THEN
      EXPAND_TAC "u" THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC NOETHERIAN_PRODUCT_MODULE THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* Over a field l, the l-module of homomorphisms from Gamma0(N) (that is,    *)
(* Gamma_H(N) with H all units mod N) to l is finitely generated.            *)
(* ------------------------------------------------------------------------- *)

let PERIOD_MODULE_FINITE_ADD_MONOID_HOM_GAMMA0_COMPLEX = prove
 (`!(l:A ring) N.
        field l /\ ~(N = 0)
        ==> finitely_generated_module l
             (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
                (ring_module l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `N:num`;
                 `group_carrier(unit_group(integer_mod_ring N))`;
                 `FST(ring_module(l:A ring))`; `SND(ring_module(l:A ring))`]
         COHCARRIER_H1_FINITELY_GENERATED) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FIELD_IMP_NOETHERIAN_RING; MODULE_RING_MODULE;
               FINITELY_GENERATED_RING_MODULE; CARRIER_SUBGROUP_OF]);;
