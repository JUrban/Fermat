(* ========================================================================= *)
(* Torsion-free H1 and free parts. Over a DVR O with uniformizer w, an       *)
(* O-module V on which w acts injectively is torsion-free; then so is H1 =   *)
(* cohcarrier_h1 M H (V,e), the homomorphisms from Gamma_H(M) to V; and      *)
(* every finitely generated O-submodule of H1 is free with a finite basis    *)
(* (PID_TORSION_FREE_FREE). Over a noetherian ring, submodules of finitely   *)
(* generated modules are finitely generated. The file needs                  *)
(* FLT/cohcarrier.ml, ANT/valuation_ring.ml and Library/pidmodules.ml.       *)
(*                                                                           *)
(*   DVR_MODULE_TORSION_OF_UNIFORMIZER_INJECTIVE and                         *)
(*   COHCARRIER_H1_TORSION: torsion.                                         *)
(*                                                                           *)
(*   FINITELY_GENERATED_SUBMODULE_OF_NOETHERIAN and                          *)
(*   COHCARRIER_H1_SUBMODULE_FREE: free submodules of H1.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

needs "FLT/cohcarrier.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/pidmodules.ml";;

(* ------------------------------------------------------------------------- *)
(* Torsion. Over a DVR with uniformizer w, a nonzero a divides a power w^n   *)
(* (DVR_DIVIDES_UNIFORMIZER_POW), so a x = 0 gives w^n x = 0 and, w being    *)
(* injective on V, x = 0 by induction on n                                   *)
(* (DVR_MODULE_TORSION_OF_UNIFORMIZER_INJECTIVE). For H1 the action is       *)
(* pointwise on Gamma_H(M) and the elements are extensional there, so a f =  *)
(* 0 with a nonzero gives f g = 0 for every g in Gamma_H(M), and f = 0       *)
(* (COHCARRIER_H1_TORSION).                                                  *)
(* ------------------------------------------------------------------------- *)

let DVR_MODULE_TORSION_OF_UNIFORMIZER_INJECTIVE = prove
 (`!(l:R ring) w (V:B group) e.
        DVR l /\ maximal_ideal l (ideal_generated l {w}) /\
        w IN ring_carrier l /\ module l (V,e) /\
        (!x y. x IN group_carrier V /\ y IN group_carrier V /\ e w x = e w y
               ==> x = y)
        ==> module_torsion l (V,e) = {group_id V}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_1 l:R = ring_0 l)` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_NONTRIVIAL THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> concl th = `DVR (l:R ring)`)) THEN
    SIMP_TAC[DVR; PID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier V /\ (e:R->B->B) (ring_pow l w n) x = group_id V
          ==> x = group_id V`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[ring_pow] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(MATCH_MP MODULE_1_SMUL (ASSUME
       `module (l:R ring) (V:B group,e)`)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN REWRITE_TAC[ring_pow] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && is_forall(snd(dest_forall(concl th))) &&
      can (find_term ((=) `w:R`)) (concl th))) THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL (ASSUME
      `module (l:R ring) (V:B group,e)`); RING_POW; GROUP_ID] THEN
    TRANS_TAC EQ_TRANS `(e:R->B->B) (ring_mul l w (ring_pow l w n)) x` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL (ASSUME
       `module (l:R ring) (V:B group,e)`)) THEN
      ASM_SIMP_TAC[RING_POW];
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID (ASSUME
       `module (l:R ring) (V:B group,e)`)) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:R` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`l:R ring`; `w:R`; `a:R`] DVR_DIVIDES_UNIFORMIZER_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `d:R`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(rhs(concl th)) &&
      can (find_term ((=) `ring_pow:R ring->R->num->R`)) (rhs(concl th)))) THEN
    TRANS_TAC EQ_TRANS `(e:R->B->B) (ring_mul l d a) x` THEN CONJ_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(e:R->B->B) d (e a x)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL (ASSUME
       `module (l:R ring) (V:B group,e)`)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID (ASSUME
       `module (l:R ring) (V:B group,e)`)) THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID] THEN
    EXISTS_TAC `ring_1 l:R` THEN ASM_REWRITE_TAC[RING_1] THEN
    MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID (ASSUME
     `module (l:R ring) (V:B group,e)`)) THEN
    REWRITE_TAC[RING_1]]);;

let COHCARRIER_H1_TORSION = prove
 (`!(l:R ring) M (H:int->bool) (V:B group) e.
        H subgroup_of unit_group(integer_mod_ring M) /\ module l (V,e) /\
        module_torsion l (V,e) = {group_id V}
        ==> module_torsion l (FST(cohcarrier_h1 M H (V,e)),
                              SND(cohcarrier_h1 M H (V,e))) =
            {group_id(FST(cohcarrier_h1 M H (V,e)))}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_torsion] THEN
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
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `f:int^2^2->B` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
      (X_CHOOSE_THEN `a:R` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_EXTENSIONAL] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `a:R`)) (concl th))) THEN
    REWRITE_TAC[COHCARRIER_H1_OPS] THEN REWRITE_TAC[FUN_EQ_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `g:int^2^2` THEN
    REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(f:int^2^2->B) g IN module_torsion (l:R ring) (V:B group,e:R->B->B)`
      MP_TAC THENL
       [REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN
        CONJ_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          EXISTS_TAC `a:R` THEN ASM_REWRITE_TAC[]];
        ASM_REWRITE_TAC[IN_SING]];
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `?a:R. a IN ring_carrier l /\ ~(a = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME
       `module_torsion l (V:B group,e:R->B->B) = {group_id V}`) THEN
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EXTENSION] THEN
      REWRITE_TAC[module_torsion; IN_ELIM_THM; IN_SING] THEN
      DISCH_THEN(MP_TAC o SPEC `group_id V:B`) THEN REWRITE_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GROUP_ID] THEN EXISTS_TAC `a:R` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID (ONCE_REWRITE_RULE[GSYM PAIR]
     (MATCH_MP MODULE_COHCARRIER_H1 (CONJ
       (ASSUME `(H:int->bool) subgroup_of unit_group(integer_mod_ring M)`)
       (ASSUME `module (l:R ring) (V:B group,e:R->B->B)`))))) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Free submodules of H1. A submodule of a finitely generated module over a  *)
(* noetherian ring is finitely generated, as a module in its own right       *)
(* (FINITELY_GENERATED_SUBMODULE_OF_NOETHERIAN). A finitely generated        *)
(* submodule C of H1 over the DVR O is torsion-free, its torsion lying in    *)
(* that of H1, so it has a finite basis by PID_TORSION_FREE_FREE             *)
(* (Library/pidmodules.ml) (COHCARRIER_H1_SUBMODULE_FREE). The               *)
(* torsion-freeness of V is read through the injectivity of w on V, the form *)
(* in which the rung at p assumes it.                                        *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_H1_SUBMODULE_FREE = prove
 (`!(l:R ring) w M (H:int->bool) (V:B group) e C.
        DVR l /\ maximal_ideal l (ideal_generated l {w}) /\
        w IN ring_carrier l /\
        H subgroup_of unit_group(integer_mod_ring M) /\ module l (V,e) /\
        (!x y. x IN group_carrier V /\ y IN group_carrier V /\ e w x = e w y
               ==> x = y) /\
        submodule l (cohcarrier_h1 M H (V,e)) C /\
        finitely_generated_module l
          (subgroup_generated (FST(cohcarrier_h1 M H (V,e))) C,
           SND(cohcarrier_h1 M H (V,e)))
        ==> ?b. FINITE b /\
                module_basis l
                  (subgroup_generated (FST(cohcarrier_h1 M H (V,e))) C,
                   SND(cohcarrier_h1 M H (V,e))) b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:R ring`; `w:R`; `V:B group`; `e:R->B->B`]
    DVR_MODULE_TORSION_OF_UNIFORMIZER_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`] COHCARRIER_H1_TORSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "tor" o REWRITE_RULE[module_torsion])] THEN
  ABBREV_TAC `G = FST(cohcarrier_h1 M H (V:B group,e:R->B->B))` THEN
  ABBREV_TAC `s = SND(cohcarrier_h1 M H (V:B group,e:R->B->B))` THEN
  SUBGOAL_THEN `module (l:R ring) (G:(int^2^2->B)group,s)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["G"; "s"] THEN REWRITE_TAC[PAIR] THEN
    MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule (l:R ring) (G:(int^2^2->B)group,s) C`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["G"; "s"] THEN REWRITE_TAC[PAIR] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(C:(int^2^2->B)->bool) subgroup_of G` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`l:R ring`; `G:(int^2^2->B)group`;
                         `s:R->(int^2^2->B)->(int^2^2->B)`]
      SUBMODULE_IMP_SUBGROUP) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC PID_TORSION_FREE_FREE THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> concl th = `DVR (l:R ring)`)) THEN
    SIMP_TAC[DVR];
    MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated (G:(int^2^2->B)group) C) = C`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "tor" MP_TAC THEN
  REWRITE_TAC[module_torsion; CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (BINOP_CONV o ONCE_DEPTH_CONV) [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
  DISCH_TAC THEN X_GEN_TAC `x:int^2^2->B` THEN EQ_TAC THENL
   [STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:int^2^2->B`) THEN
    MATCH_MP_TAC(TAUT `p ==> (p <=> q) ==> q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:(int^2^2->B)group`; `C:(int^2^2->B)->bool`]
        SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `a:R` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_id(G:(int^2^2->B)group)`) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:R` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[subgroup_of];
      EXISTS_TAC `a:R` THEN ASM_REWRITE_TAC[]]]);;
