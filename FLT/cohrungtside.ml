(* ========================================================================= *)
(* T-side adapter at p: perfect pairings on a submodule (fixed parts of      *)
(* self-adjoint idempotents), the Gamma_0 levels of the cohomology carrier   *)
(* (full unit group H), and the ordinary point form.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

needs "FLT/heckefull.ml";;
needs "FLT/rungalg.ml";;
needs "FLT/cohdescent.ml";;
needs "FLT/cohihara.ml";;
needs "FLT/iharatopnil.ml";;
needs "FLT/iharacornermap.ml";;
needs "FLT/iharacornerpow.ml";;
needs "FLT/iharasplit.ml";;
needs "FLT/iharacornerring.ml";;
needs "FLT/cohh1free.ml";;
needs "FLT/datumord.ml";;
needs "FLT/cohcarrier_base.ml";;

let MODULE_HOMOMORPHISM_SUBGROUP_GENERATED_RING_MODULE = prove
 (`!(l:R ring) (G:M group) (so:R->M->M) (s1:M->bool) (f:M->R).
     s1 subgroup_of G
     ==> (module_homomorphism l ((subgroup_generated G s1,so),ring_module l) f
          <=> (!x. x IN s1 ==> f x IN ring_carrier l) /\
              f (group_id G) = ring_0 l /\
              (!x. x IN s1 ==> f (group_inv G x) = ring_neg l (f x)) /\
              (!x y. x IN s1 /\ y IN s1
                     ==> f (group_mul G x y) = ring_add l (f x) (f y)) /\
              (!a x. a IN ring_carrier l /\ x IN s1
                     ==> f (so a x) = ring_mul l a (f x)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[module_homomorphism; group_homomorphism; ring_module;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET; FORALL_IN_IMAGE;
               CONJUNCT2 SUBGROUP_GENERATED; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[CONJ_ACI]);;

let MODULE_HOMOMORPHISM_SUBGROUP_GENERATED_RING_MODULE_MONO = prove
 (`!(l:R ring) (G:M group) (so:R->M->M) (s1:M->bool) (s2:M->bool) (f:M->R).
     s1 subgroup_of G /\ s2 subgroup_of G /\ s2 SUBSET s1 /\
     module_homomorphism l ((subgroup_generated G s1,so),ring_module l) f
     ==> module_homomorphism l ((subgroup_generated G s2,so),ring_module l) f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[SUBSET]) MP_TAC))) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SUBGROUP_GENERATED_RING_MODULE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[]);;

let MODULE_ENDOMORPHISM_SUBGROUP_GENERATED_CLAUSES = prove
 (`!(l:R ring) (G:M group) (so:R->M->M) (s1:M->bool) (f:M->M).
     s1 subgroup_of G /\
     module_homomorphism l
       ((subgroup_generated G s1,so),(subgroup_generated G s1,so)) f
     ==> (!x. x IN s1 ==> f x IN s1) /\ f (group_id G) = group_id G /\
         (!x. x IN s1 ==> f (group_inv G x) = group_inv G (f x)) /\
         (!x y. x IN s1 /\ y IN s1
                ==> f (group_mul G x y) = group_mul G (f x) (f y)) /\
         (!a x. a IN ring_carrier l /\ x IN s1 ==> f (so a x) = so a (f x))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[module_homomorphism; group_homomorphism; SUBSET;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP; FORALL_IN_IMAGE;
               CONJUNCT2 SUBGROUP_GENERATED]);;

let MODULE_PAIRING_FIRST_SLOT_IDEMPOTENT_CORNER = prove
 (`!(l:R ring) (G:M group) (so:R->M->M) (W0:M->bool) (S0:M->bool)
    (bp:M->M->R) (ep:M->M).
        module l (G,so) /\ submodule l (G,so) W0 /\
        module_homomorphism l
          ((subgroup_generated G W0,so),(subgroup_generated G W0,so)) ep /\
        (!x. x IN W0 ==> ep (ep x) = ep x) /\
        (!x y. x IN W0 /\ y IN W0 ==> bp (ep x) y = bp x (ep y)) /\
        (!x. x IN S0 <=> x IN W0 /\ ep x = x) /\
        (!x. x IN W0
             ==> module_homomorphism l
                   ((subgroup_generated G W0,so),ring_module l) (bp x)) /\
        (!y. y IN W0
             ==> module_homomorphism l
                   ((subgroup_generated G W0,so),ring_module l)
                   (\x. bp x y)) /\
        (!x x'. x IN W0 /\ x' IN W0 /\ (!y. y IN W0 ==> bp x y = bp x' y)
                ==> x = x') /\
        (!f. module_homomorphism l
               ((subgroup_generated G W0,so),ring_module l) f
             ==> ?x. x IN W0 /\ !y. y IN W0 ==> f y = bp x y)
        ==> submodule l (G,so) S0 /\
            (!x. x IN S0
                 ==> module_homomorphism l
                       ((subgroup_generated G S0,so),ring_module l) (bp x)) /\
            (!y. y IN S0
                 ==> module_homomorphism l
                       ((subgroup_generated G S0,so),ring_module l)
                       (\x. bp x y)) /\
            (!x x'. x IN S0 /\ x' IN S0 /\
                    (!y. y IN S0 ==> bp x y = bp x' y)
                    ==> x = x') /\
            (!f. module_homomorphism l
                   ((subgroup_generated G S0,so),ring_module l) f
                 ==> ?x. x IN S0 /\ !y. y IN S0 ==> f y = bp x y)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 8 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP
    MODULE_ENDOMORPHISM_SUBGROUP_GENERATED_CLAUSES
    (CONJ (ASSUME `W0 subgroup_of (G:M group)`) th))) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
              MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier l /\ x IN W0 ==> (so:R->M->M) a x IN W0`
  ASSUME_TAC THENL [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
  SUBGOAL_THEN `submodule (l:R ring) (G:M group,so) S0` ASSUME_TAC THENL
   [REWRITE_TAC[submodule; subgroup_of] THEN
    ASM_SIMP_TAC[SUBSET; IN_SUBGROUP_ID; IN_SUBGROUP_INV; IN_SUBGROUP_MUL];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `(!x:M. x IN S0 ==> x IN W0) /\ (!x:M. x IN S0 ==> ep x = x) /\
    (!x:M. x IN W0 ==> ep x IN S0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  UNDISCH_THEN `!x:M. x IN S0 <=> x IN W0 /\ (ep:M->M) x = x` (K ALL_TAC) THEN
  MATCH_MP_TAC(TAUT `(c1 /\ c2 /\ c3) /\ (a ==> c4 /\ c5)
                     ==> (a ==> c1 /\ c2 /\ c3 /\ c4 /\ c5)`) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `z:M` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SUBGROUP_GENERATED_RING_MODULE_MONO THEN
      EXISTS_TAC `W0:M->bool` THEN
    ASM_SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> CONJ_TAC THENL
    [MP_TAC(CONJUNCT1 th); MP_TAC(CONJUNCT2 th)]) THENL
   [DISCH_THEN(fun sep -> MAP_EVERY X_GEN_TAC [`x:M`; `x':M`] THEN
      STRIP_TAC THEN MATCH_MP_TAC sep) THEN
    REPEAT CONJ_TAC THENL [ASM_SMT_TAC[]; ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `w:M` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(ep:M->M) w IN S0` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z v:M. z IN S0 /\ v IN W0 ==> (bp:M->M->R) z v = bp z (ep v)`
    (fun th -> MP_TAC(ISPECL [`x:M`; `w:M`] th) THEN
               MP_TAC(ISPECL [`x':M`; `w:M`] th)) THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(bp:M->M->R) z v = bp (ep z) v` SUBST1_TAC THENL
       [AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[]; ASM_SMT_TAC[]];
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN(fun onto -> X_GEN_TAC `f:M->R` THEN DISCH_TAC THEN
      MP_TAC(SPEC `\w:M. (f:M->R) (ep w)` onto)) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC
       `module_homomorphism l ((subgroup_generated G S0,so),ring_module l)
                            (f:M->R)` THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SUBGROUP_GENERATED_RING_MODULE] THEN
        STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:M` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(ep:M->M) x0` THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]
      THEN
    X_GEN_TAC `y:M` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(ep:M->M) y = y /\ y IN W0` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:M`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

let COHCARRIER_PRE_H_FULL_UNIT_GROUP = prove
 (`!(N:num) (p:num).
        cohcarrier_pre_h N p (group_carrier(unit_group(integer_mod_ring N))) =
        group_carrier(unit_group(integer_mod_ring (N * p)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cohcarrier_pre_h; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `u:int` THEN ASM_CASES_TAC `(N:num) = 0` THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; INT_REM_0] THEN
  EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(N:num) * (p:num)`; `N:num`]
    COHCARRIER_UNIT_GROUP_REDUCTION) THEN
  ASM_REWRITE_TAC[NUMBER_RULE `!(N:num) (p:num). N divides N * p`] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;
