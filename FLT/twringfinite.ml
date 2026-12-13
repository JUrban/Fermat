(* ========================================================================= *)
(* The TW Hecke ring is finite. When ML is finitely generated over a         *)
(* Noetherian O, the TW Hecke ring is a finite O-algebra and a Noetherian    *)
(* ring, and ML is a faithful finitely generated module over it. The file    *)
(* needs FLT/twheckering.ml and Algebra/completion.ml.                       *)
(*                                                                           *)
(*   FINITE_ALGEBRA_MODULE_BICOMMUTANT_SUBRING: subrings of the              *)
(*   bicommutant are finite algebras.                                        *)
(*                                                                           *)
(*   TWLEVEL_HECKE_RING_FINITE: the TW Hecke ring is finite and              *)
(*   Noetherian.                                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 5 theorems of this file are kept.    *)

needs "FLT/twdiamond.ml";;
needs "Algebra/completion.ml";;

(* ------------------------------------------------------------------------- *)
(* Finiteness of rings of endomorphisms. Let M be a finitely generated       *)
(* module over a Noetherian ring r, and hs a commuting family of             *)
(* endomorphisms. Every subring T of the bicommutant of hs that contains the *)
(* scalars of r is then a finite r-algebra                                   *)
(* (FINITE_ALGEBRA_MODULE_BICOMMUTANT_SUBRING). The proof: restriction to a  *)
(* finite generating set b is an injective r-linear map from T to the        *)
(* product of copies of M indexed by b (MODULE_HOMOMORPHISM_EQ_ON_SPAN), and *)
(* that product is a Noetherian module (NOETHERIAN_PRODUCT_MODULE and        *)
(* NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE). M is a module over T, with f     *)
(* acting as itself (MODULE_BICOMMUTANT_SUBRING_MODULE). It is generated     *)
(* over T by b (FINITELY_GENERATED_MODULE_BICOMMUTANT_SUBRING), and it is    *)
(* faithful: an element acting as 0 is 0                                     *)
(* (MODULE_BICOMMUTANT_SUBRING_FAITHFUL).                                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_ALGEBRA_MODULE_BICOMMUTANT_SUBRING = prove
 (`!r (G:B group) (e:A->B->B) hs t.
        noetherian_ring r /\ module r (G,e) /\
        finitely_generated_module r (G,e) /\
        (!h. h IN hs ==> module_homomorphism r ((G,e),(G,e)) h) /\
        (!h h' x. h IN hs /\ h' IN hs /\ x IN group_carrier G
                  ==> h(h' x) = h'(h x)) /\
        (!a. a IN ring_carrier r
             ==> RESTRICTION (group_carrier G) (e a) IN
                 ring_carrier(subring_generated
                               (module_bicommutant_family r (G,e) hs) t))
        ==> finite_algebra
             (r,subring_generated (module_bicommutant_family r (G,e) hs) t)
             (\a. RESTRICTION (group_carrier G) (e a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `hs:(B->B)->bool`]
    MODULE_BICOMMUTANT_FAMILY_SCALAR) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `hs:(B->B)->bool`]
    MODULE_BICOMMUTANT_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (r,subring_generated (module_bicommutant_family r (G,e) hs) t)
     (\a. RESTRICTION (group_carrier G) ((e:A->B->B) a))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN; SUBSET;
                    FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier
              (subring_generated (module_bicommutant_family r (G,e) hs) t)
        ==> EXTENSIONAL (group_carrier G) (f:B->B) /\
            module_homomorphism r ((G,e:A->B->B),(G,e)) f`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:B->B) IN ring_carrier (module_bicommutant_family r (G,e:A->B->B) hs)`
    MP_TAC THENL
     [ASM_SMT_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[finite_algebra] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [finitely_generated_module] o
    check (fun th -> concl th = `finitely_generated_module r
      (G:B group,e:A->B->B)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NOETHERIAN_IMP_FINITELY_GENERATED_MODULE THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `algebra_module
      (r,subring_generated (module_bicommutant_family r (G,e) hs) t)
      (\a. RESTRICTION (group_carrier G) ((e:A->B->B) a))`;
    `product_module (b:B->bool) (\i:B. (G,(e:A->B->B)))`;
    `\f:B->B. RESTRICTION (b:B->bool) f`]
   NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_PRODUCT_MODULE] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC NOETHERIAN_PRODUCT_MODULE THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED]] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[algebra_module; product_module; RING_ADDITIVE_GROUP; FST; SND;
              PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; CONJUNCT2
                SUBRING_GENERATED] THEN
  ASM_REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  SUBGOAL_THEN `!x:B. x IN b ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN X_GEN_TAC `i:B` THEN
    DISCH_TAC THEN REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:B->B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM o
      CONJUNCT2) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `i:B` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `f:B->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `i:B` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:B->B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM o
      CONJUNCT2) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `g:B->B` th) THEN
                            MP_TAC(SPEC `f:B->B` th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(G:B group)` THEN
    CONJ_TAC THENL [REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `module_span r (G:B group,e:A->B->B) b =
        group_carrier G`)) THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_ON_SPAN THEN
    MAP_EVERY EXISTS_TAC [`G:B group`; `e:A->B->B`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B` o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[RESTRICTION]]);;

let MODULE_BICOMMUTANT_SUBRING_MODULE = prove
 (`!r (G:B group) (e:A->B->B) hs t.
        module r (G,e) /\
        (!h. h IN hs ==> module_homomorphism r ((G,e),(G,e)) h) /\
        (!h h' x. h IN hs /\ h' IN hs /\ x IN group_carrier G
                  ==> h(h' x) = h'(h x))
        ==> module (subring_generated (module_bicommutant_family r (G,e) hs) t)
                   (G,I)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[ETA_AX] (BETA_RULE (ISPECL
   [`subring_generated (module_bicommutant_family (r:A ring) (G,e:A->B->B) hs)
     (t:(B->B)->bool)`;
    `module_bicommutant_family r (G:B group,e:A->B->B) hs`;
    `\x:B->B. x`; `G:B group`; `I:(B->B)->B->B`]
   MODULE_RESTRICT_SCALARS))) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN
  MATCH_MP_TAC MODULE_BICOMMUTANT_FAMILY_MODULE THEN ASM_REWRITE_TAC[]);;

let MODULE_BICOMMUTANT_SUBRING_FAITHFUL = prove
 (`!r (G:B group) (e:A->B->B) hs t f.
        module r (G,e) /\
        (!h. h IN hs ==> module_homomorphism r ((G,e),(G,e)) h) /\
        (!h h' x. h IN hs /\ h' IN hs /\ x IN group_carrier G
                  ==> h(h' x) = h'(h x)) /\
        f IN ring_carrier(subring_generated
                           (module_bicommutant_family r (G,e) hs) t) /\
        (!x. x IN group_carrier G ==> f x = group_id G)
        ==> f = ring_0(subring_generated
                        (module_bicommutant_family r (G,e) hs) t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `hs:(B->B)->bool`]
    MODULE_BICOMMUTANT_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  SUBGOAL_THEN
   `(f:B->B) IN ring_carrier (module_bicommutant_family r (G,e:A->B->B) hs)`
  MP_TAC THENL
   [ASM_SMT_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier(G:B group)` THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  CONJ_TAC THENL [REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION]);;
