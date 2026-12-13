(* ========================================================================= *)
(* Residual Deligne-Serre lifting of Hecke eigenvalues: a nebentypus cusp    *)
(* form h of level N whose q-coefficients lie in a subring R of C, with a    *)
(* residual character ph: R -> kf and residual Hecke eigenvalues alpha p     *)
(* (the congruence hT), has a nonzero nebentypus Hecke eigenform g of the    *)
(* same weight whose eigenvalues b p reduce to ph(alpha p) under an          *)
(* extension ph' of ph to a larger subring R'                                *)
(* (EXISTS_HECKE_EIGEN_REDUCTION_EQ_OF_QCOEFF_HECKE_CONGR).                  *)
(*                                                                           *)
(* Proof: the abstract lemma DS_RESIDUAL_EIGEN_LIFT (a finitely generated    *)
(* complex module with commuting operators and jointly faithful linear       *)
(* coordinates; residual character DS_RESIDUAL_CHARACTER, minimal primes and *)
(* common eigenvectors) is specialized to submodules of num->complex         *)
(* (SEQUENCE_SUBMODULE_RESIDUAL_EIGEN_LIFT) and then to the q-expansions of  *)
(* the nebentypus forms with the Hecke operators heckewcoeff (finite         *)
(* generation by the Sturm bound, GAMMA1_NEBENTYPUS_QCOEFF_FINITELY_         *)
(* GENERATED); weight 0 is empty (GAMMA1_NEBENTYPUS_WEIGHT_ZERO_QCOEFF).     *)
(* Every general step is a top-level theorem.                                *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complexes.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "100/dirichlet.ml";;
needs "Multivariate/complex_field.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/integer.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/primitive.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/minkowski_theory.ml";;
needs "Library/dickson.ml";;
needs "ANT/integral_primes.ml";;
needs "FLT/mf_structure.ml";;
needs "FLT/mf_group.ml";;
needs "FLT/mf_arith.ml";;
needs "FLT/mf_nebentypus.ml";;
needs "FLT/mf_heckechar.ml";;
needs "FLT/mf_newform_transport.ml";;
needs "FLT/ltcond.ml";;
needs "FLT/eigenchar.ml";;
needs "FLT/commoneigen.ml";;

let dsreseigen_saved_interface = !the_interface;;
prioritize_real();;
prioritize_num();;

let HOM_MODULE_COMMUTING_MONOID_EXISTS = prove
 (`!k (G:B group) (e:A->B->B) s.
        module k (G,e) /\
        s SUBSET group_carrier(FST(hom_module k ((G,e),(G,e)))) /\
        (!u v x. u IN s /\ v IN s /\ x IN group_carrier G ==> u(v x) = v(u x))
        ==> ?xs. s SUBSET xs /\
                 xs SUBSET group_carrier(FST(hom_module k ((G,e),(G,e)))) /\
                 RESTRICTION (group_carrier G) (\x. x) IN xs /\
                 (!u v. u IN xs /\ v IN xs
                        ==> RESTRICTION (group_carrier G) (u o v) IN xs) /\
                 (!u v x. u IN xs /\ v IN xs /\ x IN group_carrier G
                          ==> u(v x) = v(u x))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `module k (G:B group,e:A->B->B)` THEN
  ASM_SIMP_TAC[CARRIER_HOM_MODULE; SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u x. u IN s /\ x IN group_carrier G ==> (u:B->B) x IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[module_homomorphism; group_homomorphism; SUBSET; IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC `P = \l:(B->B)list. ITLIST (\u f. u o f) l (\x:B. x)` THEN
  SUBGOAL_THEN
   `(P:(B->B)list->B->B) [] = (\x. x) /\ !h t. P (CONS h t) = h o P t`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "P" THEN REWRITE_TAC[ITLIST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l x. ALL (\u. u IN s) l /\ x IN group_carrier G
          ==> (P:(B->B)list->B->B) l x IN group_carrier G`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN LIST_INDUCT_TAC THEN
    ASM_SIMP_TAC[ITLIST; ALL; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. ALL (\u. u IN s) l
        ==> module_homomorphism (k:A ring) ((G,e:A->B->B),(G,e))
              ((P:(B->B)list->B->B) l)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[ITLIST; ALL; MODULE_HOMOMORPHISM_ID] THEN
    STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(G:B group,e:A->B->B)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l u x. ALL (\u. u IN s) l /\ u IN s /\ x IN group_carrier G
            ==> u((P:(B->B)list->B->B) l x) = P l (u x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN LIST_INDUCT_TAC THEN
    ASM_SIMP_TAC[ITLIST; ALL; o_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:B->B`; `x:B`]) THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `!l x. ALL (\u. u IN s) l /\ x IN group_carrier G
          ==> ITLIST (\u f. u o f) l (\x:B. x) x IN group_carrier G` THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `{RESTRICTION (group_carrier G) ((P:(B->B)list->B->B) l) |
               ALL (\u. u IN s) l}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `u:B->B` THEN DISCH_TAC THEN EXISTS_TAC `[u:B->B]` THEN
    EXPAND_TAC "P" THEN ASM_REWRITE_TAC[ALL; ITLIST] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    SUBGOAL_THEN `EXTENSIONAL (group_carrier G) (u:B->B)` MP_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN MESON_TAC[]];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:B->B`; `l:(B->B)list`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                   `e:A->B->B`; `(P:(B->B)list->B->B) l`]
       IN_HOM_MODULE_RESTRICTION) THEN
    ASM_SIMP_TAC[CARRIER_HOM_MODULE; IN_ELIM_THM];
    EXISTS_TAC `[]:(B->B)list` THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[ALL; ITLIST];
    REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM;
                LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:B->B`; `v:B->B`; `l1:(B->B)list`;
                         `l2:(B->B)list`] THEN STRIP_TAC THEN
    EXISTS_TAC `APPEND l1 l2:(B->B)list` THEN ASM_REWRITE_TAC[ALL_APPEND] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN X_GEN_TAC `x:B` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[ITLIST_APPEND] THEN
    SPEC_TAC(`ITLIST (\u f. u o f) (l2:(B->B)list) (\x:B. x)`,`q:B->B`) THEN
    SPEC_TAC(`l1:(B->B)list`,`l1:(B->B)list`) THEN LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[ITLIST; o_THM];
    REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM;
                LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:B->B`; `v:B->B`; `x:B`; `l1:(B->B)list`;
                         `l2:(B->B)list`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    UNDISCH_TAC `ALL (\u. u IN s) (l1:(B->B)list)` THEN
    UNDISCH_TAC `(x:B) IN group_carrier G` THEN
    SPEC_TAC(`x:B`,`x:B`) THEN SPEC_TAC(`l1:(B->B)list`,`l1:(B->B)list`) THEN
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL; o_THM] THEN
    X_GEN_TAC `y:B` THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;
let HOM_MODULE_COMMUTING_RING_EXISTS = prove
 (`!k (G:B group) (e:A->B->B) s.
        module k (G,e) /\
        s SUBSET group_carrier(FST(hom_module k ((G,e),(G,e)))) /\
        (!u v x. u IN s /\ v IN s /\ x IN group_carrier G ==> u(v x) = v(u x))
        ==> ?r. s SUBSET ring_carrier r /\
                ring_carrier r SUBSET
                group_carrier(FST(hom_module k ((G,e),(G,e)))) /\
                ring_0 r = group_id(FST(hom_module k ((G,e),(G,e)))) /\
                ring_1 r = RESTRICTION (group_carrier G) (\x. x) /\
                ring_neg r = group_inv(FST(hom_module k ((G,e),(G,e)))) /\
                ring_add r = group_mul(FST(hom_module k ((G,e),(G,e)))) /\
                ring_mul r = (\u v. RESTRICTION (group_carrier G) (u o v)) /\
                !c u. c IN ring_carrier k /\ u IN ring_carrier r
                      ==> SND(hom_module k ((G,e),(G,e))) c u IN
                          ring_carrier r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `s:(B->B)->bool`]
    HOM_MODULE_COMMUTING_MONOID_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:(B->B)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `xs:(B->B)->bool`]
    HOM_MODULE_SPAN_COMMUTING_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(B->B)ring` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `r:(B->B)ring` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `submodule k (FST(hom_module k ((G:B group,e:A->B->B),(G,e))),
                 SND(hom_module k ((G,e),(G,e))))
      (module_span k (hom_module k ((G,e),(G,e))) xs)`
  MP_TAC THENL
   [REWRITE_TAC[PAIR] THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    ASM_SIMP_TAC[MODULE_HOM_MODULE];
    REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `xs:(B->B)->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(hom_module k ((G:B group,e:A->B->B),(G,e)))`;
                 `SND(hom_module k ((G:B group,e:A->B->B),(G,e)))`;
                 `xs:(B->B)->bool`] MODULE_SPAN_SUPERSET) THEN
  ASM_REWRITE_TAC[PAIR]);;
let MODULE_SUBRING_GENERATED = prove
 (`!(r:A ring) s (G:B group) (e:A->B->B).
        module r (G,e) ==> module (subring_generated r s) (G,e)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`]
    RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
  REWRITE_TAC[module_def; SUBSET; CONJUNCT2 SUBRING_GENERATED] THEN
  SMT_TAC[]);;

let MODULE_ANNIHILATOR_SUBRING_GENERATED = prove
 (`!(r:A ring) s (G:B group) (e:A->B->B).
        module_annihilator r (G,e) = {ring_0 r}
        ==> module_annihilator (subring_generated r s) (G,e) =
            {ring_0 (subring_generated r s)}`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`]
    RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
  MP_TAC(ISPEC `subring_generated (r:A ring) s` RING_0) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; module_annihilator; EXTENSION;
              IN_ELIM_THM; IN_SING; SUBSET] THEN
  MESON_TAC[]);;

let MODULE_ENDOMORPHISMS_COMMON_EIGENVECTOR_IN_SUBMODULE = prove
 (`!k (G:B group) (e:A->B->B) (t:I->B->B) idx W.
        algebraically_closed_field k /\ module k (G,e) /\
        finitely_generated_module k (G,e) /\
        submodule k (G,e) W /\ ~(W = {group_id G}) /\
        (!i. i IN idx ==> module_homomorphism k ((G,e),(G,e)) (t i)) /\
        (!i x. i IN idx /\ x IN W ==> t i x IN W) /\
        (!i j x. i IN idx /\ j IN idx /\ x IN W ==> t i (t j x) = t j (t i x))
        ==> ?chi v. v IN W /\ ~(v = group_id G) /\
                    !i. i IN idx
                        ==> chi i IN ring_carrier k /\ t i v = e (chi i) v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`; `W:B->bool`]
    FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`; `W:B->bool`]
    MODULE_SUBMODULE_GENERATED) THEN
  REWRITE_TAC[submodule_generated] THEN
  SUBGOAL_THEN `module_span k (G:B group,e:A->B->B) W = W` SUBST1_TAC THENL
   [ASM_MESON_TAC[MODULE_SPAN_EQ_SELF]; ALL_TAC] THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; submodule_generated] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G W) = (W:B->bool)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(subgroup_generated G W:B group,e:A->B->B)`;
                 `\i. if i IN idx then (t:I->B->B) i else (\x:B. x)`]
         MODULE_ENDOMORPHISMS_PAIRWISE_COMMON_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[FST; SND; trivial_group; SUBGROUP_GENERATED] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `i:I` THEN COND_CASES_TAC THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
      MP_TAC(ISPECL [`k:A ring`; `(subgroup_generated G W:B group,e:A->B->B)`;
                     `(G:B group,e:A->B->B)`; `W:B->bool`; `(t:I->B->B) i`]
        MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`;
                     `(G:B group,e:A->B->B)`; `W:B->bool`; `(t:I->B->B) i`]
        MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      ASM_SIMP_TAC[FST; SND; SUBSET; FORALL_IN_IMAGE];
      REPEAT GEN_TAC THEN
      REPEAT(COND_CASES_TAC THEN ASM_SIMP_TAC[])];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `chi:I->A` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:B` THEN
    MESON_TAC[]]);;

let RING_HOMOMORPHISM_FACTOR_THROUGH_IMAGE = prove
 (`!(r:A ring) (k:B ring) (kf:C ring) lam chi.
        ring_homomorphism(r,k) lam /\ ring_homomorphism(r,kf) chi /\
        (!t. t IN ring_carrier r /\ lam t = ring_0 k ==> chi t = ring_0 kf)
        ==> ?ph. ring_homomorphism
                   (subring_generated k (IMAGE lam (ring_carrier r)),kf) ph /\
                  !t. t IN ring_carrier r ==> ph(lam t) = chi t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
      FORALL_IN_IMAGE] th)) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
      FORALL_IN_IMAGE] th)) (LABEL_TAC "K")) THEN
  SUBGOAL_THEN
   `!t u. t IN ring_carrier r /\ u IN ring_carrier r /\ (lam:A->B) t = lam u
          ==> (chi:A->C) t = chi u`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "K" (MP_TAC o SPEC `ring_sub r t u:A`) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `lam:A->B`]
      RING_HOMOMORPHISM_SUB) THEN
    MP_TAC(ISPECL [`r:A ring`; `kf:C ring`; `chi:A->C`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `ph = \z. (chi:A->C)(@u. u IN ring_carrier r /\ (lam:A->B) u = z)` THEN
  SUBGOAL_THEN `!t. t IN ring_carrier r ==> (ph:B->C)((lam:A->B) t) = chi t`
  (LABEL_TAC "F") THENL
   [EXPAND_TAC "ph" THEN REPEAT STRIP_TAC THEN SELECT_ELIM_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (lam:A->B) (ring_carrier r) subring_of k` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    ALL_TAC] THEN
  EXISTS_TAC `ph:B->C` THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ring_homomorphism] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE; IMP_CONJ;
              RIGHT_FORALL_IMP_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REMOVE_THEN "F" (MP_TAC o SPEC `ring_0 r:A`) THEN ASM_SIMP_TAC[RING_0];
    REMOVE_THEN "F" (MP_TAC o SPEC `ring_1 r:A`) THEN ASM_SIMP_TAC[RING_1];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "F" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `x:A IN ring_carrier r`)]) THEN
    REMOVE_THEN "F" (MP_TAC o SPEC `ring_neg r x:A`) THEN
    ASM_SIMP_TAC[RING_NEG];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    USE_THEN "F" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `x:A IN ring_carrier r`); MATCH_MP th
      (ASSUME `y:A IN ring_carrier r`)]) THEN
    REMOVE_THEN "F" (MP_TAC o SPEC `ring_add r x y:A`) THEN
    ASM_SIMP_TAC[RING_ADD];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    USE_THEN "F" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `x:A IN ring_carrier r`); MATCH_MP th
      (ASSUME `y:A IN ring_carrier r`)]) THEN
    REMOVE_THEN "F" (MP_TAC o SPEC `ring_mul r x y:A`) THEN
    ASM_SIMP_TAC[RING_MUL]]);;

let FAITHFUL_MODULE_CHARACTER_EIGEN_LIFT = prove
 (`!k (M:B group#(A->B->B)) (r:C ring) (f:C->B->B) (kf:K ring) chi.
        algebraically_closed_field k /\ module k M /\
        finitely_generated_module k M /\ module r (FST M,f) /\
        (!t c x. t IN ring_carrier r /\ c IN ring_carrier k /\
                 x IN group_carrier(FST M)
                 ==> f t (SND M c x) = SND M c (f t x)) /\
        module_annihilator r (FST M,f) = {ring_0 r} /\
        field kf /\ ring_homomorphism(r,kf) chi
        ==> ?lam x. ring_homomorphism(r,k) lam /\
                    (!t. t IN ring_carrier r /\ lam t = ring_0 k
                         ==> chi t = ring_0 kf) /\
                    x IN group_carrier(FST M) /\ ~(x = group_id(FST M)) /\
                    !t. t IN ring_carrier r ==> f t x = SND M (lam t) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:C ring`; `kf:K ring`; `chi:C->K`]
    PRIME_IDEAL_RING_KERNEL) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MINIMAL_PRIME_IDEAL_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:C->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`; `r:C ring`;
                 `f:C->B->B`; `q:C->bool`]
    MINIMAL_PRIME_IDEAL_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:C->A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`lam:C->A`; `x:B`] THEN ASM_SIMP_TAC[] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(t:C) IN ring_kernel(r:C ring,k:A ring) (lam:C->A)` MP_TAC THENL
   [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `(t:C) IN ring_kernel(r:C ring,kf:K ring) (chi:C->K)`
  MP_TAC THENL
   [ASM SET_TAC[]; SIMP_TAC[ring_kernel; IN_ELIM_THM]]);;

let DS_RESIDUAL_CHARACTER = prove
 (`!(G:B group) (e:complex->B->B) (ar:(B->B)ring) S (c:num->B->complex) R
    (kf:K ring) ph h.
     module complex_ring (G,e) /\
     ring_carrier ar SUBSET
     group_carrier(FST(hom_module complex_ring ((G,e),(G,e)))) /\
     ring_0 ar = group_id(FST(hom_module complex_ring ((G,e),(G,e)))) /\
     ring_1 ar = RESTRICTION (group_carrier G) (\x. x) /\
     ring_neg ar = group_inv(FST(hom_module complex_ring ((G,e),(G,e)))) /\
     ring_add ar = group_mul(FST(hom_module complex_ring ((G,e),(G,e)))) /\
     ring_mul ar = (\u v. RESTRICTION (group_carrier G) (u o v)) /\
     (!n x y. x IN group_carrier G /\ y IN group_carrier G
              ==> c n (group_mul G x y) = c n x + c n y) /\
     (!n a x. x IN group_carrier G ==> c n (e a x) = a * c n x) /\
     R subring_of complex_ring /\ field kf /\
     ring_homomorphism(subring_generated complex_ring R,kf) ph /\
     h IN group_carrier G /\ (!n. c n h IN R) /\
     (?n. ~(ph(c n h) = ring_0 kf)) /\
     S SUBSET ring_carrier ar /\
     (!t. t IN S
          ==>
            (!x. x IN group_carrier (G:B group) /\
             (!n. (c:num->B->complex) n x IN (R:complex->bool))
             ==> !n. c n (t x) IN R) /\
                (!x. x IN group_carrier G /\ (!n. c n x IN R) /\
                 (!n. (ph:complex->K)(c n x) = ring_0 (kf:K ring))
                 ==> !n. ph(c n (t x)) = ring_0 kf) /\
              ?a. a IN R /\
                (!n. (ph:complex->K)
                      ((c:num->B->complex) n (t (h:B))) =
                     ring_mul (kf:K ring) (ph a) (ph(c n h))))
     ==> ?chi. ring_homomorphism(subring_generated ar S,kf) chi /\
               !t a. t IN ring_carrier(subring_generated ar S) /\ a IN R /\
                       (!n. (ph:complex->K)
                             ((c:num->B->complex) n (t (h:B))) =
                            ring_mul (kf:K ring) (ph a) (ph(c n h)))
                     ==> chi t = ph a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "SH" o check (fun th ->
    try fst(dest_var(fst(dest_forall(concl th)))) = "t"
    with Failure _ -> false)) THEN
  SUBGOAL_THEN
   `Cx(&0) IN R /\ Cx(&1) IN R /\ (!x. x IN R ==> --x IN R) /\
    (!x y. x IN R /\ y IN R ==> x + y IN R) /\
    (!x y. x IN R /\ y IN R ==> x * y IN R)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `R subring_of complex_ring` THEN
    SIMP_TAC[subring_of; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN R ==> (ph:complex->K) x IN ring_carrier kf) /\
    ph(Cx(&0)) = ring_0 kf /\ ph(Cx(&1)) = ring_1 kf /\
    (!x. x IN R ==> ph(--x) = ring_neg kf (ph x)) /\
    (!x y. x IN R /\ y IN R ==> ph(x + y) = ring_add kf (ph x) (ph y)) /\
    (!x y. x IN R /\ y IN R ==> ph(x * y) = ring_mul kf (ph x) (ph y))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism(subring_generated complex_ring R,kf)
        (ph:complex->K)` THEN
    ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED; COMPLEX_RING_CLAUSES; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN R /\ y IN R
          ==> ((ph:complex->K)(x - y) = ring_0 kf <=> ph x = ph y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[complex_sub] THEN
    ASM_SIMP_TAC[GSYM ring_sub; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. (c:num->B->complex) m (group_id G) = Cx(&0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`m:num`; `group_id G:B`; `group_id G:B`]) THEN
    SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m y. y IN group_carrier G
          ==> (c:num->B->complex) m (group_inv G y) = --(c m y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`m:num`; `y:B`; `group_inv G y:B`]) THEN
    SIMP_TAC[GROUP_INV; GROUP_MUL_RINV; ASSUME `y:B IN group_carrier G`] THEN
    REWRITE_TAC[ASSUME `!m. (c:num->B->complex) m (group_id G) = Cx(&0)`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier ar
        ==> (!x. x IN group_carrier G ==> (t:B->B) x IN group_carrier G) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> t(group_mul G x y) = group_mul G (t x) (t y)) /\
            (!a x. x IN group_carrier G
                   ==> t((e:complex->B->B) a x) = e a (t x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `module_homomorphism complex_ring ((G,e),(G,e)) (t:B->B)`
    MP_TAC THENL
     [SUBGOAL_THEN `(t:B->B) IN group_carrier(FST(hom_module complex_ring
          ((G:B group,e:complex->B->B),(G,e))))` MP_TAC THENL
       [ASM SET_TAC[]; ASM_SIMP_TAC[CARRIER_HOM_MODULE; IN_ELIM_THM]];
      SIMP_TAC[module_homomorphism; group_homomorphism; COMPLEX_RING_CLAUSES;
               IN_UNIV; SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G
         ==> ring_0 (ar:(B->B)ring) x = group_id (G:B group)) /\
    (!x. x IN group_carrier G ==> ring_1 ar x = x) /\
    (!t x. x IN group_carrier G ==> ring_neg ar t x = group_inv G (t x)) /\
    (!t u x. x IN group_carrier G
             ==> ring_add ar t u x = group_mul G (t x) (u x)) /\
    (!t u x. x IN group_carrier G ==> ring_mul ar t u x = t(u x))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[HOM_MODULE_ID; HOM_MODULE_INV; HOM_MODULE_MUL_APPLY;
                 RESTRICTION; o_THM; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. x IN group_carrier G
          ==> (e:complex->B->B) a x IN group_carrier G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `G:B group`; `e:complex->B->B`]
      MODULE_SMUL) THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `
     (!x. x IN group_carrier (G:B group) /\
      (!n. (c:num->B->complex) n x IN (R:complex->bool))
      ==> !n. c n (ring_0 (ar:(B->B)ring) x) IN R)
      /\
     (!x. x IN group_carrier G /\ (!n. c n x IN R) /\
      (!n. (ph:complex->K)(c n x) = ring_0 (kf:K ring))
      ==> !n. ph(c n (ring_0 ar x)) = ring_0 kf)
      /\
     (!n. (ph:complex->K)
           ((c:num->B->complex) n (ring_0 ar (h:B))) =
          ring_mul (kf:K ring) (ph (Cx(&0))) (ph(c n h)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `
     (!x. x IN group_carrier (G:B group) /\
      (!n. (c:num->B->complex) n x IN (R:complex->bool))
      ==> !n. c n (ring_1 (ar:(B->B)ring) x) IN R)
      /\
     (!x. x IN group_carrier G /\ (!n. c n x IN R) /\
      (!n. (ph:complex->K)(c n x) = ring_0 (kf:K ring))
      ==> !n. ph(c n (ring_1 ar x)) = ring_0 kf)
      /\
     (!n. (ph:complex->K)
           ((c:num->B->complex) n (ring_1 ar (h:B))) =
          ring_mul (kf:K ring) (ph (Cx(&1))) (ph(c n h)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(t:B->B) a. t IN ring_carrier (ar:(B->B)ring) /\
     (!x. x IN group_carrier (G:B group) /\
      (!n. (c:num->B->complex) n x IN (R:complex->bool))
      ==> !n. c n (t x) IN R)
      /\
     (!x. x IN group_carrier G /\ (!n. c n x IN R) /\
      (!n. (ph:complex->K)(c n x) = ring_0 (kf:K ring))
      ==> !n. ph(c n (t x)) = ring_0 kf)
      /\ a IN R /\
     (!n. (ph:complex->K)
           ((c:num->B->complex) n (t (h:B))) =
          ring_mul (kf:K ring) (ph a) (ph(c n h)))
          ==>
            (!x. x IN group_carrier (G:B group) /\
             (!n. (c:num->B->complex) n x IN (R:complex->bool))
             ==> !n. c n (ring_neg ar t x) IN R)
             /\
            (!x. x IN group_carrier G /\ (!n. c n x IN R) /\
             (!n. (ph:complex->K)(c n x) = ring_0 (kf:K ring))
             ==> !n. ph(c n (ring_neg ar t x)) = ring_0 kf) /\
                (!n. (ph:complex->K)
                      ((c:num->B->complex) n (ring_neg ar t (h:B))) =
                     ring_mul (kf:K ring) (ph (--a)) (ph(c n h)))`
  (LABEL_TAC "CLN") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LNEG; RING_NEG_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(t:B->B) u a b. t IN ring_carrier (ar:(B->B)ring) /\
              u IN ring_carrier ar /\
                (!x. x IN group_carrier (G:B group) /\
                 (!n. (c:num->B->complex) n x IN (R:complex->bool))
                 ==> !n. c n (t x) IN R)
                 /\
                (!x. x IN group_carrier G /\ (!n. c n x IN R) /\
                 (!n. (ph:complex->K)(c n x) = ring_0 (kf:K ring))
                 ==> !n. ph(c n (t x)) = ring_0 kf)
                 /\
                (!x. x IN group_carrier (G:B group) /\
                 (!n. (c:num->B->complex) n x IN (R:complex->bool))
                 ==> !n. c n (u x) IN R)
                 /\
                (!x. x IN group_carrier G /\ (!n. c n x IN R) /\
                 (!n. (ph:complex->K)(c n x) = ring_0 (kf:K ring))
                 ==> !n. ph(c n (u x)) = ring_0 kf) /\
              a IN R /\ b IN R /\
                (!n. (ph:complex->K)
                      ((c:num->B->complex) n (t (h:B))) =
                     ring_mul (kf:K ring) (ph a) (ph(c n h)))
                 /\
                (!n. (ph:complex->K)
                      ((c:num->B->complex) n (u (h:B))) =
                     ring_mul (kf:K ring) (ph b) (ph(c n h)))
              ==>
                (!x. x IN group_carrier (G:B group) /\
                 (!n. (c:num->B->complex) n x IN (R:complex->bool))
                 ==> !n. c n (ring_add ar t u x) IN R)
                 /\
                (!x. x IN group_carrier G /\ (!n. c n x IN R) /\
                 (!n. (ph:complex->K)(c n x) = ring_0 (kf:K ring))
                 ==> !n. ph(c n (ring_add ar t u x)) = ring_0 kf) /\
                    (!n. (ph:complex->K)
                          ((c:num->B->complex) n (ring_add ar t u (h:B))) =
                         ring_mul (kf:K ring) (ph (a + b)) (ph(c n h)))`
  (LABEL_TAC "CLA") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_ADD_LZERO; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(t:B->B) u a b. t IN ring_carrier (ar:(B->B)ring) /\
              u IN ring_carrier ar /\
                (!x. x IN group_carrier (G:B group) /\
                 (!n. (c:num->B->complex) n x IN (R:complex->bool))
                 ==> !n. c n (t x) IN R)
                 /\
                (!x. x IN group_carrier G /\ (!n. c n x IN R) /\
                 (!n. (ph:complex->K)(c n x) = ring_0 (kf:K ring))
                 ==> !n. ph(c n (t x)) = ring_0 kf)
                 /\
                (!x. x IN group_carrier (G:B group) /\
                 (!n. (c:num->B->complex) n x IN (R:complex->bool))
                 ==> !n. c n (u x) IN R)
                 /\
                (!x. x IN group_carrier G /\ (!n. c n x IN R) /\
                 (!n. (ph:complex->K)(c n x) = ring_0 (kf:K ring))
                 ==> !n. ph(c n (u x)) = ring_0 kf) /\
              a IN R /\ b IN R /\
                (!n. (ph:complex->K)
                      ((c:num->B->complex) n (t (h:B))) =
                     ring_mul (kf:K ring) (ph a) (ph(c n h)))
                 /\
                (!n. (ph:complex->K)
                      ((c:num->B->complex) n (u (h:B))) =
                     ring_mul (kf:K ring) (ph b) (ph(c n h)))
              ==>
                (!x. x IN group_carrier (G:B group) /\
                 (!n. (c:num->B->complex) n x IN (R:complex->bool))
                 ==> !n. c n (ring_mul ar t u x) IN R)
                 /\
                (!x. x IN group_carrier G /\ (!n. c n x IN R) /\
                 (!n. (ph:complex->K)(c n x) = ring_0 (kf:K ring))
                 ==> !n. ph(c n (ring_mul ar t u x)) = ring_0 kf) /\
                    (!n. (ph:complex->K)
                          ((c:num->B->complex) n (ring_mul ar t u (h:B))) =
                         ring_mul (kf:K ring) (ph (a * b)) (ph(c n h)))`
  (LABEL_TAC "CLM") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> let ths = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC ths THEN LABEL_TAC "PNT" (el 3 ths)) THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `m:num` THEN
      USE_THEN "PNT" (MP_TAC o SPEC
        `group_mul G ((u:B->B) h) ((e:complex->B->B) (--b) h)`) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; RING_MUL_LNEG; RING_ADD_RNEG; RING_MUL];
        DISCH_THEN(MP_TAC o SPEC `m:num`)] THEN
      SUBGOAL_THEN
       `(ph:complex->K)(c (m:num) ((t:B->B)((u:B->B) h))) IN ring_carrier kf /\
        ph a IN ring_carrier kf /\ ph b IN ring_carrier kf /\
        ph(c m h) IN ring_carrier kf`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; RING_MUL_LNEG] THEN RING_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `TT = ring_carrier(subring_generated (ar:(B->B)ring) S)` THEN
  SUBGOAL_THEN
   `ring_0 ar IN TT /\ ring_1 ar IN TT /\
    (!t. t IN TT ==> ring_neg ar t IN TT) /\
    (!t u. t IN TT /\ u IN TT ==> ring_add ar t u IN TT) /\
    (!t u. t IN TT /\ u IN TT ==> ring_mul ar t u IN TT) /\
    (!t:B->B. t IN TT ==> t IN ring_carrier ar)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "TT" THEN
    MP_TAC(ISPEC `subring_generated (ar:(B->B)ring) S` RING_0) THEN
    MP_TAC(ISPEC `subring_generated (ar:(B->B)ring) S` RING_1) THEN
    MP_TAC(ISPEC `subring_generated (ar:(B->B)ring) S` RING_NEG) THEN
    MP_TAC(ISPEC `subring_generated (ar:(B->B)ring) S` RING_ADD) THEN
    MP_TAC(ISPEC `subring_generated (ar:(B->B)ring) S` RING_MUL) THEN
    MP_TAC(ISPECL [`ar:(B->B)ring`; `S:(B->B)->bool`]
      RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:B->B. t IN TT
        ==> t IN ring_carrier ar /\
          (!x. x IN group_carrier (G:B group) /\
           (!n. (c:num->B->complex) n x IN (R:complex->bool))
           ==> !n. c n (t x) IN R)
           /\
          (!x. x IN group_carrier G /\ (!n. c n x IN R) /\
           (!n. (ph:complex->K)(c n x) = ring_0 (kf:K ring))
           ==> !n. ph(c n (t x)) = ring_0 kf) /\
            ?a. a IN R /\
              (!n. (ph:complex->K)
                    ((c:num->B->complex) n (t (h:B))) =
                   ring_mul (kf:K ring) (ph a) (ph(c n h)))`
  (LABEL_TAC "IND") THENL
   [EXPAND_TAC "TT" THEN MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN
    CONJ_TAC THENL
     [X_GEN_TAC `t:B->B` THEN STRIP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; USE_THEN "SH" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[RING_0]; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `Cx(&0)` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[RING_1]; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `Cx(&1)` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `t:B->B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:complex`
          STRIP_ASSUME_TAC)))) THEN
      USE_THEN "CLN" (MP_TAC o SPECL [`t:B->B`; `a:complex`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_NEG THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `--a:complex` THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[]; FIRST_ASSUM ACCEPT_TAC]];
      MAP_EVERY X_GEN_TAC [`t:B->B`; `u:B->B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:complex`
           STRIP_ASSUME_TAC))))
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:complex`
           STRIP_ASSUME_TAC))))) THEN
      USE_THEN "CLA" (MP_TAC o SPECL
        [`t:B->B`; `u:B->B`; `a:complex`; `b:complex`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `a + b:complex` THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[]; FIRST_ASSUM ACCEPT_TAC]];
      MAP_EVERY X_GEN_TAC [`t:B->B`; `u:B->B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:complex`
           STRIP_ASSUME_TAC))))
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:complex`
           STRIP_ASSUME_TAC))))) THEN
      USE_THEN "CLM" (MP_TAC o SPECL
        [`t:B->B`; `u:B->B`; `a:complex`; `b:complex`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `a * b:complex` THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[]; FIRST_ASSUM ACCEPT_TAC]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(t:B->B) a b. a IN R /\ b IN R /\
     (!n. (ph:complex->K)
           ((c:num->B->complex) n (t (h:B))) =
          ring_mul (kf:K ring) (ph a) (ph(c n h)))
      /\
     (!n. (ph:complex->K)
           ((c:num->B->complex) n (t (h:B))) =
          ring_mul (kf:K ring) (ph b) (ph(c n h)))
                   ==> (ph:complex->K) a = ph b`
  (LABEL_TAC "UQ") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (MP_TAC o SPEC `n:num`) (MP_TAC o SPEC `n:num`)))) THEN
    DISCH_THEN(fun th2 -> DISCH_THEN(fun th1 ->
      ASSUME_TAC(TRANS (SYM th1) th2))) THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`kf:K ring`; `(ph:complex->K)(c (n:num) (h:B))`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:B->B. ?a. t IN TT ==> a IN R /\
     (!n. (ph:complex->K)
           ((c:num->B->complex) n (t (h:B))) =
          ring_mul (kf:K ring) (ph a) (ph(c n h)))`
  MP_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    USE_THEN "IND" (MP_TAC o SPEC `t:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> ACCEPT_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))));
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:(B->B)->complex` (LABEL_TAC "F"))] THEN
  SUBGOAL_THEN
   `!(t:B->B) a. t IN TT /\ a IN R /\
     (!n. (ph:complex->K)
           ((c:num->B->complex) n (t (h:B))) =
          ring_mul (kf:K ring) (ph a) (ph(c n h)))
                 ==> (ph:complex->K)((f:(B->B)->complex) t) = ph a`
  (LABEL_TAC "K") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "F" (MP_TAC o SPEC `t:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "UQ" MATCH_MP_TAC THEN EXISTS_TAC `t:B->B` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `\t:B->B. (ph:complex->K)((f:(B->B)->complex) t)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN USE_THEN "K" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
  REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBRING_GENERATED] THEN
  REWRITE_TAC[ASSUME
   `ring_carrier(subring_generated (ar:(B->B)ring) S) = TT`] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:B->B` THEN DISCH_TAC THEN
    USE_THEN "F" (MP_TAC o SPEC `t:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SIMP_TAC[ASSUME `!x. x IN R ==> (ph:complex->K) x IN ring_carrier kf`;
             ASSUME `(f:(B->B)->complex) t IN R`];
    USE_THEN "K" (MP_TAC o SPECL [`ring_0 ar:B->B`; `Cx(&0)`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    USE_THEN "K" (MP_TAC o SPECL [`ring_1 ar:B->B`; `Cx(&1)`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `t:B->B` THEN DISCH_TAC THEN
    USE_THEN "F" (MP_TAC o SPEC `t:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "IND" (MP_TAC o SPEC `t:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "CLN" (MP_TAC o SPECL [`t:B->B`; `(f:(B->B)->complex) t`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "K" (MP_TAC o SPECL [`ring_neg ar t:B->B`;
      `--((f:(B->B)->complex) t)`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [SIMP_TAC[ASSUME `!t:B->B. t IN TT ==> ring_neg ar t IN TT`;
                 ASSUME `(t:B->B) IN TT`];
        SIMP_TAC[ASSUME `!x. x IN (R:complex->bool) ==> --x IN R`;
                 ASSUME `(f:(B->B)->complex) t IN R`];
                             FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[ASSUME `!x. x IN R
                       ==> (ph:complex->K)(--x) = ring_neg kf (ph x)`;
               ASSUME `(f:(B->B)->complex) t IN R`]];
    MAP_EVERY X_GEN_TAC [`t:B->B`; `u:B->B`] THEN STRIP_TAC THEN
    USE_THEN "F" (MP_TAC o SPEC `t:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "F" (MP_TAC o SPEC `u:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "IND" (MP_TAC o SPEC `t:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "IND" (MP_TAC o SPEC `u:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "CLA" (MP_TAC o SPECL [`t:B->B`; `u:B->B`;
      `(f:(B->B)->complex) t`; `(f:(B->B)->complex) u`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "K" (MP_TAC o SPECL [`ring_add ar t u:B->B`;
      `(f:(B->B)->complex) t + f u`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [SIMP_TAC[ASSUME `!t u:B->B. t IN TT /\ u IN TT
                              ==> ring_add ar t u IN TT`;
                 ASSUME `(t:B->B) IN TT`; ASSUME `(u:B->B) IN TT`];
        SIMP_TAC[ASSUME `!x y. x IN (R:complex->bool) /\ y IN R ==> x + y IN R`;
                 ASSUME `(f:(B->B)->complex) t IN R`;
                 ASSUME `(f:(B->B)->complex) u IN R`];
                             FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[ASSUME `!x y. x IN R /\ y IN R
                     ==> (ph:complex->K)(x + y) = ring_add kf (ph x) (ph y)`;
               ASSUME `(f:(B->B)->complex) t IN R`;
               ASSUME `(f:(B->B)->complex) u IN R`]];
    MAP_EVERY X_GEN_TAC [`t:B->B`; `u:B->B`] THEN STRIP_TAC THEN
    USE_THEN "F" (MP_TAC o SPEC `t:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "F" (MP_TAC o SPEC `u:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "IND" (MP_TAC o SPEC `t:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "IND" (MP_TAC o SPEC `u:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "CLM" (MP_TAC o SPECL [`t:B->B`; `u:B->B`;
      `(f:(B->B)->complex) t`; `(f:(B->B)->complex) u`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "K" (MP_TAC o SPECL [`ring_mul ar t u:B->B`;
      `(f:(B->B)->complex) t * f u`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [SIMP_TAC[ASSUME `!t u:B->B. t IN TT /\ u IN TT
                              ==> ring_mul ar t u IN TT`;
                 ASSUME `(t:B->B) IN TT`; ASSUME `(u:B->B) IN TT`];
        SIMP_TAC[ASSUME `!x y. x IN (R:complex->bool) /\ y IN R ==> x * y IN R`;
                 ASSUME `(f:(B->B)->complex) t IN R`;
                 ASSUME `(f:(B->B)->complex) u IN R`];
                             FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[ASSUME `!x y. x IN R /\ y IN R
                     ==> (ph:complex->K)(x * y) = ring_mul kf (ph x) (ph y)`;
               ASSUME `(f:(B->B)->complex) t IN R`;
               ASSUME `(f:(B->B)->complex) u IN R`]]]);;

let DS_RESIDUAL_EIGEN_LIFT = prove
 (`!(G:B group) (e:complex->B->B) (c:num->B->complex) (tp:I->B->B) idx J R
    (kf:K ring) ph h (alpha:I->complex).
     module complex_ring (G,e) /\
     finitely_generated_module complex_ring (G,e) /\
     (!n x y. x IN group_carrier G /\ y IN group_carrier G
              ==> c n (group_mul G x y) = c n x + c n y) /\
     (!n a x. x IN group_carrier G ==> c n (e a x) = a * c n x) /\
     (!i. i IN idx
          ==> tp i IN
              group_carrier(FST(hom_module complex_ring ((G,e),(G,e))))) /\
     (!i j x. i IN idx /\ j IN idx /\ x IN group_carrier G
              ==> tp i (tp j x) = tp j (tp i x)) /\
     J SUBSET idx /\
     R subring_of complex_ring /\ field kf /\
     ring_homomorphism(subring_generated complex_ring R,kf) ph /\
     h IN group_carrier G /\ (!n. c n h IN R) /\
     (?n. ~(ph(c n h) = ring_0 kf)) /\
     (!j. j IN J
          ==>
            (!x. x IN group_carrier (G:B group) /\
             (!n. (c:num->B->complex) n x IN (R:complex->bool))
             ==> !n. c n (tp j x) IN R) /\
                (!x. x IN group_carrier G /\ (!n. c n x IN R) /\
                 (!n. (ph:complex->K)(c n x) = ring_0 (kf:K ring))
                 ==> !n. ph(c n (tp j x)) = ring_0 kf) /\
              alpha j IN R /\
                (!n. (ph:complex->K)
                      ((c:num->B->complex) n (tp j (h:B))) =
                     ring_mul (kf:K ring) (ph (alpha j)) (ph(c n h))))
     ==> ?y b. y IN group_carrier G /\ ~(y = group_id G) /\
               (!i. i IN idx ==> tp i y = e (b i) y) /\
               ?R' ph'. R' subring_of complex_ring /\
                        ring_homomorphism(subring_generated complex_ring R',kf)
                          ph' /\
                        (!z. z IN R ==> z IN R' /\ ph' z = ph z) /\
                        !j. j IN J ==> b j IN R' /\ ph'(b j) = ph(alpha j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "SH" o check (fun th ->
    try fst(dest_var(fst(dest_forall(concl th)))) = "j"
    with Failure _ -> false)) THEN
  SUBGOAL_THEN
   `Cx(&0) IN R /\ Cx(&1) IN R /\ (!x. x IN R ==> --x IN R) /\
    (!x y. x IN R /\ y IN R ==> x + y IN R) /\
    (!x y. x IN R /\ y IN R ==> x * y IN R)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `R subring_of complex_ring` THEN
    SIMP_TAC[subring_of; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN R ==> (ph:complex->K) x IN ring_carrier kf) /\
    ph(Cx(&0)) = ring_0 kf /\ ph(Cx(&1)) = ring_1 kf /\
    (!x. x IN R ==> ph(--x) = ring_neg kf (ph x)) /\
    (!x y. x IN R /\ y IN R ==> ph(x + y) = ring_add kf (ph x) (ph y)) /\
    (!x y. x IN R /\ y IN R ==> ph(x * y) = ring_mul kf (ph x) (ph y))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism(subring_generated complex_ring R,kf)
        (ph:complex->K)` THEN
    ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED; COMPLEX_RING_CLAUSES; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `G:B group`; `e:complex->B->B`;
                 `IMAGE (tp:I->B->B) idx`]
    HOM_MODULE_COMMUTING_RING_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `ar:(B->B)ring` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC
   `sc = \z. SND(hom_module complex_ring
                  ((G:B group,e:complex->B->B),(G,e))) z
                (ring_1 (ar:(B->B)ring))` THEN
  SUBGOAL_THEN
   `(!z. (sc:complex->B->B) z IN ring_carrier ar) /\
    (!z x. x IN group_carrier G ==> sc z x = e z x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sc" THEN CONJ_TAC THENL
     [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[RING_1; COMPLEX_RING_CLAUSES; IN_UNIV];
      ASM_REWRITE_TAC[hom_module; SND; RESTRICTION] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `S = IMAGE (sc:complex->B->B) R UNION IMAGE (tp:I->B->B) J` THEN
  MP_TAC(ISPECL [`G:B group`; `e:complex->B->B`; `ar:(B->B)ring`;
    `S:(B->B)->bool`; `c:num->B->complex`; `R:complex->bool`; `kf:K ring`;
    `ph:complex->K`; `h:B`] DS_RESIDUAL_CHARACTER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `n:num` THEN FIRST_ASSUM ACCEPT_TAC;
      EXPAND_TAC "S" THEN
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      EXPAND_TAC "S" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      X_GEN_TAC `t:B->B` THEN DISCH_THEN(DISJ_CASES_THEN2
       (X_CHOOSE_THEN `z:complex` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
       (X_CHOOSE_THEN `j:I` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THENL
       [REPEAT CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
          REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
          EXISTS_TAC `z:complex` THEN ASM_SIMP_TAC[]];
        USE_THEN "SH" (MP_TAC o SPEC `j:I`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
        REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          EXISTS_TAC `(alpha:I->complex) j` THEN
          CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]];
    DISCH_THEN(X_CHOOSE_THEN `chi:(B->B)->K`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "K")))] THEN
  ABBREV_TAC `TT = ring_carrier(subring_generated (ar:(B->B)ring) S)` THEN
  SUBGOAL_THEN `!t:B->B. t IN TT ==> t IN ring_carrier ar` ASSUME_TAC THENL
   [EXPAND_TAC "TT" THEN REWRITE_TAC[GSYM SUBSET] THEN
    REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `(G:B group,e:complex->B->B)`;
                 `ar:(B->B)ring`] HOM_MODULE_RING_ACTION_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `(G:B group,e:complex->B->B)`;
    `subring_generated (ar:(B->B)ring) S`; `\a:B->B w:B. a w`; `kf:K ring`;
    `chi:(B->B)->K`] FAITHFUL_MODULE_CHARACTER_EIGEN_LIFT) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING; FST; SND;
               MODULE_SUBRING_GENERATED;
               MODULE_ANNIHILATOR_SUBRING_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:(B->B)->complex`
    (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier ar
        ==> (!x. x IN group_carrier G ==> (t:B->B) x IN group_carrier G) /\
            t(group_id G) = group_id G /\
            (!x. x IN group_carrier G
                 ==> t(group_inv G x) = group_inv G (t x)) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> t(group_mul G x y) = group_mul G (t x) (t y)) /\
            (!a x. x IN group_carrier G
                   ==> t((e:complex->B->B) a x) = e a (t x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `module_homomorphism complex_ring ((G,e),(G,e)) (t:B->B)`
    MP_TAC THENL
     [SUBGOAL_THEN `(t:B->B) IN group_carrier(FST(hom_module complex_ring
          ((G:B group,e:complex->B->B),(G,e))))` MP_TAC THENL
       [ASM SET_TAC[]; ASM_SIMP_TAC[CARRIER_HOM_MODULE; IN_ELIM_THM]];
      SIMP_TAC[module_homomorphism; group_homomorphism; COMPLEX_RING_CLAUSES;
               IN_UNIV; SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL [`complex_ring`; `G:B group`;
      `e:complex->B->B`] th))
   [MODULE_SMUL_ID; MODULE_SMUL_INV; MODULE_SMUL_MUL; MODULE_SMUL] THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!i. i IN idx ==> (tp:I->B->B) i IN ring_carrier ar`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `W = {v | v IN group_carrier G /\
             !t. t IN TT ==> (t:B->B) v = e ((lam:(B->B)->complex) t) v}` THEN
  MP_TAC(ISPECL [`complex_ring`; `G:B group`; `e:complex->B->B`;
    `tp:I->B->B`; `idx:I->bool`; `W:B->bool`]
    MODULE_ENDOMORPHISMS_COMMON_EIGENVECTOR_IN_SUBMODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "W" THEN
      REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM;
                  COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
      MP_TAC(ISPECL [`complex_ring`; `G:B group`; `e:complex->B->B`]
        MODULE_MUL_SMUL) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
      REWRITE_TAC[COMPLEX_MUL_SYM];
      EXPAND_TAC "W" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
      DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_SIMP_TAC[];
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(tp:I->B->B) i IN group_carrier(FST(hom_module
         complex_ring ((G:B group,e:complex->B->B),(G,e))))` MP_TAC THENL
       [ASM_SIMP_TAC[];
        SIMP_TAC[CARRIER_HOM_MODULE; IN_ELIM_THM;
                 ASSUME `module complex_ring (G:B group,e:complex->B->B)`]];
      EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`i:I`; `v:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `t:B->B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(t:B->B)((tp:I->B->B) i v) = tp i (t v)` SUBST1_TAC THENL
       [MP_TAC(ISPECL [`ar:(B->B)ring`; `t:B->B`; `(tp:I->B->B) i`]
          RING_MUL_SYM) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN BETA_TAC THEN
        DISCH_THEN(MP_TAC o C AP_THM `v:B`) THEN
        ASM_REWRITE_TAC[RESTRICTION; o_THM];
        ASM_SIMP_TAC[]];
      EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:I->complex`
      (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC))] THEN
  SUBGOAL_THEN `(y:B) IN group_carrier G /\
                !t. t IN TT ==> (t:B->B) y = e ((lam:(B->B)->complex) t) y`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(y:B) IN W` THEN EXPAND_TAC "W" THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(S:(B->B)->bool) SUBSET TT` ASSUME_TAC THENL
   [EXPAND_TAC "TT" THEN
    MATCH_MP_TAC SUBRING_GENERATED_SUBSET_CARRIER_SUBSET THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b v. v IN group_carrier G /\ ~(v = group_id G) /\
            (e:complex->B->B) a v = e b v ==> a = b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SMUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`complex_ring`; `G:B group`; `e:complex->B->B`;
                          `v:B`] THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (ar:(B->B)ring) S`; `complex_ring`;
    `kf:K ring`; `lam:(B->B)->complex`; `chi:(B->B)->K`]
    RING_HOMOMORPHISM_FACTOR_THROUGH_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph0:complex->K` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`y:B`; `b:I->complex`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`IMAGE (lam:(B->B)->complex) TT`; `ph0:complex->K`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "TT" THEN MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `subring_generated (ar:(B->B)ring) S` THEN
    ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(sc:complex->B->B) z IN TT` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
        check (fun th -> concl th = `(S:(B->B)->bool) SUBSET TT`)) THEN
      EXPAND_TAC "S" THEN REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(lam:(B->B)->complex)((sc:complex->B->B) z) = z`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        try fst(dest_var(fst(dest_forall(concl th)))) = "a"
        with Failure _ -> false)) THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `(sc:complex->B->B) z` o check (fun th ->
        try fst(dest_var(fst(dest_forall(concl th)))) = "t" &&
            free_in `x:B` (concl th) && not(free_in `y:B` (concl th))
        with Failure _ -> false)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(sc:complex->B->B) z` THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM(check (fun th -> concl th =
          `(lam:(B->B)->complex)((sc:complex->B->B) z) = z`) th)]) THEN
      ASM_SIMP_TAC[] THEN USE_THEN "K" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]];
    X_GEN_TAC `j:I` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(tp:I->B->B) j IN TT` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
        check (fun th -> concl th = `(S:(B->B)->bool) SUBSET TT`)) THEN
      EXPAND_TAC "S" THEN REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(b:I->complex) j = (lam:(B->B)->complex)((tp:I->B->B) j)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        try fst(dest_var(fst(dest_forall(concl th)))) = "a"
        with Failure _ -> false)) THEN
      SUBGOAL_THEN `(j:I) IN idx` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `(tp:I->B->B) j` (ASSUME
       `!t. t IN TT ==> (t:B->B) y = e ((lam:(B->B)->complex) t) y`)) THEN
      FIRST_ASSUM(MP_TAC o SPEC `j:I` o check (fun th ->
        try fst(dest_var(fst(dest_forall(concl th)))) = "i" &&
            free_in `b:I->complex` (concl th)
        with Failure _ -> false)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(tp:I->B->B) j` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[] THEN USE_THEN "K" MATCH_MP_TAC THEN
      USE_THEN "SH" (MP_TAC o SPEC `j:I`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let SEQUENCE_COMPLEX_MODULE_CLAUSES = prove
 (`module complex_ring (product_module (:num) (\n. ring_module complex_ring)) /\
   group_carrier(FST(product_module (:num) (\n. ring_module complex_ring))) =
   (:num->complex) /\
   group_id(FST(product_module (:num) (\n. ring_module complex_ring))) =
   (\n. Cx(&0)) /\
   group_inv(FST(product_module (:num) (\n. ring_module complex_ring))) =
   (\x n. --(x n)) /\
   group_mul(FST(product_module (:num) (\n. ring_module complex_ring))) =
   (\x y n. x n + y n) /\
   SND(product_module (:num) (\n. ring_module complex_ring)) =
   (\a x n. a * x n)`,
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN REWRITE_TAC[MODULE_RING_MODULE];
    REWRITE_TAC[product_module; ring_module; PRODUCT_GROUP;
                RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[CARTESIAN_PRODUCT_UNIV];
    REWRITE_TAC[product_module; ring_module; PRODUCT_GROUP;
                RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; RESTRICTION_UNIV];
    REWRITE_TAC[product_module; ring_module; PRODUCT_GROUP; FUN_EQ_THM;
                RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; RESTRICTION_UNIV];
    REWRITE_TAC[product_module; ring_module; PRODUCT_GROUP; FUN_EQ_THM;
                RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; RESTRICTION_UNIV];
    REWRITE_TAC[product_module; ring_module; FUN_EQ_THM; SND;
                COMPLEX_RING_CLAUSES; RESTRICTION_UNIV]]);;

let GAMMA1_NEBENTYPUS_QCOEFF_LINEAR = prove
 (`!N w eps f g a b.
     ~(N = 0) /\ dirichlet_character N eps /\
     gamma1_has_nebentypus N w eps f /\ gamma1_has_nebentypus N w eps g
     ==> gamma1_has_nebentypus N w eps (\z. a * f z + b * g z) /\
         qcoefficient (&1) (\z. a * f z + b * g z) =
         (\n. a * qcoefficient (&1) f n + b * qcoefficient (&1) g n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `w:num`; `eps:num->complex`] FSPACE_CUSP_CHAR) THEN
    REWRITE_TAC[fspace; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GSYM GAMMA1_HAS_NEBENTYPUS_IFF_CHAR];
    MATCH_MP_TAC QCOEFF_WIDTH_LINEAR THEN
    MAP_EVERY EXISTS_TAC [`congruence_subgroup_1 N`; `w:num`] THEN
    REWRITE_TAC[LE_REFL; CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
    ASM_SMT_TAC[gamma1_has_nebentypus; CUSP_FORM_IMP_MODULAR_FORM]]);;

let GAMMA1_NEBENTYPUS_QCOEFF_SUBMODULE = prove
 (`!N w eps.
     ~(N = 0) /\ dirichlet_character N eps
     ==> submodule complex_ring
           (product_module (:num) (\n. ring_module complex_ring))
           {qcoefficient (&1) f | gamma1_has_nebentypus N w eps f}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `w:num`; `eps:num->complex`]
    GAMMA1_NEBENTYPUS_QCOEFF_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `gamma1_has_nebentypus N w eps (\z. Cx(&0))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `w:num`; `eps:num->complex`] FSPACE_CUSP_CHAR) THEN
    REWRITE_TAC[fspace; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GSYM GAMMA1_HAS_NEBENTYPUS_IFF_CHAR];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[submodule; subgroup_of; SEQUENCE_COMPLEX_MODULE_CLAUSES] THEN
  REWRITE_TAC[SUBSET_UNIV; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[FORALL_IN_GSPEC; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `\z:complex. Cx(&0)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`\z:complex. Cx(&0)`; `\z:complex. Cx(&0)`;
      `Cx(&0)`; `Cx(&0)`]) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; ETA_AX] THEN
    MESON_TAC[];
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    EXISTS_TAC `\z. --Cx(&1) * (f:complex->complex) z + Cx(&0) * f z` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:complex->complex`; `f:complex->complex`;
      `--Cx(&1)`; `Cx(&0)`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM] THEN
    GEN_TAC THEN CONV_TAC COMPLEX_RING;
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    EXISTS_TAC `\z. Cx(&1) * (f:complex->complex) z + Cx(&1) * g z` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:complex->complex`; `g:complex->complex`;
      `Cx(&1)`; `Cx(&1)`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM] THEN
    GEN_TAC THEN CONV_TAC COMPLEX_RING;
    X_GEN_TAC `a:complex` THEN X_GEN_TAC `f:complex->complex` THEN
    DISCH_TAC THEN
    EXISTS_TAC `\z. a * (f:complex->complex) z + Cx(&0) * f z` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:complex->complex`; `f:complex->complex`;
      `a:complex`; `Cx(&0)`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM] THEN
    GEN_TAC THEN CONV_TAC COMPLEX_RING]);;

let GAMMA1_NEBENTYPUS_QCOEFF_FINITELY_GENERATED = prove
 (`!N w eps.
     ~(N = 0) /\ dirichlet_character N eps
     ==> finitely_generated_module complex_ring
          (submodule_generated complex_ring
            (product_module (:num) (\n. ring_module complex_ring))
            {qcoefficient (&1) f | gamma1_has_nebentypus N w eps f})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `w:num`; `eps:num->complex`]
    GAMMA1_NEBENTYPUS_QCOEFF_SUBMODULE) THEN
  MP_TAC(ISPECL [`N:num`; `w:num`; `eps:num->complex`]
    GAMMA1_NEBENTYPUS_QCOEFF_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Q = {qcoefficient (&1) f | gamma1_has_nebentypus N w eps f}` THEN
  ABBREV_TAC `G0 = product_module (:num) (\n. ring_module complex_ring)` THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC `K =
      {n | 12 * n <=
       CARD (group_cosets modular_group (congruence_subgroup_1 N)) * w}` THEN
  SUBGOAL_THEN `FINITE(K:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
    `{n | n <=
      CARD (group_cosets modular_group (congruence_subgroup_1 N)) * w}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LE; SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`;
    `submodule_generated complex_ring (G0:(num->complex)group#
       (complex->(num->complex)->(num->complex))) Q`;
    `product_module (K:num->bool) (\n. ring_module complex_ring)`;
    `\x:num->complex. RESTRICTION K (\i. x i)`]
    MODULE_MONOMORPHISM_DIMENSION_LE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  SUBGOAL_THEN `module complex_ring (G0:(num->complex)group#
       (complex->(num->complex)->(num->complex)))` ASSUME_TAC THENL
   [EXPAND_TAC "G0" THEN REWRITE_TAC[SEQUENCE_COMPLEX_MODULE_CLAUSES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; MODULE_SUBMODULE_GENERATED;
               MODULE_PRODUCT_MODULE; MODULE_RING_MODULE] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_MODULE_EQ_PRODUCT_MODULE; GSYM free_module;
                 FINITELY_GENERATED_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Q:(num->complex)->bool) subgroup_of FST(G0:(num->complex)group#
       (complex->(num->complex)->(num->complex)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `FST(G0:(num->complex)group#
       (complex->(num->complex)->(num->complex)))`; `SND(G0:(num->complex)group#
       (complex->(num->complex)->(num->complex)))`; `Q:(num->complex)->bool`]
      SUBMODULE_IMP_SUBGROUP) THEN ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule_generated complex_ring G0 Q =
    (subgroup_generated (FST G0) Q,SND(G0:(num->complex)group#
       (complex->(num->complex)->(num->complex))))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
    REWRITE_TAC[submodule_generated; PAIR_EQ; PAIR] THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[module_monomorphism; group_monomorphism] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ c ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[PAIR] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
    MP_TAC(ISPECL [`complex_ring`; `G0:(num->complex)group#
       (complex->(num->complex)->(num->complex))`;
      `\n:num. ring_module complex_ring`; `\i:num x:num->complex. x i`;
      `K:num->bool`] MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "G0" THEN
    REWRITE_TAC[product_module; ring_module; module_homomorphism;
                group_homomorphism; PRODUCT_GROUP; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE; IN_UNIV;
                CARTESIAN_PRODUCT_UNIV; RESTRICTION_UNIV];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`complex_ring`;
      `subgroup_generated (FST(G0:(num->complex)group#
       (complex->(num->complex)->(num->complex)))) Q`;
      `SND(G0:(num->complex)group#(complex->(num->complex)->(num->complex)))`;
      `FST(product_module (K:num->bool) (\n. ring_module complex_ring))`;
      `SND(product_module (K:num->bool) (\n. ring_module complex_ring))`;
      `\x:num->complex. RESTRICTION K (\i. x i)`]
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  EXPAND_TAC "Q" THEN REWRITE_TAC[FORALL_IN_GSPEC; IMP_CONJ;
    RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `f1:complex->complex` THEN DISCH_TAC THEN
  X_GEN_TAC `f2:complex->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`f1:complex->complex`; `f2:complex->complex`;
    `Cx(&1)`; `--Cx(&1)`] o check (fun th ->
      try fst(dest_var(fst(dest_forall(concl th)))) = "f"
      with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 N`; `w:num`;
    `\z. Cx(&1) * (f1:complex->complex) z + --Cx(&1) * f2 z`; `1`]
    STURM_ARITHMETIC) THEN
  ASM_SIMP_TAC[GAMMA1_SL2Z_ARITHMETIC; LE_REFL;
               CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[gamma1_has_nebentypus; CUSP_FORM_IMP_MODULAR_FORM];
      X_GEN_TAC `n:num` THEN REWRITE_TAC[MULT_CLAUSES] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (is_forall o concl) o
        check (fun th -> free_in `K:num->bool` (concl th))) THEN
      EXPAND_TAC "K" THEN ASM_REWRITE_TAC[IN_ELIM_THM; MULT_CLAUSES] THEN
      CONV_TAC COMPLEX_RING];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`&1:real`;
      `\z. Cx(&1) * (f1:complex->complex) z + --Cx(&1) * f2 z`;
      `\z. Cx(&0) * (f1:complex->complex) z + Cx(&0) * f1 z`]
      QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!g a b. gamma1_has_nebentypus N w eps g
              ==> qcoefficient (&1) (\z. a * (f1:complex->complex) z + b * g z)
                  =
                  (\n. a * qcoefficient (&1) f1 n + b * qcoefficient (&1) g n)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`N:num`; `w:num`; `eps:num->complex`;
        `f1:complex->complex`; `g:complex->complex`; `a:complex`; `b:complex`]
        GAMMA1_NEBENTYPUS_QCOEFF_LINEAR) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try let l,r = dest_eq(concl th) in
          is_abs(rand l) && is_abs(rand r) && rator l = rator r
      with Failure _ -> false)) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o C AP_THM `x:num`) THEN REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING]);;

let GAMMA1_NEBENTYPUS_WEIGHT_ZERO_QCOEFF = prove
 (`!N (eps:num->complex) (f:complex->complex).
     ~(N = 0) /\ dirichlet_character N eps /\ gamma1_has_nebentypus N 0 eps f
     ==> !n. qcoefficient (&1) f n = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 N`; `0`; `f:complex->complex`; `1`]
    STURM_ARITHMETIC) THEN
  ASM_SIMP_TAC[GAMMA1_SL2Z_ARITHMETIC; LE_REFL;
               CONGRUENCE_SUBGROUP_1_TRANSLATION;
               MULT_CLAUSES; ARITH_RULE `12 * n <= 0 <=> n = 0`] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[gamma1_has_nebentypus; CUSP_FORM_IMP_MODULAR_FORM];
      GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
      ASM_MESON_TAC[gamma1_has_nebentypus; CUSP_FORM_GAMMA1_QCOEFF_0]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`&1:real`; `f:complex->complex`;
    `\z. Cx(&0) * (f:complex->complex) z + Cx(&0) * f z`]
    QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`N:num`; `0`; `eps:num->complex`; `f:complex->complex`;
    `f:complex->complex`; `Cx(&0)`; `Cx(&0)`]
    GAMMA1_NEBENTYPUS_QCOEFF_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID]);;

let SEQUENCE_SUBMODULE_RESIDUAL_EIGEN_LIFT = prove
 (`!(Q:(num->complex)->bool) (tp:I->(num->complex)->num->complex) idx J R
    (kf:K ring) ph (h:num->complex) (alpha:I->complex).
     submodule complex_ring
       (product_module (:num) (\n. ring_module complex_ring)) Q /\
     finitely_generated_module complex_ring
      (submodule_generated complex_ring
        (product_module (:num) (\n. ring_module complex_ring)) Q) /\
     (!i x. i IN idx /\ x IN Q ==> tp i x IN Q) /\
     (!i x y. i IN idx /\ x IN Q /\ y IN Q
              ==> tp i (\n. x n + y n) = (\n. tp i x n + tp i y n)) /\
     (!i a x. i IN idx /\ x IN Q
              ==> tp i (\n. a * x n) = (\n. a * tp i x n)) /\
     (!i j x. i IN idx /\ j IN idx /\ x IN Q
              ==> tp i (tp j x) = tp j (tp i x)) /\
     J SUBSET idx /\ R subring_of complex_ring /\ field kf /\
     ring_homomorphism(subring_generated complex_ring R,kf) ph /\
     h IN Q /\ (!n. h n IN R) /\ (?n. ~(ph(h n) = ring_0 kf)) /\
     (!j. j IN J
          ==> (!x. x IN Q /\ (!n. x n IN R) ==> !n. tp j x n IN R) /\
              (!x. x IN Q /\ (!n. x n IN R) /\ (!n. ph(x n) = ring_0 kf)
                   ==> !n. ph(tp j x n) = ring_0 kf) /\
              alpha j IN R /\
              (!n. ph(tp j h n) = ring_mul kf (ph(alpha j)) (ph(h n))))
     ==> ?y b. y IN Q /\ ~(y = (\n. Cx(&0))) /\
               (!i n. i IN idx ==> tp i y n = b i * y n) /\
               ?R' ph'. R' subring_of complex_ring /\
                        ring_homomorphism
                         (subring_generated complex_ring R',kf) ph' /\
                        (!z. z IN R ==> z IN R' /\ ph' z = ph z) /\
                        !j. j IN J ==> b j IN R' /\ ph'(b j) = ph(alpha j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC SEQUENCE_COMPLEX_MODULE_CLAUSES THEN STRIP_TAC THEN
  ABBREV_TAC `M = submodule_generated complex_ring
      (product_module (:num) (\n. ring_module complex_ring)) Q` THEN
  SUBGOAL_THEN
   `module complex_ring
      (M:(num->complex)group#(complex->(num->complex)->num->complex)) /\
    group_carrier(FST M) = (Q:(num->complex)->bool) /\
    group_id(FST M) = (\n. Cx(&0)) /\
    group_mul(FST M) = (\x y n. x n + y n) /\ SND M = (\a x n. a * x n)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    ASM_SIMP_TAC[MODULE_SUBMODULE_GENERATED; CARRIER_SUBMODULE_GENERATED;
                 MODULE_SPAN_EQ_SELF; SUBMODULE_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?(G:(num->complex)group) (e:complex->(num->complex)->num->complex).
      M = (G,e)`
  STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN
   `!x y. x IN (Q:(num->complex)->bool) /\ y IN Q ==> (\n. x n + y n) IN Q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:(num->complex)group`; `x:num->complex`;
                   `y:num->complex`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:complex) x. x IN (Q:(num->complex)->bool) ==> (\n. a * x n) IN Q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `G:(num->complex)group`;
                   `\a (x:num->complex) n. a * x n`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(num->complex)group`;
    `\a (x:num->complex) n. a * x n`;
    `\n (x:num->complex). x n`;
    `\i. RESTRICTION Q ((tp:I->(num->complex)->num->complex) i)`;
    `idx:I->bool`; `J:I->bool`; `R:complex->bool`; `kf:K ring`;
    `ph:complex->K`; `h:num->complex`; `alpha:I->complex`]
    DS_RESIDUAL_EIGEN_LIFT) THEN
  ASM_SIMP_TAC[CARRIER_HOM_MODULE; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL;
               REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
               module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
               FORALL_IN_IMAGE; RESTRICTION; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN TRY(ASM_SMT_TAC[]) THEN NO_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->complex` (X_CHOOSE_THEN `b:I->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC [`y:num->complex`; `b:I->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `m:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:I` o
    check (fun th -> free_in `b:I->complex` (concl th))) THEN
  ASM_SIMP_TAC[FUN_EQ_THM]);;

let HECKEWCOEFF_PRIME_FORMULA = prove
 (`!N (eps:num->complex) p w (c:num->complex) n.
     dirichlet_character N eps /\ prime p
     ==> heckewcoeff eps p w c n =
         c(p * n) + eps p * Cx(&p) pow (w - 1) *
         (if p divides n then c(n DIV p) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(eps:num->complex) 1 = Cx(&1) /\ (!a b. eps(a * b) = eps a * eps b)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1; dirichlet_character];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`eps:num->complex`; `p:num`; `1`; `w:num`;
                 `c:num->complex`; `n:num`] HECKEWCOEFF_PRIME_SPLIT) THEN
  ASM_REWRITE_TAC[EXP_1; LE_REFL; SUB_REFL; EXP] THEN
  ASM_SIMP_TAC[HECKEWCOEFF_ONE_N] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The main statement (g <> 0 is ?n. qcoefficient g n <> 0).                 *)
(* ------------------------------------------------------------------------- *)

the_interface := dsreseigen_saved_interface;;
