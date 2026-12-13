(* ========================================================================= *)
(* Common eigenvectors of commuting endomorphisms.                           *)
(* If k is an algebraically closed field and M is a nonzero finitely         *)
(* generated k-module, then any family t of k-endomorphisms of M that        *)
(* commute pairwise has a common eigenvector: a nonzero v in M and           *)
(* eigenvalues chi i in k with t i v = chi i * v for every i                 *)
(* (MODULE_ENDOMORPHISMS_PAIRWISE_COMMON_EIGENVECTOR). The proof is by       *)
(* induction on the dimension of M: if some t i is not a scalar, the         *)
(* eigenspace of one of its eigenvalues (MODULE_ENDOMORPHISM_EIGENVECTOR) is *)
(* a nonzero proper submodule that every t j maps into itself, and it has    *)
(* smaller dimension (SUBMODULE_DIMENSION_EQ_IMP_CARRIER).                   *)
(* ========================================================================= *)

needs "Library/representations.ml";;

let MODULE_ENDOMORPHISMS_PAIRWISE_COMMON_EIGENVECTOR =
  let commoneigen_ind = prove
   (`!k n (G:B group) (e:A->B->B) (t:I->B->B).
          algebraically_closed_field k /\ module k (G,e) /\
          finitely_generated_module k (G,e) /\ ~trivial_group G /\
          module_dimension k (G,e) = n /\
          (!i. module_homomorphism k ((G,e),(G,e)) (t i)) /\
          (!i j x. x IN group_carrier G ==> t i (t j x) = t j (t i x))
          ==> ?chi v. v IN group_carrier G /\ ~(v = group_id G) /\
                      !i. chi i IN ring_carrier k /\ t i v = e (chi i) v`,
    GEN_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`; `t:I->B->B`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. (!x. x IN group_carrier G ==> (t:I->B->B) i x IN group_carrier G) /\
          (!a x. a IN ring_carrier k /\ x IN group_carrier G
                 ==> t i ((e:A->B->B) a x) = e a (t i x))`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:I` THEN
      MP_TAC(SPEC `i:I` (ASSUME
       `!i. module_homomorphism k ((G:B group,e:A->B->B),(G,e))
                                  ((t:I->B->B) i)`)) THEN
      SIMP_TAC[module_homomorphism; group_homomorphism; SUBSET;
               FORALL_IN_IMAGE];
      ALL_TAC] THEN
    ASM_CASES_TAC
     `!i. ?c. c IN ring_carrier k /\
              !x. x IN group_carrier G ==> (t:I->B->B) i x = (e:A->B->B) c x`
    THENL
     [FIRST_X_ASSUM(X_CHOOSE_TAC `chi:I->A` o REWRITE_RULE[SKOLEM_THM]) THEN
      EXISTS_TAC `chi:I->A` THEN
      UNDISCH_TAC `~trivial_group(G:B group)` THEN
      REWRITE_TAC[trivial_group] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (SET_RULE
       `~(s = {a:B}) ==> a IN s ==> ?v. v IN s /\ ~(v = a)`)) THEN
      REWRITE_TAC[GROUP_ID] THEN MATCH_MP_TAC MONO_EXISTS THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `i0:I` o
      REWRITE_RULE[NOT_FORALL_THM; NOT_EXISTS_THM]) THEN
    MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`; `(t:I->B->B) i0`]
      MODULE_ENDOMORPHISM_EIGENVECTOR) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `v0:B` STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC
     `E = {x | x IN group_carrier G /\ (t:I->B->B) i0 x = (e:A->B->B) c x}` THEN
    SUBGOAL_THEN `submodule k (G:B group,e:A->B->B) E` ASSUME_TAC THENL
     [EXPAND_TAC "E" THEN
      MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`;
                     `(G:B group,e:A->B->B)`;
                     `(t:I->B->B) i0`; `(e:A->B->B) c`]
        SUBMODULE_EQUALIZER) THEN
      ASM_SIMP_TAC[FST; MODULE_HOMOMORPHISM_SCALAR];
      ALL_TAC] THEN
    SUBGOAL_THEN `E SUBSET group_carrier(G:B group) /\ ~(E = group_carrier G)`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "E" THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(v0:B) IN E` ASSUME_TAC THENL
     [EXPAND_TAC "E" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `E subgroup_of (G:B group)` ASSUME_TAC THENL
     [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`; `E:B->bool`]
      SUBMODULE_GENERATED_OF_SUBMODULE) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
    SUBGOAL_THEN `module k (subgroup_generated (G:B group) E,(e:A->B->B))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC MODULE_SUBMODULE_GENERATED THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(subgroup_generated (G:B group) E,(e:A->B->B))`;
                   `(G:B group,e:A->B->B)`; `\x:B. x`]
      MODULE_MONOMORPHISM_DIMENSION_LE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
      MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`; `E:B->bool`]
        MODULE_MONOMORPHISM_SUBMODULE_INCLUSION) THEN
      REWRITE_TAC[FST; SND];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `module_dimension k (subgroup_generated (G:B group) E,(e:A->B->B)) < n`
    ASSUME_TAC THENL
     [REWRITE_TAC[LT_LE] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `E:B->bool`]
        SUBMODULE_DIMENSION_EQ_IMP_CARRIER) THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `module_dimension k (subgroup_generated (G:B group) E,(e:A->B->B))`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`subgroup_generated G (E:B->bool)`; `e:A->B->B`; `t:I->B->B`]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[trivial_group] THEN
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                     CONJUNCT2 SUBGROUP_GENERATED] THEN
        ASM SET_TAC[];
        X_GEN_TAC `i:I` THEN
        MP_TAC(ISPECL [`k:A ring`;
                       `(subgroup_generated (G:B group) E,(e:A->B->B))`;
                       `(G:B group,e:A->B->B)`; `E:B->bool`; `(t:I->B->B) i`]
          MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
        REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`;
                         `(G:B group,e:A->B->B)`; `E:B->bool`; `(t:I->B->B) i`]
            MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
          ASM_REWRITE_TAC[FST; SND];
          ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
          EXPAND_TAC "E" THEN REWRITE_TAC[IN_ELIM_THM] THEN
          X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
          ASM_MESON_TAC[]];
        ASM_SMT_TAC[SUBSET]];
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      MATCH_MP_TAC MONO_EXISTS THEN ASM SET_TAC[]]) in
  prove
   (`!k (M:B group#(A->B->B)) (t:I->B->B).
          algebraically_closed_field k /\ module k M /\
          finitely_generated_module k M /\ ~trivial_group(FST M) /\
          (!i. module_homomorphism k (M,M) (t i)) /\
          (!i j x. ~(i = j) /\ x IN group_carrier(FST M)
                   ==> t i (t j x) = t j (t i x))
          ==> ?chi v. v IN group_carrier(FST M) /\ ~(v = group_id(FST M)) /\
                      !i. chi i IN ring_carrier k /\ t i v = SND M (chi i) v`,
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC
     [`k:A ring`; `G:B group`; `e:A->B->B`; `t:I->B->B`] THEN
    STRIP_TAC THEN MATCH_MP_TAC commoneigen_ind THEN
    EXISTS_TAC `module_dimension k (G:B group,e:A->B->B)` THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`i:I`; `j:I`; `x:B`] THEN
    ASM_CASES_TAC `i:I = j` THEN ASM_SIMP_TAC[]);;
