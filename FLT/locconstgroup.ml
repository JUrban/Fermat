(* ========================================================================= *)
(* Locally constant functions on topological groups.                         *)
(*                                                                           *)
(* Declarations:                                                             *)
(*   LOCALLY_CONSTANT_COMPACT_SUPPORT_BIINVARIANT                            *)
(* ========================================================================= *)

needs "Multivariate/profinite_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* A locally constant function f on a topological group whose support (the   *)
(* closure of the set where f differs from a fixed value z) is compact is    *)
(* invariant under multiplication on both sides by the elements of some      *)
(* open neighbourhood V of the identity: f(u * g * u') = f g for u, u' in V. *)
(* ------------------------------------------------------------------------- *)

let LOCALLY_CONSTANT_COMPACT_SUPPORT_BIINVARIANT =
  let LEMMA_THREEFOLD_454 = prove
   (`!(G:A group) (top:A topology) (f:A->B) (g:A).
       topological_group G top /\
       (!x. x IN group_carrier G
            ==> ?U. open_in top U /\ x IN U /\ !y. y IN U ==> f y = f x) /\
       g IN group_carrier G
       ==> ?V. open_in top V /\ group_id G IN V /\
               !u v w. u IN V /\ v IN V /\ w IN V
                       ==> f(group_mul G (group_mul G (group_mul G u v) g) w) =
                           f g`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_group]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `U:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `continuous_map (prod_topology top (prod_topology top top),top)
        (\p:A#A#A. group_mul G (group_mul G (group_mul G (FST p) (FST(SND p)))
                     (g:A)) (SND(SND p)))`
    MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL
           [REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST];
            REWRITE_TAC[CONTINUOUS_MAP_OF_SND; CONTINUOUS_MAP_FST]];
          ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST]];
        REWRITE_TAC[CONTINUOUS_MAP_OF_SND; CONTINUOUS_MAP_SND]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `U:A->bool` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      OPEN_IN_CONTINUOUS_MAP_PREIMAGE)) THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [OPEN_IN_PROD_TOPOLOGY_ALT] THEN
    DISCH_THEN(MP_TAC o SPECL
      [`group_id G:A`; `(group_id G:A,group_id G:A)`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_MUL];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u1:A->bool` (X_CHOOSE_THEN `v1:A#A->bool`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_IN_PROD_TOPOLOGY_ALT]) THEN
    DISCH_THEN(MP_TAC o SPECL [`group_id G:A`; `group_id G:A`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u2:A->bool` (X_CHOOSE_THEN `u3:A->bool`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `u1 INTER u2 INTER u3:A->bool` THEN
    REWRITE_TAC[IN_INTER] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[OPEN_IN_INTER]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`; `w:A`] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE
      [SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM]) THEN
    ASM_MESON_TAC[]) in
  let LEMMA_CONJ_454 = prove
   (`!(G:A group) u g u'.
       u IN group_carrier G /\ g IN group_carrier G /\ u' IN group_carrier G
       ==> group_mul G (group_mul G (group_inv G u)
             (group_mul G (group_mul G u g) u')) (group_inv G u') = g`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_LID]) in
  prove
   (`!(G:A group) (top:A topology) (f:A->B) (z:B).
       topological_group G top /\
       (!x. x IN group_carrier G
            ==> ?U. open_in top U /\ x IN U /\ !y. y IN U ==> f y = f x) /\
       compact_in top (top closure_of {x | x IN group_carrier G /\ ~(f x = z)})
       ==> ?V. open_in top V /\ group_id G IN V /\
               !u u' g. u IN V /\ u' IN V /\ g IN group_carrier G
                        ==> f(group_mul G (group_mul G u g) u') = f g`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `ks = top closure_of
            {x:A | x IN group_carrier G /\ ~((f:A->B) x = z)}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
     [ASM_SMT_TAC[topological_group]; ALL_TAC] THEN
    SUBGOAL_THEN `(ks:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `f:A->B`]
      LEMMA_THREEFOLD_454) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `nb:A->A->bool` (LABEL_TAC "nb") o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    SUBGOAL_THEN
     `?t:A->bool. FINITE t /\ t SUBSET ks /\
        !x. x IN ks ==> ?k. k IN t /\ x IN group_carrier G /\
                            group_mul G x (group_inv G k) IN nb k`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `compact_in top (ks:A->bool)` THEN
      REWRITE_TAC[compact_in] THEN
      DISCH_THEN(MP_TAC o SPEC
       `IMAGE (\k:A. {x | x IN group_carrier G /\
                          group_mul G x (group_inv G k) IN nb k}) ks` o
       CONJUNCT2) THEN
      REWRITE_TAC[EXISTS_FINITE_SUBSET_IMAGE; FORALL_IN_IMAGE] THEN
      REWRITE_TAC[UNIONS_IMAGE; SUBSET; IN_ELIM_THM] THEN
      ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      CONJ_TAC THEN X_GEN_TAC `k:A` THEN DISCH_TAC THEN
      (SUBGOAL_THEN `(k:A) IN group_carrier G` ASSUME_TAC THENL
        [ASM_SMT_TAC[SUBSET]; ALL_TAC]) THENL
       [MP_TAC(ISPECL [`\x:A. group_mul G x (group_inv G k:A)`;
                       `top:A topology`;
                       `top:A topology`; `(nb:A->A->bool) k`]
          OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
          ASM_SIMP_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST; GROUP_INV];
          ASM_SMT_TAC[]];
        EXISTS_TAC `k:A` THEN ASM_SIMP_TAC[GROUP_MUL_RINV] THEN
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!k:A. k IN t ==> k IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?V0:A->bool. open_in top V0 /\ group_id G IN V0 /\
                   V0 SUBSET group_carrier G /\
                   !k:A. k IN t ==> V0 SUBSET (nb:A->A->bool) k`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `INTERS(group_carrier G INSERT IMAGE (nb:A->A->bool) t)` THEN
      REWRITE_TAC[SUBSET; IN_INTERS; FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_IN_INTERS THEN
        ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY;
                     FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[OPEN_IN_TOPSPACE];
        ALL_TAC] THEN
      REWRITE_TAC[GROUP_ID] THEN CONJ_TAC THENL
       [X_GEN_TAC `k:A` THEN DISCH_TAC THEN
        USE_THEN "nb" (MP_TAC o SPEC `k:A`) THEN ASM_SIMP_TAC[];
        MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!h a b k:A. k IN t /\ h IN group_carrier G /\
                  group_mul G h (group_inv G k) IN nb k /\ a IN V0 /\ b IN V0
                  ==> (f:A->B)(group_mul G (group_mul G a h) b) = f h`
    (LABEL_TAC "hU") THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(k:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(a:A) IN nb (k:A) /\ (b:A) IN (nb:A->A->bool) k /\
                    a IN group_carrier G /\ b IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN
       `?v:A. v IN nb k /\ v IN group_carrier G /\ h = group_mul G v k`
      (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THENL
       [EXISTS_TAC `group_mul G h (group_inv G k):A` THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                     GROUP_MUL_RID];
        ALL_TAC] THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      REMOVE_THEN "nb" (MP_TAC o SPEC `k:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      DISCH_THEN(fun th ->
        MP_TAC(SPECL [`group_id G:A`; `v:A`; `group_id G:A`] th) THEN
        MP_TAC(SPECL [`a:A`; `v:A`; `b:A`] th)) THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID; GROUP_MUL; GROUP_ID;
                   GROUP_MUL_ASSOC];
      ALL_TAC] THEN
    EXISTS_TAC `(V0:A->bool) INTER
                {x | x IN group_carrier G /\ group_inv G x IN V0}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`\x:A. group_inv G x:A`; `top:A topology`;
                     `top:A topology`;
                     `V0:A->bool`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID];
      ASM_SIMP_TAC[IN_INTER; IN_ELIM_THM; GROUP_INV_ID; GROUP_ID];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `u':A`; `g:A`] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:A) IN group_carrier G /\ (u':A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_CASES_TAC
     `?k:A. k IN t /\ group_mul G g (group_inv G k) IN nb k` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `k:A` STRIP_ASSUME_TAC) THEN
      USE_THEN "hU" MATCH_MP_TAC THEN EXISTS_TAC `k:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC
     `?k:A. k IN t /\
            group_mul G (group_mul G (group_mul G u g) u') (group_inv G k)
            IN nb k`
    THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `k:A` STRIP_ASSUME_TAC) THEN
      USE_THEN "hU" (MP_TAC o SPECL
       [`group_mul G (group_mul G u g) u':A`; `group_inv G u:A`;
        `group_inv G u':A`; `k:A`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `u:A`; `g:A`; `u':A`] LEMMA_CONJ_454) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN group_carrier G /\ ~(x IN ks) ==> (f:A->B) x = z`
    (LABEL_TAC "out") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`top:A topology`;
        `{x:A | x IN group_carrier G /\ ~((f:A->B) x = z)}`]
      CLOSURE_OF_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((g:A) IN ks) /\ ~(group_mul G (group_mul G u g) u' IN ks)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "out" (MP_TAC o SPEC `g:A`) THEN
    USE_THEN "out" (MP_TAC o SPEC `group_mul G (group_mul G u g) u':A`) THEN
    ASM_SIMP_TAC[GROUP_MUL]);;
