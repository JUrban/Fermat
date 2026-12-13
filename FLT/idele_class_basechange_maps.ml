(* ========================================================================= *)
(* Base change of idele classes in a tower of Galois extensions of number    *)
(* fields: the restriction of automorphisms and the map of idele class       *)
(* groups.                                                                   *)
(*                                                                           *)
(* Let k -> l -> l' be number fields with l/k and l'/k Galois. The           *)
(* restriction pi : Gal(l'/k) -> Gal(l/k) (written with a choice term) is an *)
(* epimorphism with kernel Gal(l'/l), and the orders and degrees multiply    *)
(* (GALOIS_GROUP_RESTRICTION_CHOICE). The base change iota of idele classes, *)
(* which sends a class to the class of the transport of a representative, is *)
(* a monomorphism of modules onto the invariants of Gal(l'/l), compatible    *)
(* with pi (IDELE_CLASS_BASECHANGE_MAP), and it sends the class of an idele  *)
(* to the class of its transport (IDELE_CLASS_BASECHANGE_MAP_COSET).         *)
(*                                                                           *)
(* The three theorems are those of FLT/ideleclass_basechange.ml,             *)
(* restated with the same names and proofs (that file goes on to the base    *)
(* change of invariant systems), with the lemma                              *)
(* GALOIS_GROUP_RESTRICTION_EMBEDDING_ONTO of FLT/ideleclass_pgroup.ml       *)
(* that the first of them reads.                                             *)
(* ========================================================================= *)

let idele_class_basechange_maps_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ideleclass_descent.ml";;
type_invention_error := false;;
needs "FLT/idele_frobenius.ml";;
type_invention_error := idele_class_basechange_maps_saved_tie;;

let idele_class_basechange_maps_saved_interface = !the_interface;;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Automorphisms of a Galois extension restrict onto those of a Galois       *)
(* subextension (for an embedding that need not be an inclusion).            *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_RESTRICTION_EMBEDDING_ONTO = prove
 (`!(k:A ring) (l:B ring) (M:C ring) h j.
        galois_extension(k,l) h /\ normal_extension(k,M) ((j:B->C) o h) /\
        field M /\ ring_homomorphism(l,M) j
        ==> ?r. group_epimorphism
                 (galois_group(k,M) ((j:B->C) o h),galois_group(k,l) h) r /\
                (!g y. g IN group_carrier(galois_group(k,M) (j o h)) /\
                       y IN ring_carrier l
                       ==> g(j y) = j(r g y)) /\
                (!g. g IN group_carrier(galois_group(k,M) (j o h))
                     ==> (r g = I <=>
                          g IN group_carrier(galois_group(l,M) j)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_NORMAL_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP NORMAL_IMP_FIELD_EXTENSION o check (fun th ->
      concl th = `normal_extension(k:A ring,l:B ring) h`)) THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `(j:B->C) o (h:A->B)`; `I:A->A`; `j:B->C`;
                 `k:A ring`; `l:B ring`; `k:A ring`; `M:C ring`]
    GALOIS_GROUP_RESTRICTION_EMBEDDING) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; I_THM; o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(C->C)->B->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `r:(C->C)->B->B` THEN ASM_REWRITE_TAC[group_epimorphism] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k,M) ((j:B->C) o (h:A->B)))
        ==> (r:(C->C)->B->B) g IN group_carrier(galois_group(k,l) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(galois_group(k,M) ((j:B->C) o (h:A->B)),
                                    galois_group(k,l) h) (r:(C->C)->B->B)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `I IN group_carrier(galois_group(k:A ring,l:B ring) h)`
  ASSUME_TAC THENL [SMT_TAC[GROUP_ID; GALOIS_GROUP]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `t:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `M:C ring`]
      RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
    DISCH_THEN(X_CHOOSE_THEN `ji:C->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_homomorphism(l:B ring,l) t` ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(j:B->C) o (h:A->B)`; `(j:B->C) o (t:B->B) o (ji:C->B)`;
                   `k:A ring`; `M:C ring`; `IMAGE (j:B->C) (ring_carrier l)`]
      GALOIS_GROUP_EXTEND_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[IMAGE_o] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
        ASM_SMT_TAC[ring_homomorphism];
        MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
        SUBGOAL_THEN `(h:A->B) x IN ring_carrier l` ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
        ASM_SMT_TAC[GALOIS_GROUP_FIXES]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:C->C` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `f:C->C` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) `j:B->C`)) (concl th) &&
      not(can (find_term ((=) `r:(C->C)->B->B`)) (concl th)))) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:C->C`; `y:B`] o check (fun th ->
      is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) `r:(C->C)->B->B`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `(j:B->C) y IN IMAGE j (ring_carrier l)` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[o_THM];
    X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [CONJUNCT1 GALOIS_GROUP] o
      check (fun th -> concl th =
        `g IN group_carrier(galois_group(k,M) ((j:B->C) o (h:A->B)))`)) THEN
    REWRITE_TAC[IN_ELIM_THM; CONJUNCT1 GALOIS_GROUP] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`g:C->C`; `y:B`] o check (fun th ->
        is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `r:(C->C)->B->B`)) (concl th))) THEN
      ASM_REWRITE_TAC[I_THM];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `j:B->C`)) (concl th) &&
        not(can (find_term ((=) `r:(C->C)->B->B`)) (concl th)))) THEN
      ASM_SIMP_TAC[I_THM] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`g:C->C`; `y:B`] o check (fun th ->
        is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `r:(C->C)->B->B`)) (concl th))) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]]);;

(* ------------------------------------------------------------------------- *)
(* The restriction pi and the base change iota of idele classes.             *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_RESTRICTION_CHOICE = prove
 (`!k:A ring l:B ring l':B ring h j.
        number_field k /\ number_field l /\ number_field l' /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(l,l') j /\
        galois_extension(k,l) h /\ galois_extension(k,l') (j o h)
        ==> group_epimorphism(galois_group(k,l') ((j:B->B) o (h:A->B)),
                              galois_group(k,l) (h:A->B))
          (\s. @t. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
                !y. y IN ring_carrier l ==> (j:B->B)(t y) = s(j y)) /\
            (!s. s IN group_carrier(galois_group(k,l') ((j:B->B) o (h:A->B)))
                 ==> (\s. @t. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
                !y. y IN ring_carrier l ==> (j:B->B)(t y) = s(j y)) s IN
                  group_carrier(galois_group(k,l) (h:A->B)) /\
                     !y. y IN ring_carrier l ==>
                       j((\s. @t. t IN group_carrier(galois_group(k,l)
                                                     (h:A->B)) /\
                !y. y IN ring_carrier l ==> (j:B->B)(t y) = s(j y)) s
                  y) = s(j y)) /\
            (!s. s IN group_carrier(galois_group(k,l') ((j:B->B) o (h:A->B)))
                 ==> ((\s. @t. t IN group_carrier(galois_group(k,l) (h:A->B))
                   /\
                !y. y IN ring_carrier l ==> (j:B->B)(t y) = s(j y)) s = I <=>
                  s IN group_carrier(galois_group(l,l') (j:B->B)))) /\
            group_carrier(galois_group(l,l') (j:B->B)) normal_subgroup_of
              galois_group(k,l') ((j:B->B) o (h:A->B)) /\
            galois_extension(l,l') j /\
            FINITE(group_carrier(galois_group(k,l') ((j:B->B) o (h:A->B)))) /\
            CARD(group_carrier(galois_group(k,l') ((j:B->B) o (h:A->B)))) =
            CARD(group_carrier(galois_group(k,l) (h:A->B))) *
              CARD(group_carrier(galois_group(l,l') (j:B->B))) /\
            extension_degree(l,l') j =
              CARD(group_carrier(galois_group(l,l') (j:B->B)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP NUMBER_FIELD_IMP_FIELD
    (ASSUME t))) [`number_field(k:A ring)`; `number_field(l:B ring)`;
                  `number_field(l':B ring)`] THEN
  SUBGOAL_THEN `ring_monomorphism(l:B ring,l':B ring) j /\
                ring_monomorphism(k:A ring,l) h`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(l:B ring,l':B ring) j` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`h:A->B`; `j:B->B`] GALOIS_EXTENSION_INTERMEDIATE)
     THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':B ring`; `h:A->B`; `j:B->B`]
    GALOIS_GROUP_RESTRICTION_EMBEDDING_ONTO) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(B->B)->(B->B)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(k,l') ((j:B->B) o (h:A->B))) ==>
    (@t. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
                !y. y IN ring_carrier l ==> (j:B->B)(t y) = s(j y)) = r s`
  (LABEL_TAC "pr") THENL
   [X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(r:(B->B)->(B->B)) s IN
                  group_carrier(galois_group(k,l) (h:A->B))` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                  [group_epimorphism]) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `t:B->B` THEN REWRITE_TAC[] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
      MP_TAC(ASSUME `(t:B->B) IN
                     group_carrier(galois_group(k,l) (h:A->B))`) THEN
      MP_TAC(ASSUME `(r:(B->B)->(B->B)) s IN
                     group_carrier(galois_group(k,l) (h:A->B))`) THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rp") (K ALL_TAC)) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tp") (K ALL_TAC)) THEN
      ASM_CASES_TAC `(y:B) IN ring_carrier l` THENL
       [UNDISCH_TAC `ring_monomorphism(l:B ring,l':B ring) j` THEN
        REWRITE_TAC[ring_monomorphism] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "tp" (fun th -> ASM_SIMP_TAC[MATCH_MP PERMUTES_IN_IMAGE
           th]);
          USE_THEN "rp" (fun th -> ASM_SIMP_TAC[MATCH_MP PERMUTES_IN_IMAGE
            th]);
          ASM_SIMP_TAC[]];
        USE_THEN "tp" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [permutes]) THEN
        USE_THEN "rp" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [permutes]) THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_epimorphism(galois_group(k,l') ((j:B->B) o (h:A->B)),
                                  galois_group(k,l) (h:A->B))
                (\s. @t. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
                !y. y IN ring_carrier l ==> (j:B->B)(t y) = s(j y))`
                  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_EPIMORPHISM_EQ THEN
    EXISTS_TAC `r:(B->B)->(B->B)` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pr" (fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,l':B ring) ((j:B->B) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l') ((j:B->B) o
    (h:A->B))))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    MP_TAC(ISPECL [`k:A ring`; `l':B ring`; `(j:B->B) o (h:A->B)`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(galois_group(l,l') (j:B->B)) SUBSET
                group_carrier(galois_group(k,l') ((j:B->B) o (h:A->B)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GALOIS_GROUP; SUBSET; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel(galois_group(k,l') ((j:B->B) o (h:A->B)),galois_group(k,l)
                 (h:A->B)) (\s. @t. t IN
                            group_carrier(galois_group(k,l) (h:A->B)) /\
                !y. y IN ring_carrier l ==> (j:B->B)(t y) = s(j y)) =
                  group_carrier(galois_group(l,l') (j:B->B))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM;
                CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    X_GEN_TAC `s:B->B` THEN
    ASM_CASES_TAC `(s:B->B) IN
                   group_carrier(galois_group(k,l') ((j:B->B) o (h:A->B)))`
                     THEN
    ASM_REWRITE_TAC[] THENL
     [USE_THEN "pr" (fun th -> ASM_SIMP_TAC[th]);
      ASM SET_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[group_epimorphism; group_homomorphism; SUBSET;
                  FUN_IN_IMAGE];
    X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
    DISCH_THEN(MP_TAC o SPEC `s:B->B`) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM;
                CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN
    ASM_SMT_TAC[group_epimorphism];
    MP_TAC(ISPECL [`galois_group(k,l') ((j:B->B) o (h:A->B))`;
                   `galois_group(k,l) (h:A->B)`;
                   `(\s. @t. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
                !y. y IN ring_carrier l ==> (j:B->B)(t y) = s(j y))`]
                  CARD_GROUP_KERNEL_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[group_epimorphism]; ALL_TAC] THEN
    UNDISCH_TAC `group_epimorphism(galois_group(k,l') ((j:B->B) o (h:A->B)),
                                   galois_group(k,l) (h:A->B))
                 (\s. @t. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
                !y. y IN ring_carrier l ==> (j:B->B)(t y) = s(j y))` THEN
    REWRITE_TAC[group_epimorphism; group_image] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ARITH_TAC;
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`j:B->B`; `l:B ring`; `l':B ring`]
           GALOIS_EXTENSION_EQ_CARD) THEN
    MP_TAC(ISPECL [`l:B ring`; `l':B ring`; `j:B->B`]
           NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[]]);;

let IDELE_CLASS_BASECHANGE_MAP = prove
 (`!k:A ring l:B ring l':B ring h j.
        number_field k /\ number_field l /\ number_field l' /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(l,l') j /\
        galois_extension(k,l) h /\ galois_extension(k,l') (j o h)
        ==> module_monomorphism integer_ring
          ((quotient_module (unit_group(adele_ring (l:B ring)),
             \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l)),
             (quotient_module (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l')))
               (\c. right_coset (unit_group(adele_ring (l':B ring)))
                (principal_ideles l')
                 (adele_transport (l,l') (j:B->B) (@z. z IN c))) /\
            IMAGE (\c. right_coset (unit_group(adele_ring (l':B ring)))
                   (principal_ideles l')
                 (adele_transport (l,l') (j:B->B) (@z. z IN c)))
                   (group_carrier(FST (quotient_module
                                       (unit_group(adele_ring (l:B ring)),
             \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l)))) =
               (group_invariants
                (subgroup_generated (galois_group(k,l') ((j:B->B) o (h:A->B)))
                 (group_carrier(galois_group(l,l') (j:B->B))))
                (quotient_module (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l'))
               (group_quotient_module_action
                (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l') (adele_transport (l',l')))) /\
            (!g x. g IN group_carrier(galois_group(k,l')
                                      ((j:B->B) o (h:A->B))) /\ x IN
             group_carrier(FST (quotient_module
                                (unit_group(adele_ring (l:B ring)),
             \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l)))
                   ==> (\c. right_coset (unit_group(adele_ring (l':B ring)))
                        (principal_ideles l')
                 (adele_transport (l,l') (j:B->B) (@z. z IN c)))
                   ((group_quotient_module_action
                     (unit_group(adele_ring (l:B ring)),
             \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l) (adele_transport (l,l)))
               ((\s. @t. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
                !y. y IN ring_carrier l ==> (j:B->B)(t y) = s(j y)) g) x) =
                  (group_quotient_module_action
                   (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l') (adele_transport (l',l'))) g
               ((\c. right_coset (unit_group(adele_ring (l':B ring)))
                 (principal_ideles l')
                 (adele_transport (l,l') (j:B->B) (@z. z IN c))) x))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':B ring`; `h:A->B`; `j:B->B`]
    GALOIS_GROUP_RESTRICTION_CHOICE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "piepi") (CONJUNCTS_THEN2
    (LABEL_TAC "pic") (CONJUNCTS_THEN2 (LABEL_TAC "pik") (CONJUNCTS_THEN2
      (LABEL_TAC "hn") (CONJUNCTS_THEN2 (LABEL_TAC "gll") (K ALL_TAC)))))) THEN
  MP_TAC(ISPECL [`l:B ring`; `l':B ring`; `j:B->B`]
    IDELE_CLASS_BASECHANGE_ISOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
`b:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
 bool)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
     bool)->bool)`
    (CONJUNCTS_THEN2 (LABEL_TAC "biso") (LABEL_TAC "bf"))) THEN
  ALL_TAC) THEN
  (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "im") (LABEL_TAC "pm")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':B ring`; `(j:B->B) o (h:A->B)`]
    GROUP_MODULE_IDELES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "imp") (LABEL_TAC "pmp"))) THEN
  (MP_TAC(ISPECL [`integer_ring`; `galois_group(k,l) (h:A->B)`;
                  `(unit_group(adele_ring (l:B ring)),
             \n x. group_zpow (unit_group(adele_ring l)) x n)`;
             `adele_transport (l:B ring,l)`;
                 `principal_ideles (l:B ring)`]
                   GROUP_MODULE_QUOTIENT_MODULE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "im" ACCEPT_TAC; USE_THEN "pm" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "clm")
             (CONJUNCTS_THEN2 (LABEL_TAC "clc")
    (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k,l') ((j:B->B) o (h:A->B))`;
                 `(unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)`;
             `adele_transport (l':B ring,l')`;
                 `principal_ideles (l':B ring)`]
                   GROUP_MODULE_QUOTIENT_MODULE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "imp" ACCEPT_TAC; USE_THEN "pmp" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "clpm")
             (CONJUNCTS_THEN2 (LABEL_TAC "clpc")
    (K ALL_TAC)))) THEN
  (ASSUME_TAC(MATCH_MP PRINCIPAL_IDELES_SUBGROUP
              (ASSUME `number_field(l:B ring)`)) THEN
  ASSUME_TAC(MATCH_MP PRINCIPAL_IDELES_SUBGROUP
             (ASSUME `number_field(l':B ring)`))) THEN
  (SUBGOAL_THEN
   `!X. X IN group_carrier(FST (quotient_module
                                (unit_group(adele_ring (l:B ring)),
             \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l))) ==>
               (\c. right_coset (unit_group(adele_ring (l':B ring)))
                (principal_ideles l')
                 (adele_transport (l,l') (j:B->B) (@z. z IN c))) X = b X`
  (LABEL_TAC "ib") THENL
   [USE_THEN "clc" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FORALL_IN_GSPEC; FST] THEN
    X_GEN_TAC
  `a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
    THEN DISCH_TAC THEN
    ABBREV_TAC `z = @z. z IN right_coset (unit_group(adele_ring (l:B ring)))
                                         (principal_ideles l)
 (a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))`
   THEN
    SUBGOAL_THEN
 `(z:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))
   IN right_coset (unit_group(adele_ring (l:B ring)))
                                (principal_ideles l) a` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC
  `a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
    THEN
      MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
 `(z:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))
   IN group_carrier(unit_group(adele_ring (l:B ring)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
 `(z:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))
   IN right_coset (unit_group(adele_ring (l:B ring)))
                                (principal_ideles l) a` THEN
      REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN
  `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
    STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `right_coset (unit_group(adele_ring (l:B ring)))
                   (principal_ideles l)
  (z:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))
    =
                  right_coset (unit_group(adele_ring l)) (principal_ideles l)
                    a`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RIGHT_COSETS_EQ] THEN
      REWRITE_TAC[DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
      EXISTS_TAC
  `z:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
    THEN ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhand(concl th)) &&
      fst(strip_comb(lhand(concl th))) =
`right_coset:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
 bool)->bool))group->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
     B->bool)->bool)->bool)->((B->complex)->complex)#((B->bool)->(num->B->
         bool)#(num->B->bool)->bool)->((B->complex)->complex)#((B->bool)->
           (num->
             B->bool)#(num->B->bool)->bool)->bool`))
THEN
    CONV_TAC SYM_CONV THEN USE_THEN "bf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`l:B ring`; `l':B ring`; `j:B->B`] ADELE_BASECHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "atm" o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1)) THEN
  (SUBGOAL_THEN `group_homomorphism
                 (FST (quotient_module (unit_group(adele_ring (l:B ring)),
             \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l)),
             FST (quotient_module (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l'))) b` ASSUME_TAC THENL
   [USE_THEN "biso" (MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism
                (FST (quotient_module (unit_group(adele_ring (l:B ring)),
             \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l)),
             FST (quotient_module (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l')))
               (\c. right_coset (unit_group(adele_ring (l':B ring)))
                (principal_ideles l')
                 (adele_transport (l,l') (j:B->B) (@z. z IN c)))`
                   ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN EXISTS_TAC
`b:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
 bool)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
     bool)->bool)`
THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "ib" ACCEPT_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `group_invariants (galois_group(l,l') (j:B->B))
    (quotient_module (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l'))
               (group_quotient_module_action
                (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l') (adele_transport (l',l'))) =
               (group_invariants
                (subgroup_generated (galois_group(k,l') ((j:B->B) o (h:A->B)))
                 (group_carrier(galois_group(l,l') (j:B->B))))
                (quotient_module (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l'))
               (group_quotient_module_action
                (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l') (adele_transport (l',l'))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_invariants] THEN
    USE_THEN "hn" (fun th ->
                   REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
      (MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP th)]);
    ALL_TAC]) THEN
  (USE_THEN "biso"
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM])) THEN
  (SUBGOAL_THEN `(group_invariants
                  (subgroup_generated (galois_group(k,l') ((j:B->B) o
                    (h:A->B)))
                   (group_carrier(galois_group(l,l') (j:B->B))))
                  (quotient_module (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l'))
               (group_quotient_module_action
                (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l') (adele_transport (l',l')))) subgroup_of
               FST (quotient_module (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l'))` ASSUME_TAC THENL
   [USE_THEN "clpm"
    (MP_TAC o SPEC `group_carrier(galois_group(l,l') (j:B->B))` o
      MATCH_MP GROUP_MODULE_SUBGROUP_GENERATED) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_GROUP_INVARIANTS) THEN
    SIMP_TAC[SUBMODULE_GEN];
    ALL_TAC]) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [USE_THEN "clm" (ACCEPT_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION);
      USE_THEN "clpm" (ACCEPT_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION)];
    MAP_EVERY X_GEN_TAC
[`x:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
  bool`;
`y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
 bool`]
THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ib" (fun th -> RULE_ASSUM_TAC(SIMP_RULE[th]) THEN
      ASM_SMT_TAC[th])];
    TRANS_TAC EQ_TRANS
      `IMAGE
(b:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
    bool)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
        bool)->bool))
(group_carrier(FST (quotient_module (unit_group(adele_ring (l:B ring)),
             \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(SET_RULE
                 `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s =
                  IMAGE g s`) THEN
    USE_THEN "ib" ACCEPT_TAC;
    USE_THEN "biso" (fun th ->
                     REWRITE_TAC[CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I
      [GROUP_ISOMORPHISM] th))]) THEN
    REWRITE_TAC[ASSUME
                `group_invariants (galois_group(l,l') (j:B->B))
                 (quotient_module (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l'))
               (group_quotient_module_action
                (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l') (adele_transport (l',l'))) =
               (group_invariants
                (subgroup_generated (galois_group(k,l') ((j:B->B) o (h:A->B)))
                 (group_carrier(galois_group(l,l') (j:B->B))))
                (quotient_module (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l'))
               (group_quotient_module_action
                (unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)
               (principal_ideles l') (adele_transport (l',l'))))`] THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST_ASSUM ACCEPT_TAC];
    (MAP_EVERY X_GEN_TAC
     [`g:B->B`;
`X:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
 bool`]
THEN STRIP_TAC THEN
  UNDISCH_TAC
`(X:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
 bool)
IN group_carrier(FST (quotient_module (unit_group(adele_ring (l:B ring)),
             \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l)))` THEN
  USE_THEN "clc" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_ELIM_THM; FST] THEN
  DISCH_THEN(X_CHOOSE_THEN
  `a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
    STRIP_ASSUME_TAC) THEN
  USE_THEN "pic" (MP_TAC o SPEC `g:B->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];
                  DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE)] THEN
  REWRITE_TAC[]) THEN
  (SUBGOAL_THEN
   `adele_transport (l,l)
    ((\s. @t. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
                !y. y IN ring_carrier l ==> (j:B->B)(t y) = s(j y)) g)
  (a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))
    IN group_carrier(unit_group(adele_ring (l:B ring))) /\
    adele_transport (l,l') (j:B->B)
  (a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))
    IN group_carrier(unit_group(adele_ring (l':B ring)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "im" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
                     MATCH_MP GROUP_MODULE_ACTION) THEN
      REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
 `(a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))
   IN group_carrier(unit_group(adele_ring (l:B ring)))` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      USE_THEN "atm" (fun th -> MESON_TAC[th; RING_UNIT_HOMOMORPHIC_IMAGE])];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
 `!a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool).
   a
   IN group_carrier(unit_group(adele_ring (l:B ring)))
        ==> right_coset (unit_group(adele_ring (l':B ring)))
          (principal_ideles l')
             (adele_transport (l,l') (j:B->B)
               (@z. z IN right_coset (unit_group(adele_ring l))
                (principal_ideles l) a)) =
            right_coset (unit_group(adele_ring l')) (principal_ideles l')
             (adele_transport (l,l') j a)`
  (LABEL_TAC "ia") THENL
   [X_GEN_TAC
  `c:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
    THEN DISCH_TAC THEN
    USE_THEN "ib" (MP_TAC o SPEC
      `right_coset (unit_group(adele_ring (l:B ring))) (principal_ideles l)
(c:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))`)
  THEN
    ANTS_TAC THENL
     [USE_THEN "clc" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_ELIM_THM; FST] THEN
      EXISTS_TAC
  `c:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
    THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "bf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) =
`X:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
 bool`)))
THEN
  (MP_TAC(ISPECL [`integer_ring`; `galois_group(k,l) (h:A->B)`;
                  `(unit_group(adele_ring (l:B ring)),
             \n x. group_zpow (unit_group(adele_ring l)) x n)`;
             `adele_transport (l:B ring,l)`;
                 `principal_ideles (l:B ring)`;
                 `(@t. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
                !y. y IN ring_carrier l ==> (j:B->B)(t y) = g(j y))`;
 `a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
    GROUP_QUOTIENT_MODULE_ACTION) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FST] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [USE_THEN "im" ACCEPT_TAC; USE_THEN "pm" ACCEPT_TAC];
    DISCH_THEN(SUBST1_TAC o REWRITE_RULE[FST])]) THEN
  (RULE_ASSUM_TAC BETA_RULE THEN USE_THEN "ia" (fun th -> REWRITE_TAC[
    MP (SPEC `adele_transport (l,l)
              (@t. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
                !y. y IN ring_carrier l ==> (j:B->B)(t y) = g(j y))
 (a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))`
   th)
       (ASSUME `adele_transport (l,l)
                (@t. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
                !y. y IN ring_carrier l ==> (j:B->B)(t y) = g(j y))
  (a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))
    IN
                group_carrier(unit_group(adele_ring (l:B ring)))`);
    MP (SPEC
  `a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
    th)
       (ASSUME
 `(a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))
   IN group_carrier(unit_group(adele_ring (l:B ring)))`)])) THEN
  (MP_TAC(ISPECL [`integer_ring`; `galois_group(k,l') ((j:B->B) o (h:A->B))`;
                  `(unit_group(adele_ring (l':B ring)),
             \n x. group_zpow (unit_group(adele_ring l')) x n)`;
             `adele_transport (l':B ring,l')`;
                 `principal_ideles (l':B ring)`; `g:B->B`;
                 `adele_transport (l,l') (j:B->B)
(a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))`]
    GROUP_QUOTIENT_MODULE_ACTION) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FST] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [USE_THEN "imp" ACCEPT_TAC; USE_THEN "pmp" ACCEPT_TAC];
    DISCH_THEN(SUBST1_TAC o REWRITE_RULE[FST])]) THEN
  (AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC ADELE_BASECHANGE_TRANSPORT THEN ASM_REWRITE_TAC[]) THEN
  (REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(g:B->B) IN
                 group_carrier(galois_group(k,l') ((j:B->B) o (h:A->B)))` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN SIMP_TAC[];
    UNDISCH_TAC `(@t. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
                !y. y IN ring_carrier l ==> (j:B->B)(t y) = g(j y)) IN
                  group_carrier(galois_group(k,l) (h:A->B))` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN SIMP_TAC[];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `(j:B->B)`)) (concl th) &&
      not(can (find_term (fun t -> is_const t && fst(dest_const t) = "IMAGE"))
              (concl th)) &&
      length(fst(strip_forall(concl th))) = 1)) THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC
 `(a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))
   IN group_carrier(unit_group(adele_ring (l:B ring)))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER]])]);;

let IDELE_CLASS_BASECHANGE_MAP_COSET = prove
 (`!k:A ring l:B ring l':B ring h j a.
        number_field k /\ number_field l /\ number_field l' /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(l,l') j /\
        galois_extension(k,l) h /\ galois_extension(k,l') (j o h) /\ a IN
          group_carrier(unit_group(adele_ring l))
        ==> (\c. right_coset (unit_group(adele_ring (l':B ring)))
             (principal_ideles l')
                 (adele_transport (l,l') (j:B->B) (@z. z IN c)))
                   (right_coset (unit_group(adele_ring l))
                    (principal_ideles l) a) =
            right_coset (unit_group(adele_ring l')) (principal_ideles l')
             (adele_transport (l,l') j a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':B ring`; `h:A->B`; `j:B->B`]
    GALOIS_GROUP_RESTRICTION_CHOICE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
  MP_TAC(ISPECL [`l:B ring`; `l':B ring`; `j:B->B`]
    IDELE_CLASS_BASECHANGE_ISOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
`b:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
 bool)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
     bool)->bool)`
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "bf"))) THEN
  ASSUME_TAC(MATCH_MP PRINCIPAL_IDELES_SUBGROUP
    (ASSUME `number_field(l:B ring)`)) THEN
  REWRITE_TAC[] THEN
  ABBREV_TAC `z = @z. z IN right_coset (unit_group(adele_ring (l:B ring)))
                                       (principal_ideles l)
 (a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))`
   THEN
  SUBGOAL_THEN
 `(z:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))
   IN right_coset (unit_group(adele_ring (l:B ring)))
                                       (principal_ideles l) a` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC
  `a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
    THEN
    MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
 `(z:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))
   IN group_carrier(unit_group(adele_ring (l:B ring)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
 `(z:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))
   IN right_coset (unit_group(adele_ring (l:B ring)))
                                       (principal_ideles l) a` THEN
    REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN
  `y:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
    STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset (unit_group(adele_ring (l:B ring))) (principal_ideles l)
  (z:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))
    =
    right_coset (unit_group(adele_ring l)) (principal_ideles l) a`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RIGHT_COSETS_EQ] THEN
    REWRITE_TAC[DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    EXISTS_TAC
  `z:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
    THEN ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
`(b:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
 bool)->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
     bool)->bool))
      (right_coset (unit_group(adele_ring (l:B ring))) (principal_ideles l)
(a:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)))`
  THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> aconv (concl th)
      `right_coset (unit_group(adele_ring (l:B ring))) (principal_ideles l)
  (z:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool))
    =
       right_coset (unit_group(adele_ring l)) (principal_ideles l) a`)) THEN
    CONV_TAC SYM_CONV THEN USE_THEN "bf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "bf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

the_interface := idele_class_basechange_maps_saved_interface;;
type_invention_error := idele_class_basechange_maps_saved_tie;;
