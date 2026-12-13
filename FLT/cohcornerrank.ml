(* ========================================================================= *)
(* Ranks of corner submodules of H^1 at two levels Gamma_H(L,H) <=           *)
(* Gamma_H(L, H').                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 48 of the 70 theorems of this file are kept.  *)

needs "FLT/cohparaeis.ml";;
needs "FLT/iharacornerring.ml";;
needs "FLT/heckelocaluniv.ml";;
needs "ANT/dedekind_struct.ml";;
needs "FLT/cohlevelmaps.ml";;
needs "FLT/cohcarrier_base.ml";;
needs "FLT/cohcarrier_index.ml";;
needs "FLT/cohpairing.ml";;
needs "FLT/cohcornerbasis.ml";;
needs "FLT/twdiamond.ml";;
needs "FLT/cohh1free.ml";;
needs "FLT/heckedata.ml";;

(* ------------------------------------------------------------------------- *)
(* Coinvariants of a finite p-group acting on a finitely generated torsion-  *)
(* free module over a DVR with finite residue field of characteristic p:     *)
(* GROUP_MODULE_DIMENSION_COINVARIANTS_PGROUP (field case first, then the    *)
(* reduction modulo the maximal ideal).                                      *)
(* ------------------------------------------------------------------------- *)

let QH_PGROUP_FIXED_VECTOR = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) p.
        field r /\ prime p /\ ring_char r = p /\
        group_module r G M act /\ FINITE(group_carrier(FST M)) /\
        ~(group_carrier(FST M) = {group_id(FST M)}) /\
        FINITE(group_carrier G) /\ pgroup {p} G
        ==> ?x. x IN group_carrier(FST M) /\ ~(x = group_id(FST M)) /\
                !g. g IN group_carrier G ==> act g x = x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  MP_TAC(ISPECL [`G:K group`; `group_carrier(FST(M:B group#(A->B->B)))`;
                 `act:K->B->B`; `p:num`] PGROUP_ACTION_FIXPOINTS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `p divides CARD(group_carrier(FST(M:B group#(A->B->B))))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `pgroup {p} (FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
     [REWRITE_TAC[pgroup; IN_SING] THEN
      MAP_EVERY X_GEN_TAC [`q:num`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_element_order (FST(M:B group#(A->B->B))) x divides p`
      ASSUME_TAC THENL
       [FIRST_ASSUM(fun th ->
                    REWRITE_TAC[GSYM(MATCH_MP GROUP_POW_EQ_ID th)]) THEN
        MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                       `SND(M:B group#(A->B->B))`] MODULE_OF_NUM_SMUL) THEN
        MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                       `SND(M:B group#(A->B->B))`] MODULE_0_SMUL) THEN
        ASM_REWRITE_TAC[PAIR] THEN
        DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        DISCH_THEN(MP_TAC o SPECL [`p:num`; `x:B`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rhs(concl th) = `p:num`)) THEN
        REWRITE_TAC[RING_OF_NUM_CHAR];
        ASM_MESON_TAC[DIVIDES_TRANS; DIVIDES_PRIME_PRIME]];
      ALL_TAC] THEN
    MP_TAC(SPEC `CARD(group_carrier(FST(M:B group#(A->B->B))))`
      PRIME_FACTOR) THEN
    ANTS_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(group_carrier(FST(M:B group#(A->B->B))) =
                     {group_id(FST M)})` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `group_carrier(FST(M:B group#(A->B->B))) HAS_SIZE 1`
      MP_TAC THENL [ASM_REWRITE_TAC[HAS_SIZE]; ALL_TAC] THEN
      CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN
      DISCH_THEN(X_CHOOSE_TAC `a:B`) THEN
      MP_TAC(ISPEC `FST(M:B group#(A->B->B))` GROUP_ID) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`{p:num}`; `FST(M:B group#(A->B->B))`] FINITE_PGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `q:num`) THEN
    ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `p divides CARD {x | x IN group_carrier(FST(M:B group#(A->B->B))) /\
                        !g. g IN group_carrier G ==> (act:K->B->B) g x = x}`
  MP_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!a b p:num. (a == b) (mod p) /\ p divides b ==> p divides a`) THEN
    EXISTS_TAC `CARD(group_carrier(FST(M:B group#(A->B->B))))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(FST(M:B group#(A->B->B))) /\
         !g. g IN group_carrier G ==> (act:K->B->B) g x = x} =
    {group_id(FST M)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_ID]];
    REWRITE_TAC[CARD_SING; DIVIDES_ONE] THEN ASM_SMT_TAC[PRIME_1]]);;

let QH_PGROUP_AUGMENTATION_PROPER = prove
 (`!r G (V:B group) (e:A->B->B) (act:K->B->B) p.
        field r /\ prime p /\ ring_char r = p /\
        group_module r G (V,e) act /\ FINITE(group_carrier V) /\
        ~(group_carrier V = {group_id V}) /\
        FINITE(group_carrier G) /\ pgroup {p} G
        ==> ?x. x IN group_carrier V /\
                ~(x IN group_augmentation_span r G (V,e) act)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`]
    MODULE_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:B->bool`) THEN
  SUBGOAL_THEN `FINITE(b:B->bool)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
    REWRITE_TAC[module_independent] THEN ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(V:B group,e:A->B->B)`; `b:B->bool`]
    DUAL_MODULE_ISOMORPHIC_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f:B->B->A`) THEN
  MP_TAC(ISPECL [`r:A ring`; `(V:B group,e:A->B->B)`] DUAL_MODULE) THEN
  ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN
  ABBREV_TAC `D = dual_module r (V:B group,e:A->B->B)` THEN
  SUBGOAL_THEN
   `group_module r G (D:(B->A) group#(A->(B->A)->(B->A)))
      (hom_module_action G (V:B group,e:A->B->B) act (\g:K x:A. x))`
  ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[dual_module] THEN
    MATCH_MP_TAC GROUP_MODULE_HOM_MODULE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_MODULE_TRIVIAL THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(D:(B->A) group#(A->(B->A)->(B->A))))) /\
    ~(group_carrier(FST D) = {group_id(FST D)})`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o
      MATCH_MP MODULE_ISOMORPHISM_IMP_ISOMORPHIC_GROUP) THEN
    REWRITE_TAC[FST] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY) THEN
    REWRITE_TAC[trivial_group] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `D:(B->A) group#(A->(B->A)->(B->A))`;
                 `hom_module_action G (V:B group,e:A->B->B) act (\g:K x:A.
                     x)`;
                 `p:num`] QH_PGROUP_FIXED_VECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:B->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(lam:B->A) IN EXTENSIONAL (group_carrier V) /\
    module_homomorphism r ((V:B group,e:A->B->B),ring_module r) lam`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(lam:B->A) IN
      {f | f IN EXTENSIONAL (group_carrier V) /\
           module_homomorphism r ((V:B group,e:A->B->B),ring_module r) f}`
               THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM o
              REWRITE_RULE[ring_module]) THEN
  SUBGOAL_THEN
   `group_augmentation_span r (G:K group) (V:B group,e:A->B->B)
      (act:K->B->B) SUBSET
    group_kernel (V,ring_additive_group r) (lam:B->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_augmentation_span; FST] THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`;
                     `ring_additive_group r:A group`; `ring_mul r:A->A->A`;
                     `lam:B->A`] SUBMODULE_GROUP_KERNEL) THEN
      ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; group_kernel] THEN
    X_GEN_TAC `y:B` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(lam:B->A)(act (g:K) (x:B)) = lam x` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `group_inv G (g:K)`) THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV; hom_module_action; FST] THEN
      DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN
      ASM_REWRITE_TAC[RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN `(lam:B->A) x IN group_carrier(ring_additive_group r)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
        check (is_comb o concl)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `(lam:B->A) x IN group_carrier(ring_additive_group r)` THEN
    UNDISCH_TAC `group_homomorphism (V,ring_additive_group r) (lam:B->A)` THEN
    REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; RING_ADD_RNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x. x IN group_carrier V /\ ~((lam:B->A) x = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `~((lam:B->A) = RESTRICTION (group_carrier V) (\x. ring_0 r))` THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; NOT_FORALL_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` MP_TAC) THEN
    COND_CASES_TAC THENL [ASM_SMT_TAC[]; ASM_SMT_TAC[IN_EXTENSIONAL]];
    ALL_TAC] THEN
  EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN group_kernel (V,ring_additive_group r) (lam:B->A)`
  MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[group_kernel; IN_ELIM_THM; RING_ADDITIVE_GROUP]);;

let QH_AUGMENTATION_SPAN_HOMOMORPHIC_IMAGE = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B) act' f.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') f
        ==> IMAGE f (group_augmentation_span r G M act) SUBSET
            group_augmentation_span r G N act'`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `W:C group`;
    `e':A->C->C`; `act:K->B->B`; `act':K->C->C`; `f:B->C`] THEN
  REWRITE_TAC[group_module_homomorphism; FST] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(W:C group,e':A->C->C)`;
                 `act':K->C->C`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_augmentation_span; FST] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `W:C group`;
                 `e':A->C->C`; `f:B->C`;
                 `{group_mul V ((act:K->B->B) g x) (group_inv V x) | g,x |
                   g IN group_carrier G /\ x IN group_carrier V}`]
    MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC MODULE_SPAN_MONO THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`g:K`; `(f:B->C) x`] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV]);;

let QH_PGROUP_SUBMODULE_AUGMENTATION_EQ = prove
 (`!r G (V:B group) (e:A->B->B) (act:K->B->B) p u.
        field r /\ prime p /\ ring_char r = p /\
        group_module r G (V,e) act /\ FINITE(group_carrier V) /\
        FINITE(group_carrier G) /\ pgroup {p} G /\
        group_submodule r G (V,e) act u /\
        group_carrier V SUBSET
        module_span r (V,e) (u UNION group_augmentation_span r G (V,e) act)
        ==> u = group_carrier V`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_submodule])
      THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,e:A->B->B)`;
                 `act:K->B->B`; `u:B->bool`] GROUP_MODULE_QUOTIENT_MODULE)
                     THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  ABBREV_TAC `W = quotient_module (V:B group,e:A->B->B) u` THEN
  ABBREV_TAC
   `act' = group_quotient_module_action (V:B group,e:A->B->B) u
             (act:K->B->B)` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_module_homomorphism]) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `V:B group`; `e:A->B->B`;
       `FST(W:(B->bool)group#(A->(B->bool)->(B->bool)))`;
       `SND(W:(B->bool)group#(A->(B->bool)->(B->bool)))`;
    `right_coset V (u:B->bool)`] MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM))
        THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
      `W:(B->bool)group#(A->(B->bool)->(B->bool))`;
                 `act':K->(B->bool)->(B->bool)`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
      `FINITE(group_carrier(FST(W:(B->bool)group#(A->(B->bool)->(B->bool)))))`
      ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SIMPLE_IMAGE] THEN ASM_SIMP_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
      `~(group_carrier(FST(W:(B->bool)group#(A->(B->bool)->(B->bool))))
      = {group_id(FST W)})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(V:B group,e:A->B->B)`; `u:B->bool`]
      QUOTIENT_MODULE_TRIVIAL) THEN ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN u ==> right_coset V u x =
      group_id(FST(W:(B->bool)group#(A->(B->bool)->(B->bool))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[RIGHT_COSET_EQ_SUBGROUP; subgroup_of; SUBSET; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (right_coset V u)
      (module_span r (V:B group,e:A->B->B)
         (u UNION group_augmentation_span r (G:K group) (V,e) (act:K->B->B)))
    SUBSET
    group_augmentation_span r G (W:(B->bool)group#(A->(B->bool)->(B->bool)))
        act'`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `V:B group`; `e:A->B->B`;
         `FST(W:(B->bool)group#(A->(B->bool)->(B->bool)))`;
         `SND(W:(B->bool)group#(A->(B->bool)->(B->bool)))`;
      `right_coset V (u:B->bool)`;
      `u UNION group_augmentation_span r (G:K group) (V:B group,e:A->B->B)
                 (act:K->B->B)`]
      MODULE_SPAN_HOMOMORPHIC_IMAGE)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[UNION_SUBSET] THEN
      REWRITE_TAC[group_augmentation_span] THEN
      ASM_SIMP_TAC[MODULE_SPAN_SUBSET];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(W:(B->bool)group#(A->(B->bool)->(B->bool)))`;
         `SND(W:(B->bool)group#(A->(B->bool)->(B->bool)))`]
         MODULE_SPAN_MINIMAL)) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[MODULE_GROUP_TATE_COHOMOLOGY_MINUS1];
                    ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE
     `!c s t:(B->bool)->bool. s SUBSET t ==> c INTER s SUBSET t`) THEN
    REWRITE_TAC[IMAGE_UNION; UNION_SUBSET] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`;
          `W:(B->bool)group#(A->(B->bool)->(B->bool))`;
                     `act':K->(B->bool)->(B->bool)`]
        MODULE_GROUP_TATE_COHOMOLOGY_MINUS1) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[PAIR] (ISPECL
       [`r:A ring`; `FST(W:(B->bool)group#(A->(B->bool)->(B->bool)))`;
           `SND(W:(B->bool)group#(A->(B->bool)->(B->bool)))`]
           SUBMODULE_IMP_SUBGROUP)) o
       CONJUNCT1) THEN
      SIMP_TAC[subgroup_of];
      MATCH_MP_TAC QH_AUGMENTATION_SPAN_HOMOMORPHIC_IMAGE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
      `FST(W:(B->bool)group#(A->(B->bool)->(B->bool)))`;
      `SND(W:(B->bool)group#(A->(B->bool)->(B->bool)))`;
                 `act':K->(B->bool)->(B->bool)`; `p:num`]
    QH_PGROUP_AUGMENTATION_PROPER) THEN
  ASM_REWRITE_TAC[PAIR] THEN REWRITE_TAC[NOT_EXISTS_THM] THEN ASM SET_TAC[]);;

let QH_QUOTIENT_LIFT_SPANNING = prove
 (`!r (V:C group) (e:A->C->C) (n:C->bool) (b:(C->bool)->bool)
    (l:(C->bool)->C).
        module r (V,e) /\ submodule r (V,e) n /\
        module_span r (quotient_module (V,e) n) b =
        group_carrier(quotient_group V n) /\
        (!i. i IN b ==> l i IN group_carrier V /\ right_coset V n (l i) = i)
        ==> group_carrier V SUBSET module_span r (V,e) (IMAGE l b UNION n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(n:C->bool) subgroup_of (V:C group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (V:C group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(n:C->bool) normal_subgroup_of (V:C group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (l:(C->bool)->C) b SUBSET group_carrier V`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (right_coset V (n:C->bool))
                  (IMAGE (l:(C->bool)->C) b) = b` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN ONCE_REWRITE_TAC[EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; o_THM] THEN X_GEN_TAC `j:C->bool` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `k:C->bool` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[];
      DISCH_TAC THEN EXISTS_TAC `j:C->bool` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:C group`; `e:A->C->C`; `n:C->bool`;
                 `IMAGE (l:(C->bool)->C) b`]
    MODULE_SPAN_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `right_coset V (n:C->bool) (y:C) IN
                IMAGE (right_coset V n)
                  (module_span r (V,e:A->C->C) (IMAGE (l:(C->bool)->C) b))`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `s:C` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:C) IN group_carrier V` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`V:C group`; `n:C->bool`; `y:C`; `s:C`] RIGHT_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`V:C group`; `s:C`; `y:C`] ABELIAN_GROUP_MUL_DIV_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `(V:C group,e:A->C->C)`;
                 `IMAGE (l:(C->bool)->C) b UNION n`] SUBMODULE_MODULE_SPAN)
                     THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(V:C group,e:A->C->C)`;
                   `IMAGE (l:(C->bool)->C) b`;
                   `IMAGE (l:(C->bool)->C) b UNION n`] MODULE_SPAN_MONO) THEN
    REWRITE_TAC[SUBSET_UNION; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `V:C group`; `e:A->C->C`;
                   `IMAGE (l:(C->bool)->C) b UNION n`]
      MODULE_SPAN_SUPERSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[UNION_SUBSET] THEN ASM_SMT_TAC[subgroup_of];
      REWRITE_TAC[SUBSET; IN_UNION] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]]);;

let QH_GROUP_MODULE_MOD_IDEAL = prove
 (`!(r:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B) j.
        group_module r G (P,e) act /\ ring_ideal r j
        ==> group_module (quotient_ring r j) G (module_mod_ideal r (P,e) j)
              (group_quotient_module_action (P,e)
                 (module_ideal_product r (P,e) j (group_carrier P)) act)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `N = module_ideal_product (r:A ring) (P:B group,e:A->B->B) j
                    (group_carrier P)` THEN
  SUBGOAL_THEN `module (r:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_submodule (r:A ring) (G:K group) (P:B group,e:A->B->B) act N`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
     [EXPAND_TAC "N" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(P:B group,e:A->B->B)`;
      `(P:B group,e:A->B->B)`; `(act:K->B->B) g`; `j:A->bool`;
      `group_carrier P:B->bool`] MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; FST; SUBSET_REFL] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[group_module]; DISCH_TAC] THEN
    SUBGOAL_THEN `IMAGE ((act:K->B->B) g) N SUBSET N` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "N" THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO_SUBSET THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[group_module; group_action; FST]) THEN
      ASM_MESON_TAC[];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(P:B group,e:A->B->B)`;
    `act:K->B->B`; `N:B->bool`] GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `act' = group_quotient_module_action (P:B group,e:A->B->B) N
                       (act:K->B->B)` THEN
  REWRITE_TAC[quotient_module; FST; group_module_homomorphism] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FST(module_mod_ideal (r:A ring) (P:B group,e:A->B->B) j) =
                quotient_group P N` ASSUME_TAC THENL
   [REWRITE_TAC[module_mod_ideal; FST] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_module] THEN ASM_SIMP_TAC[MODULE_MOD_IDEAL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_module]) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!(M:(B->bool)group#((A->bool)->(B->bool)->(B->bool))) f.
      module_homomorphism (quotient_ring (r:A ring) j) (M,M) f <=>
      group_homomorphism (FST M,FST M) f /\
      (!a x. a IN ring_carrier(quotient_ring r j) /\
             x IN group_carrier(FST M) ==> f (SND M a x) = SND M a (f x))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FORALL_PAIR_THM; module_homomorphism]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IMP_CONJ; RIGHT_FORALL_IMP_THM;
               FORALL_IN_GSPEC] THEN
  X_GEN_TAC `b:A` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`; `j:A->bool`; `b:A`]
    MODULE_MOD_IDEAL_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `module_homomorphism (r:A ring)
     ((P:B group,e:A->B->B),(P,e)) ((act:K->B->B) g)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN group_carrier P ==> (act:K->B->B) g x IN
                group_carrier P` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_action; FST]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN group_carrier P ==>
     (act':K->(B->bool)->(B->bool)) g (right_coset P N x) =
     right_coset P N ((act:K->B->B) g x)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  UNDISCH_THEN `!g x. g IN group_carrier (G:K group) /\
    x IN group_carrier (P:B group) ==> right_coset P N ((act:K->B->B) g x) =
    (act':K->(B->bool)->(B->bool)) g (right_coset P N x)` (K ALL_TAC) THEN
  ASM_SIMP_TAC[MODULE_SMUL] THEN
  SUBGOAL_THEN `(e:A->B->B) b y IN group_carrier P` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_SMUL]; ASM_SIMP_TAC[]] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[MODULE_HOMOMORPHISM_SMUL]);;

let QH_MODULE_BASIS_IDEAL_PRODUCT_COEFFS = prove
 (`!(r:A ring) (P:B group) (e:A->B->B) j b (d:B->A).
        module r (P,e) /\ ring_ideal r j /\ FINITE b /\
        module_basis r (P,e) b /\ (!z. z IN b ==> d z IN ring_carrier r) /\
        group_sum P b (\z. e (d z) z) IN
        module_ideal_product r (P,e) j (group_carrier P)
        ==> !z. z IN b ==> d z IN j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier P` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN b ==> z IN group_carrier P` ASSUME_TAC THENL
   [UNDISCH_TAC `(b:B->bool) SUBSET group_carrier P` THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (P:B group)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP); ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`; `j:A->bool`;
    `b:B->bool`; `group_sum P b (\z. (e:A->B->B) ((d:B->A) z) z)`]
    MODULE_IDEAL_PRODUCT_SPAN_REPRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!z:B. (c:B->A) z IN ring_carrier r` ASSUME_TAC THENL
   [X_GEN_TAC `z:B` THEN FIRST_ASSUM(MATCH_MP_TAC o
      REWRITE_RULE[SUBSET] o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`] MODULE_SUB_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`] MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `group_sum P b (\z. (e:A->B->B) (ring_sub r ((d:B->A) z) (c z)) z) =
    group_id P`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_sum P b (\z. (e:A->B->B) (ring_sub r ((d:B->A) z) (c z)) z) =
      group_sum P b (\z. group_mul P (e (d z) z) (group_inv P (e (c z) z)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(z:B) IN group_carrier P` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ASM_SIMP_TAC[group_div]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_MUL o
      lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_INV o
      rand o lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_SUM];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_independent])
      THEN
  DISCH_THEN(MP_TAC o SPECL
   [`b:B->bool`; `\z:B. ring_sub r ((d:B->A) z) (c z)`]) THEN
  ASM_SIMP_TAC[SUBSET_REFL; RING_SUB; RING_SUB_EQ_0]);;

let QH_MODULE_BASIS_MOD_IDEAL_INJ = prove
 (`!(r:A ring) (P:B group) (e:A->B->B) j b x y.
        module r (P,e) /\ ring_ideal r j /\ ~(j = ring_carrier r) /\
        FINITE b /\ module_basis r (P,e) b /\ x IN b /\ y IN b /\
        right_coset P (module_ideal_product r (P,e) j (group_carrier P)) x =
        right_coset P (module_ideal_product r (P,e) j (group_carrier P)) y
        ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:B = y` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(y:B = x)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o GSYM); ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier P` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN group_carrier P /\ y IN group_carrier P`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(b:B->bool) SUBSET group_carrier P` THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN
      FIRST_ASSUM ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (P:B group)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP); ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (r:A ring) (P,(e:A->B->B)) j (group_carrier P)
    subgroup_of (P:B group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(P:B group,(e:A->B->B))`; `j:A->bool`;
      `group_carrier (P:B group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_SIMP_TAC[submodule];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div P x y IN
    module_ideal_product (r:A ring) (P,(e:A->B->B)) j (group_carrier P)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:B group`;
      `module_ideal_product (r:A ring) (P,(e:A->B->B)) j (group_carrier P)`;
      `x:B`; `y:B`] RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `~(j:A->bool = ring_carrier r)` THEN
  ASM_SIMP_TAC[RING_IDEAL_EQ_CARRIER] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`; `j:A->bool`;
    `b:B->bool`; `\z:B. if z = x then ring_1 r
                        else if z = y then ring_neg r (ring_1 r)
                        else ring_0 (r:A ring)`]
    QH_MODULE_BASIS_IDEAL_PRODUCT_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REPEAT COND_CASES_TAC THEN
    SIMP_TAC[RING_1; RING_NEG; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum P b (\z. (e:A->B->B) (if z = x then ring_1 r
                        else if z = y then ring_neg r (ring_1 r)
                        else ring_0 (r:A ring)) z) = group_div P x y`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`P:B group`; `b:B->bool`; `{x:B,y}`;
    `\z. (e:A->B->B) (if z = x then ring_1 r
                        else if z = y then ring_neg r (ring_1 r)
                        else ring_0 (r:A ring)) z`] GROUP_SUM_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT; NOT_IN_EMPTY;
      DE_MORGAN_THM] THEN
    X_GEN_TAC `z:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(z:B) IN group_carrier P` ASSUME_TAC THENL
     [UNDISCH_TAC `(b:B->bool) SUBSET group_carrier P` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`] MODULE_0_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_SING]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`] MODULE_1_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`] MODULE_NEG_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_SUM_SING; IN_SING; RING_1; GROUP_INV; group_div]);;

let QH_MODULE_MOD_IDEAL_GROUP_SUM = prove
 (`!(r:A ring) (P:B group) (e:A->B->B) j s (d:B->A).
        module r (P,e) /\ ring_ideal r j /\ FINITE s /\
        s SUBSET group_carrier P /\ (!x. x IN s ==> d x IN ring_carrier r)
        ==> group_sum (FST(module_mod_ideal r (P,e) j)) s
             (\x. SND(module_mod_ideal r (P,e) j) (ring_coset r j (d x))
                  (right_coset P
                    (module_ideal_product r (P,e) j (group_carrier P)) x)) =
            right_coset P (module_ideal_product r (P,e) j (group_carrier P))
             (group_sum P s (\x. e (d x) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group (P:B group)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP); ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (r:A ring) (P,(e:A->B->B)) j (group_carrier P)
    subgroup_of (P:B group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(P:B group,(e:A->B->B))`; `j:A->bool`;
      `group_carrier (P:B group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_SIMP_TAC[submodule];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (r:A ring) (P,(e:A->B->B)) j (group_carrier P)
    normal_subgroup_of (P:B group)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FST(module_mod_ideal (r:A ring) (P,(e:A->B->B)) j) =
    quotient_group P (module_ideal_product r (P,e) j (group_carrier P))`
  SUBST1_TAC THENL
   [REWRITE_TAC[module_mod_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN s ==> x IN group_carrier P` ASSUME_TAC THENL
   [UNDISCH_TAC `(s:B->bool) SUBSET group_carrier P` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`] MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`P:B group`;
    `quotient_group P (module_ideal_product (r:A ring) (P,(e:A->B->B)) j
      (group_carrier P))`;
    `right_coset P (module_ideal_product (r:A ring) (P,(e:A->B->B)) j
      (group_carrier P))`;
    `s:B->bool`; `\x:B. (e:A->B->B) (d x) x`] GROUP_SUM_HOMOMORPHIC_IMAGE)
        THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; ABELIAN_QUOTIENT_GROUP;
      FINITE_RESTRICT];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN MATCH_MP_TAC MODULE_MOD_IDEAL_ACTION THEN
  ASM_SIMP_TAC[]);;

let QH_MODULE_BASIS_MOD_IDEAL_INDEPENDENT = prove
 (`!(r:A ring) (P:B group) (e:A->B->B) j b.
        module r (P,e) /\ ring_ideal r j /\ ~(j = ring_carrier r) /\
        FINITE b /\ module_basis r (P,e) b
        ==> module_independent (quotient_ring r j) (module_mod_ideal r (P,e)
            j)
             (IMAGE (right_coset P
               (module_ideal_product r (P,e) j (group_carrier P))) b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier P` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN b ==> z IN group_carrier P` ASSUME_TAC THENL
   [UNDISCH_TAC `(b:B->bool) SUBSET group_carrier P` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (P:B group)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP); ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (r:A ring) (P,(e:A->B->B)) j (group_carrier P)
    subgroup_of (P:B group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(P:B group,(e:A->B->B))`; `j:A->bool`;
      `group_carrier (P:B group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_SIMP_TAC[submodule];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (r:A ring) (P,(e:A->B->B)) j (group_carrier P)
    normal_subgroup_of (P:B group)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FST(module_mod_ideal (r:A ring) (P,(e:A->B->B)) j) =
    quotient_group P (module_ideal_product r (P,e) j (group_carrier P))`
  ASSUME_TAC THENL
   [REWRITE_TAC[module_mod_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id(FST(module_mod_ideal (r:A ring) (P,(e:A->B->B)) j)) =
    module_ideal_product r (P,e) j (group_carrier P)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[QUOTIENT_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`IMAGE (right_coset P (module_ideal_product (r:A ring) (P,(e:A->B->B)) j
      (group_carrier P))) b`;
    `SND(module_mod_ideal (r:A ring) (P,(e:A->B->B)) j)`;
    `FST(module_mod_ideal (r:A ring) (P,(e:A->B->B)) j)`;
    `quotient_ring (r:A ring) j`] module_independent) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:(B->bool)->bool`; `c:(B->bool)->(A->bool)`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET_IMAGE]) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `!x:B. x IN u ==> x IN b` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:B->bool) SUBSET b` THEN REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(u:B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `b:B->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN u /\ y IN u /\
          right_coset P (module_ideal_product (r:A ring) (P,(e:A->B->B)) j
            (group_carrier P)) x =
          right_coset P (module_ideal_product r (P,e) j (group_carrier P)) y
          ==> x = y`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`; `j:A->bool`;
      `b:B->bool`; `x:B`; `y:B`] QH_MODULE_BASIS_MOD_IDEAL_INJ) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?d:B->A. !x. x IN u ==> d x IN ring_carrier r /\
       c (right_coset P (module_ideal_product r (P,(e:A->B->B)) j
          (group_carrier P)) x) = ring_coset r j (d x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(c:(B->bool)->(A->bool)) (right_coset P (module_ideal_product
        (r:A ring) (P,(e:A->B->B)) j (group_carrier P)) x) IN
      ring_carrier (quotient_ring r j)`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum (FST(module_mod_ideal (r:A ring) (P,(e:A->B->B)) j))
     (IMAGE (right_coset P (module_ideal_product r (P,e) j
       (group_carrier P))) u)
     (\x. SND(module_mod_ideal r (P,e) j) (c x) x) =
    right_coset P (module_ideal_product r (P,e) j (group_carrier P))
     (group_sum P u (\x. e ((d:B->A) x) x))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`; `j:A->bool`;
      `u:B->bool`; `d:B->A`] QH_MODULE_MOD_IDEAL_GROUP_SUM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBSET]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum P u (\x. (e:A->B->B) ((d:B->A) x) x) IN
    module_ideal_product (r:A ring) (P,e) j (group_carrier P)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:B group`;
      `module_ideal_product (r:A ring) (P,(e:A->B->B)) j (group_carrier P)`;
      `group_sum P u (\x. (e:A->B->B) ((d:B->A) x) x)`]
      RIGHT_COSET_EQ_SUBGROUP) THEN
    ASM_SIMP_TAC[GROUP_SUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`; `j:A->bool`;
    `b:B->bool`; `\z:B. if z IN u then (d:B->A) z else ring_0 r`]
    QH_MODULE_BASIS_IDEAL_PRODUCT_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum P b (\z. (e:A->B->B) (if z IN u then (d:B->A) z
        else ring_0 r) z) = group_sum P u (\x. e (d x) x)`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`P:B group`; `b:B->bool`; `u:B->bool`;
      `\z. (e:A->B->B) (if z IN u then (d:B->A) z else ring_0 r) z`]
      GROUP_SUM_SUPERSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`] MODULE_0_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN MP_TAC(SPEC `x:B` th)) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]);;

let QH_MODULE_BASIS_MOD_IDEAL = prove
 (`!(r:A ring) (P:B group) (e:A->B->B) j b.
        module r (P,e) /\ ring_ideal r j /\ ~(j = ring_carrier r) /\
        FINITE b /\ module_basis r (P,e) b
        ==> module_basis (quotient_ring r j) (module_mod_ideal r (P,e) j)
             (IMAGE (right_coset P
               (module_ideal_product r (P,e) j (group_carrier P))) b) /\
            CARD(IMAGE (right_coset P
               (module_ideal_product r (P,e) j (group_carrier P))) b) =
            CARD b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`quotient_ring (r:A ring) j`;
      `SND(module_mod_ideal (r:A ring) (P,(e:A->B->B)) j)`;
      `IMAGE (right_coset P (module_ideal_product (r:A ring) (P,(e:A->B->B))
        j (group_carrier P))) b`;
      `FST(module_mod_ideal (r:A ring) (P,(e:A->B->B)) j)`] module_basis) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[QH_MODULE_BASIS_MOD_IDEAL_INDEPENDENT] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
    SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier P` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[MODULE_MOD_IDEAL_SPAN] THEN
    MATCH_MP_TAC GROUP_SETMUL_CARRIER_SUBGROUP THEN
    MP_TAC(ISPECL [`r:A ring`; `(P:B group,(e:A->B->B))`; `j:A->bool`;
      `group_carrier (P:B group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_SIMP_TAC[submodule];
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`; `j:A->bool`;
      `b:B->bool`; `x:B`; `y:B`] QH_MODULE_BASIS_MOD_IDEAL_INJ) THEN
    ASM_SIMP_TAC[]]);;

let QH_MODULE_DIMENSION_MOD_IDEAL = prove
 (`!(r:A ring) (P:B group) (e:A->B->B) j b.
        module r (P,e) /\ maximal_ideal r j /\ FINITE b /\
        module_basis r (P,e) b
        ==> module_dimension (quotient_ring r j) (module_mod_ideal r (P,e) j)
            =
            CARD b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal (r:A ring) j /\ ~(j = ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IDEAL_IMP_PSUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`; `j:A->bool`;
    `b:B->bool`] QH_MODULE_BASIS_MOD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`quotient_ring (r:A ring) j`;
    `FST(module_mod_ideal (r:A ring) (P,(e:A->B->B)) j)`;
    `SND(module_mod_ideal (r:A ring) (P,(e:A->B->B)) j)`;
    `IMAGE (right_coset P (module_ideal_product (r:A ring) (P,(e:A->B->B))
      j (group_carrier P))) b`] MODULE_DIMENSION_EQ_CARD) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MODULE_MOD_IDEAL; FINITE_IMAGE]);;

let QH_GROUP_SUBMODULE_MODULE_IDEAL_PRODUCT = prove
 (`!(r:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B) j.
        group_module r G (P,e) act /\ ring_ideal r j
        ==> group_submodule r G (P,e) act
              (module_ideal_product r (P,e) j (group_carrier P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `N = module_ideal_product (r:A ring) (P:B group,e:A->B->B) j
                    (group_carrier P)` THEN
  SUBGOAL_THEN `module (r:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
     [EXPAND_TAC "N" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(P:B group,e:A->B->B)`;
      `(P:B group,e:A->B->B)`; `(act:K->B->B) g`; `j:A->bool`;
      `group_carrier P:B->bool`] MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; FST; SUBSET_REFL] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[group_module]; DISCH_TAC] THEN
    SUBGOAL_THEN `IMAGE ((act:K->B->B) g) N SUBSET N` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "N" THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO_SUBSET THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[group_module; group_action; FST]) THEN
      ASM_MESON_TAC[];
      ASM SET_TAC[]]);;

let QH_MOD_IDEAL_AUGMENTATION_GENERATOR = prove
 (`!(r:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B) j g x.
        group_module r G (P,e) act /\ ring_ideal r j /\
        g IN group_carrier G /\ x IN group_carrier P
        ==> right_coset P (module_ideal_product r (P,e) j (group_carrier P))
              (group_mul P (act g x) (group_inv P x)) IN
            group_augmentation_span (quotient_ring r j) G
              (module_mod_ideal r (P,e) j)
              (group_quotient_module_action (P,e)
                 (module_ideal_product r (P,e) j (group_carrier P)) act)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module (r:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (P:B group)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP); ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (r:A ring) (P,(e:A->B->B)) j (group_carrier P)
    subgroup_of (P:B group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(P:B group,(e:A->B->B))`; `j:A->bool`;
      `group_carrier (P:B group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_SIMP_TAC[submodule];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (r:A ring) (P,(e:A->B->B)) j (group_carrier P)
    normal_subgroup_of (P:B group)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(act:K->B->B) g x IN group_carrier P` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module; group_action; FST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:B group`; `e:A->B->B`;
    `act:K->B->B`; `j:A->bool`] QH_GROUP_MODULE_MOD_IDEAL) THEN
  ASM_REWRITE_TAC[group_module; group_action] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FST(module_mod_ideal (r:A ring) (P,(e:A->B->B)) j) =
    quotient_group P (module_ideal_product r (P,e) j (group_carrier P))`
  ASSUME_TAC THENL
   [REWRITE_TAC[module_mod_ideal]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(P:B group,(e:A->B->B))`;
    `act:K->B->B`;
    `module_ideal_product (r:A ring) (P,(e:A->B->B)) j (group_carrier P)`;
    `g:K`; `x:B`] GROUP_QUOTIENT_MODULE_ACTION) THEN
  ASM_SIMP_TAC[QH_GROUP_SUBMODULE_MODULE_IDEAL_PRODUCT; FST] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`P:B group`;
    `quotient_group P (module_ideal_product (r:A ring) (P,(e:A->B->B)) j
      (group_carrier P))`;
    `right_coset P (module_ideal_product (r:A ring) (P,(e:A->B->B)) j
      (group_carrier P))`] GROUP_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`P:B group`;
    `quotient_group P (module_ideal_product (r:A ring) (P,(e:A->B->B)) j
      (group_carrier P))`;
    `right_coset P (module_ideal_product (r:A ring) (P,(e:A->B->B)) j
      (group_carrier P))`] GROUP_HOMOMORPHISM_INV) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  REWRITE_TAC[group_augmentation_span] THEN
  MATCH_MP_TAC(prove
   (`!(r:(A->bool) ring)
      (M:(B->bool)group#((A->bool)->(B->bool)->(B->bool))) s x.
        s SUBSET group_carrier(FST M) /\ x IN s ==> x IN module_span r M s`,
    REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
    MESON_TAC[IN_MODULE_SPAN_SUPERSET])) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`g:K`;
      `right_coset P (module_ideal_product (r:A ring) (P,(e:A->B->B)) j
        (group_carrier P)) x`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
    ASM_MESON_TAC[]]);;

let QH_MOD_IDEAL_AUGMENTATION_COSET = prove
 (`!(r:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B) j y.
        group_module r G (P,e) act /\ ring_ideal r j /\
        y IN group_augmentation_span r G (P,e) act
        ==> right_coset P (module_ideal_product r (P,e) j (group_carrier P))
              y IN
            group_augmentation_span (quotient_ring r j) G
              (module_mod_ideal r (P,e) j)
              (group_quotient_module_action (P,e)
                 (module_ideal_product r (P,e) j (group_carrier P)) act)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module (r:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (P:B group)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP); ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (r:A ring) (P,(e:A->B->B)) j (group_carrier P)
    subgroup_of (P:B group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(P:B group,(e:A->B->B))`; `j:A->bool`;
      `group_carrier (P:B group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_SIMP_TAC[submodule];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (r:A ring) (P,(e:A->B->B)) j (group_carrier P)
    normal_subgroup_of (P:B group)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  ABBREV_TAC
   `W = group_augmentation_span (quotient_ring (r:A ring) j) (G:K group)
          (module_mod_ideal r (P,(e:A->B->B)) j)
          (group_quotient_module_action (P,e)
             (module_ideal_product r (P,e) j (group_carrier P))
             (act:K->B->B))` THEN
  SUBGOAL_THEN
   `submodule (quotient_ring (r:A ring) j)
      (module_mod_ideal r (P,(e:A->B->B)) j) W`
  MP_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[group_augmentation_span] THEN
    MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_SIMP_TAC[MODULE_MOD_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`FST(module_mod_ideal (r:A ring) (P,(e:A->B->B)) j)`;
    `quotient_ring (r:A ring) j`;
    `SND(module_mod_ideal (r:A ring) (P,(e:A->B->B)) j)`;
    `W:(B->bool)->bool`] submodule) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `FST(module_mod_ideal (r:A ring) (P,(e:A->B->B)) j) =
    quotient_group P (module_ideal_product r (P,e) j (group_carrier P))`
  SUBST1_TAC THENL
   [REWRITE_TAC[module_mod_ideal]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_augmentation_span r (G:K group) (P,e) (act:K->B->B) SUBSET
    {z | z IN group_carrier P /\
         right_coset P (module_ideal_product (r:A ring) (P,(e:A->B->B)) j
           (group_carrier P)) z IN W}`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[group_augmentation_span] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[submodule] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `quotient_group P (module_ideal_product (r:A ring)
        (P,(e:A->B->B)) j (group_carrier P))` THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`a:A`; `z:B`] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`] MODULE_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`; `j:A->bool`;
      `a:A`; `z:B`] MODULE_MOD_IDEAL_ACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; FST] THEN X_GEN_TAC `z:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:B group`; `e:A->B->B`;
    `act:K->B->B`; `j:A->bool`; `g:K`; `x:B`]
    QH_MOD_IDEAL_AUGMENTATION_GENERATOR) THEN
  ASM_REWRITE_TAC[]);;

let QH_MODULE_TORSION_FREE_SMUL_CANCEL = prove
 (`!(r:A ring) (P:B group) (e:A->B->B) w x y.
        module r (P,e) /\ module_torsion r (P,e) = {group_id P} /\
        w IN ring_carrier r /\ ~(w = ring_0 r) /\
        x IN group_carrier P /\ y IN group_carrier P /\ e w x = e w y
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`] MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_div P x y IN module_torsion (r:A ring) (P,(e:A->B->B))`
  MP_TAC THENL
   [REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN ASM_SIMP_TAC[GROUP_DIV] THEN
    EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`; `w:A`]
      MODULE_HOMOMORPHISM_SCALAR) THEN
    ASM_REWRITE_TAC[module_homomorphism] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV o CONJUNCT1) THEN
    ASM_SIMP_TAC[GROUP_DIV_REFL];
    ASM_REWRITE_TAC[IN_SING] THEN ASM_SIMP_TAC[GROUP_DIV_EQ_ID]]);;

let QH_CARD_IMAGE_FIBRES = prove
 (`!(f:B->C) (g:B->D) s.
        FINITE(IMAGE f s) /\
        (!x y. x IN s /\ y IN s ==> (f x = f y <=> g x = g y))
        ==> FINITE(IMAGE g s) /\ CARD(IMAGE f s) = CARD(IMAGE g s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE(ISPECL [`\x:B. x IN s`; `g:B->D`; `f:B->C`]
    FUNCTION_FACTORS_LEFT_GEN))) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[]; DISCH_THEN(X_CHOOSE_TAC `h:C->D`)] THEN
  SUBGOAL_THEN `IMAGE (g:B->D) s = IMAGE (h:C->D) (IMAGE (f:B->C) s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]);;

let QH_MOD_IDEAL_IMAGE_SUBMODULE = prove
 (`!(l:A ring) (P:B group) (e:A->B->B) j s.
        module l (P,e) /\ ring_ideal l j /\ submodule l (P,e) s
        ==> submodule (quotient_ring l j) (module_mod_ideal l (P,e) j)
              (IMAGE (right_coset P
                 (module_ideal_product l (P,e) j (group_carrier P))) s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module_ideal_product (l:A ring) (P,(e:A->B->B)) j (group_carrier P)
    subgroup_of (P:B group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:A ring`; `(P:B group,(e:A->B->B))`; `j:A->bool`;
      `group_carrier (P:B group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_SIMP_TAC[submodule];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (l:A ring) (P,(e:A->B->B)) j (group_carrier P)
    normal_subgroup_of (P:B group)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) subgroup_of P` ASSUME_TAC THENL
   [ASM_MESON_TAC[submodule]; ALL_TAC] THEN
  MATCH_MP_TAC(prove
   (`!r (M:(B->bool)group#((A->bool)->(B->bool)->(B->bool))) t.
        t subgroup_of FST M /\
        (!a x. a IN ring_carrier r /\ x IN t ==> SND M a x IN t)
        ==> submodule r M t`,
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND; submodule])) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[module_mod_ideal] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `P:B group` THEN ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC;
              FORALL_IN_IMAGE] THEN
  X_GEN_TAC `b:A` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN group_carrier P` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_MOD_IDEAL_ACTION] THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(e:A->B->B) b y` THEN
  REWRITE_TAC[] THEN ASM_SMT_TAC[submodule]);;

let GROUP_MODULE_DIMENSION_COINVARIANTS_PGROUP =
  let QH_GROUP_MODULE_FREE_REGULAR = prove
   (`!(r:A ring) (G:K group) (b:B->bool).
          FINITE(group_carrier G) /\ FINITE b
          ==> group_module r G (free_module r (group_carrier G CROSS b))
                (\h (f:K#B->A). RESTRICTION (group_carrier G CROSS b)
                                  (\z. f(group_mul G (FST z) h,SND z)))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[group_module; MODULE_FREE_MODULE] THEN
    REWRITE_TAC[FREE_MODULE; group_action; MODULE_HOMOMORPHISM_GEN;
      GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; SUM_GROUP_CLAUSES; FST; SND;
      RING_ADDITIVE_GROUP; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
      RESTRICTION_IN_EXTENSIONAL;
      MESON[IN] `!s (f:K#B->A). EXTENSIONAL s f <=> f IN EXTENSIONAL s`] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_CROSS] THEN
    TRY(MATCH_MP_TAC(SMT[RESTRICTION_UNIQUE; IN]
     `!s f (g:K#B->A). g IN EXTENSIONAL s /\ (!x. x IN s ==> f x = g x)
                       ==> RESTRICTION s f = g`)) THEN
    ASM_REWRITE_TAC[RESTRICTION_EXTENSION; RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    DEEP_ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_MUL_ASSOC; GROUP_MUL_RID;
      GROUP_ID; IN_CROSS; FST; SND; RING_ADD; RING_MUL]) in
  let QH_FREE_REGULAR_COMBINATION = prove
   (`!r G (V:C group) (e:A->C->C) (act:K->C->C) (b:B->bool) (l:B->C).
          group_module r G (V,e) act /\ FINITE(group_carrier G) /\ FINITE b /\
          (!i. i IN b ==> l i IN group_carrier V)
          ==> module_homomorphism r
                (free_module r (group_carrier G CROSS b),(V,e))
                (\f. group_sum V (group_carrier G CROSS b)
                       (\z. e (f z) (act (group_inv G (FST z)) (l (SND z))))) /\
              !h f. h IN group_carrier G /\
                    f IN group_carrier
                           (FST(free_module r (group_carrier G CROSS b)))
                    ==> group_sum V (group_carrier G CROSS b)
                          (\z. e (RESTRICTION (group_carrier G CROSS b)
                                    (\z. f(group_mul G (FST z) h,SND z)) z)
                                 (act (group_inv G (FST z)) (l (SND z)))) =
                        act h (group_sum V (group_carrier G CROSS b)
                          (\z. e (f z) (act (group_inv G (FST z)) (l (SND
                              z)))))`,
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
    SUBGOAL_THEN `!z. z IN group_carrier G CROSS (b:B->bool)
                      ==> (act:K->C->C) (group_inv G (FST z)) (l (SND z)) IN
                          group_carrier V`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_FREE_MODULE THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
    (MAP_EVERY X_GEN_TAC [`h:K`; `f:K#B->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!z. z IN group_carrier (G:K group) CROSS (b:B->bool)
                      ==> (f:K#B->A) z IN ring_carrier r` ASSUME_TAC THENL
     [UNDISCH_TAC `(f:K#B->A) IN group_carrier(FST(free_module (r:A ring)
                      (group_carrier (G:K group) CROSS (b:B->bool))))` THEN
      REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
                  IN_ELIM_THM; IN_CARTESIAN_PRODUCT; FST] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_homomorphism(V,V) ((act:K->C->C) h)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `h:K` o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_module]) THEN
      ASM_REWRITE_TAC[] THEN
      MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM; FST];
      ALL_TAC] THEN
    SUBGOAL_THEN `abelian_group(V:C group)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP; FST]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier (G:K group) CROSS (b:B->bool)
          ==> (e:A->C->C) ((f:K#B->A) z)
                ((act:K->C->C) (group_inv G (FST z)) ((l:B->C) (SND z))) IN
              group_carrier V`
    ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`V:C group`; `V:C group`; `(act:K->C->C) h`;
                   `group_carrier (G:K group) CROSS (b:B->bool)`;
                   `\z:K#B. (e:A->C->C) ((f:K#B->A) z)
                       ((act:K->C->C) (group_inv (G:K group) (FST z))
                        ((l:B->C) (SND z)))`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_CROSS; o_DEF] THEN
    DISCH_THEN SUBST1_TAC) THEN
    (SUBGOAL_THEN
     `group_carrier G CROSS (b:B->bool) =
      IMAGE (\z. (group_mul (G:K group) (FST z) h,SND z))
            (group_carrier G CROSS b)`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; FORALL_PAIR_THM;
                  IN_CROSS; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`x:K`; `i:B`] THEN EQ_TAC THENL
       [STRIP_TAC THEN
        MAP_EVERY EXISTS_TAC [`group_mul G x (group_inv G (h:K))`; `i:B`] THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
                     GROUP_MUL_LINV; GROUP_MUL_RID];
        STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]];
      ALL_TAC] THEN
    W(fun (asl,w) ->
      MP_TAC(PART_MATCH (lhand o rand) GROUP_SUM_IMAGE (rand w))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
      ASM_SMT_TAC[GROUP_MUL_RCANCEL];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; o_DEF] THEN
    MAP_EVERY X_GEN_TAC [`x:K`; `i:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; IN_CROSS; GROUP_MUL; GROUP_INV_MUL] THEN
    SUBGOAL_THEN `(f:K#B->A)(group_mul G x h,i) IN ring_carrier r`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_CROSS; GROUP_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]) THEN
    (SUBGOAL_THEN `!w. w IN group_carrier V
                     ==> (act:K->C->C) h (act (group_inv G h) w) = w`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `(act:K->C->C) (group_mul G h (group_inv G h)) w` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[GROUP_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_RINV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV]) THEN
    ASM_SMT_TAC[GROUP_INV]) in
  let QH_FREE_REGULAR_FIXED_CONST = prove
   (`!(G:K group) (b:B->bool) (f:K#B->A).
          (!h. h IN group_carrier G
               ==> RESTRICTION (group_carrier G CROSS b)
                     (\z. f(group_mul G (FST z) h,SND z)) = f)
          ==> !x i. x IN group_carrier G /\ i IN b
                    ==> f(x,i) = f(group_id G,i)`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o C AP_THM `(group_id G:K,i:B)`) THEN
    ASM_SIMP_TAC[RESTRICTION; IN_CROSS; GROUP_ID; GROUP_MUL_LID; FST; SND]) in
  let QH_FREE_REGULAR_PHI_CONST = prove
   (`!r G (V:C group) (e:A->C->C) (act:K->C->C) (b:B->bool) (l:B->C) (c:B->A).
          group_module r G (V,e) act /\ FINITE(group_carrier G) /\ FINITE b /\
          (!i. i IN b ==> l i IN group_carrier V) /\
          (!i. i IN b ==> c i IN ring_carrier r)
          ==> group_sum V (group_carrier G CROSS b)
                (\z. e (c (SND z)) (act (group_inv G (FST z)) (l (SND z)))) =
              group_module_norm G (V,e) act (group_sum V b (\i. e (c i) (l
                  i)))`,
    (REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
    SUBGOAL_THEN `abelian_group(V:C group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP; FST]; ALL_TAC] THEN
    SUBGOAL_THEN `!g. g IN group_carrier G
                      ==> group_homomorphism (V,V) ((act:K->C->C) g)`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `g:K` o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_module]) THEN
      ASM_REWRITE_TAC[] THEN
      MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM; FST];
      ALL_TAC] THEN
    REWRITE_TAC[group_module_norm; FST] THEN
    ABBREV_TAC `(y:C) = group_sum (V:C group) (b:B->bool)
                           (\i. (e:A->C->C) ((c:B->A) i) ((l:B->C) i))` THEN
    MP_TAC(ISPECL [`V:C group`; `group_carrier G:K->bool`; `b:B->bool`;
      `\(g:K) (i:B). (e:A->C->C) (c i) ((act:K->C->C) (group_inv G g) (l i))`]
      GROUP_SUM_SUM_PRODUCT) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[MODULE_SMUL; GROUP_INV]; ALL_TAC] THEN
    REWRITE_TAC[GSYM CROSS]) THEN
    (SUBGOAL_THEN
     `(\(i:K,j:B). (e:A->C->C) ((c:B->A) j)
          ((act:K->C->C) (group_inv (G:K group) i) ((l:B->C) j))) =
      (\z. e (c (SND z)) (act (group_inv G (FST z)) (l (SND z))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    TRANS_TAC EQ_TRANS
     `group_sum V (group_carrier G) (\g. (act:K->C->C) (group_inv G g) y)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      EXPAND_TAC "y" THEN
      MP_TAC(ISPECL [`V:C group`; `V:C group`;
                     `(act:K->C->C) (group_inv G g)`; `b:B->bool`;
                     `\i:B. (e:A->C->C) ((c:B->A) i) ((l:B->C) i)`]
        GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[GROUP_INV; o_DEF; FINITE_RESTRICT] THEN
      ANTS_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC]) THEN
    (MP_TAC(ISPECL [`V:C group`; `group_inv (G:K group)`;
                   `\g:K. (act:K->C->C) g y`; `group_carrier G:K->bool`]
      GROUP_SUM_IMAGE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[GROUP_INV_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (group_inv G) (group_carrier G) = group_carrier (G:K group)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN MESON_TAC[GROUP_INV; GROUP_INV_INV];
      DISCH_THEN(ACCEPT_TAC o SYM)])) in
  let QH_FREE_REGULAR_FIXED_KERNEL_ZERO = prove
   (`!r G (V:C group) (e:A->C->C) (act:K->C->C) (b:B->bool) (l:B->C) (f:K#B->A).
          group_module r G (V,e) act /\ FINITE(group_carrier G) /\ FINITE b /\
          (!i. i IN b ==> l i IN group_carrier V) /\
          (!x. x IN group_carrier V /\
               group_module_norm G (V,e) act x = group_id V
               ==> x IN group_augmentation_span r G (V,e) act) /\
          (!c. (!i. i IN b ==> c i IN ring_carrier r) /\
               group_sum V b (\i. e (c i) (l i)) IN
               group_augmentation_span r G (V,e) act
               ==> !i. i IN b ==> c i = ring_0 r) /\
          f IN group_carrier(FST(free_module r (group_carrier G CROSS b))) /\
          (!h. h IN group_carrier G
               ==> RESTRICTION (group_carrier G CROSS b)
                     (\z. f(group_mul G (FST z) h,SND z)) = f) /\
          group_sum V (group_carrier G CROSS b)
            (\z. e (f z) (act (group_inv G (FST z)) (l (SND z)))) = group_id V
          ==> f = group_id(FST(free_module r (group_carrier G CROSS b)))`,
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CARRIER_FREE_MODULE; IN_ELIM_THM]) THEN
    REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; FST; RING_ADDITIVE_GROUP] THEN
    SUBGOAL_THEN `!i. i IN b ==> (f:K#B->A)(group_id G,i) = ring_0 r`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `\i:B. (f:K#B->A)(group_id G,i)`) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[IN_CROSS; GROUP_ID]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[GROUP_SUM] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `V:C group`; `e:A->C->C`;
                     `act:K->C->C`; `b:B->bool`; `l:B->C`;
                     `\i:B. (f:K#B->A)(group_id G,i)`]
        QH_FREE_REGULAR_PHI_CONST) THEN
      ASM_SIMP_TAC[IN_CROSS; GROUP_ID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP QH_FREE_REGULAR_FIXED_CONST) THEN
      DISCH_TAC THEN REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[];
      ALL_TAC]) THEN
    (REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; RESTRICTION; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`x:K`; `i:B`] THEN COND_CASES_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP QH_FREE_REGULAR_FIXED_CONST) THEN
      ASM_SMT_TAC[];
      FIRST_X_ASSUM(MP_TAC o el 0 o CONJUNCTS o check (fun th ->
        try fst(dest_const(fst(strip_comb(lhand(concl th))))) = "EXTENSIONAL"
        with Failure _ -> false)) THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM IN] THEN REWRITE_TAC[IN_EXTENSIONAL] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_CROSS]])) in
  let QH_FREE_REGULAR_PHI_INJECTIVE = prove
   (`!r G (V:C group) (e:A->C->C) (act:K->C->C) (b:B->bool) (l:B->C) p.
          field r /\ FINITE(ring_carrier r) /\ prime p /\ ring_char r = p /\
          group_module r G (V,e) act /\ FINITE(group_carrier G) /\
          pgroup {p} G /\ FINITE b /\
          (!i. i IN b ==> l i IN group_carrier V) /\
          (!x. x IN group_carrier V /\
               group_module_norm G (V,e) act x = group_id V
               ==> x IN group_augmentation_span r G (V,e) act) /\
          (!c. (!i. i IN b ==> c i IN ring_carrier r) /\
               group_sum V b (\i. e (c i) (l i)) IN
               group_augmentation_span r G (V,e) act
               ==> !i. i IN b ==> c i = ring_0 r)
          ==> !f. f IN group_carrier(FST(free_module r (group_carrier G CROSS
              b)))
              /\
                  group_sum V (group_carrier G CROSS b)
                    (\z. e (f z) (act (group_inv G (FST z)) (l (SND z)))) =
                  group_id V
                  ==> f = group_id(FST(free_module r (group_carrier G CROSS
                      b)))`,
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `b:B->bool`]
      QH_GROUP_MODULE_FREE_REGULAR) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `V:C group`; `e:A->C->C`;
                   `act:K->C->C`; `b:B->bool`; `l:B->C`]
      QH_FREE_REGULAR_COMBINATION) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:C group,e:A->C->C)`;
                   `act:K->C->C`] GROUP_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
    SUBGOAL_THEN
     `group_submodule r G (free_module (r:A ring) (group_carrier (G:K group)
         CROSS
         (b:B->bool))) (\h (f:K#B->A). RESTRICTION (group_carrier (G:K group)
         CROSS (b:B->bool))
                      (\z. f(group_mul G (FST z) h,SND z)))
        (group_kernel (FST(free_module (r:A ring) (group_carrier (G:K group)
            CROSS
            (b:B->bool))),(V:C group))
        (\f:K#B->A. group_sum (V:C group) (group_carrier (G:K group) CROSS
            (b:B->bool))
           (\z. (e:A->C->C) (f z)
                 ((act:K->C->C) (group_inv G (FST z)) ((l:B->C) (SND z))))))`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (group_carrier
           (G:K
           group) CROSS (b:B->bool)))`; `SND(free_module (r:A ring)
               (group_carrier
           (G:K group) CROSS (b:B->bool)))`;
                       `V:C group`; `e:A->C->C`; `(\f:K#B->A. group_sum (V:C
                           group) (group_carrier (G:K group) CROSS (b:B->bool))
           (\z. (e:A->C->C) (f z)
                 ((act:K->C->C) (group_inv G (FST z)) ((l:B->C) (SND z)))))`]
          SUBMODULE_GROUP_KERNEL) THEN
        REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[MODULE_FREE_MODULE];
        REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [`h:K`; `f:K#B->A`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
          ASM_SIMP_TAC[];
          ASM_SIMP_TAC[]]];
      ALL_TAC]) THEN
    (X_GEN_TAC `f:K#B->A` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(group_kernel (FST(free_module (r:A ring) (group_carrier (G:K
        group) CROSS (b:B->bool))),(V:C group))
        (\f:K#B->A. group_sum (V:C group) (group_carrier (G:K group) CROSS
            (b:B->bool))
           (\z. (e:A->C->C) (f z)
                 ((act:K->C->C) (group_inv G (FST z)) ((l:B->C) (SND z))))))
                     subgroup_of FST(free_module (r:A ring) (group_carrier (G:K
                     group) CROSS (b:B->bool)))` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_submodule; SUBMODULE_IMP_SUBGROUP; PAIR]; ALL_TAC]
         THEN
    SUBGOAL_THEN
     `group_module r G (subgroup_generated (FST(free_module (r:A ring)
         (group_carrier (G:K group) CROSS (b:B->bool)))) (group_kernel
         (FST(free_module (r:A ring) (group_carrier (G:K group) CROSS
         (b:B->bool))),(V:C group))
        (\f:K#B->A. group_sum (V:C group) (group_carrier (G:K group) CROSS
            (b:B->bool))
           (\z. (e:A->C->C) (f z)
                 ((act:K->C->C) (group_inv G (FST z)) ((l:B->C) (SND
                     z)))))),SND(free_module (r:A ring) (group_carrier (G:K
                         group)
                     CROSS (b:B->bool))))
        (\h (f:K#B->A). RESTRICTION (group_carrier (G:K group) CROSS
            (b:B->bool))
                      (\z. f(group_mul G (FST z) h,SND z)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_SUBMODULE_IMP_GROUP_MODULE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_kernel (FST(free_module (r:A ring) (group_carrier
        (G:K group) CROSS (b:B->bool))),(V:C group))
        (\f:K#B->A. group_sum (V:C group) (group_carrier (G:K group) CROSS
            (b:B->bool))
           (\z. (e:A->C->C) (f z)
                 ((act:K->C->C) (group_inv G (FST z)) ((l:B->C) (SND z))))))`
                     ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(FST(free_module (r:A ring) (group_carrier (G:K
          group) CROSS (b:B->bool))))` THEN
      ASM_SIMP_TAC[FINITE_FREE_MODULE; FINITE_CROSS] THEN
      REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:K#B->A) IN group_kernel (FST(free_module (r:A ring)
        (group_carrier (G:K group) CROSS (b:B->bool))),(V:C group))
        (\f:K#B->A. group_sum (V:C group) (group_carrier (G:K group) CROSS
            (b:B->bool))
           (\z. (e:A->C->C) (f z)
                 ((act:K->C->C) (group_inv G (FST z)) ((l:B->C) (SND z)))))`
                     ASSUME_TAC THENL
     [ASM_REWRITE_TAC[group_kernel; IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
      `(subgroup_generated (FST(free_module (r:A ring) (group_carrier (G:K
          group)
          CROSS (b:B->bool)))) (group_kernel (FST(free_module (r:A ring)
          (group_carrier (G:K group) CROSS (b:B->bool))),(V:C group))
        (\f:K#B->A. group_sum (V:C group) (group_carrier (G:K group) CROSS
            (b:B->bool))
           (\z. (e:A->C->C) (f z)
                 ((act:K->C->C) (group_inv G (FST z)) ((l:B->C) (SND
                     z)))))),SND(free_module (r:A ring) (group_carrier (G:K
                         group)
                     CROSS (b:B->bool))))`;
      `(\h (f:K#B->A). RESTRICTION (group_carrier (G:K group) CROSS (b:B->bool))
                      (\z. f(group_mul G (FST z) h,SND z)))`; `p:num`]
                          QH_PGROUP_FIXED_VECTOR) THEN
    ASM_SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED)]) THEN
    (MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p ==> q)`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN_SING]; ALL_TAC] THEN
    REWRITE_TAC[NOT_EXISTS_THM; group_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `x:K#B->A` THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `V:C group`; `e:A->C->C`;
                   `act:K->C->C`; `b:B->bool`; `l:B->C`; `x:K#B->A`]
      QH_FREE_REGULAR_FIXED_KERNEL_ZERO) THEN
    ASM_REWRITE_TAC[])) in
  let QH_FREE_REGULAR_PHI_ONTO = prove
   (`!r G (V:C group) (e:A->C->C) (act:K->C->C) (b:B->bool) (l:B->C) p.
          field r /\ prime p /\ ring_char r = p /\
          group_module r G (V,e) act /\ FINITE(group_carrier V) /\
          FINITE(group_carrier G) /\ pgroup {p} G /\ FINITE b /\
          (!i. i IN b ==> l i IN group_carrier V) /\
          group_carrier V SUBSET
          module_span r (V,e)
            (IMAGE l b UNION group_augmentation_span r G (V,e) act)
          ==> IMAGE (\f. group_sum V (group_carrier G CROSS b)
                           (\z. e (f z) (act (group_inv G (FST z)) (l (SND
                               z)))))
                    (group_carrier(FST(free_module r (group_carrier G CROSS
                        b))))
                        =
              group_carrier V`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `V:C group`; `e:A->C->C`;
                   `act:K->C->C`; `b:B->bool`; `l:B->C`]
      QH_FREE_REGULAR_COMBINATION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `b:B->bool`]
      QH_GROUP_MODULE_FREE_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:C group,e:A->C->C)`;
                   `act:K->C->C`] GROUP_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `G:K group`; `V:C group`; `e:A->C->C`;
                         `act:K->C->C`; `p:num`]
      QH_PGROUP_SUBMODULE_AUGMENTATION_EQ) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL [`r:A ring`; `free_module r (group_carrier G CROSS
           (b:B->bool)):(K#B->A)group#(A->(K#B->A)->(K#B->A))`; `(V:C
           group,e:A->C->C)`;
                             `\f:K#B->A. group_sum (V:C group) (group_carrier G
                                 CROSS b) (\z. (e:A->C->C) (f z) ((act:K->C->C)
                                 (group_inv G (FST z)) ((l:B->C) (SND z))))`;
                                 `group_carrier(FST(free_module r
                                     (group_carrier G
                                 CROSS
            (b:B->bool)):(K#B->A)group#(A->(K#B->A)->(K#B->A))))`]
          SUBMODULE_HOMOMORPHIC_IMAGE) THEN
        ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
        MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
         [`r:A ring`; `FST(free_module r (group_carrier G CROSS
             (b:B->bool)):(K#B->A)group#(A->(K#B->A)->(K#B->A)))`;
             `SND(free_module r (group_carrier G CROSS
             (b:B->bool)):(K#B->A)group#(A->(K#B->A)->(K#B->A)))`]
             SUBMODULE_CARRIER)) THEN
        REWRITE_TAC[MODULE_FREE_MODULE];
        ALL_TAC] THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `h:K` THEN DISCH_TAC THEN X_GEN_TAC `f:K#B->A` THEN
      DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `RESTRICTION (group_carrier G CROSS b)
                    (\z. (f:K#B->A)(group_mul G (FST z) h,SND z))` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `free_module r (group_carrier G
          CROSS (b:B->bool)):(K#B->A)group#(A->(K#B->A)->(K#B->A))`; `\h
          (f:K#B->A). RESTRICTION (group_carrier G CROSS (b:B->bool)) (\z.
          f(group_mul G (FST z) h,SND z))`]
        GROUP_MODULE_ACTION) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`h:K`; `f:K#B->A`] o CONJUNCT1 o CONJUNCT2)
          THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `module_span r (V:C group,e:A->C->C)
        (IMAGE (l:B->C) b UNION
         group_augmentation_span r (G:K group) (V,e) (act:K->C->C))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_SPAN_MONO THEN
    MATCH_MP_TAC(SET_RULE
     `!s t u:C->bool. s SUBSET t ==> s UNION u SUBSET t UNION u`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `i:B` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `free_module_basis (r:A ring) (group_carrier G CROSS b) (group_id G:K,i:B)`
         THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_CROSS; GROUP_ID] THEN
    TRANS_TAC EQ_TRANS
     `group_sum V (group_carrier G CROSS b)
        (\z. if z = (group_id G:K,i:B) then (l:B->C) i else group_id V)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_DELTA THEN
      ASM_SIMP_TAC[IN_CROSS; GROUP_ID];
      MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`g:K`; `j:B`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[free_module_basis; RESTRICTION; IN_CROSS; PAIR_EQ] THEN
      ASM_CASES_TAC `g:K = group_id G /\ j:B = i` THEN ASM_REWRITE_TAC[] THENL
       [MP_TAC(ISPECL [`r:A ring`; `V:C group`; `e:A->C->C`] MODULE_1_SMUL) THEN
        ASM_SIMP_TAC[GROUP_INV_ID];
        MP_TAC(ISPECL [`r:A ring`; `V:C group`; `e:A->C->C`] MODULE_0_SMUL) THEN
        ASM_SIMP_TAC[GROUP_INV]]]) in
  let QH_FREE_REGULAR_DIMENSION = prove
   (`!r G (V:C group) (e:A->C->C) (act:K->C->C) (b:B->bool) (l:B->C) p.
          field r /\ FINITE(ring_carrier r) /\ prime p /\ ring_char r = p /\
          group_module r G (V,e) act /\ FINITE(group_carrier V) /\
          FINITE(group_carrier G) /\ pgroup {p} G /\ FINITE b /\
          (!i. i IN b ==> l i IN group_carrier V) /\
          (!x. x IN group_carrier V /\
               group_module_norm G (V,e) act x = group_id V
               ==> x IN group_augmentation_span r G (V,e) act) /\
          (!c. (!i. i IN b ==> c i IN ring_carrier r) /\
               group_sum V b (\i. e (c i) (l i)) IN
               group_augmentation_span r G (V,e) act
               ==> !i. i IN b ==> c i = ring_0 r) /\
          group_carrier V SUBSET
          module_span r (V,e)
            (IMAGE l b UNION group_augmentation_span r G (V,e) act)
          ==> module_dimension r (V,e) = CARD(group_carrier G) * CARD b`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:C group,e:A->C->C)`;
                   `act:K->C->C`] GROUP_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `V:C group`; `e:A->C->C`;
                   `act:K->C->C`; `b:B->bool`; `l:B->C`]
      QH_FREE_REGULAR_COMBINATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `V:C group`; `e:A->C->C`;
                   `act:K->C->C`; `b:B->bool`; `l:B->C`; `p:num`]
      QH_FREE_REGULAR_PHI_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `V:C group`; `e:A->C->C`;
                   `act:K->C->C`; `b:B->bool`; `l:B->C`; `p:num`]
      QH_FREE_REGULAR_PHI_ONTO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(free_module r (group_carrier G CROSS
         (b:B->bool)):(K#B->A)group#(A->(K#B->A)->(K#B->A)))`; `SND(free_module
             r
         (group_carrier G CROSS
         (b:B->bool)):(K#B->A)group#(A->(K#B->A)->(K#B->A)))`; `V:C group`;
         `e:A->C->C`;
      `\f:K#B->A. group_sum (V:C group) (group_carrier G CROSS b) (\z.
          (e:A->C->C)
          (f z) ((act:K->C->C) (group_inv G (FST z)) ((l:B->C) (SND z))))`]
          MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `free_module r (group_carrier G CROSS
        (b:B->bool)):(K#B->A)group#(A->(K#B->A)->(K#B->A))`; `(V:C
        group,e:A->C->C)`; `\f:K#B->A. group_sum (V:C group) (group_carrier G
        CROSS b) (\z. (e:A->C->C) (f z) ((act:K->C->C) (group_inv G (FST z))
        ((l:B->C) (SND z))))`]
      MODULE_DIMENSION_ISOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_ISOMORPHISM_GEN] THEN
      REWRITE_TAC[GSYM GROUP_MONOMORPHISM_EPIMORPHISM] THEN
      ASM_REWRITE_TAC[GROUP_MONOMORPHISM; group_epimorphism; FST] THEN
      REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `f:K#B->A` THEN EQ_TAC THENL
       [ASM_SMT_TAC[];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID] THEN
        FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
          GEN_REWRITE_RULE I [group_homomorphism]) THEN
        REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[MODULE_DIMENSION_FREE_MODULE; FINITE_CROSS; CARD_CROSS]) in
  let QH_QUOTIENT_LIFT_INDEPENDENT = prove
   (`!r (V:C group) (e:A->C->C) (n:C->bool) (b:(C->bool)->bool)
      (l:(C->bool)->C).
          module r (V,e) /\ submodule r (V,e) n /\ FINITE b /\
          module_independent r (quotient_module (V,e) n) b /\
          (!i. i IN b ==> l i IN group_carrier V /\ right_coset V n (l i) = i)
          ==> !c. (!i. i IN b ==> c i IN ring_carrier r) /\
                  group_sum V b (\i. e (c i) (l i)) IN n
                  ==> !i. i IN b ==> c i = ring_0 r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(n:C->bool) subgroup_of (V:C group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `abelian_group (V:C group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `(n:C->bool) normal_subgroup_of (V:C group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
    UNDISCH_TAC
     `module_independent r (quotient_module (V:C group,e:A->C->C) n)
                         (b:(C->bool)->bool)` THEN
    REWRITE_TAC[quotient_module; module_independent] THEN
    DISCH_THEN(MP_TAC o SPECL [`b:(C->bool)->bool`; `c:(C->bool)->A`] o
               CONJUNCT2) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
    TRANS_TAC EQ_TRANS
     `group_sum (quotient_group V (n:C->bool)) (b:(C->bool)->bool)
        (right_coset V n o (\i. (e:A->C->C) ((c:(C->bool)->A) i)
                                    ((l:(C->bool)->C) i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:C->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN
      SUBGOAL_THEN `(l:(C->bool)->C) i IN group_carrier V /\
                    right_coset V (n:C->bool) (l i) = i` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `V:C group`; `e:A->C->C`; `n:C->bool`]
        QUOTIENT_MODULE_SMUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`(c:(C->bool)->A) i`; `(l:(C->bool)->C) i`])
          THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`V:C group`; `quotient_group V (n:C->bool)`;
                   `right_coset V (n:C->bool)`; `b:(C->bool)->bool`;
                   `\i. (e:A->C->C) ((c:(C->bool)->A) i) ((l:(C->bool)->C) i)`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP; GROUP_HOMOMORPHISM_RIGHT_COSET;
                 FINITE_RESTRICT] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:C->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `V:C group`; `e:A->C->C`] MODULE_SMUL) THEN
      ASM_MESON_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SMT_TAC[RIGHT_COSET_EQ_SUBGROUP; subgroup_of; SUBSET]) in
  let QH_PGROUP_DIMENSION_COINVARIANTS_FIELD = prove
   (`!r G (V:C group) (e:A->C->C) (act:K->C->C) p.
          field r /\ FINITE(ring_carrier r) /\ prime p /\ ring_char r = p /\
          group_module r G (V,e) act /\ FINITE(group_carrier V) /\
          FINITE(group_carrier G) /\ pgroup {p} G /\
          (!x. x IN group_carrier V /\
               group_module_norm G (V,e) act x = group_id V
               ==> x IN group_augmentation_span r G (V,e) act)
          ==> module_dimension r (V,e) =
              CARD(group_carrier G) *
              module_dimension r
               (quotient_module (V,e) (group_augmentation_span r G (V,e) act))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:C group,e:A->C->C)`;
                   `act:K->C->C`] GROUP_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:C group,e:A->C->C)`;
                   `act:K->C->C`] MODULE_GROUP_TATE_COHOMOLOGY_MINUS1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ABBREV_TAC `n = group_augmentation_span r (G:K group) (V:C group,e:A->C->C)
                      (act:K->C->C)` THEN
    SUBGOAL_THEN `(n:C->bool) normal_subgroup_of (V:C group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                    SUBMODULE_IMP_SUBGROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module r (quotient_group V (n:C->bool),
                (\a c. group_setmul V n (IMAGE ((e:A->C->C) a) c)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(V:C group,e:A->C->C)`; `n:C->bool`]
        MODULE_QUOTIENT_MODULE) THEN
      ASM_REWRITE_TAC[quotient_module];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `quotient_group V (n:C->bool)`;
                   `\a c. group_setmul V (n:C->bool) (IMAGE ((e:A->C->C) a) c)`]
      MODULE_BASIS_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:(C->bool)->bool`) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
                GEN_REWRITE_RULE I [module_independent]) THEN
    SUBGOAL_THEN `FINITE(group_carrier(quotient_group V (n:C->bool)))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP; SIMPLE_IMAGE; FINITE_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(b:(C->bool)->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(quotient_group V (n:C->bool))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i IN b
          ==> ?x. x IN group_carrier V /\ right_coset V (n:C->bool) x = i`
    MP_TAC THENL
     [X_GEN_TAC `i:C->bool` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `(b:(C->bool)->bool) SUBSET group_carrier(quotient_group V n)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `i:C->bool`) THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MESON_TAC[];
      REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `l:(C->bool)->C`)] THEN
    SUBGOAL_THEN `!i. i IN b ==> (l:(C->bool)->C) i IN group_carrier V`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `V:C group`; `e:A->C->C`; `n:C->bool`;
                   `b:(C->bool)->bool`; `l:(C->bool)->C`]
      QH_QUOTIENT_LIFT_INDEPENDENT) THEN
    ASM_REWRITE_TAC[quotient_module] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:C group`; `e:A->C->C`; `n:C->bool`;
                   `b:(C->bool)->bool`; `l:(C->bool)->C`]
      QH_QUOTIENT_LIFT_SPANNING) THEN
    ASM_REWRITE_TAC[quotient_module] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `V:C group`; `e:A->C->C`;
                   `act:K->C->C`; `b:(C->bool)->bool`; `l:(C->bool)->C`;
                   `p:num`] QH_FREE_REGULAR_DIMENSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[quotient_module] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MODULE_DIMENSION_EQ_CARD THEN ASM_REWRITE_TAC[]) in
  let QH_MOD_IDEAL_NORM_COSET = prove
   (`!(r:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B) j x.
          group_module r G (P,e) act /\ ring_ideal r j /\
          FINITE(group_carrier G) /\ x IN group_carrier P
          ==> group_module_norm G (module_mod_ideal r (P,e) j)
                (group_quotient_module_action (P,e)
                   (module_ideal_product r (P,e) j (group_carrier P)) act)
                (right_coset P
                   (module_ideal_product r (P,e) j (group_carrier P)) x) =
              right_coset P (module_ideal_product r (P,e) j (group_carrier P))
                (group_module_norm G (P,e) act x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `module (r:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    SUBGOAL_THEN `abelian_group (P:B group)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP); ALL_TAC] THEN
    SUBGOAL_THEN
     `module_ideal_product (r:A ring) (P,(e:A->B->B)) j (group_carrier P)
      subgroup_of (P:B group)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(P:B group,(e:A->B->B))`; `j:A->bool`;
        `group_carrier (P:B group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
      ASM_SIMP_TAC[submodule];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_ideal_product (r:A ring) (P,(e:A->B->B)) j (group_carrier P)
      normal_subgroup_of (P:B group)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!g y. g IN group_carrier G /\ y IN group_carrier P
            ==> (act:K->B->B) g y IN group_carrier P`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module; group_action; FST]; ALL_TAC] THEN
    REWRITE_TAC[group_module_norm] THEN
    SUBGOAL_THEN
     `FST(module_mod_ideal (r:A ring) (P,(e:A->B->B)) j) =
      quotient_group P (module_ideal_product r (P,e) j (group_carrier P))`
    SUBST1_TAC THENL
     [REWRITE_TAC[module_mod_ideal]; ALL_TAC] THEN
    REWRITE_TAC[FST] THEN
    MP_TAC(ISPECL [`P:B group`;
      `quotient_group P (module_ideal_product (r:A ring) (P,(e:A->B->B)) j
        (group_carrier P))`;
      `right_coset P (module_ideal_product (r:A ring) (P,(e:A->B->B)) j
        (group_carrier P))`;
      `group_carrier (G:K group)`; `\g:K. (act:K->B->B) g x`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; ABELIAN_QUOTIENT_GROUP;
        FINITE_RESTRICT];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(P:B group,(e:A->B->B))`;
      `act:K->B->B`;
      `module_ideal_product (r:A ring) (P,(e:A->B->B)) j (group_carrier P)`;
      `g:K`; `x:B`] GROUP_QUOTIENT_MODULE_ACTION) THEN
    ASM_SIMP_TAC[QH_GROUP_SUBMODULE_MODULE_IDEAL_PRODUCT; FST]) in
  let QH_MODULE_IDEAL_PRODUCT_PRINCIPAL_SUBSET = prove
   (`!(r:A ring) (P:B group) (e:A->B->B) w.
          module r (P,e) /\ w IN ring_carrier r
          ==> module_ideal_product r (P,e) (ideal_generated r {w})
                (group_carrier P) SUBSET IMAGE (e w) (group_carrier P)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(P:B group,(e:A->B->B))`;
        `(P:B group,(e:A->B->B))`; `(e:A->B->B) w`;
        `group_carrier(P:B group)`] SUBMODULE_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; SUBMODULE_CARRIER; FST];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC))) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(e:A->B->B) c x` THEN
    MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`] MODULE_MUL_SMUL) THEN
    MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[]) in
  let QH_MOD_IDEAL_COSET_DIV_SMUL = prove
   (`!(r:A ring) (P:B group) (e:A->B->B) w y m.
          module r (P,e) /\ w IN ring_carrier r /\
          y IN group_carrier P /\ m IN group_carrier P
          ==> right_coset P (module_ideal_product r (P,e) (ideal_generated r
              {w})
                (group_carrier P)) (group_div P y (e w m)) =
              right_coset P (module_ideal_product r (P,e) (ideal_generated r
                  {w})
                (group_carrier P)) y`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `abelian_group (P:B group)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP); ALL_TAC] THEN
    SUBGOAL_THEN
     `module_ideal_product (r:A ring) (P,(e:A->B->B)) (ideal_generated r {w})
        (group_carrier P) subgroup_of (P:B group)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(P:B group,(e:A->B->B))`;
        `ideal_generated (r:A ring) {w}`;
        `group_carrier (P:B group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
      ASM_SIMP_TAC[submodule];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:A->B->B) w m IN module_ideal_product (r:A ring) (P,e)
        (ideal_generated r {w}) (group_carrier P)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_SING;
        IN_ELIM_THM; RING_DIVIDES_REFL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_DIV] THEN
    SUBGOAL_THEN
     `group_div P (group_div P y ((e:A->B->B) w m)) y =
      group_inv P (e w m)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[group_div; GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV] THEN
      ASM_SMT_TAC[abelian_group; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
        GROUP_MUL_RID; GROUP_INV];
      ASM_MESON_TAC[IN_SUBGROUP_INV]]) in
  let QH_MOD_IDEAL_NORM_KERNEL = prove
   (`!(l:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B) w.
          group_module l G (P,e) act /\ FINITE(group_carrier G) /\
          w IN ring_carrier l /\ ~(w = ring_0 l) /\
          module_torsion l (P,e) = {group_id P} /\
          (!x. x IN group_carrier P /\
               (!g. g IN group_carrier G ==> act g x = x)
               ==> ?m. m IN group_carrier P /\
                       group_module_norm G (P,e) act m = x) /\
          (!x. x IN group_carrier P /\
               group_module_norm G (P,e) act x = group_id P
               ==> x IN group_augmentation_span l G (P,e) act)
          ==> !X. X IN group_carrier
                    (FST(module_mod_ideal l (P,e) (ideal_generated l {w}))) /\
                  group_module_norm G
                    (module_mod_ideal l (P,e) (ideal_generated l {w}))
                    (group_quotient_module_action (P,e)
                       (module_ideal_product l (P,e) (ideal_generated l {w})
                          (group_carrier P)) act) X =
                  group_id
                    (FST(module_mod_ideal l (P,e) (ideal_generated l {w})))
                  ==> X IN group_augmentation_span
                        (quotient_ring l (ideal_generated l {w})) G
                        (module_mod_ideal l (P,e) (ideal_generated l {w}))
                        (group_quotient_module_action (P,e)
                           (module_ideal_product l (P,e)
                              (ideal_generated l {w}) (group_carrier P)) act)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `module (l:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `abelian_group (P:B group)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP); ALL_TAC] THEN
    SUBGOAL_THEN `ring_ideal (l:A ring) (ideal_generated l {w})` ASSUME_TAC
    THENL [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module_ideal_product (l:A ring) (P,(e:A->B->B)) (ideal_generated l {w})
        (group_carrier P) subgroup_of (P:B group)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:A ring`; `(P:B group,(e:A->B->B))`;
        `ideal_generated (l:A ring) {w}`;
        `group_carrier (P:B group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
      ASM_SIMP_TAC[submodule];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_ideal_product (l:A ring) (P,(e:A->B->B)) (ideal_generated l {w})
        (group_carrier P) normal_subgroup_of (P:B group)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `FST(module_mod_ideal (l:A ring) (P,(e:A->B->B)) (ideal_generated l {w})) =
      quotient_group P (module_ideal_product l (P,e) (ideal_generated l {w})
        (group_carrier P))`
    SUBST1_TAC THENL
     [REWRITE_TAC[module_mod_ideal]; ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `X:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) MP_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
    MP_TAC(ISPECL [`l:A ring`; `G:K group`; `P:B group`; `e:A->B->B`;
      `act:K->B->B`; `ideal_generated (l:A ring) {w}`; `y:B`]
      QH_MOD_IDEAL_NORM_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `G:K group`; `(P:B group,(e:A->B->B))`;
      `act:K->B->B`] GROUP_MODULE_NORM) THEN
    ASM_REWRITE_TAC[group_invariants; FST; IN_ELIM_THM; module_homomorphism]
        THEN
    STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_module_norm G (P,(e:A->B->B)) (act:K->B->B) y IN
      module_ideal_product (l:A ring) (P,e) (ideal_generated l {w})
        (group_carrier P)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`P:B group`;
        `module_ideal_product (l:A ring) (P,(e:A->B->B)) (ideal_generated l {w})
          (group_carrier P)`;
        `group_module_norm G (P,(e:A->B->B)) (act:K->B->B) y`]
        RIGHT_COSET_EQ_SUBGROUP) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`; `w:A`]
      QH_MODULE_IDEAL_PRODUCT_PRINCIPAL_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC
      `group_module_norm G (P,(e:A->B->B)) (act:K->B->B) y`) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!g. g IN group_carrier G ==> (act:K->B->B) g z = z`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      MATCH_MP_TAC QH_MODULE_TORSION_FREE_SMUL_CANCEL THEN
      MAP_EVERY EXISTS_TAC [`l:A ring`; `P:B group`; `e:A->B->B`; `w:A`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[group_module; group_action; FST]; ALL_TAC] THEN
      SUBGOAL_THEN
       `module_homomorphism (l:A ring) ((P,(e:A->B->B)),(P,e)) ((act:K->B->B)
           g)`
      ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
      MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`; `P:B group`;
        `e:A->B->B`; `(act:K->B->B) g`] MODULE_HOMOMORPHISM_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`w:A`; `z:B`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_THEN
       `group_module_norm G (P,(e:A->B->B)) (act:K->B->B) y = e w z`
       (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:B` o check (can (find_term is_exists) o
        concl))
    THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `group_module_norm G (P,(e:A->B->B)) (act:K->B->B)
        (group_div P y (e w m)) = group_id P`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
      ASM_SIMP_TAC[GROUP_DIV_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div P y ((e:A->B->B) w m) IN
      group_augmentation_span l G (P,e) (act:K->B->B)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `G:K group`; `P:B group`; `e:A->B->B`;
      `act:K->B->B`; `ideal_generated (l:A ring) {w}`;
      `group_div P y ((e:A->B->B) w m)`] QH_MOD_IDEAL_AUGMENTATION_COSET) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`; `w:A`; `y:B`; `m:B`]
      QH_MOD_IDEAL_COSET_DIV_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]) in
  let QH_GROUP_MODULE_NORM_AUGMENTATION = prove
   (`!(r:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B) x.
          group_module r G (P,e) act /\ FINITE(group_carrier G) /\
          x IN group_augmentation_span r G (P,e) act
          ==> group_module_norm G (P,e) act x = group_id P`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `module (r:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(P:B group,(e:A->B->B))`;
      `act:K->B->B`] GROUP_MODULE_NORM) THEN
    ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_homomorphism (P,P)
        (group_module_norm G (P,(e:A->B->B)) (act:K->B->B))`
    ASSUME_TAC THENL [ASM_SMT_TAC[module_homomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_augmentation_span (r:A ring) G (P,e) act SUBSET
      group_kernel (P,P) (group_module_norm G (P,(e:A->B->B)) (act:K->B->B))`
    MP_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_SIMP_TAC[]] THEN
    REWRITE_TAC[group_augmentation_span] THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_GROUP_KERNEL THEN EXISTS_TAC `e:A->B->B` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; FST; group_kernel] THEN
    X_GEN_TAC `z:B` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`g:K`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(act:K->B->B) g y IN group_carrier P` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module; group_action; FST]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_module_norm G (P,(e:A->B->B)) (act:K->B->B) y IN group_carrier P`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_module_norm; FST; GROUP_SUM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`P:B group`; `P:B group`;
      `group_module_norm G (P,(e:A->B->B)) (act:K->B->B)`]
      GROUP_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`P:B group`; `P:B group`;
      `group_module_norm G (P,(e:A->B->B)) (act:K->B->B)`]
      GROUP_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV]) in
  let QH_AUGMENTATION_SMUL_CANCEL = prove
   (`!(r:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B) a x.
          group_module r G (P,e) act /\ FINITE(group_carrier G) /\
          module_torsion r (P,e) = {group_id P} /\
          (!x. x IN group_carrier P /\
               group_module_norm G (P,e) act x = group_id P
               ==> x IN group_augmentation_span r G (P,e) act) /\
          a IN ring_carrier r /\ ~(a = ring_0 r) /\ x IN group_carrier P /\
          e a x IN group_augmentation_span r G (P,e) act
          ==> x IN group_augmentation_span r G (P,e) act`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(P:B group,(e:A->B->B))`;
      `act:K->B->B`] GROUP_MODULE_NORM) THEN
    ASM_REWRITE_TAC[FST; module_homomorphism; SND] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_module_norm G (P,(e:A->B->B)) (act:K->B->B) x IN group_carrier P`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_module_norm; FST; GROUP_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_module_norm G (P,(e:A->B->B)) (act:K->B->B) x IN
      module_torsion (r:A ring) (P,e)`
    MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[IN_SING]] THEN
    REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`a:A`; `x:B`] th) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
    MATCH_MP_TAC QH_GROUP_MODULE_NORM_AUGMENTATION THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]) in
  let QH_QUOTIENT_AUGMENTATION_TORSION_FREE = prove
   (`!(r:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B).
          group_module r G (P,e) act /\ FINITE(group_carrier G) /\
          module_torsion r (P,e) = {group_id P} /\
          (!x. x IN group_carrier P /\
               group_module_norm G (P,e) act x = group_id P
               ==> x IN group_augmentation_span r G (P,e) act)
          ==> module_torsion r
                (quotient_module (P,e) (group_augmentation_span r G (P,e) act))
                    =
              {group_id(FST(quotient_module (P,e)
                              (group_augmentation_span r G (P,e) act)))}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `module (r:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    SUBGOAL_THEN
     `submodule (r:A ring) (P:B group,e:A->B->B)
        (group_augmentation_span r (G:K group) (P,e) (act:K->B->B))`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_augmentation_span] THEN
      MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`;
      `SND(quotient_module (P:B group,(e:A->B->B))
         (group_augmentation_span (r:A ring) (G:K group) (P,e)
            (act:K->B->B)))`;
      `FST(quotient_module (P:B group,(e:A->B->B))
         (group_augmentation_span (r:A ring) (G:K group) (P,e)
            (act:K->B->B)))`] module_torsion) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
    ONCE_REWRITE_TAC[EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `z:B->bool` THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL [`r:A ring`; `(P:B group,(e:A->B->B))`;
        `group_augmentation_span (r:A ring) (G:K group) (P,(e:A->B->B))
           (act:K->B->B)`; `a:A`] QUOTIENT_MODULE_SMUL_EQ_ID) THEN
      ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC QH_AUGMENTATION_SMUL_CANCEL THEN
        EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `(P:B group,(e:A->B->B))`;
        `group_augmentation_span (r:A ring) (G:K group) (P,(e:A->B->B))
           (act:K->B->B)`] MODULE_QUOTIENT_MODULE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      CONJ_TAC THENL [REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_id P IN module_torsion (r:A ring) (P:B group,(e:A->B->B))`
      MP_TAC THENL [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
      REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
      EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`;
        `FST(quotient_module (P:B group,(e:A->B->B))
           (group_augmentation_span (r:A ring) (G:K group) (P,e)
              (act:K->B->B)))`;
        `SND(quotient_module (P:B group,(e:A->B->B))
           (group_augmentation_span (r:A ring) (G:K group) (P,e)
              (act:K->B->B)))`] MODULE_SMUL_ID) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]) in
  let QH_QUOTIENT_AUGMENTATION_FREE = prove
   (`!(r:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B).
          PID r /\ group_module r G (P,e) act /\ FINITE(group_carrier G) /\
          module_torsion r (P,e) = {group_id P} /\
          (?b. FINITE b /\ module_basis r (P,e) b) /\
          (!x. x IN group_carrier P /\
               group_module_norm G (P,e) act x = group_id P
               ==> x IN group_augmentation_span r G (P,e) act)
          ==> ?c. FINITE c /\
                  module_basis r
                    (quotient_module (P,e)
                       (group_augmentation_span r G (P,e) act)) c`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `module (r:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    SUBGOAL_THEN
     `submodule (r:A ring) (P:B group,e:A->B->B)
        (group_augmentation_span r (G:K group) (P,e) (act:K->B->B))`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_augmentation_span] THEN
      MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module (r:A ring)
        (quotient_module (P:B group,(e:A->B->B))
           (group_augmentation_span r (G:K group) (P,e) (act:K->B->B)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `finitely_generated_module (r:A ring) (P:B group,(e:A->B->B))`
    ASSUME_TAC THENL
     [REWRITE_TAC[finitely_generated_module] THEN
      EXISTS_TAC `b:B->bool` THEN
      ASM_SMT_TAC[module_basis; module_independent];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `finitely_generated_module (r:A ring)
        (quotient_module (P:B group,(e:A->B->B))
           (group_augmentation_span r (G:K group) (P,e) (act:K->B->B)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITELY_GENERATED_QUOTIENT_MODULE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `P:B group`; `e:A->B->B`;
      `act:K->B->B`] QH_QUOTIENT_AUGMENTATION_TORSION_FREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`;
      `FST(quotient_module (P:B group,(e:A->B->B))
         (group_augmentation_span (r:A ring) (G:K group) (P,e)
            (act:K->B->B)))`;
      `SND(quotient_module (P:B group,(e:A->B->B))
         (group_augmentation_span (r:A ring) (G:K group) (P,e)
            (act:K->B->B)))`] PID_TORSION_FREE_FREE) THEN
    ASM_REWRITE_TAC[PAIR]) in
  let QH_QUOTIENT_IDEAL_PRODUCT_IMP_AUGMENTATION = prove
   (`!(l:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B) w z.
          group_module l G (P,e) act /\ w IN ring_carrier l /\
          z IN group_carrier P /\
          right_coset P (group_augmentation_span l G (P,e) act) z IN
          module_ideal_product l
            (quotient_module (P,e) (group_augmentation_span l G (P,e) act))
            (ideal_generated l {w})
            (group_carrier(FST(quotient_module (P,e)
                                 (group_augmentation_span l G (P,e) act))))
          ==> right_coset P
                (module_ideal_product l (P,e) (ideal_generated l {w})
                   (group_carrier P)) z IN
              group_augmentation_span (quotient_ring l (ideal_generated l {w}))
                G (module_mod_ideal l (P,e) (ideal_generated l {w}))
                (group_quotient_module_action (P,e)
                   (module_ideal_product l (P,e) (ideal_generated l {w})
                      (group_carrier P)) act)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `module (l:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    SUBGOAL_THEN
     `submodule (l:A ring) (P:B group,e:A->B->B)
        (group_augmentation_span l (G:K group) (P,e) (act:K->B->B))`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_augmentation_span] THEN
      MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(group_augmentation_span (l:A ring) (G:K group) (P:B group,e:A->B->B)
        (act:K->B->B)) subgroup_of P /\
      (group_augmentation_span l G (P,e) act) normal_subgroup_of P`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                    SUBMODULE_IMP_SUBGROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module (l:A ring)
        (quotient_module (P:B group,(e:A->B->B))
           (group_augmentation_span l (G:K group) (P,e) (act:K->B->B)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`;
      `FST(quotient_module (P:B group,(e:A->B->B))
         (group_augmentation_span (l:A ring) (G:K group) (P,e)
            (act:K->B->B)))`;
      `SND(quotient_module (P:B group,(e:A->B->B))
         (group_augmentation_span (l:A ring) (G:K group) (P,e)
            (act:K->B->B)))`; `w:A`]
      QH_MODULE_IDEAL_PRODUCT_PRINCIPAL_SUBSET) THEN
    ASM_REWRITE_TAC[PAIR; SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC
     `right_coset P (group_augmentation_span (l:A ring) (G:K group)
        (P:B group,(e:A->B->B)) (act:K->B->B)) z`) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    REWRITE_TAC[quotient_module; FST; SND] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Y:B->bool` (CONJUNCTS_THEN2 MP_TAC
      (X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
    MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`;
      `group_augmentation_span (l:A ring) (G:K group) (P:B group,(e:A->B->B))
         (act:K->B->B)`] QUOTIENT_MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    SUBGOAL_THEN `(e:A->B->B) w y IN group_carrier P` ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`; `w:A`; `z:B`; `y:B`]
      QH_MOD_IDEAL_COSET_DIV_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC QH_MOD_IDEAL_AUGMENTATION_COSET THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]) in
  let QH_MODULE_IDEAL_PRODUCT_COSET_QUOTIENT = prove
   (`!(l:A ring) (P:B group) (e:A->B->B) t w n.
          module l (P,e) /\ submodule l (P,e) t /\ w IN ring_carrier l /\
          n IN module_ideal_product l (P,e) (ideal_generated l {w})
                 (group_carrier P)
          ==> right_coset P t n IN
              module_ideal_product l (quotient_module (P,e) t)
                (ideal_generated l {w})
                (group_carrier(FST(quotient_module (P,e) t)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`; `w:A`]
      QH_MODULE_IDEAL_PRODUCT_PRINCIPAL_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `n:B`) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `(t:B->bool) subgroup_of P /\ t normal_subgroup_of P`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                    SUBMODULE_IMP_SUBGROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `module (l:A ring) (quotient_module (P:B group,(e:A->B->B)) t)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `right_coset P t (v:B) IN
      group_carrier(FST(quotient_module (P:B group,(e:A->B->B)) t))`
    ASSUME_TAC THENL
     [REWRITE_TAC[quotient_module; FST] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`; `t:B->bool`]
      QUOTIENT_MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`w:A`; `v:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`l:A ring`;
      `FST(quotient_module (P:B group,(e:A->B->B)) t)`;
      `SND(quotient_module (P:B group,(e:A->B->B)) t)`;
      `ideal_generated (l:A ring) {w}`;
      `group_carrier(FST(quotient_module (P:B group,(e:A->B->B)) t))`;
      `w:A`; `right_coset P t (v:B)`] MODULE_IDEAL_PRODUCT_INC) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      MP_TAC(ISPECL [`l:A ring`; `{w:A}`] IDEAL_GENERATED_SUBSET_CARRIER) THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_SING] THEN ASM_MESON_TAC[];
      REWRITE_TAC[quotient_module; SND]]) in
  let QH_MOD_IDEAL_AUGMENTATION_SUBSET_IMAGE = prove
   (`!(l:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B) j s.
          group_module l G (P,e) act /\ ring_ideal l j /\
          submodule l (P,e) s /\
          group_augmentation_span l G (P,e) act SUBSET s
          ==> group_augmentation_span (quotient_ring l j) G
                (module_mod_ideal l (P,e) j)
                (group_quotient_module_action (P,e)
                   (module_ideal_product l (P,e) j (group_carrier P)) act)
              SUBSET
              IMAGE (right_coset P
                       (module_ideal_product l (P,e) j (group_carrier P))) s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `module (l:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
     [ASM_MESON_TAC[group_module]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module_ideal_product (l:A ring) (P,(e:A->B->B)) j (group_carrier P)
      subgroup_of (P:B group)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:A ring`; `(P:B group,(e:A->B->B))`; `j:A->bool`;
        `group_carrier (P:B group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
      ASM_SIMP_TAC[submodule];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_ideal_product (l:A ring) (P,(e:A->B->B)) j (group_carrier P)
      normal_subgroup_of (P:B group)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FST(module_mod_ideal (l:A ring) (P,(e:A->B->B)) j) =
      quotient_group P (module_ideal_product l (P,e) j (group_carrier P))`
    ASSUME_TAC THENL
     [REWRITE_TAC[module_mod_ideal]; ALL_TAC] THEN
    MP_TAC(ISPECL [`quotient_ring (l:A ring) j`;
      `FST(module_mod_ideal (l:A ring) (P:B group,(e:A->B->B)) j)`;
      `SND(module_mod_ideal (l:A ring) (P:B group,(e:A->B->B)) j)`;
      `{group_mul (FST(module_mod_ideal (l:A ring) (P:B group,(e:A->B->B)) j))
         (group_quotient_module_action (P,e)
            (module_ideal_product l (P,e) j (group_carrier P))
            (act:K->B->B) g x)
         (group_inv (FST(module_mod_ideal l (P,e) j)) x) |g,x|
         g IN group_carrier (G:K group) /\
         x IN group_carrier(FST(module_mod_ideal l (P,e) j))}`;
      `IMAGE (right_coset P
         (module_ideal_product (l:A ring) (P:B group,(e:A->B->B)) j
            (group_carrier P))) s`] MODULE_SPAN_MINIMAL) THEN
    REWRITE_TAC[PAIR; GSYM group_augmentation_span] THEN REWRITE_TAC[ETA_AX]
        THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC QH_MOD_IDEAL_IMAGE_SUBMODULE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `Z:B->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `g:K` (X_CHOOSE_THEN `X:B->bool`
      STRIP_ASSUME_TAC) o CONJUNCT2) THEN
    UNDISCH_TAC
     `X IN group_carrier(FST(module_mod_ideal (l:A ring)
        (P:B group,(e:A->B->B)) j))` THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN `(act:K->B->B) g x IN group_carrier P` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module; group_action; FST]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `G:K group`; `(P:B group,(e:A->B->B))`;
      `act:K->B->B`;
      `module_ideal_product (l:A ring) (P,(e:A->B->B)) j (group_carrier P)`;
      `g:K`; `x:B`] GROUP_QUOTIENT_MODULE_ACTION) THEN
    ASM_SIMP_TAC[QH_GROUP_SUBMODULE_MODULE_IDEAL_PRODUCT; FST] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`P:B group`;
      `quotient_group P (module_ideal_product (l:A ring) (P,(e:A->B->B)) j
        (group_carrier P))`;
      `right_coset P (module_ideal_product (l:A ring) (P,(e:A->B->B)) j
        (group_carrier P))`] GROUP_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`P:B group`;
      `quotient_group P (module_ideal_product (l:A ring) (P,(e:A->B->B)) j
        (group_carrier P))`;
      `right_coset P (module_ideal_product (l:A ring) (P,(e:A->B->B)) j
        (group_carrier P))`] GROUP_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET] THEN REPEAT DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `group_mul P ((act:K->B->B) g x) (group_inv P x)` THEN
    ASM_SIMP_TAC[GROUP_INV; QUOTIENT_GROUP] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[group_augmentation_span] THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
    REWRITE_TAC[IN_ELIM_THM; FST] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[GROUP_INV] THEN
      ASM_SMT_TAC[group_module; group_action; FST];
      MAP_EVERY EXISTS_TAC [`g:K`; `x:B`] THEN ASM_REWRITE_TAC[]]) in
  let QH_AUGMENTATION_IMP_QUOTIENT_IDEAL_PRODUCT = prove
   (`!(l:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B) w z.
          group_module l G (P,e) act /\ w IN ring_carrier l /\
          z IN group_carrier P /\
          right_coset P
            (module_ideal_product l (P,e) (ideal_generated l {w})
               (group_carrier P)) z IN
          group_augmentation_span (quotient_ring l (ideal_generated l {w}))
            G (module_mod_ideal l (P,e) (ideal_generated l {w}))
            (group_quotient_module_action (P,e)
               (module_ideal_product l (P,e) (ideal_generated l {w})
                  (group_carrier P)) act)
          ==> right_coset P (group_augmentation_span l G (P,e) act) z IN
              module_ideal_product l
                (quotient_module (P,e) (group_augmentation_span l G (P,e) act))
                (ideal_generated l {w})
                (group_carrier(FST(quotient_module (P,e)
                                     (group_augmentation_span l G (P,e)
                                        act))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `module (l:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    SUBGOAL_THEN
     `submodule (l:A ring) (P:B group,e:A->B->B)
        (group_augmentation_span l (G:K group) (P,e) (act:K->B->B))`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_augmentation_span] THEN
      MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(group_augmentation_span (l:A ring) (G:K group) (P:B group,e:A->B->B)
        (act:K->B->B)) subgroup_of P /\
      (group_augmentation_span l G (P,e) act) normal_subgroup_of P`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                    SUBMODULE_IMP_SUBGROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module (l:A ring)
        (quotient_module (P:B group,(e:A->B->B))
           (group_augmentation_span l (G:K group) (P,e) (act:K->B->B)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!a y. a IN ring_carrier l /\ y IN group_carrier P
            ==> SND(quotient_module (P:B group,(e:A->B->B))
                  (group_augmentation_span (l:A ring) (G:K group) (P,e)
                     (act:K->B->B))) a
                  (right_coset P (group_augmentation_span l G (P,e) act) y) =
                right_coset P (group_augmentation_span l G (P,e) act) (e a y)`
    (LABEL_TAC "smul") THENL
     [REWRITE_TAC[quotient_module; SND] THEN
      MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`;
        `group_augmentation_span (l:A ring) (G:K group) (P:B group,(e:A->B->B))
           (act:K->B->B)`] QUOTIENT_MODULE_SMUL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(module_ideal_product (l:A ring)
        (quotient_module (P:B group,(e:A->B->B))
           (group_augmentation_span l (G:K group) (P,e) (act:K->B->B)))
        (ideal_generated l {w})
        (group_carrier(FST(quotient_module (P,e)
           (group_augmentation_span l G (P,e) act))))) subgroup_of
      quotient_group P (group_augmentation_span l G (P,e) act)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:A ring`;
        `quotient_module (P:B group,(e:A->B->B))
           (group_augmentation_span (l:A ring) (G:K group) (P,e)
               (act:K->B->B))`;
        `ideal_generated (l:A ring) {w}`;
        `group_carrier(FST(quotient_module (P:B group,(e:A->B->B))
           (group_augmentation_span (l:A ring) (G:K group) (P,e)
              (act:K->B->B))))`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (prove
       (`!r (M:(B->bool)group#(A->(B->bool)->(B->bool))) t.
            submodule r M t ==> t subgroup_of FST M`,
        REWRITE_TAC[FORALL_PAIR_THM; FST; submodule] THEN MESON_TAC[]))) THEN
      REWRITE_TAC[quotient_module; FST];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a X. a IN ring_carrier l /\ X IN module_ideal_product (l:A ring)
        (quotient_module (P:B group,(e:A->B->B))
           (group_augmentation_span l (G:K group) (P,e) (act:K->B->B)))
        (ideal_generated l {w})
        (group_carrier(FST(quotient_module (P,e)
           (group_augmentation_span l G (P,e) act))))
            ==> SND(quotient_module (P:B group,(e:A->B->B))
                  (group_augmentation_span l G (P,e) act)) a X IN
                      module_ideal_product (l:A ring)
        (quotient_module (P:B group,(e:A->B->B))
           (group_augmentation_span l (G:K group) (P,e) (act:K->B->B)))
        (ideal_generated l {w})
        (group_carrier(FST(quotient_module (P,e)
           (group_augmentation_span l G (P,e) act))))`
    (LABEL_TAC "close") THENL
     [MP_TAC(ISPECL [`l:A ring`;
        `quotient_module (P:B group,(e:A->B->B))
           (group_augmentation_span (l:A ring) (G:K group) (P,e)
               (act:K->B->B))`;
        `ideal_generated (l:A ring) {w}`;
        `group_carrier(FST(quotient_module (P:B group,(e:A->B->B))
           (group_augmentation_span (l:A ring) (G:K group) (P,e)
              (act:K->B->B))))`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP (prove
       (`!r (M:(B->bool)group#(A->(B->bool)->(B->bool))) t.
            submodule r M t
            ==> !a x. a IN ring_carrier r /\ x IN t ==> SND M a x IN t`,
        REWRITE_TAC[FORALL_PAIR_THM; SND; submodule] THEN MESON_TAC[])));
      ALL_TAC] THEN
    SUBGOAL_THEN `(group_augmentation_span (l:A ring) (G:K group) (P:B
        group,(e:A->B->B)) (act:K->B->B)) IN module_ideal_product (l:A ring)
        (quotient_module (P:B group,(e:A->B->B))
           (group_augmentation_span l (G:K group) (P,e) (act:K->B->B)))
        (ideal_generated l {w})
        (group_carrier(FST(quotient_module (P,e)
           (group_augmentation_span l G (P,e) act))))` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(module_ideal_product (l:A ring)
        (quotient_module (P:B group,(e:A->B->B))
           (group_augmentation_span l (G:K group) (P,e) (act:K->B->B)))
        (ideal_generated l {w})
        (group_carrier(FST(quotient_module (P,e)
           (group_augmentation_span l G (P,e) act))))) subgroup_of
        quotient_group P (group_augmentation_span l G (P,e) act)` THEN
      ASM_SIMP_TAC[subgroup_of; QUOTIENT_GROUP];
      ALL_TAC] THEN
    ABBREV_TAC
     `S = {y | y IN group_carrier P /\
               right_coset P (group_augmentation_span (l:A ring) (G:K group)
                   (P:B group,(e:A->B->B)) (act:K->B->B)) y IN
                       module_ideal_product (l:A ring)
        (quotient_module (P:B group,(e:A->B->B))
           (group_augmentation_span l (G:K group) (P,e) (act:K->B->B)))
        (ideal_generated l {w})
        (group_carrier(FST(quotient_module (P,e)
           (group_augmentation_span l G (P,e) act))))}` THEN
    SUBGOAL_THEN `(S:B->bool) subgroup_of P` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `quotient_group P (group_augmentation_span (l:A ring) (G:K
          group) (P:B group,(e:A->B->B)) (act:K->B->B))` THEN
              REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `submodule (l:A ring) (P:B group,(e:A->B->B)) S` ASSUME_TAC
        THENL
     [ASM_REWRITE_TAC[submodule] THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(e:A->B->B) a x IN group_carrier P` ASSUME_TAC THENL
       [ASM_SMT_TAC[MODULE_SMUL]; ASM_REWRITE_TAC[]] THEN
      USE_THEN "smul" (MP_TAC o SPECL [`a:A`; `x:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "close" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `G:K group`; `P:B group`; `e:A->B->B`;
      `act:K->B->B`; `ideal_generated (l:A ring) {w}`; `S:B->bool`]
      QH_MOD_IDEAL_AUGMENTATION_SUBSET_IMAGE) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `(y:B) IN group_carrier P` ASSUME_TAC THENL
       [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN
       `right_coset P (group_augmentation_span (l:A ring) (G:K group)
          (P:B group,(e:A->B->B)) (act:K->B->B)) (y:B) =
        group_augmentation_span l G (P,e) act`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC
     `right_coset P (module_ideal_product (l:A ring) (P:B group,(e:A->B->B))
        (ideal_generated l {w}) (group_carrier P)) z`) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(s:B) IN group_carrier P` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module_ideal_product (l:A ring) (P,(e:A->B->B)) (ideal_generated l {w})
        (group_carrier P) subgroup_of (P:B group)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:A ring`; `(P:B group,(e:A->B->B))`;
        `ideal_generated (l:A ring) {w}`;
        `group_carrier (P:B group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
      ASM_SIMP_TAC[submodule];
      ALL_TAC] THEN
    UNDISCH_TAC
     `right_coset P (module_ideal_product (l:A ring) (P:B group,(e:A->B->B))
        (ideal_generated l {w}) (group_carrier P)) z =
      right_coset P (module_ideal_product l (P,e) (ideal_generated l {w})
        (group_carrier P)) s` THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_div P z (s:B) IN S` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_DIV] THEN
      MATCH_MP_TAC QH_MODULE_IDEAL_PRODUCT_COSET_QUOTIENT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:B) IN S` MP_TAC THENL
     [SUBGOAL_THEN `z = group_mul P (group_div P z s) (s:B)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                     GROUP_MUL_LINV; GROUP_MUL_RID];
        ALL_TAC] THEN
      UNDISCH_TAC `(S:B->bool) subgroup_of P` THEN REWRITE_TAC[subgroup_of] THEN
      ASM_SMT_TAC[];
      EXPAND_TAC "S" THEN SIMP_TAC[IN_ELIM_THM]]) in
  let QH_COINVARIANTS_MOD_IDEAL_CARD = prove
   (`!(l:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B) w.
          group_module l G (P,e) act /\ w IN ring_carrier l /\
          FINITE(group_carrier(FST (module_mod_ideal (l:A ring) (P:B
              group,(e:A->B->B)) (ideal_generated (l:A ring) {w}))))
          ==> FINITE(group_carrier(FST (module_mod_ideal (l:A ring)
              (quotient_module (P:B group,(e:A->B->B)) (group_augmentation_span
                  (l:A ring) (G:K group) (P:B group,(e:A->B->B))
                      (act:K->B->B))) (ideal_generated (l:A ring) {w})))) /\
              CARD(group_carrier(FST(quotient_module (module_mod_ideal (l:A
                  ring) (P:B group,(e:A->B->B)) (ideal_generated (l:A ring)
                      {w})) (group_augmentation_span (quotient_ring (l:A ring)
                          (ideal_generated (l:A ring) {w})) (G:K group)
                              (module_mod_ideal (l:A ring) (P:B
                                  group,(e:A->B->B)) (ideal_generated (l:A
                                      ring) {w})) (group_quotient_module_action
                                        (P:B group,(e:A->B->B))
                                        (module_ideal_product (l:A ring) (P:B
                                        group,(e:A->B->B)) (ideal_generated
                                        (l:A ring) {w}) (group_carrier P))
                                        (act:K->B->B)))))) =
              CARD(group_carrier(FST (module_mod_ideal (l:A ring)
                  (quotient_module (P:B group,(e:A->B->B))
                      (group_augmentation_span (l:A ring) (G:K group) (P:B
                          group,(e:A->B->B)) (act:K->B->B))) (ideal_generated
                              (l:A ring) {w}))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `module (l:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_ideal (l:A ring) (ideal_generated (l:A ring) {w})`
        ASSUME_TAC THENL
     [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `submodule (l:A ring) (P:B group,e:A->B->B)
        (group_augmentation_span (l:A ring) (G:K group) (P:B group,(e:A->B->B))
            (act:K->B->B))` ASSUME_TAC THENL
     [REWRITE_TAC[group_augmentation_span] THEN
      MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(group_augmentation_span (l:A ring) (G:K group) (P:B
        group,(e:A->B->B)) (act:K->B->B)) subgroup_of (P:B group) /\
            (group_augmentation_span (l:A ring) (G:K group) (P:B
                group,(e:A->B->B)) (act:K->B->B)) normal_subgroup_of P`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                    SUBMODULE_IMP_SUBGROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `(module_ideal_product (l:A ring) (P:B group,(e:A->B->B))
        (ideal_generated (l:A ring) {w}) (group_carrier P)) subgroup_of (P:B
            group) /\ (module_ideal_product (l:A ring) (P:B group,(e:A->B->B))
                (ideal_generated (l:A ring) {w}) (group_carrier P))
                    normal_subgroup_of P`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:A ring`; `(P:B group,(e:A->B->B))`; `(ideal_generated
         (l:A ring) {w})`;
        `group_carrier (P:B group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
      ASM_SIMP_TAC[submodule] THEN
      ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `module (l:A ring) (quotient_module (P:B group,(e:A->B->B))
        (group_augmentation_span (l:A ring) (G:K group) (P:B group,(e:A->B->B))
            (act:K->B->B)))` ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `module (quotient_ring (l:A ring) (ideal_generated (l:A ring)
        {w})) (module_mod_ideal (l:A ring) (P:B group,(e:A->B->B))
            (ideal_generated (l:A ring) {w}))` ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_MOD_IDEAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(group_augmentation_span (quotient_ring (l:A ring)
        (ideal_generated (l:A ring) {w})) (G:K group) (module_mod_ideal (l:A
            ring) (P:B group,(e:A->B->B)) (ideal_generated (l:A ring) {w}))
                (group_quotient_module_action (P:B group,(e:A->B->B))
                    (module_ideal_product (l:A ring) (P:B group,(e:A->B->B))
                        (ideal_generated (l:A ring) {w}) (group_carrier P))
                            (act:K->B->B))) subgroup_of FST (module_mod_ideal
                                (l:A ring) (P:B group,(e:A->B->B))
                                    (ideal_generated (l:A ring) {w})) /\
                                        (group_augmentation_span (quotient_ring
                                        (l:A ring) (ideal_generated (l:A ring)
                                        {w})) (G:K group) (module_mod_ideal
                                        (l:A ring) (P:B group,(e:A->B->B))
                                        (ideal_generated (l:A ring) {w}))
                                        (group_quotient_module_action (P:B
                                        group,(e:A->B->B))
                                        (module_ideal_product (l:A ring) (P:B
                                        group,(e:A->B->B)) (ideal_generated
                                        (l:A ring) {w}) (group_carrier P))
                                        (act:K->B->B))) normal_subgroup_of FST
                                        (module_mod_ideal (l:A ring) (P:B
                                        group,(e:A->B->B)) (ideal_generated
                                        (l:A ring) {w}))`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(prove
       (`!r (M:C group#(D->C->C)) t.
            module r M /\ submodule r M t
            ==> t subgroup_of FST M /\ t normal_subgroup_of FST M`,
        REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
        MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP])) THEN
      EXISTS_TAC `quotient_ring (l:A ring) (ideal_generated (l:A ring) {w})`
          THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[group_augmentation_span] THEN
      MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(module_ideal_product (l:A ring) (quotient_module (P:B
        group,(e:A->B->B)) (group_augmentation_span (l:A ring) (G:K group) (P:B
            group,(e:A->B->B)) (act:K->B->B))) (ideal_generated (l:A ring) {w})
                (group_carrier(FST (quotient_module (P:B group,(e:A->B->B))
                    (group_augmentation_span (l:A ring) (G:K group) (P:B
                        group,(e:A->B->B)) (act:K->B->B)))))) subgroup_of FST
                            (quotient_module (P:B group,(e:A->B->B))
                                (group_augmentation_span (l:A ring) (G:K group)
                                    (P:B group,(e:A->B->B)) (act:K->B->B))) /\
                                        (module_ideal_product (l:A ring)
                                        (quotient_module (P:B
                                        group,(e:A->B->B))
                                        (group_augmentation_span (l:A ring)
                                        (G:K group) (P:B group,(e:A->B->B))
                                        (act:K->B->B))) (ideal_generated (l:A
                                        ring) {w}) (group_carrier(FST
                                        (quotient_module (P:B
                                        group,(e:A->B->B))
                                        (group_augmentation_span (l:A ring)
                                        (G:K group) (P:B group,(e:A->B->B))
                                        (act:K->B->B)))))) normal_subgroup_of
                                        FST (quotient_module (P:B
                                        group,(e:A->B->B))
                                        (group_augmentation_span (l:A ring)
                                        (G:K group) (P:B group,(e:A->B->B))
                                        (act:K->B->B)))`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(prove
       (`!r (M:C group#(D->C->C)) t.
            module r M /\ submodule r M t
            ==> t subgroup_of FST M /\ t normal_subgroup_of FST M`,
        REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
        MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP])) THEN
      EXISTS_TAC `l:A ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBMODULE_MODULE_IDEAL_PRODUCT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_homomorphism (P,FST (module_mod_ideal (l:A ring) (P:B
        group,(e:A->B->B)) (ideal_generated (l:A ring) {w}))) (right_coset P
            (module_ideal_product (l:A ring) (P:B group,(e:A->B->B))
                (ideal_generated (l:A ring) {w}) (group_carrier P)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[module_mod_ideal] THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_homomorphism (P,FST (quotient_module (P:B
        group,(e:A->B->B)) (group_augmentation_span (l:A ring) (G:K group) (P:B
            group,(e:A->B->B)) (act:K->B->B)))) (right_coset P
                (group_augmentation_span (l:A ring) (G:K group) (P:B
                    group,(e:A->B->B)) (act:K->B->B)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[quotient_module] THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(\x. right_coset (FST (module_mod_ideal (l:A ring) (P:B
        group,(e:A->B->B)) (ideal_generated (l:A ring) {w})))
            (group_augmentation_span (quotient_ring (l:A ring) (ideal_generated
                (l:A ring) {w})) (G:K group) (module_mod_ideal (l:A ring) (P:B
                    group,(e:A->B->B)) (ideal_generated (l:A ring) {w}))
                        (group_quotient_module_action (P:B group,(e:A->B->B))
                            (module_ideal_product (l:A ring) (P:B
                                group,(e:A->B->B)) (ideal_generated (l:A ring)
                                    {w}) (group_carrier P)) (act:K->B->B)))
                                        (right_coset P (module_ideal_product
                                        (l:A ring) (P:B group,(e:A->B->B))
                                        (ideal_generated (l:A ring) {w})
                                        (group_carrier P)) x))`; `(\x.
                                        right_coset (FST (quotient_module (P:B
                                        group,(e:A->B->B))
                                        (group_augmentation_span (l:A ring)
                                        (G:K group) (P:B group,(e:A->B->B))
                                        (act:K->B->B)))) (module_ideal_product
                                        (l:A ring) (quotient_module (P:B
                                        group,(e:A->B->B))
                                        (group_augmentation_span (l:A ring)
                                        (G:K group) (P:B group,(e:A->B->B))
                                        (act:K->B->B))) (ideal_generated (l:A
                                        ring) {w}) (group_carrier(FST
                                        (quotient_module (P:B
                                        group,(e:A->B->B))
                                        (group_augmentation_span (l:A ring)
                                        (G:K group) (P:B group,(e:A->B->B))
                                        (act:K->B->B)))))) (right_coset P
                                        (group_augmentation_span (l:A ring)
                                        (G:K group) (P:B group,(e:A->B->B))
                                        (act:K->B->B)) x))`; `group_carrier(P:B
                                        group)`]
      QH_CARD_IMAGE_FIBRES) THEN
    SUBGOAL_THEN
     `group_carrier(FST(quotient_module (module_mod_ideal (l:A ring) (P:B
         group,(e:A->B->B)) (ideal_generated (l:A ring) {w}))
             (group_augmentation_span (quotient_ring (l:A ring)
                 (ideal_generated (l:A ring) {w})) (G:K group)
                     (module_mod_ideal (l:A ring) (P:B group,(e:A->B->B))
                         (ideal_generated (l:A ring) {w}))
                             (group_quotient_module_action (P:B
                                 group,(e:A->B->B)) (module_ideal_product (l:A
                                     ring) (P:B group,(e:A->B->B))
                                        (ideal_generated (l:A ring) {w})
                                        (group_carrier P)) (act:K->B->B))))) =
                                        IMAGE (\x. right_coset (FST
                                        (module_mod_ideal (l:A ring) (P:B
                                        group,(e:A->B->B)) (ideal_generated
                                        (l:A ring) {w})))
                                        (group_augmentation_span (quotient_ring
                                        (l:A ring) (ideal_generated (l:A ring)
                                        {w})) (G:K group) (module_mod_ideal
                                        (l:A ring) (P:B group,(e:A->B->B))
                                        (ideal_generated (l:A ring) {w}))
                                        (group_quotient_module_action (P:B
                                        group,(e:A->B->B))
                                        (module_ideal_product (l:A ring) (P:B
                                        group,(e:A->B->B)) (ideal_generated
                                        (l:A ring) {w}) (group_carrier P))
                                        (act:K->B->B))) (right_coset P
                                        (module_ideal_product (l:A ring) (P:B
                                        group,(e:A->B->B)) (ideal_generated
                                        (l:A ring) {w}) (group_carrier P)) x))
                                        (group_carrier P)`
    SUBST1_TAC THENL
     [REWRITE_TAC[QUOTIENT_MODULE_ALT; FST] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP; SIMPLE_IMAGE] THEN
      REWRITE_TAC[module_mod_ideal] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP; SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_carrier(FST (module_mod_ideal (l:A ring)
        (quotient_module (P:B group,(e:A->B->B)) (group_augmentation_span (l:A
            ring) (G:K group) (P:B group,(e:A->B->B)) (act:K->B->B)))
                (ideal_generated (l:A ring) {w}))) = IMAGE (\x. right_coset
                    (FST (quotient_module (P:B group,(e:A->B->B))
                        (group_augmentation_span (l:A ring) (G:K group) (P:B
                            group,(e:A->B->B)) (act:K->B->B))))
                                (module_ideal_product (l:A ring)
                                    (quotient_module (P:B group,(e:A->B->B))
                                        (group_augmentation_span (l:A ring)
                                        (G:K group) (P:B group,(e:A->B->B))
                                        (act:K->B->B))) (ideal_generated (l:A
                                        ring) {w}) (group_carrier(FST
                                        (quotient_module (P:B
                                        group,(e:A->B->B))
                                        (group_augmentation_span (l:A ring)
                                        (G:K group) (P:B group,(e:A->B->B))
                                        (act:K->B->B)))))) (right_coset P
                                        (group_augmentation_span (l:A ring)
                                        (G:K group) (P:B group,(e:A->B->B))
                                        (act:K->B->B)) x)) (group_carrier P)`
    SUBST1_TAC THENL
     [REWRITE_TAC[module_mod_ideal] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP; SIMPLE_IMAGE] THEN
      REWRITE_TAC[quotient_module] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP; SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF];
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE (right_coset (FST (module_mod_ideal (l:A ring) (P:B
          group,(e:A->B->B)) (ideal_generated (l:A ring) {w})))
              (group_augmentation_span (quotient_ring (l:A ring)
                  (ideal_generated (l:A ring) {w})) (G:K group)
                      (module_mod_ideal (l:A ring) (P:B group,(e:A->B->B))
                          (ideal_generated (l:A ring) {w}))
                              (group_quotient_module_action (P:B
                                  group,(e:A->B->B)) (module_ideal_product (l:A
                                      ring) (P:B group,(e:A->B->B))
                                        (ideal_generated (l:A ring) {w})
                                        (group_carrier P)) (act:K->B->B))))
                                        (group_carrier(FST (module_mod_ideal
                                        (l:A ring) (P:B group,(e:A->B->B))
                                        (ideal_generated (l:A ring) {w}))))`
                                        THEN
      ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN BETA_TAC THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `right_coset P (module_ideal_product (l:A ring) (P:B
          group,(e:A->B->B)) (ideal_generated (l:A ring) {w}) (group_carrier
              P)) (x:B)` THEN REWRITE_TAC[] THEN
      MP_TAC(ASSUME `group_homomorphism (P,FST (module_mod_ideal (l:A ring)
          (P:B group,(e:A->B->B)) (ideal_generated (l:A ring) {w})))
              (right_coset P (module_ideal_product (l:A ring) (P:B
                  group,(e:A->B->B)) (ideal_generated (l:A ring) {w})
                      (group_carrier P)))`) THEN
      MP_TAC(ASSUME `group_homomorphism (P,FST (quotient_module (P:B
          group,(e:A->B->B)) (group_augmentation_span (l:A ring) (G:K group)
              (P:B group,(e:A->B->B)) (act:K->B->B)))) (right_coset P
                  (group_augmentation_span (l:A ring) (G:K group) (P:B
                      group,(e:A->B->B)) (act:K->B->B)))`) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    BETA_TAC THEN
    SUBGOAL_THEN `group_div P x (y:B) IN group_carrier P` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `right_coset P (module_ideal_product (l:A ring) (P:B group,(e:A->B->B))
         (ideal_generated (l:A ring) {w}) (group_carrier P)) (x:B) IN
             group_carrier(FST (module_mod_ideal (l:A ring) (P:B
                 group,(e:A->B->B)) (ideal_generated (l:A ring) {w}))) /\
      right_coset P (module_ideal_product (l:A ring) (P:B group,(e:A->B->B))
          (ideal_generated (l:A ring) {w}) (group_carrier P)) (y:B) IN
              group_carrier(FST (module_mod_ideal (l:A ring) (P:B
                  group,(e:A->B->B)) (ideal_generated (l:A ring) {w}))) /\
      right_coset P (group_augmentation_span (l:A ring) (G:K group) (P:B
          group,(e:A->B->B)) (act:K->B->B)) (x:B) IN group_carrier(FST
              (quotient_module (P:B group,(e:A->B->B)) (group_augmentation_span
                  (l:A ring) (G:K group) (P:B group,(e:A->B->B))
                      (act:K->B->B)))) /\
      right_coset P (group_augmentation_span (l:A ring) (G:K group) (P:B
          group,(e:A->B->B)) (act:K->B->B)) (y:B) IN group_carrier(FST
              (quotient_module (P:B group,(e:A->B->B)) (group_augmentation_span
                  (l:A ring) (G:K group) (P:B group,(e:A->B->B))
                      (act:K->B->B))))`
    STRIP_ASSUME_TAC THENL
     [
       MP_TAC(ASSUME `group_homomorphism (P,FST (module_mod_ideal (l:A ring)
           (P:B group,(e:A->B->B)) (ideal_generated (l:A ring) {w})))
               (right_coset P (module_ideal_product (l:A ring) (P:B
                   group,(e:A->B->B)) (ideal_generated (l:A ring) {w})
                       (group_carrier P)))`) THEN
      MP_TAC(ASSUME `group_homomorphism (P,FST (quotient_module (P:B
          group,(e:A->B->B)) (group_augmentation_span (l:A ring) (G:K group)
              (P:B group,(e:A->B->B)) (act:K->B->B)))) (right_coset P
                  (group_augmentation_span (l:A ring) (G:K group) (P:B
                      group,(e:A->B->B)) (act:K->B->B)))`) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
    MP_TAC(ISPECL [`P:B group`; `FST (module_mod_ideal (l:A ring) (P:B
        group,(e:A->B->B)) (ideal_generated (l:A ring) {w}))`; `right_coset P
            (module_ideal_product (l:A ring) (P:B group,(e:A->B->B))
                (ideal_generated (l:A ring) {w}) (group_carrier P))`]
      GROUP_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:B`; `y:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`P:B group`; `FST (quotient_module (P:B group,(e:A->B->B))
        (group_augmentation_span (l:A ring) (G:K group) (P:B group,(e:A->B->B))
            (act:K->B->B)))`; `right_coset P (group_augmentation_span (l:A
                ring) (G:K group) (P:B group,(e:A->B->B)) (act:K->B->B))`]
      GROUP_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:B`; `y:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EQ_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC QH_AUGMENTATION_IMP_QUOTIENT_IDEAL_PRODUCT;
      MATCH_MP_TAC QH_QUOTIENT_IDEAL_PRODUCT_IMP_AUGMENTATION] THEN
    ASM_SIMP_TAC[]) in
  let QH_COINVARIANTS_MOD_IDEAL_DIMENSION = prove
   (`!(l:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B) w c.
          group_module l G (P,e) act /\ w IN ring_carrier l /\
          maximal_ideal l (ideal_generated (l:A ring) {w}) /\
              FINITE(ring_carrier (quotient_ring (l:A ring) (ideal_generated
                  (l:A ring) {w}))) /\
          FINITE(group_carrier(FST (module_mod_ideal (l:A ring) (P:B
              group,(e:A->B->B)) (ideal_generated (l:A ring) {w})))) /\
          FINITE c /\ module_basis l (quotient_module (P:B group,(e:A->B->B))
              (group_augmentation_span (l:A ring) (G:K group) (P:B
                  group,(e:A->B->B)) (act:K->B->B))) c
          ==> module_dimension (quotient_ring (l:A ring) (ideal_generated (l:A
              ring) {w})) (quotient_module (module_mod_ideal (l:A ring) (P:B
                  group,(e:A->B->B)) (ideal_generated (l:A ring) {w}))
                      (group_augmentation_span (quotient_ring (l:A ring)
                          (ideal_generated (l:A ring) {w})) (G:K group)
                              (module_mod_ideal (l:A ring) (P:B
                                  group,(e:A->B->B)) (ideal_generated (l:A
                                      ring) {w})) (group_quotient_module_action
                                        (P:B group,(e:A->B->B))
                                        (module_ideal_product (l:A ring) (P:B
                                        group,(e:A->B->B)) (ideal_generated
                                        (l:A ring) {w}) (group_carrier P))
                                        (act:K->B->B)))) = CARD c`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `module (l:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_ideal (l:A ring) (ideal_generated (l:A ring) {w})`
        ASSUME_TAC THENL
     [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `field (quotient_ring (l:A ring) (ideal_generated (l:A ring)
        {w}))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
    SUBGOAL_THEN `submodule (l:A ring) (P:B group,e:A->B->B)
        (group_augmentation_span (l:A ring) (G:K group) (P:B group,(e:A->B->B))
            (act:K->B->B))` ASSUME_TAC THENL
     [REWRITE_TAC[group_augmentation_span] THEN
      MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `module (l:A ring) (quotient_module (P:B group,(e:A->B->B))
        (group_augmentation_span (l:A ring) (G:K group) (P:B group,(e:A->B->B))
            (act:K->B->B)))` ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `FST (quotient_module (P:B group,(e:A->B->B))
        (group_augmentation_span (l:A ring) (G:K group) (P:B group,(e:A->B->B))
            (act:K->B->B)))`; `SND (quotient_module (P:B group,(e:A->B->B))
                (group_augmentation_span (l:A ring) (G:K group) (P:B
                    group,(e:A->B->B)) (act:K->B->B)))`; `(ideal_generated (l:A
                        ring) {w})`; `c:(B->bool)->bool`]
      QH_MODULE_DIMENSION_MOD_IDEAL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`l:A ring`; `G:K group`; `P:B group`; `e:A->B->B`;
      `act:K->B->B`; `w:A`] QH_COINVARIANTS_MOD_IDEAL_CARD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `module (quotient_ring (l:A ring) (ideal_generated (l:A ring)
        {w})) (module_mod_ideal (l:A ring) (P:B group,(e:A->B->B))
            (ideal_generated (l:A ring) {w}))` ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_MOD_IDEAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `submodule (quotient_ring (l:A ring) (ideal_generated (l:A
        ring) {w})) (module_mod_ideal (l:A ring) (P:B group,(e:A->B->B))
            (ideal_generated (l:A ring) {w})) (group_augmentation_span
                (quotient_ring (l:A ring) (ideal_generated (l:A ring) {w}))
                    (G:K group) (module_mod_ideal (l:A ring) (P:B
                        group,(e:A->B->B)) (ideal_generated (l:A ring) {w}))
                            (group_quotient_module_action (P:B
                                group,(e:A->B->B)) (module_ideal_product (l:A
                                    ring) (P:B group,(e:A->B->B))
                                        (ideal_generated (l:A ring) {w})
                                        (group_carrier P)) (act:K->B->B)))`
                                        ASSUME_TAC THENL
     [REWRITE_TAC[group_augmentation_span] THEN
      MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `module (quotient_ring (l:A ring) (ideal_generated (l:A ring)
        {w})) (module_mod_ideal (l:A ring) (quotient_module (P:B
            group,(e:A->B->B)) (group_augmentation_span (l:A ring) (G:K group)
                (P:B group,(e:A->B->B)) (act:K->B->B))) (ideal_generated (l:A
                    ring) {w}))` ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_MOD_IDEAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_DIMENSION_EQ_FROM_CARD THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; FINITE_IMP_FINITELY_GENERATED_MODULE;
                 FINITELY_GENERATED_QUOTIENT_MODULE]) in
  prove
   (`!(l:A ring) (w:A) p (G:K group) (P:B group) (e:A->B->B) (act:K->B->B).
          DVR l /\ w IN ring_carrier l /\
          maximal_ideal l (ideal_generated l {w}) /\
          FINITE(ring_carrier(quotient_ring l (ideal_generated l {w}))) /\
          prime p /\ ring_char(quotient_ring l (ideal_generated l {w})) = p /\
          group_module l G (P,e) act /\
          FINITE(group_carrier G) /\ pgroup {p} G /\
          finitely_generated_module l (P,e) /\
          module_torsion l (P,e) = {group_id P} /\
          (!x. x IN group_carrier P /\
               (!g. g IN group_carrier G ==> act g x = x)
               ==> ?m. m IN group_carrier P /\
                       group_module_norm G (P,e) act m = x) /\
          (!x. x IN group_carrier P /\
               group_module_norm G (P,e) act x = group_id P
               ==> x IN group_augmentation_span l G (P,e) act)
          ==> (?c. FINITE c /\
                   module_basis l
                     (quotient_module (P,e)
                        (group_augmentation_span l G (P,e) act)) c) /\
              module_dimension l (P,e) =
              CARD(group_carrier G) *
              module_dimension l
                (quotient_module (P,e) (group_augmentation_span l G (P,e)
                    act))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `PID (l:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
    SUBGOAL_THEN `module (l:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`]
      PID_TORSION_FREE_FREE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`l:A ring`; `G:K group`; `P:B group`; `e:A->B->B`;
      `act:K->B->B`] QH_QUOTIENT_AUGMENTATION_FREE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(w:A = ring_0 l)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IDEAL_GENERATED_0; MAXIMAL_IDEAL_0]) THEN
      ASM_MESON_TAC[DVR];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_ideal (l:A ring) (ideal_generated l {w:A})`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    SUBGOAL_THEN `field(quotient_ring (l:A ring) (ideal_generated l {w:A}))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ideal_generated (l:A ring) {w:A} = ring_carrier l)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:A ring`; `ideal_generated (l:A ring) {w:A}`]
        MAXIMAL_IMP_PROPER_IDEAL) THEN
      ASM_REWRITE_TAC[proper_ideal; PSUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`;
      `ideal_generated (l:A ring) {w:A}`; `b:B->bool`]
      QH_MODULE_BASIS_MOD_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `module (quotient_ring (l:A ring) (ideal_generated l {w:A}))
        (module_mod_ideal l (P:B group,e:A->B->B) (ideal_generated l {w}))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_MOD_IDEAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(group_carrier(FST(module_mod_ideal (l:A ring)
        (P:B group,e:A->B->B) (ideal_generated l {w:A}))))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`quotient_ring (l:A ring) (ideal_generated l {w:A})`;
        `module_mod_ideal (l:A ring) (P:B group,e:A->B->B)
           (ideal_generated l {w:A})`] CARD_MODULE_DIMENSION) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`quotient_ring (l:A ring) (ideal_generated l {w:A})`;
        `FST(module_mod_ideal (l:A ring) (P:B group,e:A->B->B)
           (ideal_generated l {w:A}))`;
        `SND(module_mod_ideal (l:A ring) (P:B group,e:A->B->B)
           (ideal_generated l {w:A}))`]
        FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[FINITE_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`quotient_ring (l:A ring) (ideal_generated l {w:A})`;
      `G:K group`;
      `FST(module_mod_ideal (l:A ring) (P:B group,e:A->B->B)
         (ideal_generated l {w:A}))`;
      `SND(module_mod_ideal (l:A ring) (P:B group,e:A->B->B)
         (ideal_generated l {w:A}))`;
      `group_quotient_module_action (P:B group,e:A->B->B)
         (module_ideal_product (l:A ring) (P,e) (ideal_generated l {w:A})
            (group_carrier P)) (act:K->B->B)`;
      `p:num`] QH_PGROUP_DIMENSION_COINVARIANTS_FIELD) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC QH_GROUP_MODULE_MOD_IDEAL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC QH_MOD_IDEAL_NORM_KERNEL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`;
      `ideal_generated (l:A ring) {w:A}`; `b:B->bool`]
      QH_MODULE_DIMENSION_MOD_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `G:K group`; `P:B group`; `e:A->B->B`;
      `act:K->B->B`; `w:A`; `c:(B->bool)->bool`]
      QH_COINVARIANTS_MOD_IDEAL_DIMENSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(ring_1 (l:A ring) = ring_0 l)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PID_IMP_INTEGRAL_DOMAIN; integral_domain]; ALL_TAC] THEN
    SUBGOAL_THEN
     `submodule (l:A ring) (P:B group,e:A->B->B)
        (group_augmentation_span l (G:K group) (P,e) (act:K->B->B))`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_augmentation_span] THEN
      MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module (l:A ring)
        (quotient_module (P:B group,e:A->B->B)
           (group_augmentation_span l (G:K group) (P,e) (act:K->B->B)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `c:(B->bool)->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `(P:B group,e:A->B->B)`; `b:B->bool`]
      MODULE_DIMENSION_FINITE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`l:A ring`;
      `quotient_module (P:B group,e:A->B->B)
         (group_augmentation_span l (G:K group) (P,e) (act:K->B->B))`;
      `c:(B->bool)->bool`] MODULE_DIMENSION_FINITE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Group-ring bases: a finite p-group G acting on a free module P over a DVR *)
(* with free coinvariants; lifts of a basis of P/aug(G) give a family whose  *)
(* G-translates form a basis of P (used by the corner theorem of the last    *)
(* section).                                                                 *)
(* ------------------------------------------------------------------------- *)

let QH_MODULE_SPAN_MUL_IN = prove
 (`!(r:A ring) (M:B group#(A->B->B)) s x y.
        module r M /\ x IN group_carrier(FST M) /\ x IN s /\
        y IN group_carrier(FST M) /\ y IN s
        ==> group_mul (FST M) x y IN module_span r M s`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
    `x:B`; `y:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `s:B->bool`]
    SUBMODULE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
    MODULE_SPAN_SUPERSET_GEN) THEN
  ASM SET_TAC[]);;

let QH_MOD_IDEAL_IMAGE_GROUP_SUBMODULE = prove
 (`!(l:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B) j u.
        group_module l G (P,e) act /\ ring_ideal l j /\
        group_submodule l G (P,e) act u
        ==> group_submodule (quotient_ring l j) G (module_mod_ideal l (P,e) j)
              (group_quotient_module_action (P,e)
                 (module_ideal_product l (P,e) j (group_carrier P)) act)
              (IMAGE (right_coset P
                 (module_ideal_product l (P,e) j (group_carrier P))) u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `G:K group`; `P:B group`; `e:A->B->B`;
    `act:K->B->B`; `j:A->bool`] QH_GROUP_SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `G:K group`; `(P:B group,e:A->B->B)`;
    `act:K->B->B`;
    `module_ideal_product (l:A ring) (P:B group,e:A->B->B) j
       (group_carrier P)`] GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN
  REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
   [MATCH_MP_TAC QH_MOD_IDEAL_IMAGE_SUBMODULE THEN
    ASM_SMT_TAC[group_module; group_submodule];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(act:K->B->B) g x` THEN
  SUBGOAL_THEN `(x:B) IN group_carrier P` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:B) IN u` THEN SPEC_TAC(`x:B`,`x:B`) THEN
    REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBMODULE_IMP_SUBSET THEN
    MAP_EVERY EXISTS_TAC [`l:A ring`; `e:A->B->B`] THEN
    ASM_SMT_TAC[group_submodule];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[group_submodule]] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module_homomorphism] o
    check (fun th -> free_in
      `right_coset (P:B group)
         (module_ideal_product (l:A ring) (P,e:A->B->B) j (group_carrier P))`
      (concl th))) THEN
  REWRITE_TAC[FST] THEN
  DISCH_THEN(fun th -> MESON_TAC[th; ASSUME `(g:K) IN group_carrier G`;
    ASSUME `(x:B) IN group_carrier P`]));;

let QH_MOD_IDEAL_SPAN_UNION_AUG = prove
 (`!(l:A ring) (G:K group) (P:B group) (e:A->B->B) (act:K->B->B) j u.
        group_module l G (P,e) act /\ ring_ideal l j /\
        group_submodule l G (P,e) act u /\
        group_carrier P SUBSET
        module_span l (P,e) (u UNION group_augmentation_span l G (P,e) act)
        ==> group_carrier(FST(module_mod_ideal l (P,e) j)) SUBSET
            module_span (quotient_ring l j) (module_mod_ideal l (P,e) j)
             (IMAGE (right_coset P
                (module_ideal_product l (P,e) j (group_carrier P))) u UNION
              group_augmentation_span (quotient_ring l j) G
               (module_mod_ideal l (P,e) j)
               (group_quotient_module_action (P,e)
                  (module_ideal_product l (P,e) j (group_carrier P)) act))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module (l:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `submodule (l:A ring) (P:B group,e:A->B->B) u` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_submodule]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `G:K group`; `P:B group`; `e:A->B->B`;
    `act:K->B->B`; `j:A->bool`] QH_GROUP_SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_ideal_product (l:A ring) (P:B group,e:A->B->B) j (group_carrier P)
    normal_subgroup_of P`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[ABELIAN_GROUP_NORMAL_SUBGROUP]
     `abelian_group (G:B group) /\ n subgroup_of G
      ==> n normal_subgroup_of G`) THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP];
      ASM_SMT_TAC[group_submodule; submodule]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_augmentation_span l (G:K group) (P:B group,e:A->B->B)
      (act:K->B->B) SUBSET
    group_carrier P /\ u SUBSET group_carrier P`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBMODULE_IMP_SUBSET THEN
    MAP_EVERY EXISTS_TAC [`l:A ring`; `e:A->B->B`] THEN
    ASM_SIMP_TAC[group_augmentation_span; SUBMODULE_MODULE_SPAN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier P
        ==> right_coset P
             (module_ideal_product l (P:B group,e:A->B->B) j
               (group_carrier P)) z IN
            group_carrier(FST(module_mod_ideal l (P,e) j))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[module_mod_ideal; FST; QUOTIENT_GROUP] THEN SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `X:B->bool` THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[module_mod_ideal; FST]) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check
    (fun th -> is_eq(concl th) && lhs(concl th) = `X:B->bool`)) THEN
  SUBGOAL_THEN
   `?a b. a IN u /\
          b IN group_augmentation_span l (G:K group) (P:B group,e:A->B->B)
      (act:K->B->B) /\
          x = group_mul P a b`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_carrier P SUBSET
      module_span l (P:B group,e:A->B->B)
       (u UNION group_augmentation_span l (G:K group) (P,e) (act:K->B->B))` THEN
    ASM_SIMP_TAC[MODULE_SPAN_UNION] THEN
    SUBGOAL_THEN `module_span l (P:B group,e:A->B->B) u = u` SUBST1_TAC THENL
     [ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module_span l (P:B group,e:A->B->B)
       (group_augmentation_span l (G:K group) (P,e) (act:K->B->B)) =
      group_augmentation_span l G (P,e) act`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[group_augmentation_span; MODULE_SPAN_SPAN]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:B) IN group_carrier P /\ (b:B) IN group_carrier P`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check
    (fun th -> is_eq(concl th) && lhs(concl th) = `x:B`)) THEN
  SUBGOAL_THEN
   `right_coset P
     (module_ideal_product l (P:B group,e:A->B->B) j (group_carrier P))
     (group_mul P a b) =
    group_mul (FST(module_mod_ideal l (P,e) j))
     (right_coset P (module_ideal_product l (P,e) j (group_carrier P)) a)
     (right_coset P (module_ideal_product l (P,e) j (group_carrier P)) b)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[module_mod_ideal; FST; QUOTIENT_GROUP_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC QH_MODULE_SPAN_MUL_IN THEN
  ASM_SIMP_TAC[MODULE_MOD_IDEAL; IN_UNION; FUN_IN_IMAGE;
               QH_MOD_IDEAL_AUGMENTATION_COSET]);;

let QH_PGROUP_NAKAYAMA_SUBMODULE_EQ = prove
 (`!(l:A ring) (w:A) p (G:K group) (P:B group) (e:A->B->B) (act:K->B->B) b u.
        DVR l /\ w IN ring_carrier l /\
        maximal_ideal l (ideal_generated l {w}) /\
        FINITE(ring_carrier(quotient_ring l (ideal_generated l {w}))) /\
        prime p /\ ring_char(quotient_ring l (ideal_generated l {w})) = p /\
        group_module l G (P,e) act /\
        FINITE(group_carrier G) /\ pgroup {p} G /\
        FINITE b /\ module_basis l (P,e) b /\
        group_submodule l G (P,e) act u /\
        group_carrier P SUBSET
        module_span l (P,e) (u UNION group_augmentation_span l G (P,e) act)
        ==> u = group_carrier P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module (l:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `submodule (l:A ring) (P:B group,e:A->B->B) u` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_submodule]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (l:A ring) (ideal_generated l {w:A})`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring (l:A ring) (ideal_generated l {w:A}))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ideal_generated (l:A ring) {w:A} = ring_carrier l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:A ring`; `ideal_generated (l:A ring) {w:A}`]
      MAXIMAL_IMP_PROPER_IDEAL) THEN
    ASM_REWRITE_TAC[proper_ideal; PSUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`;
    `ideal_generated (l:A ring) {w:A}`; `b:B->bool`]
    QH_MODULE_BASIS_MOD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module (quotient_ring (l:A ring) (ideal_generated l {w:A}))
      (module_mod_ideal l (P:B group,e:A->B->B) (ideal_generated l {w}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_MOD_IDEAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(module_mod_ideal (l:A ring)
      (P:B group,e:A->B->B) (ideal_generated l {w:A}))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`quotient_ring (l:A ring) (ideal_generated l {w:A})`;
      `module_mod_ideal (l:A ring) (P:B group,e:A->B->B)
         (ideal_generated l {w:A})`] CARD_MODULE_DIMENSION) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`quotient_ring (l:A ring) (ideal_generated l {w:A})`;
      `FST(module_mod_ideal (l:A ring) (P:B group,e:A->B->B)
         (ideal_generated l {w:A}))`;
      `SND(module_mod_ideal (l:A ring) (P:B group,e:A->B->B)
         (ideal_generated l {w:A}))`]
      FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring (l:A ring) (ideal_generated l {w:A})`;
    `G:K group`;
    `FST(module_mod_ideal (l:A ring) (P:B group,e:A->B->B)
       (ideal_generated l {w:A}))`;
    `SND(module_mod_ideal (l:A ring) (P:B group,e:A->B->B)
       (ideal_generated l {w:A}))`;
    `group_quotient_module_action (P:B group,e:A->B->B)
       (module_ideal_product (l:A ring) (P,e) (ideal_generated l {w:A})
         (group_carrier P)) (act:K->B->B)`;
    `p:num`;
    `IMAGE (right_coset (P:B group)
       (module_ideal_product (l:A ring) (P,e:A->B->B)
         (ideal_generated l {w:A}) (group_carrier P))) (u:B->bool)`]
    QH_PGROUP_SUBMODULE_AUGMENTATION_EQ) THEN
  REWRITE_TAC[PAIR] THEN
  ASM_SIMP_TAC[QH_GROUP_MODULE_MOD_IDEAL; QH_MOD_IDEAL_IMAGE_GROUP_SUBMODULE;
               QH_MOD_IDEAL_SPAN_UNION_AUG] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `G:K group`; `P:B group`; `e:A->B->B`;
    `act:K->B->B`; `ideal_generated (l:A ring) {w:A}`]
    QH_GROUP_SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_ideal_product (l:A ring) (P:B group,e:A->B->B)
      (ideal_generated l {w:A}) (group_carrier P) subgroup_of P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_submodule; submodule]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (l:A ring) (P:B group,e:A->B->B)
      (ideal_generated l {w:A}) (group_carrier P) normal_subgroup_of P`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[ABELIAN_GROUP_NORMAL_SUBGROUP]
     `abelian_group (G:B group) /\ n subgroup_of G
      ==> n normal_subgroup_of G`) THEN
    ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (l:A ring) (P:B group,e:A->B->B)
      (ideal_generated l {w:A}) (group_carrier P) SUBSET group_carrier P /\
    u SUBSET group_carrier P /\ abelian_group P`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBMODULE_IMP_SUBSET; MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier P
        ==> right_coset P
             (module_ideal_product l (P:B group,e:A->B->B)
               (ideal_generated l {w:A}) (group_carrier P)) z IN
            group_carrier(FST(module_mod_ideal l (P,e)
               (ideal_generated l {w})))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[module_mod_ideal; FST; QUOTIENT_GROUP] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`; `u:B->bool`]
    MODULE_NAKAYAMA_LOCAL) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `local_ring (l:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier l /\ ~ring_unit l a} =
    ideal_generated (l:A ring) {w:A}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[finitely_generated_module] THEN EXISTS_TAC `b:B->bool` THEN
    ASM_SMT_TAC[module_basis; module_independent];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul P u
     (module_ideal_product (l:A ring) (P:B group,e:A->B->B)
       (ideal_generated l {w:A}) (group_carrier P)) =
    group_setmul P
     (module_ideal_product (l:A ring) (P:B group,e:A->B->B)
       (ideal_generated l {w:A}) (group_carrier P)) u`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SETMUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `right_coset P
     (module_ideal_product l (P:B group,e:A->B->B)
       (ideal_generated l {w:A}) (group_carrier P)) x IN
    IMAGE (right_coset P
     (module_ideal_product l (P:B group,e:A->B->B)
       (ideal_generated l {w:A}) (group_carrier P))) u`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(a:B) IN group_carrier P` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`P:B group`;
    `module_ideal_product (l:A ring) (P:B group,e:A->B->B)
       (ideal_generated l {w:A}) (group_carrier P)`; `x:B`; `a:B`]
    RIGHT_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`group_div P x (a:B)`; `a:B`] THEN
  ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
               GROUP_MUL_RID]);;

let QH_FIELD_SPANNING_FAMILY_INDEPENDENT = prove
 (`!r (G:B group) (e:A->B->B) (ix:C->bool) (f:C->B) c.
        field r /\ module r (G,e) /\
        FINITE ix /\ CARD ix = module_dimension r (G,e) /\
        (!i. i IN ix ==> f i IN group_carrier G) /\
        module_span r (G,e) (IMAGE f ix) = group_carrier G /\
        (!i. i IN ix ==> c i IN ring_carrier r) /\
        group_sum G ix (\i. e (c i) (f i)) = group_id G
        ==> !i. i IN ix ==> c i = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `IMAGE (f:C->B) ix`]
    MODULE_SPANNING_CONTAINS_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(IMAGE (f:C->B) ix)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:B->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
    MODULE_DIMENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `CARD(IMAGE (f:C->B) ix) = CARD(ix:C->bool) /\ s = IMAGE f ix`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:C->B`; `ix:C->bool`] CARD_IMAGE_LE) THEN
    MP_TAC(ISPECL [`s:B->bool`; `IMAGE (f:C->B) ix`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN ix /\ y IN ix /\ (f:C->B) x = f y ==> x = y`
  ASSUME_TAC THENL [ASM_SMT_TAC[CARD_IMAGE_EQ_INJ]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN ix ==> (@j. j IN ix /\ (f:C->B) j = f i) = i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(G:B group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `module_independent r (G:B group,e:A->B->B) (IMAGE (f:C->B) ix)`
  MP_TAC THENL [ASM_SMT_TAC[module_basis]; ALL_TAC] THEN
  REWRITE_TAC[module_independent] THEN
  DISCH_THEN(MP_TAC o SPECL [`IMAGE (f:C->B) ix`;
    `\x:B. (c:C->A)(@j. j IN ix /\ f j = x)`] o CONJUNCT2) THEN
  ASM_SIMP_TAC[SUBSET_REFL; FORALL_IN_IMAGE; GROUP_SUM_IMAGE; o_DEF] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `f:C->B`;
    `\x:B. (e:A->B->B) ((c:C->A)(@j. j IN ix /\ f j = x)) x`; `ix:C->bool`]
    GROUP_SUM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS `group_sum (G:B group) (ix:C->bool)
               (\i. (e:A->B->B) ((c:C->A) i) ((f:C->B) i))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[o_THM];
                  ASM_REWRITE_TAC[]]);;

let QH_DVR_POW_DIVIDES_ALL_ZERO = prove
 (`!(l:A ring) (w:A) a.
        DVR l /\ w IN ring_carrier l /\
        maximal_ideal l (ideal_generated l {w}) /\ a IN ring_carrier l /\
        (!n. ring_divides l (ring_pow l w n) a)
        ==> a = ring_0 l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain (l:A ring) /\ local_ring l`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[DVR; PID]; ALL_TAC] THEN
  SUBGOAL_THEN `~ring_unit l (w:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:A ring`; `ideal_generated (l:A ring) {w:A}`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `w:A`; `w:A`] IN_IDEAL_GENERATED_SING) THEN
    ASM_REWRITE_TAC[RING_DIVIDES_REFL; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `w:A`; `a:A`] DVR_DIVIDES_UNIFORMIZER_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s + 1` o check (is_forall o concl)) THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o SYM)) o CONJUNCT2 o CONJUNCT2) THEN
  UNDISCH_TAC `~ring_unit l (w:A)` THEN REWRITE_TAC[ring_unit] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_mul l (d:A) y` THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MP_TAC(ISPECL [`l:A ring`; `a:A`; `ring_mul l (w:A) (ring_mul l d y)`;
    `ring_1 l:A`] INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
  ASM_SIMP_TAC[RING_MUL; RING_1; RING_MUL_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  TRANS_TAC EQ_TRANS `ring_mul l (ring_mul l (ring_mul l a d) w) (y:A)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:A ring`; `a:A`; `d:A`; `w:A`; `y:A`] (RING_RULE
     `!r a d w y:A. a IN ring_carrier r /\ d IN ring_carrier r /\
                    w IN ring_carrier r /\ y IN ring_carrier r
                    ==> ring_mul r a (ring_mul r w (ring_mul r d y)) =
                        ring_mul r (ring_mul r (ring_mul r a d) w) y`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul l (ring_pow l w s) w = ring_pow l (w:A) (s + 1)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1]; ASM_REWRITE_TAC[]]);;

let QH_DVR_SPANNING_RELATION_DIVISIBLE = prove
 (`!(l:A ring) (w:A) (P:B group) (e:A->B->B) b (ix:C->bool) (f:C->B) c.
        DVR l /\ w IN ring_carrier l /\
        maximal_ideal l (ideal_generated l {w}) /\
        module l (P,e) /\ module_torsion l (P,e) = {group_id P} /\
        FINITE b /\ module_basis l (P,e) b /\
        FINITE ix /\ CARD ix = CARD b /\
        (!i. i IN ix ==> f i IN group_carrier P) /\
        module_span l (P,e) (IMAGE f ix) = group_carrier P /\
        (!i. i IN ix ==> c i IN ring_carrier l) /\
        group_sum P ix (\i. e (c i) (f i)) = group_id P
        ==> ?d. (!i. i IN ix
                     ==> d i IN ring_carrier l /\ c i = ring_mul l w (d i)) /\
                group_sum P ix (\i. e (d i) (f i)) = group_id P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(w:A = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IDEAL_GENERATED_0; MAXIMAL_IDEAL_0]) THEN
    ASM_MESON_TAC[DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (l:A ring) (ideal_generated l {w:A})`
  ASSUME_TAC THENL [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring (l:A ring) (ideal_generated l {w:A}))`
  ASSUME_TAC THENL [ASM_MESON_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(P:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL) THEN
  SUBGOAL_THEN `group_homomorphism (P,P) ((e:A->B->B) w)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN ix
        ==> ring_coset l (ideal_generated l {w:A}) ((c:C->A) i) IN
            ring_carrier(quotient_ring l (ideal_generated l {w}))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (l:A ring) (P:B group,e:A->B->B)
      (ideal_generated l {w:A}) (group_carrier P) subgroup_of P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT; submodule]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (l:A ring) (P:B group,e:A->B->B)
      (ideal_generated l {w:A}) (group_carrier P) normal_subgroup_of P`
  ASSUME_TAC THENL [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module (quotient_ring (l:A ring) (ideal_generated l {w:A}))
      (module_mod_ideal l (P:B group,e:A->B->B) (ideal_generated l {w}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_MOD_IDEAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier P
        ==> right_coset P
             (module_ideal_product l (P:B group,e:A->B->B)
               (ideal_generated l {w:A}) (group_carrier P)) z IN
            group_carrier(FST(module_mod_ideal l (P,e)
               (ideal_generated l {w})))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[module_mod_ideal; FST; QUOTIENT_GROUP] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum (FST(module_mod_ideal (l:A ring) (P:B group,e:A->B->B)
       (ideal_generated l {w:A}))) (ix:C->bool)
     (\i. SND(module_mod_ideal l (P,e) (ideal_generated l {w}))
            (ring_coset l (ideal_generated l {w}) (c i))
            (right_coset P (module_ideal_product l (P,e)
               (ideal_generated l {w}) (group_carrier P)) ((f:C->B) i))) =
    group_id(FST(module_mod_ideal l (P,e) (ideal_generated l {w})))`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_sum (FST(module_mod_ideal (l:A ring) (P:B group,e:A->B->B)
         (ideal_generated l {w:A}))) (ix:C->bool)
       (right_coset P (module_ideal_product l (P,e)
          (ideal_generated l {w}) (group_carrier P)) o
        (\i. e ((c:C->A) i) ((f:C->B) i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN
      ASM_SIMP_TAC[o_THM; MODULE_MOD_IDEAL_ACTION];
      ALL_TAC] THEN
    REWRITE_TAC[module_mod_ideal; FST] THEN
    MP_TAC(ISPECL [`P:B group`;
      `quotient_group (P:B group) (module_ideal_product (l:A ring)
         (P,e:A->B->B) (ideal_generated l {w:A}) (group_carrier P))`;
      `right_coset (P:B group) (module_ideal_product (l:A ring)
         (P,e:A->B->B) (ideal_generated l {w:A}) (group_carrier P))`;
      `ix:C->bool`; `\i. (e:A->B->B) ((c:C->A) i) ((f:C->B) i)`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; ABELIAN_QUOTIENT_GROUP;
                 FINITE_RESTRICT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`P:B group`;
      `module_ideal_product (l:A ring) (P:B group,e:A->B->B)
         (ideal_generated l {w:A}) (group_carrier P)`]
      GROUP_HOMOMORPHISM_RIGHT_COSET) THEN
    ASM_SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring (l:A ring) (ideal_generated l {w:A})`;
    `FST(module_mod_ideal (l:A ring) (P:B group,e:A->B->B)
       (ideal_generated l {w:A}))`;
    `SND(module_mod_ideal (l:A ring) (P:B group,e:A->B->B)
       (ideal_generated l {w:A}))`;
    `ix:C->bool`;
    `\i. right_coset (P:B group) (module_ideal_product (l:A ring)
       (P,e:A->B->B) (ideal_generated l {w:A}) (group_carrier P))
       ((f:C->B) i)`;
    `\i. ring_coset (l:A ring) (ideal_generated l {w:A}) ((c:C->A) i)`]
    QH_FIELD_SPANNING_FAMILY_INDEPENDENT) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[QH_MODULE_DIMENSION_MOD_IDEAL] THEN
    ONCE_REWRITE_TAC[SET_RULE
     `IMAGE (\i. g((f:C->B) i)) s = IMAGE (g:B->B->bool) (IMAGE f s)`] THEN
    MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`;
      `ideal_generated (l:A ring) {w:A}`; `IMAGE (f:C->B) ix`]
      MODULE_MOD_IDEAL_SPAN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
                    DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM_SMT_TAC[subgroup_of; SUBSET];
      REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`x:B`; `group_id P:B`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID] THEN ASM_SMT_TAC[subgroup_of]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL] THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; ring_divides] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?d. !i. i IN ix
            ==> d i IN ring_carrier l /\ (c:C->A) i = ring_mul l w (d i)`
  (X_CHOOSE_TAC `d:C->A`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `d:C->A` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC QH_MODULE_TORSION_FREE_SMUL_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`l:A ring`; `P:B group`; `e:A->B->B`; `w:A`] THEN
  ASM_SIMP_TAC[GROUP_SUM; GROUP_ID; MODULE_SMUL_ID] THEN
  MP_TAC(ISPECL [`P:B group`; `P:B group`; `(e:A->B->B) w`;
      `ix:C->bool`; `\i. (e:A->B->B) ((d:C->A) i) ((f:C->B) i)`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MATCH_MP (MATCH_MP MODULE_SMUL_ID
    (ASSUME `module (l:A ring) (P:B group,e:A->B->B)`))
    (ASSUME `(w:A) IN ring_carrier l`)] THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o check
    (fun th -> is_eq(concl th) && rhs(concl th) = `group_id P:B`)) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN
  ASM_SIMP_TAC[o_THM; MATCH_MP MODULE_MUL_SMUL
    (ASSUME `module (l:A ring) (P:B group,e:A->B->B)`)]);;

let QH_DVR_SPANNING_FAMILY_INDEPENDENT = prove
 (`!(l:A ring) (w:A) (P:B group) (e:A->B->B) b (ix:C->bool) (f:C->B) c.
        DVR l /\ w IN ring_carrier l /\
        maximal_ideal l (ideal_generated l {w}) /\
        module l (P,e) /\ module_torsion l (P,e) = {group_id P} /\
        FINITE b /\ module_basis l (P,e) b /\
        FINITE ix /\ CARD ix = CARD b /\
        (!i. i IN ix ==> f i IN group_carrier P) /\
        module_span l (P,e) (IMAGE f ix) = group_carrier P /\
        (!i. i IN ix ==> c i IN ring_carrier l) /\
        group_sum P ix (\i. e (c i) (f i)) = group_id P
        ==> !i. i IN ix ==> c i = ring_0 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n (a:C->A).
        (!i. i IN ix ==> a i IN ring_carrier l) /\
        group_sum P ix (\i. (e:A->B->B) (a i) ((f:C->B) i)) = group_id P
        ==> !i. i IN ix ==> ring_divides l (ring_pow l (w:A) n) (a i)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `a:C->A` THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[ring_pow; RING_DIVIDES_1]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `w:A`; `P:B group`; `e:A->B->B`; `b:B->bool`;
      `ix:C->bool`; `f:C->B`; `a:C->A`]
      QH_DVR_SPANNING_RELATION_DIVISIBLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:C->A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:C->A`) THEN ASM_SIMP_TAC[] THEN
    DISCH_TAC THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[ring_divides]) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(d:C->A) i IN ring_carrier l /\ (a:C->A) i = ring_mul l w (d i)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_divides; ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN EXISTS_TAC `x:A` THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW];
    ALL_TAC] THEN
  X_GEN_TAC `i:C` THEN DISCH_TAC THEN
  MATCH_MP_TAC QH_DVR_POW_DIVIDES_ALL_ZERO THEN
  EXISTS_TAC `w:A` THEN ASM_SMT_TAC[]);;

let QH_PGROUP_ORBIT_SPAN_EQ = prove
 (`!(l:A ring) (w:A) p (G:K group) (P:B group) (e:A->B->B) (act:K->B->B)
    b (ix:C->bool) (y:C->B).
        DVR l /\ w IN ring_carrier l /\
        maximal_ideal l (ideal_generated l {w}) /\
        FINITE(ring_carrier(quotient_ring l (ideal_generated l {w}))) /\
        prime p /\ ring_char(quotient_ring l (ideal_generated l {w})) = p /\
        group_module l G (P,e) act /\
        FINITE(group_carrier G) /\ pgroup {p} G /\
        FINITE b /\ module_basis l (P,e) b /\
        (!i. i IN ix ==> y i IN group_carrier P) /\
        group_carrier P SUBSET
        module_span l (P,e)
         (IMAGE y ix UNION group_augmentation_span l G (P,e) act)
        ==> module_span l (P,e)
             {act g (y i) | g IN group_carrier G /\ i IN ix} =
            group_carrier P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module (l:A ring) (P:B group,e:A->B->B) /\
                group_action (G:K group) (group_carrier P) (act:K->B->B) /\
                !g. g IN group_carrier G
                    ==> module_homomorphism l ((P,e),(P,e)) (act g)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module; FST]; ALL_TAC] THEN
  ABBREV_TAC
   `X = {(act:K->B->B) g ((y:C->B) i) | g IN group_carrier G /\ i IN ix}` THEN
  SUBGOAL_THEN `X SUBSET group_carrier(P:B group) /\
                IMAGE (y:C->B) ix SUBSET X /\
                !g x. g IN group_carrier G /\ x IN X ==> (act:K->B->B) g x IN X`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN RULE_ASSUM_TAC(REWRITE_RULE[group_action]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[GROUP_ID];
      ASM_SMT_TAC[GROUP_MUL]];
    ALL_TAC] THEN
  MATCH_MP_TAC QH_PGROUP_NAKAYAMA_SUBMODULE_EQ THEN
  MAP_EVERY EXISTS_TAC [`l:A ring`; `w:A`; `p:num`; `G:K group`;
                        `e:A->B->B`; `act:K->B->B`; `b:B->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[group_submodule] THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
    MAP_EVERY X_GEN_TAC [`g:K`; `x:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`; `P:B group`;
      `e:A->B->B`; `(act:K->B->B) g`; `X:B->bool`]
      MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `!f:B->B s t. IMAGE f s SUBSET t /\ x IN s ==> f x IN t`) THEN
    EXISTS_TAC `module_span l (P:B group,e:A->B->B) X` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_SPAN_MONO THEN ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
   `(s:B->bool) SUBSET t ==> t SUBSET u ==> s SUBSET u`)) THEN
  MATCH_MP_TAC MODULE_SPAN_MONO THEN
  MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`; `X:B->bool`]
    MODULE_SPAN_SUPERSET) THEN
  ASM SET_TAC[]);;

let QH_DVR_SPANNING_DOUBLE_FAMILY_INDEPENDENT = prove
 (`!(l:A ring) (w:A) (P:B group) (e:A->B->B) b (s:K->bool) (t:L->bool)
    (f:K->L->B) c.
        DVR l /\ w IN ring_carrier l /\
        maximal_ideal l (ideal_generated l {w}) /\
        module l (P,e) /\ module_torsion l (P,e) = {group_id P} /\
        FINITE b /\ module_basis l (P,e) b /\
        FINITE s /\ FINITE t /\ CARD s * CARD t = CARD b /\
        (!i j. i IN s /\ j IN t ==> f i j IN group_carrier P) /\
        module_span l (P,e) {f i j | i IN s /\ j IN t} = group_carrier P /\
        (!i j. i IN s /\ j IN t ==> c i j IN ring_carrier l) /\
        group_sum P s (\i. group_sum P t (\j. e (c i j) (f i j))) =
        group_id P
        ==> !i j. i IN s /\ j IN t ==> c i j = ring_0 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(P:B group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL) THEN
  SUBGOAL_THEN
   `group_sum P (s CROSS t)
     (\z. (e:A->B->B) ((c:K->L->A) (FST z) (SND z))
                      ((f:K->L->B) (FST z) (SND z))) =
    group_id P`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> is_eq(concl th) && rhs(concl th) = `group_id P:B`)) THEN
    MP_TAC(ISPECL [`P:B group`; `s:K->bool`; `\i:K. (t:L->bool)`;
      `\i j. (e:A->B->B) ((c:K->L->A) i j) ((f:K->L->B) i j)`]
      ABELIAN_GROUP_SUM_SUM_PRODUCT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
    REWRITE_TAC[CROSS] THEN BETA_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `w:A`; `P:B group`; `e:A->B->B`; `b:B->bool`;
    `(s:K->bool) CROSS (t:L->bool)`;
    `\z. (f:K->L->B) (FST z) (SND z)`; `\z. (c:K->L->A) (FST z) (SND z)`]
    QH_DVR_SPANNING_FAMILY_INDEPENDENT) THEN
  ASM_SIMP_TAC[FINITE_CROSS; CARD_CROSS; FORALL_PAIR_THM; IN_CROSS] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\z. (f:K->L->B) (FST z) (SND z)) (s CROSS t) =
    {f i j | i IN s /\ j IN t}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_CROSS; EXISTS_PAIR_THM;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ASM_REWRITE_TAC[]]);;

let QH_MODULE_SPAN_IMAGE_TOTAL_SUM = prove
 (`!(r:A ring) (P:B group) (e:A->B->B) (h:K->B) (u:K->bool) (z:B).
        module r (P,e) /\ (!i. i IN u ==> h i IN group_carrier P) /\
        z IN module_span r (P,e) (IMAGE h u)
        ==> ?c. (!i. i IN u ==> c i IN ring_carrier r) /\
                z = group_sum P u (\i. e (c i) (h i))`,
  (* Library/modules.ml *)
  ACCEPT_TAC MODULE_SPAN_IMAGE_GROUP_SUM_TOTAL);;

let QH_MODULE_SPAN_DOUBLE_FAMILY_SUM = prove
 (`!(r:A ring) (P:B group) (e:A->B->B) (s:K->bool) (t:L->bool)
    (f:K->L->B) (z:B).
        module r (P,e) /\ FINITE s /\ FINITE t /\
        (!i j. i IN s /\ j IN t ==> f i j IN group_carrier P) /\
        z IN module_span r (P,e) {f i j | i IN s /\ j IN t}
        ==> ?c. (!i j. i IN s /\ j IN t ==> c i j IN ring_carrier r) /\
                z = group_sum P s (\i. group_sum P t (\j. e (c i j) (f i j)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(P:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:B group`; `e:A->B->B`;
    `\z. (f:K->L->B) (FST z) (SND z)`; `(s:K->bool) CROSS (t:L->bool)`;
    `z:B`] QH_MODULE_SPAN_IMAGE_TOTAL_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    SUBGOAL_THEN
     `IMAGE (\z. (f:K->L->B) (FST z) (SND z)) (s CROSS t) =
      {f i j | i IN s /\ j IN t}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_CROSS; EXISTS_PAIR_THM;
                  IN_ELIM_THM] THEN
      MESON_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:K#L->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\(i:K) (j:L). (c:K#L->A) (i,j)` THEN
  ASM_SIMP_TAC[IN_CROSS] THEN
  MP_TAC(ISPECL [`P:B group`; `s:K->bool`; `\i:K. (t:L->bool)`;
    `\(i:K) (j:L). (e:A->B->B) ((c:K#L->A) (i,j)) ((f:K->L->B) i j)`]
    ABELIAN_GROUP_SUM_SUM_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
    ASM_SIMP_TAC[IN_CROSS];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  REWRITE_TAC[CROSS] THEN BETA_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]);;

let QH_PGROUP_COINVARIANT_LIFT_ORBIT_SPAN = prove
 (`!(l:A ring) (w:A) p (G:K group) (P:B group) (e:A->B->B) (act:K->B->B)
    (b0:B->bool) k.
        DVR l /\ w IN ring_carrier l /\
        maximal_ideal l (ideal_generated l {w}) /\
        FINITE(ring_carrier(quotient_ring l (ideal_generated l {w}))) /\
        prime p /\ ring_char(quotient_ring l (ideal_generated l {w})) = p /\
        group_module l G (P,e) act /\
        FINITE(group_carrier G) /\ pgroup {p} G /\
        finitely_generated_module l (P,e) /\
        module_torsion l (P,e) = {group_id P} /\
        (!x. x IN group_carrier P /\
             (!g. g IN group_carrier G ==> act g x = x)
             ==> ?m. m IN group_carrier P /\
                     group_module_norm G (P,e) act m = x) /\
        (!x. x IN group_carrier P /\
             group_module_norm G (P,e) act x = group_id P
             ==> x IN group_augmentation_span l G (P,e) act) /\
        FINITE b0 /\ module_basis l (P,e) b0 /\
        k = module_dimension l
             (quotient_module (P,e) (group_augmentation_span l G (P,e) act))
        ==> CARD b0 = CARD(group_carrier G) * k /\
            ?b. (!i. i < k ==> b i IN group_carrier P) /\
                module_span l (P,e)
                 {act g (b i) | g IN group_carrier G /\ i IN {i | i < k}} =
                group_carrier P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `w:A`; `p:num`; `G:K group`; `P:B group`;
    `e:A->B->B`; `act:K->B->B`] GROUP_MODULE_DIMENSION_COINVARIANTS_PGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `cb:(B->bool)->bool`
    STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  SUBGOAL_THEN `module (l:A ring) (P:B group,e:A->B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1(l:A ring) = ring_0 l)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN; integral_domain]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `G:K group`; `(P:B group,e:A->B->B)`;
                 `act:K->B->B`] MODULE_GROUP_TATE_COHOMOLOGY_MINUS1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `n = group_augmentation_span l (G:K group) (P:B group,e:A->B->B)
                    (act:K->B->B)` THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of (P:B group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `(P:B group,e:A->B->B)`; `n:B->bool`]
    MODULE_QUOTIENT_MODULE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `quotient_module (P:B group,e:A->B->B) n`;
    `cb:(B->bool)->bool`] MODULE_DIMENSION_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `(P:B group,e:A->B->B)`; `b0:B->bool`]
    MODULE_DIMENSION_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(cb:(B->bool)->bool) HAS_SIZE k` MP_TAC THENL
   [ASM_REWRITE_TAC[HAS_SIZE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:num->B->bool` STRIP_ASSUME_TAC o
    MATCH_MP HAS_SIZE_INDEX) THEN
  SUBGOAL_THEN
   `module_span l (quotient_group P n,
      (\a cl. group_setmul P n (IMAGE ((e:A->B->B) a) cl))) cb =
    group_carrier(quotient_group P (n:B->bool)) /\
    (cb:(B->bool)->bool) SUBSET group_carrier(quotient_group P n)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis l (quotient_module (P:B group,e:A->B->B) n)
                   (cb:(B->bool)->bool)` THEN
    REWRITE_TAC[quotient_module; module_basis; module_independent] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!cl. cl IN cb
         ==> ?x. x IN group_carrier P /\ right_coset P (n:B->bool) x = cl`
  MP_TAC THENL
   [X_GEN_TAC `cl:B->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `(cb:(B->bool)->bool) SUBSET group_carrier(quotient_group P n)` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `cl:B->bool`) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[];
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `l0:(B->bool)->B`)] THEN
  MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`; `n:B->bool`;
                 `cb:(B->bool)->bool`; `l0:(B->bool)->B`]
    QH_QUOTIENT_LIFT_SPANNING) THEN
  ASM_REWRITE_TAC[quotient_module] THEN DISCH_TAC THEN
  EXISTS_TAC `\i. (l0:(B->bool)->B) ((cc:num->B->bool) i)` THEN
  CONJ_TAC THENL [REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `w:A`; `p:num`; `G:K group`; `P:B group`;
    `e:A->B->B`; `act:K->B->B`; `b0:B->bool`; `{i:num | i < k}`;
    `\i. (l0:(B->bool)->B) ((cc:num->B->bool) i)`] QH_PGROUP_ORBIT_SPAN_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (\i. (l0:(B->bool)->B) ((cc:num->B->bool) i))
        {i | i < CARD(cb:(B->bool)->bool)} = IMAGE l0 cb`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[]];
    BETA_TAC THEN DISCH_THEN(MP_TAC o BETA_RULE) THEN ASM_REWRITE_TAC[]]);;

let QH_PGROUP_GROUP_RING_FAMILY_BASIS = prove
 (`!(l:A ring) (w:A) p (G:K group) (P:B group) (e:A->B->B) (act:K->B->B)
    (b0:B->bool) k (D:Q group) (dg:Q->B->B).
        DVR l /\ w IN ring_carrier l /\
        maximal_ideal l (ideal_generated l {w}) /\
        FINITE(ring_carrier(quotient_ring l (ideal_generated l {w}))) /\
        prime p /\ ring_char(quotient_ring l (ideal_generated l {w})) = p /\
        group_module l G (P,e) act /\
        FINITE(group_carrier G) /\ pgroup {p} G /\
        finitely_generated_module l (P,e) /\
        module_torsion l (P,e) = {group_id P} /\
        (!x. x IN group_carrier P /\
             (!g. g IN group_carrier G ==> act g x = x)
             ==> ?m. m IN group_carrier P /\
                     group_module_norm G (P,e) act m = x) /\
        (!x. x IN group_carrier P /\
             group_module_norm G (P,e) act x = group_id P
             ==> x IN group_augmentation_span l G (P,e) act) /\
        FINITE b0 /\ module_basis l (P,e) b0 /\
        k = module_dimension l
             (quotient_module (P,e) (group_augmentation_span l G (P,e) act)) /\
        FINITE(group_carrier D) /\
        CARD(group_carrier D) = CARD(group_carrier G) /\
        (!d. d IN group_carrier D
             ==> ?g. g IN group_carrier G /\
                     !x. x IN group_carrier P ==> dg d x = act g x) /\
        (!g. g IN group_carrier G
             ==> ?d. d IN group_carrier D /\
                     !x. x IN group_carrier P ==> dg d x = act g x)
        ==> ?b. (!i. i < k ==> b i IN group_carrier P) /\
                (!x. x IN group_carrier P
                     ==> ?c. (!i d. i < k /\ d IN group_carrier D
                                    ==> c i d IN ring_carrier l) /\
                             x = group_sum P {i | i < k}
                                  (\i. group_sum P (group_carrier D)
                                        (\d. e (c i d) (dg d (b i))))) /\
                (!c. (!i d. i < k /\ d IN group_carrier D
                            ==> c i d IN ring_carrier l) /\
                     group_sum P {i | i < k}
                      (\i. group_sum P (group_carrier D)
                            (\d. e (c i d) (dg d (b i)))) = group_id P
                     ==> !i d. i < k /\ d IN group_carrier D
                               ==> c i d = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `w:A`; `p:num`; `G:K group`; `P:B group`;
    `e:A->B->B`; `act:K->B->B`; `b0:B->bool`; `k:num`]
    QH_PGROUP_COINVARIANT_LIFT_ORBIT_SPAN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> lhs(concl th) = `k:num`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `b:num->B` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`l:A ring`; `G:K group`; `(P:B group,e:A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i d. i < k /\ d IN group_carrier D
          ==> (dg:Q->B->B) d ((b:num->B) i) IN group_carrier P`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span l (P:B group,e:A->B->B)
     {(dg:Q->B->B) d ((b:num->B) i) |i,d|
       i IN {i | i < k} /\ d IN group_carrier D} =
    group_carrier P`
  MP_TAC THENL
   [SUBGOAL_THEN
     `{(dg:Q->B->B) d ((b:num->B) i) |i,d|
       i IN {i | i < k} /\ d IN group_carrier D} =
      {(act:K->B->B) g (b i) | g IN group_carrier G /\ i IN {i | i < k}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC] THEN
  EXISTS_TAC `b:num->B` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:A ring`; `P:B group`; `e:A->B->B`; `{i:num | i < k}`;
      `group_carrier(D:Q group)`; `\i d. (dg:Q->B->B) d ((b:num->B) i)`;
      `x:B`] QH_MODULE_SPAN_DOUBLE_FAMILY_SUM) THEN
    BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    X_GEN_TAC `c:num->Q->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `CARD {i:num | i < k} * CARD(group_carrier(D:Q group)) =
                  CARD(b0:B->bool)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CARD_NUMSEG_LT] THEN REWRITE_TAC[MULT_SYM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `w:A`; `P:B group`; `e:A->B->B`;
      `b0:B->bool`; `{i:num | i < k}`; `group_carrier(D:Q group)`;
      `\i d. (dg:Q->B->B) d ((b:num->B) i)`; `c:num->Q->A`]
      QH_DVR_SPANNING_DOUBLE_FAMILY_INDEPENDENT) THEN
    BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN SIMP_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Corner ranks at two levels: COHCARRIER_CORNER_H1_RANK_RELINDEX (with a    *)
(* finite residue field).                                                    *)
(* ------------------------------------------------------------------------- *)

let QH_COHCARRIER_DELTA_CARD = prove
 (`!L (H:int->bool) (H':int->bool).
        ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        H' subgroup_of unit_group(integer_mod_ring L) /\
        cohcarrier_level_le L L H' H 1
        ==> H SUBSET H' /\
            H normal_subgroup_of
              subgroup_generated (unit_group(integer_mod_ring L)) H' /\
            FINITE(group_carrier(quotient_group
              (subgroup_generated (unit_group(integer_mod_ring L)) H') H)) /\
            CARD(group_carrier(quotient_group
              (subgroup_generated (unit_group(integer_mod_ring L)) H') H)) =
            CARD H' DIV CARD H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(H:int->bool) SUBSET H'` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `u:int` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [cohcarrier_level_le]) THEN
    DISCH_THEN(MP_TAC o SPEC `u:int`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
    SUBGOAL_THEN
     `(u:int) IN group_carrier(unit_group(integer_mod_ring L))`
    MP_TAC THENL
     [ASM_MESON_TAC[subgroup_of; SUBSET];
      SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; ring_unit]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(unit_group(integer_mod_ring L)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_carrier(integer_mod_ring L)` THEN
    ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN
    SIMP_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM; ring_unit];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(H':int->bool) /\ FINITE(H:int->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `H normal_subgroup_of
      subgroup_generated (unit_group(integer_mod_ring L)) (H':int->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(H:int->bool) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `group_id(unit_group(integer_mod_ring L))` THEN
    ASM_MESON_TAC[subgroup_of];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group(integer_mod_ring L)`; `H:int->bool`;
    `H':int->bool`] CARD_QUOTIENT_GROUP_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[DIV_MULT; FINITE_QUOTIENT_GROUP;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let QH_COHCARRIER_DIAMOND_COSET = prove
 (`!(r:R ring) L (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B)
    C u f.
        ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        H' subgroup_of unit_group(integer_mod_ring L) /\
        H SUBSET H' /\ module r (V,e) /\
        C IN group_carrier(quotient_group
              (subgroup_generated (unit_group(integer_mod_ring L)) H') H) /\
        u IN C /\
        f IN group_carrier(FST(cohcarrier_h1 L H (V,e)))
        ==> CHOICE C IN C /\ C SUBSET H' /\
            cohcarrier_diamond L H u f = cohcarrier_diamond L H (CHOICE C) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `H normal_subgroup_of
      subgroup_generated (unit_group(integer_mod_ring L)) (H':int->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  UNDISCH_TAC
   `C IN group_carrier(quotient_group
      (subgroup_generated (unit_group(integer_mod_ring L)) H')
      (H:int->bool))` THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `!v. v IN right_coset
              (subgroup_generated (unit_group(integer_mod_ring L)) H') H x
        ==> v IN H' /\
            cohcarrier_diamond L H v f =
            cohcarrier_diamond L H x (f:int^2^2->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING;
                SUBGROUP_GENERATED] THEN
    X_GEN_TAC `v:int` THEN
    DISCH_THEN(X_CHOOSE_THEN `h:int` (X_CHOOSE_THEN `z:int`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(h:int) IN group_carrier(unit_group(integer_mod_ring L)) /\
      (x:int) IN group_carrier(unit_group(integer_mod_ring L)) /\
      h IN H'`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `group_mul (unit_group(integer_mod_ring L)) h x IN (H':int->bool)`
      MP_TAC THENL [ASM_SMT_TAC[subgroup_of]; REWRITE_TAC[UNIT_GROUP]];
      REWRITE_TAC[UNIT_GROUP] THEN
      MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `V:B group`;
        `e:R->B->B`; `h:int`; `x:int`; `f:int^2^2->B`]
        COHCARRIER_DIAMOND_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`;
        `V:B group`; `e:R->B->B`] COHCARRIER_DIAMOND_OF_MEM) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[COHCARRIER_DIAMOND_IN_H1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:int) IN right_coset
      (subgroup_generated (unit_group(integer_mod_ring L)) H') H x`
  ASSUME_TAC THENL
   [REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING;
                SUBGROUP_GENERATED] THEN
    MAP_EVERY EXISTS_TAC
     [`group_id(unit_group(integer_mod_ring L))`; `x:int`] THEN
    ASM_SMT_TAC[GROUP_MUL_LID; subgroup_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CHOICE(right_coset
      (subgroup_generated (unit_group(integer_mod_ring L)) H') H x) IN
    right_coset
      (subgroup_generated (unit_group(integer_mod_ring L)) H') H (x:int)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CHOICE_DEF THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let QH_COHCARRIER_DELTA_GROUP_MODULE = prove
 (`!(r:R ring) L (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B).
        ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        H' subgroup_of unit_group(integer_mod_ring L) /\
        H SUBSET H' /\ module r (V,e)
        ==> group_module r
             (quotient_group
               (subgroup_generated (unit_group(integer_mod_ring L)) H') H)
             (cohcarrier_h1 L H (V,e))
             (\C. cohcarrier_diamond L H (CHOICE C))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `H normal_subgroup_of
      subgroup_generated (unit_group(integer_mod_ring L)) (H':int->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!C. C IN group_carrier(quotient_group
          (subgroup_generated (unit_group(integer_mod_ring L)) H') H)
        ==> ?u:int. u IN C`
  ASSUME_TAC THENL
   [X_GEN_TAC `C:int->bool` THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:int` THEN
    ASM_REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING;
                    SUBGROUP_GENERATED] THEN
    MAP_EVERY EXISTS_TAC
     [`group_id(unit_group(integer_mod_ring L))`; `x:int`] THEN
    ASM_SMT_TAC[GROUP_MUL_LID; subgroup_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!C. C IN group_carrier(quotient_group
          (subgroup_generated (unit_group(integer_mod_ring L)) H') H)
        ==> CHOICE C IN C /\ C SUBSET H' /\
            CHOICE C IN group_carrier(unit_group(integer_mod_ring L))`
  ASSUME_TAC THENL
   [X_GEN_TAC `C:int->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?u0:int. u0 IN C` (X_CHOOSE_TAC `u0:int`) THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
      `V:B group`; `e:R->B->B`; `C:int->bool`; `u0:int`;
      `group_id(FST(cohcarrier_h1 L H (V:B group,e:R->B->B)))`]
      QH_COHCARRIER_DIAMOND_COSET) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[group_module; MODULE_COHCARRIER_H1; group_action] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[COHCARRIER_DIAMOND_IN_H1];
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `V:B group`;
      `e:R->B->B`] COHCARRIER_DIAMOND_OF_MEM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CHOICE_DEF THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN ASM_SMT_TAC[subgroup_of];
    MAP_EVERY X_GEN_TAC [`C:int->bool`; `D:int->bool`; `f:int^2^2->B`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `CHOICE C IN C /\ CHOICE D IN D /\
      CHOICE C IN group_carrier(unit_group(integer_mod_ring L)) /\
      CHOICE D IN group_carrier(unit_group(integer_mod_ring L))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (quotient_group
        (subgroup_generated (unit_group(integer_mod_ring L)) H') H) C D IN
      group_carrier(quotient_group
        (subgroup_generated (unit_group(integer_mod_ring L)) H')
        (H:int->bool))`
    ASSUME_TAC THENL [ASM_MESON_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (integer_mod_ring L) (CHOICE C) (CHOICE D) IN
      group_mul (quotient_group
        (subgroup_generated (unit_group(integer_mod_ring L)) H')
        (H:int->bool)) C D`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
      REWRITE_TAC[group_setmul; IN_ELIM_THM; SUBGROUP_GENERATED;
                  UNIT_GROUP] THEN
      MAP_EVERY EXISTS_TAC [`CHOICE C:int`; `CHOICE D:int`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
      `V:B group`; `e:R->B->B`;
      `group_mul (quotient_group
        (subgroup_generated (unit_group(integer_mod_ring L)) H')
        (H:int->bool)) C D`;
      `ring_mul (integer_mod_ring L) (CHOICE C) (CHOICE D)`;
      `f:int^2^2->B`] QH_COHCARRIER_DIAMOND_COSET) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `V:B group`;
      `e:R->B->B`] COHCARRIER_DIAMOND_MUL) THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[COHCARRIER_DIAMOND_HOMOMORPHISM]]);;

let QH_COHCARRIER_H1_GROUP_SUM_APPLY = prove
 (`!(r:R ring) M (H:int->bool) (V:B group) (e:R->B->B) (k:K->bool)
    (a:K->int^2^2->B) z.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        FINITE k /\
        (!i. i IN k ==> a i IN group_carrier(FST(cohcarrier_h1 M H (V,e)))) /\
        z IN cohcarrier_gamma_h M H
        ==> group_sum (FST(cohcarrier_h1 M H (V,e))) k a z =
            group_sum V k (\i. a i z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`FST(cohcarrier_h1 M H (V:B group,e:R->B->B))`; `V:B group`;
    `\f:int^2^2->B. f z`; `k:K->bool`; `a:K->int^2^2->B`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  SUBGOAL_THEN `module (r:R ring) (cohcarrier_h1 M H (V:B group,e:R->B->B))`
  ASSUME_TAC THENL [ASM_MESON_TAC[MODULE_COHCARRIER_H1]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP; PAIR];
    ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; COHCARRIER_H1_OPS; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN X_GEN_TAC `f:int^2^2->B` THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
    `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_ELIM_THM; group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP]);;

let QH_COHCARRIER_TRANSFER_ELEMENT_COSET = prove
 (`!L (H:int->bool) (H':int->bool) X z.
        ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        H' subgroup_of unit_group(integer_mod_ring L) /\
        cohcarrier_level_le L L H' H 1 /\
        X IN {left_coset (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h L H')) x
                (cohcarrier_gamma_h L H) |x| x IN cohcarrier_gamma_h L H'} /\
        z IN cohcarrier_gamma_h L H
        ==> (@y. y IN X) IN cohcarrier_gamma_h L H' /\
            group_transfer_element
             (subgroup_generated (special_linear_group integer_ring)
               (cohcarrier_gamma_h L H')) z X =
            group_mul (special_linear_group integer_ring)
             (group_inv (special_linear_group integer_ring) (@y. y IN X))
             (group_mul (special_linear_group integer_ring) z (@y. y IN X))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`L:num`; `L:num`; `H':int->bool`; `H:int->bool`; `1:num`]
    COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX) THEN
  ASM_REWRITE_TAC[ARITH_EQ; COHCARRIER_CONJ_LOWER_1; IMAGE_I] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [`L:num`; t] COHCARRIER_GAMMA_H_SUBGROUP))
   [`H:int->bool`; `H':int->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `congruence_subgroup_0 L subgroup_of special_linear_group integer_ring`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:num`; `group_carrier(unit_group(integer_mod_ring L))`]
      COHCARRIER_GAMMA_H_SUBGROUP) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP];
    ALL_TAC] THEN
  ABBREV_TAC
   `G' = subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma_h L (H':int->bool))` THEN
  SUBGOAL_THEN
   `group_carrier G' = cohcarrier_gamma_h L H' /\
    group_mul G' = group_mul (special_linear_group integer_ring) /\
    group_inv G' = group_inv (special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G'" THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2(CONJUNCT2 SUBGROUP_GENERATED)];
    ALL_TAC] THEN
  SUBGOAL_THEN `cohcarrier_gamma_h L H SUBSET cohcarrier_gamma_h L H'`
  ASSUME_TAC THENL [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:int^2^2) IN cohcarrier_gamma_h L H' /\
    (x:int^2^2) IN congruence_subgroup_0 L /\
    z IN congruence_subgroup_0 L /\
    x IN group_carrier(special_linear_group integer_ring) /\
    z IN group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; COHCARRIER_GAMMA_H_SUBSET_GAMMA0;
                  SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G':(int^2^2)group`; `cohcarrier_gamma_h L H`; `x:int^2^2`]
    LEFT_COSET_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_transfer_element] THEN
  SUBGOAL_THEN
   `left_coset G' (z:int^2^2) (left_coset G' x (cohcarrier_gamma_h L H)) =
    left_coset G' x (cohcarrier_gamma_h L H)`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET] THEN
  MP_TAC(ISPECL [`G':(int^2^2)group`; `cohcarrier_gamma_h L H`;
    `group_mul (special_linear_group integer_ring) (z:int^2^2) x`;
    `x:int^2^2`]
    LEFT_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring)
     (group_inv (special_linear_group integer_ring)
       (group_mul (special_linear_group integer_ring) (z:int^2^2) x)) x =
    group_mul (special_linear_group integer_ring)
     (group_inv (special_linear_group integer_ring) (x:int^2^2))
     (group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) z)
       (group_inv (special_linear_group integer_ring)
         (group_inv (special_linear_group integer_ring) x)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_MUL_ASSOC; GROUP_INV;
                 GROUP_MUL];
    MATCH_MP_TAC COHCARRIER_GAMMA_H_NORMAL THEN
    ASM_SMT_TAC[subgroup_of]]);;

let QH_COHCARRIER_I_DEG_J_DEG_COSET_SUM = prove
 (`!(r:R ring) L (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B) f.
        ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        H' subgroup_of unit_group(integer_mod_ring L) /\
        cohcarrier_level_le L L H' H 1 /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 L H (V,e)))
        ==> cohcarrier_i_deg L H 1 (cohcarrier_j_deg L H' L H 1 (V,e) f) =
            group_sum (FST(cohcarrier_h1 L H (V,e)))
             {left_coset (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h L H')) y
                (cohcarrier_gamma_h L H) |y| y IN cohcarrier_gamma_h L H'}
             (\X. cohcarrier_diamond_raw L H
                   (group_inv (special_linear_group integer_ring)
                     (@y. y IN X)) f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m:int^2^2. cohcarrier_conj_upper 1 m = m` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`1:num`; `m:int^2^2`] COHCARRIER_CONJ_UPPER_CONJ_LOWER) THEN
    REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; I_THM; INT_DIVIDES_1; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `L:num`; `H':int->bool`; `H:int->bool`; `1:num`]
    COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX) THEN
  ASM_REWRITE_TAC[ARITH_EQ; COHCARRIER_CONJ_LOWER_1; IMAGE_I] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [`L:num`; t] COHCARRIER_GAMMA_H_SUBGROUP))
   [`H:int->bool`; `H':int->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `congruence_subgroup_0 L subgroup_of special_linear_group integer_ring`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:num`; `group_carrier(unit_group(integer_mod_ring L))`]
      COHCARRIER_GAMMA_H_SUBGROUP) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id(special_linear_group integer_ring) IN cohcarrier_gamma_h L H`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN {left_coset (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h L H')) y
                (cohcarrier_gamma_h L H) |y| y IN cohcarrier_gamma_h L H'}
        ==> (@y. y IN X) IN group_carrier(special_linear_group integer_ring)
            /\
            cohcarrier_diamond_raw L H
             (group_inv (special_linear_group integer_ring) (@y. y IN X))
             (f:int^2^2->B)
            IN group_carrier(FST(cohcarrier_h1 L H (V:B group,e:R->B->B)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:int^2^2->bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`L:num`; `H:int->bool`; `H':int->bool`; `X:int^2^2->bool`;
      `group_id(special_linear_group integer_ring):int^2^2`]
      QH_COHCARRIER_TRANSFER_ELEMENT_COSET) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(@y. y IN X) IN congruence_subgroup_0 L /\
                  (@y. y IN X) IN group_carrier(special_linear_group
                      integer_ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; COHCARRIER_GAMMA_H_SUBSET_GAMMA0;
                    SUBGROUP_OF_IMP_SUBSET];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `V:B group`;
      `e:R->B->B`;
      `group_inv (special_linear_group integer_ring) (@y:int^2^2. y IN X)`]
      COHCARRIER_DIAMOND_RAW_HOMOMORPHISM) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_i_deg; COHCARRIER_CONJ_LOWER_1; I_O_ID] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `z:int^2^2` THEN
  REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`FST(cohcarrier_h1 L H (V:B group,e:R->B->B))`;
      `{left_coset (subgroup_generated (special_linear_group integer_ring)
                      (cohcarrier_gamma_h L H')) y
          (cohcarrier_gamma_h L H) |y| y IN cohcarrier_gamma_h L H'}`;
      `\X. cohcarrier_diamond_raw L H
            (group_inv (special_linear_group integer_ring)
              (@y:int^2^2. y IN X)) (f:int^2^2->B)`] GROUP_SUM) THEN
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`;
      `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    SIMP_TAC[IN_ELIM_THM; EXTENSIONAL] THEN ASM_SMT_TAC[]] THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `V:B group`;
    `e:R->B->B`;
    `{left_coset (subgroup_generated (special_linear_group integer_ring)
                    (cohcarrier_gamma_h L H')) y
        (cohcarrier_gamma_h L H) |y| y IN cohcarrier_gamma_h L H'}`;
    `\X. cohcarrier_diamond_raw L H
          (group_inv (special_linear_group integer_ring)
            (@y:int^2^2. y IN X)) (f:int^2^2->B)`; `z:int^2^2`]
    QH_COHCARRIER_H1_GROUP_SUM_APPLY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`L:num`; `H':int->bool`; `L:num`; `H:int->bool`; `1:num`;
    `(V:B group,e:R->B->B)`; `f:int^2^2->B`; `z:int^2^2`]
    COHCARRIER_J_DEG_APPLY) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET;
    CARRIER_SUBGROUP_GENERATED_SUBGROUP]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; IMAGE_I; FST] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:int^2^2->bool` THEN
  DISCH_TAC THEN BETA_TAC THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`; `H':int->bool`; `X:int^2^2->bool`;
    `z:int^2^2`] QH_COHCARRIER_TRANSFER_ELEMENT_COSET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[cohcarrier_diamond_raw; RESTRICTION] THEN
  ASM_SMT_TAC[GROUP_INV_INV]);;

let QH_GROUP_HOMOMORPHISM_COSET_BIJ = prove
 (`!G K (ph:A->B) N.
        group_homomorphism(G,K) ph /\
        IMAGE ph (group_carrier G) = group_carrier K /\ N subgroup_of K
        ==> (!X Y. X IN {left_coset G x {s | s IN group_carrier G /\ ph s IN
            N}
                         |x| x IN group_carrier G} /\
                   Y IN {left_coset G x {s | s IN group_carrier G /\ ph s IN
                       N}
                         |x| x IN group_carrier G} /\
                   right_coset K N (ph(group_inv G (@y. y IN X))) =
                   right_coset K N (ph(group_inv G (@y. y IN Y)))
                   ==> X = Y) /\
            IMAGE (\X. right_coset K N (ph(group_inv G (@y. y IN X))))
                  {left_coset G x {s | s IN group_carrier G /\ ph s IN N}
                   |x| x IN group_carrier G} =
            {right_coset K N u |u| u IN group_carrier K}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `hh = {s | s IN group_carrier G /\ (ph:A->B) s IN N}` THEN
  SUBGOAL_THEN `hh subgroup_of (G:A group)` ASSUME_TAC THENL
   [EXPAND_TAC "hh" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `K:B group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G ==> (ph:A->B) x IN group_carrier K`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(N:B->bool) SUBSET group_carrier K /\
                hh SUBSET group_carrier (G:A group)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:A. w IN group_carrier G ==> (w IN hh <=> (ph:A->B) w IN N)`
  ASSUME_TAC THENL [EXPAND_TAC "hh" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> right_coset K N ((ph:A->B)(group_inv G (@y. y IN left_coset G x
              hh))) =
              right_coset K N (ph(group_inv G x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `hh:A->bool`; `x:A`]
      LEFT_COSET_REPRESENTATIVE) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `a = @y:A. y IN left_coset G x hh` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `hh:A->bool`; `a:A`; `x:A`] IN_LEFT_COSET)
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`K:B group`; `N:B->bool`; `(ph:A->B)(group_inv G a)`;
      `(ph:A->B)(group_inv G x)`] RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(ph:A->B)(group_inv G (group_mul G (group_inv G x) a)) IN N`
    MP_TAC THENL
     [SUBGOAL_THEN `group_inv G (group_mul G (group_inv G x) a:A) IN hh`
      MP_TAC THENL
       [ASM_SMT_TAC[subgroup_of]; EXPAND_TAC "hh" THEN
           SIMP_TAC[IN_ELIM_THM]];
      ASM_SIMP_TAC[group_div; GROUP_INV_MUL; GROUP_INV; GROUP_MUL;
                   GROUP_INV_INV]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) MP_TAC)) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`K:B group`; `N:B->bool`; `group_inv K ((ph:A->B) x)`;
      `group_inv K ((ph:A->B) y)`] RIGHT_COSET_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `hh:A->bool`; `x:A`; `y:A`] LEFT_COSET_EQ)
        THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "hh" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[group_div; GROUP_INV; GROUP_MUL; GROUP_INV_INV];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `Z:B->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `X:A->bool` (CONJUNCTS_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `(ph:A->B)(group_inv G x)` THEN ASM_SIMP_TAC[GROUP_INV];
    DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?s:A. s IN group_carrier G /\ ph s = (u:B)`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `left_coset G (group_inv G s) hh:A->bool` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV];
      EXISTS_TAC `group_inv G (s:A)` THEN ASM_SIMP_TAC[GROUP_INV]]]);;

let QH_COHCARRIER_COSET_SUM_DELTA = prove
 (`!(r:R ring) L (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B) f.
        ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        H' subgroup_of unit_group(integer_mod_ring L) /\
        cohcarrier_level_le L L H' H 1 /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 L H (V,e)))
        ==> group_sum (FST(cohcarrier_h1 L H (V,e)))
             {left_coset (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h L H')) y
                (cohcarrier_gamma_h L H) |y| y IN cohcarrier_gamma_h L H'}
             (\X. cohcarrier_diamond_raw L H
                   (group_inv (special_linear_group integer_ring)
                     (@y. y IN X)) f) =
            group_sum (FST(cohcarrier_h1 L H (V,e)))
             (group_carrier(quotient_group
               (subgroup_generated (unit_group(integer_mod_ring L)) H') H))
             (\C. cohcarrier_diamond L H (CHOICE C) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`; `H':int->bool`]
    QH_COHCARRIER_DELTA_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [`L:num`; t] COHCARRIER_GAMMA_H_SUBGROUP))
   [`H:int->bool`; `H':int->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `congruence_subgroup_0 L subgroup_of special_linear_group integer_ring`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:num`; `group_carrier(unit_group(integer_mod_ring L))`]
      COHCARRIER_GAMMA_H_SUBGROUP) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(H:int->bool) subgroup_of
                subgroup_generated (unit_group(integer_mod_ring L)) H'`
  ASSUME_TAC THENL [ASM_SMT_TAC[normal_subgroup_of]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h L H')`;
    `subgroup_generated (unit_group(integer_mod_ring L)) H'`;
    `\m:int^2^2. ring_of_int (integer_mod_ring L) (m$2$2)`; `H:int->bool`]
   QH_GROUP_HOMOMORPHISM_COSET_BIJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPEC `L:num` COHCARRIER_GAMMA0_UNITS) THEN
      ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
      REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN MESON_TAC[];
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `u:int` THEN
      EQ_TAC THENL
       [REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN BETA_TAC THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC] THEN
      MP_TAC(SPECL [`L:num`; `u:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(SET_RULE `!s t x:int. s SUBSET t
           /\ x IN s ==> x IN t`) THEN
        EXISTS_TAC `H':int->bool` THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `s:int^2^2` THEN
      ASM_REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{s | s IN cohcarrier_gamma_h L H' /\
         ring_of_int (integer_mod_ring L) (s$2$2) IN H} =
    cohcarrier_gamma_h L H`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(H:int->bool) SUBSET H'` THEN
    REWRITE_TAC[cohcarrier_gamma_h; EXTENSION; IN_ELIM_THM; SUBSET] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MP_TAC(ISPECL [`FST(cohcarrier_h1 L H (V:B group,e:R->B->B))`;
    `\X:int^2^2->bool. right_coset
       (subgroup_generated (unit_group(integer_mod_ring L)) H') H
       (ring_of_int (integer_mod_ring L)
         ((group_inv (special_linear_group integer_ring) (@y. y IN X))$2$2))`;
    `\C:int->bool. cohcarrier_diamond L H (CHOICE C) (f:int^2^2->B)`;
    `{left_coset (subgroup_generated (special_linear_group integer_ring)
                    (cohcarrier_gamma_h L H')) y
        (cohcarrier_gamma_h L H) |y| y IN cohcarrier_gamma_h L H'}`]
    GROUP_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[MODULE_COHCARRIER_H1; MODULE_IMP_ABELIAN_GROUP; PAIR];
      REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:int^2^2->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[o_DEF] THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`; `H':int->bool`; `X:int^2^2->bool`;
      `group_id(special_linear_group integer_ring):int^2^2`]
      QH_COHCARRIER_TRANSFER_ELEMENT_COSET) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  ABBREV_TAC `t = group_inv (special_linear_group integer_ring)
                    (@y:int^2^2. y IN X)` THEN
  SUBGOAL_THEN `t IN cohcarrier_gamma_h L H'` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `t IN congruence_subgroup_0 L /\
                ring_of_int (integer_mod_ring L) ((t:int^2^2)$2$2) IN H'`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `t IN cohcarrier_gamma_h L H'` THEN
    REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `V:B group`;
    `e:R->B->B`; `ring_of_int (integer_mod_ring L) ((t:int^2^2)$2$2)`;
        `t:int^2^2`;
    `f:int^2^2->B`] COHCARRIER_DIAMOND_EQ_RAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
    `V:B group`; `e:R->B->B`;
    `right_coset (subgroup_generated (unit_group(integer_mod_ring L)) H') H
       (ring_of_int (integer_mod_ring L) ((t:int^2^2)$2$2))`;
    `ring_of_int (integer_mod_ring L) ((t:int^2^2)$2$2)`; `f:int^2^2->B`]
    QH_COHCARRIER_DIAMOND_COSET) THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `X:int^2^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let QH_COHCARRIER_DELTA_NORM_I_DEG_J_DEG = prove
 (`!(r:R ring) L (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B) f.
        ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        H' subgroup_of unit_group(integer_mod_ring L) /\
        cohcarrier_level_le L L H' H 1 /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 L H (V,e)))
        ==> group_module_norm
             (quotient_group
               (subgroup_generated (unit_group(integer_mod_ring L)) H') H)
             (cohcarrier_h1 L H (V,e))
             (\C. cohcarrier_diamond L H (CHOICE C)) f =
            cohcarrier_i_deg L H 1 (cohcarrier_j_deg L H' L H 1 (V,e) f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_module_norm] THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
      `V:B group`; `e:R->B->B`; `f:int^2^2->B`] th) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC)
   [QH_COHCARRIER_I_DEG_J_DEG_COSET_SUM; QH_COHCARRIER_COSET_SUM_DELTA] THEN
  REWRITE_TAC[]);;

let QH_COHCARRIER_I_DEG_ONE_INJECTIVE_TORSION = prove
 (`!(r:R ring) L (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B) y.
        ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        H' subgroup_of unit_group(integer_mod_ring L) /\
        cohcarrier_level_le L L H' H 1 /\ module r (V,e) /\
        ring_char r = 0 /\ module_torsion r (V,e) = {group_id V} /\
        y IN group_carrier(FST(cohcarrier_h1 L H' (V,e))) /\
        cohcarrier_i_deg L H 1 y = group_id(FST(cohcarrier_h1 L H (V,e)))
        ==> y = group_id(FST(cohcarrier_h1 L H' (V,e)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `L:num`; `H':int->bool`; `H:int->bool`; `1:num`]
    COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX) THEN
  ASM_REWRITE_TAC[ARITH_EQ; COHCARRIER_CONJ_LOWER_1; IMAGE_I] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_j_deg L H' L H 1 (V:B group,e:R->B->B)
     (group_id(FST(cohcarrier_h1 L H (V,e)))) =
    group_id(FST(cohcarrier_h1 L H' (V,e)))`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:R ring`; `FST(cohcarrier_h1 L H (V:B group,e:R->B->B))`;
      `SND(cohcarrier_h1 L H (V:B group,e:R->B->B))`;
      `FST(cohcarrier_h1 L H' (V:B group,e:R->B->B))`;
      `SND(cohcarrier_h1 L H' (V:B group,e:R->B->B))`;
      `cohcarrier_j_deg L H' L H 1 (V:B group,e:R->B->B)`]
     MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC COHCARRIER_J_DEG_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      SIMP_TAC[group_homomorphism]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `H':int->bool`; `L:num`; `H:int->bool`;
    `1:num`; `V:B group`; `e:R->B->B`; `y:int^2^2->B`]
    COHCARRIER_J_DEG_I_DEG_SELF) THEN
  ASM_REWRITE_TAC[ARITH_EQ; COHCARRIER_CONJ_LOWER_1; IMAGE_I] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `H':int->bool`; `V:B group`;
    `e:R->B->B`] COHCARRIER_H1_TORSION) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_SING] THEN
  DISCH_THEN(MP_TAC o SPEC `y:int^2^2->B`) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    let t = rand(rator(lhs(concl th))) in
    if fst(dest_const(rator(rator t))) = "ring_of_num" then EXISTS_TAC t
    else failwith "no") THEN
  REWRITE_TAC[RING_OF_NUM] THEN
  ASM_SIMP_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; CARD_EQ_0] THEN
  REWRITE_TAC[SIMPLE_IMAGE; IMAGE_EQ_EMPTY] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  EXISTS_TAC `group_id(special_linear_group integer_ring):int^2^2` THEN
  MP_TAC(SPECL [`L:num`; `H':int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
  ASM_SIMP_TAC[subgroup_of]);;

let QH_COHCARRIER_DELTA_INVARIANT_RAW = prove
 (`!(r:R ring) L (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B)
    (w:int^2^2->B).
        ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        H' subgroup_of unit_group(integer_mod_ring L) /\
        cohcarrier_level_le L L H' H 1 /\ module r (V,e) /\
        w IN group_carrier(FST(cohcarrier_h1 L H (V,e))) /\
        (!C. C IN group_carrier(quotient_group
                (subgroup_generated (unit_group(integer_mod_ring L)) H') H)
             ==> cohcarrier_diamond L H (CHOICE C) w = w)
        ==> !s. s IN cohcarrier_gamma_h L H'
                ==> cohcarrier_diamond_raw L H s w = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:int^2^2` THEN
  REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `H':int->bool`]
    QH_COHCARRIER_DELTA_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `V:B group`;
    `e:R->B->B`; `ring_of_int (integer_mod_ring L) ((s:int^2^2)$2$2)`;
    `s:int^2^2`; `w:int^2^2->B`] COHCARRIER_DIAMOND_EQ_RAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC `d = ring_of_int (integer_mod_ring L) ((s:int^2^2)$2$2)` THEN
  SUBGOAL_THEN
   `right_coset (subgroup_generated (unit_group(integer_mod_ring L)) H') H d
    IN group_carrier(quotient_group
         (subgroup_generated (unit_group(integer_mod_ring L)) H') H) /\
    d IN right_coset (subgroup_generated (unit_group(integer_mod_ring L)) H')
           H d`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   IN_ELIM_THM] THEN
      EXISTS_TAC `d:int` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING;
                      SUBGROUP_GENERATED] THEN
      MAP_EVERY EXISTS_TAC
       [`group_id(unit_group(integer_mod_ring L))`; `d:int`] THEN
      ASM_SMT_TAC[GROUP_MUL_LID; subgroup_of; SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `H':int->bool`;
    `V:B group`; `e:R->B->B`;
    `right_coset (subgroup_generated (unit_group(integer_mod_ring L)) H')
       H d`; `d:int`; `w:int^2^2->B`] QH_COHCARRIER_DIAMOND_COSET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let QH_MODULE_TORSION_FREE_POW_EQ_ID = prove
 (`!(r:R ring) (V:B group) (e:R->B->B) k a.
        module r (V,e) /\ ring_char r = 0 /\
        module_torsion r (V,e) = {group_id V} /\ ~(k = 0) /\
        a IN group_carrier V /\ group_pow V a k = group_id V
        ==> a = group_id V`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:B) IN module_torsion r (V,e:R->B->B)` MP_TAC THENL
   [REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_of_num (r:R ring) k` THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    ASM_MESON_TAC[MODULE_OF_NUM_SMUL];
    ASM_REWRITE_TAC[IN_SING]]);;

let QH_RING_MODULE_TORSION_FREE = prove
 (`!rr:A ring.
        integral_domain rr
        ==> module_torsion rr (ring_module rr) =
            {group_id(FST(ring_module rr))}`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ring_module; module_torsion; RING_ADDITIVE_GROUP; FST;
              EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    ASM_MESON_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_0] THEN
    EXISTS_TAC `ring_1 (rr:A ring)` THEN
    ASM_MESON_TAC[RING_1; RING_MUL_RZERO; RING_0; integral_domain]]);;

let QH_RESIDUE_MAP_UNIFORMIZER_FINITE = prove
 (`!(O:A ring) (kf:K ring) (pl:A->K) (p:num).
        DVR O /\ residue_map (O,kf) pl /\ FINITE(ring_carrier kf) /\
        ring_char kf = p
        ==> ?w. w IN ring_carrier O /\
                maximal_ideal O (ideal_generated O {w}) /\
                FINITE(ring_carrier(quotient_ring O (ideal_generated O {w})))
                    /\
                ring_char(quotient_ring O (ideal_generated O {w})) = p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[residue_map] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?q:A. q IN ring_carrier O /\ maximal_ideal O (ideal_generated O {q})`
  MP_TAC THENL
   [UNDISCH_TAC `DVR(O:A ring)` THEN
    REWRITE_TAC[DVR; PID; local_ring; EXISTS_UNIQUE_THM] THEN
    REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[principal_ideal; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ideal_generated O {w:A} = ring_kernel (O,kf) (pl:A->K)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS; DVR];
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIRST_RING_EPIMORPHISM_THEOREM) THEN
    ASM_SMT_TAC[ISOMORPHIC_RING_FINITENESS; ISOMORPHIC_RING_CHAR]]);;

let QH_COHCARRIER_LEVEL_LE_REFL = prove
 (`!L (H:int->bool).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L)
        ==> cohcarrier_level_le L L H H 1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_level_le; DIVIDES_1; DIVIDES_REFL] THEN
  X_GEN_TAC `u:int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:int) rem &L = u` (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
  SUBGOAL_THEN
   `(u:int) IN group_carrier(unit_group(integer_mod_ring L))`
  MP_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET];
    SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; ring_unit]]);;
