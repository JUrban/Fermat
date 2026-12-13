(* ========================================================================= *)
(* Regular sequences on modules, depth, and regular local rings.             *)
(*                                                                           *)
(* module_regular_mod r M n a says a is regular on M/n: a x IN n implies     *)
(* x IN n. Sequences are lists. module_weakly_regular_from r M n l says each *)
(* element of l is regular on M modulo n plus the multiples of the earlier   *)
(* elements, with module_seq_span M n l the final submodule n + (l)M. So     *)
(* module_weakly_regular r M l (from n = {0}) says that l is weakly regular  *)
(* on M, and module_regular_sequence r M l adds M <> (l)M (Matsumura's       *)
(* M-sequence). Working modulo a submodule keeps every module and ring at    *)
(* its own type.                                                             *)
(* ========================================================================= *)

needs "Algebra/primes.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/permuted.ml";;

(* ------------------------------------------------------------------------- *)
(* M-regular sequences. In the Noetherian case, for M finitely generated     *)
(* and elements in the Jacobson radical, regularity is invariant under       *)
(* permutation (Matsumura 16.3 and its corollary, condition (alpha)). It is  *)
(* enough to swap two neighbours (MODULE_REGULAR_MOD_SWAP, by Nakayama       *)
(* (MODULE_NAKAYAMA_JACOBSON, primes.ml) on the submodule {x | b x IN n});   *)
(* permutations of lists are PERMUTED (Permutation/permuted.ml). A nonempty  *)
(* list is l0 @ [x] (LIST_SNOC_EXISTS, lists.ml) and a list has finitely     *)
(* many proper prefixes (FINITE_PROPER_PREFIXES, sets.ml).                   *)
(* ------------------------------------------------------------------------- *)

let module_regular_mod = new_definition
 `module_regular_mod r (M:B group#(A->B->B)) n a <=>
        a IN ring_carrier r /\
        !x. x IN group_carrier(FST M) /\ SND M a x IN n ==> x IN n`;;

let module_weakly_regular_from = define
 `(module_weakly_regular_from r (M:B group#(A->B->B)) n [] = T) /\
  (module_weakly_regular_from r M n (CONS a l) <=>
        module_regular_mod r M n a /\
        module_weakly_regular_from r M
         (group_setmul (FST M) n (IMAGE (SND M a) (group_carrier(FST M))))
         l)`;;

let module_seq_span = define
 `(module_seq_span (M:B group#(A->B->B)) n [] = n) /\
  (module_seq_span M n (CONS a l) =
        module_seq_span M
         (group_setmul (FST M) n (IMAGE (SND M a) (group_carrier(FST M))))
         l)`;;

let module_weakly_regular = new_definition
 `module_weakly_regular r (M:B group#(A->B->B)) l <=>
        module_weakly_regular_from r M {group_id(FST M)} l`;;

let module_regular_sequence = new_definition
 `module_regular_sequence r (M:B group#(A->B->B)) l <=>
        module_weakly_regular r M l /\
        ~(module_seq_span M {group_id(FST M)} l = group_carrier(FST M))`;;

let MODULE_REGULAR_MOD_SWAP = prove
 (`!r G (e:A->B->B) n a b.
        noetherian_ring r /\ module r (G,e) /\
        finitely_generated_module r (G,e) /\ submodule r (G,e) n /\
        a IN jacobson_radical r /\
        module_regular_mod r (G,e) n a /\
        module_regular_mod r (G,e)
          (group_setmul G n (IMAGE (e a) (group_carrier G))) b
        ==> module_regular_mod r (G,e) n b /\
            module_regular_mod r (G,e)
              (group_setmul G n (IMAGE (e b) (group_carrier G))) a`,
  REWRITE_TAC[module_regular_mod; FST; SND; IN_SETMUL_IMAGE_SMUL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `(n:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN n ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c x. c IN ring_carrier r /\ x IN n ==> (e:A->B->B) c x IN n`
  ASSUME_TAC THENL [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y:B. x IN n /\ y IN n ==> group_mul G x y IN n) /\
    (!x:B. x IN n ==> group_inv G x IN n)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[JACOBSON_RADICAL_SUBSET; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                   `{x | x IN group_carrier G /\ (e:A->B->B) b x IN n}`;
                   `n:B->bool`; `a:A`] MODULE_NAKAYAMA_JACOBSON) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBMODULE_SMUL_PREIMAGE] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
          `{x | x IN group_carrier G /\ (e:A->B->B) b x IN n}`]
          FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED) THEN
        ASM_SIMP_TAC[SUBMODULE_SMUL_PREIMAGE] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC FINITELY_GENERATED_MODULE_SUBMODULE THEN
        ASM_SIMP_TAC[SUBMODULE_SMUL_PREIMAGE];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        X_GEN_TAC `x:B` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `?y z. y IN n /\ z IN group_carrier G /\
                x = group_mul G y ((e:A->B->B) a z)`
        (X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THENL
         [MATCH_MP_TAC(ASSUME
           `!x:B. x IN group_carrier G /\
                  (?y z. y IN n /\ z IN group_carrier G /\
                         (e:A->B->B) b x = group_mul G y (e a z))
                  ==> (?y z. y IN n /\ z IN group_carrier G /\
                             x = group_mul G y (e a z))`) THEN
          ASM_REWRITE_TAC[] THEN
          MAP_EVERY EXISTS_TAC [`(e:A->B->B) b x`; `group_id G:B`] THEN
          ASM_REWRITE_TAC[GROUP_ID] THEN MODULE_ASM_SIMP_TAC[GROUP_MUL_RID];
          ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`y:B`; `z:B`] THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        MATCH_MP_TAC(ASSUME
         `!x:B. x IN group_carrier G /\ (e:A->B->B) a x IN n ==> x IN n`) THEN
        CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(e:A->B->B) a (e b z) =
          group_mul G (group_inv G (e b y)) (e b x)`
        SUBST1_TAC THENL
         [ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[] THEN
          SUBGOAL_THEN `(e:A->B->B) b (e a z) = e a (e b z)` SUBST1_TAC
          THENL [MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM
                  (ASSUME `module r (G:B group,(e:A->B->B))`)) THEN
                 ASM_REWRITE_TAC[];
                 ALL_TAC] THEN
          W(fun (asl,w) -> let th = GROUP_RULE w in
            MATCH_ACCEPT_TAC th ORELSE
            (MATCH_MP_TAC th THEN MODULE_ASM_SIMP_TAC[]));
          ASM_SIMP_TAC[]]];
      DISCH_THEN(MP_TAC o MATCH_MP
       (SET_RULE `(n:B->bool) = k ==> k SUBSET n`)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `?y' w'. y' IN n /\ w' IN group_carrier G /\
              w = group_mul G y' ((e:A->B->B) a w')`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(ASSUME
       `!x:B. x IN group_carrier G /\
              (?y z. y IN n /\ z IN group_carrier G /\
                     (e:A->B->B) b x = group_mul G y (e a z))
              ==> (?y z. y IN n /\ z IN group_carrier G /\
                         x = group_mul G y (e a z))`) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`group_inv G y:B`; `x:B`] THEN
      ASM_SIMP_TAC[] THEN
      W(fun (asl,w) -> let th = GROUP_RULE w in
        MATCH_ACCEPT_TAC th ORELSE
        (MATCH_MP_TAC th THEN MODULE_ASM_SIMP_TAC[]));
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`group_mul G x (group_inv G ((e:A->B->B) b w'))`; `w':B`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC;
      W(fun (asl,w) -> let th = GROUP_RULE w in
        MATCH_ACCEPT_TAC th ORELSE
        (MATCH_MP_TAC th THEN MODULE_ASM_SIMP_TAC[]))] THEN
    MATCH_MP_TAC(ASSUME
     `!x:B. x IN group_carrier G /\ (e:A->B->B) a x IN n ==> x IN n`) THEN
    CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:A->B->B) a (group_mul G x (group_inv G (e b w'))) =
      group_mul G y (e b y')`
    SUBST1_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    SUBGOAL_THEN `(e:A->B->B) a (e b w') = e b (e a w')` ASSUME_TAC
    THENL [MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM
            (ASSUME `module r (G:B group,(e:A->B->B))`)) THEN
           ASM_REWRITE_TAC[];
           ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_MUL
                  (ASSUME `module r (G:B group,(e:A->B->B))`);
                 MATCH_MP MODULE_SMUL_INV
                  (ASSUME `module r (G:B group,(e:A->B->B))`);
                 MATCH_MP MODULE_SMUL
                  (ASSUME `module r (G:B group,(e:A->B->B))`);
                 GROUP_INV; GROUP_MUL] THEN
    W(fun (asl,w) -> let th = GROUP_RULE w in
      MATCH_ACCEPT_TAC th ORELSE
      (MATCH_MP_TAC th THEN MODULE_ASM_SIMP_TAC[]))]);;

let MODULE_SEQ_SPAN_APPEND = prove
 (`!(M:B group#(A->B->B)) n l l'.
        module_seq_span M n (APPEND l l') =
        module_seq_span M (module_seq_span M n l) l'`,
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; module_seq_span]);;

let MODULE_WEAKLY_REGULAR_FROM_APPEND = prove
 (`!r (M:B group#(A->B->B)) n l l'.
        module_weakly_regular_from r M n (APPEND l l') <=>
        module_weakly_regular_from r M n l /\
        module_weakly_regular_from r M (module_seq_span M n l) l'`,
  REPEAT GEN_TAC THEN SPEC_TAC(`n:B->bool`,`n:B->bool`) THEN
  SPEC_TAC(`l:A list`,`l:A list`) THEN
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; module_seq_span; module_weakly_regular_from] THEN
  REWRITE_TAC[CONJ_ASSOC]);;

let SUBMODULE_MODULE_SEQ_SPAN = prove
 (`!r (M:B group#(A->B->B)) n l.
        module r M /\ submodule r M n /\ ALL (\a. a IN ring_carrier r) l
        ==> submodule r M (module_seq_span M n l)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[module_seq_span; ALL; FST; SND] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SUBMODULE_SETMUL_IMAGE_SMUL]);;

let SETMUL_IMAGE_SMUL_SUBSET = prove
 (`!r G (e:A->B->B) n a.
        module r (G,e) /\ n SUBSET group_carrier G /\ a IN ring_carrier r
        ==> IMAGE (e a) (group_carrier G) SUBSET group_carrier G /\
            group_setmul G n (IMAGE (e a) (group_carrier G)) SUBSET
            group_carrier G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE ((e:A->B->B) a) (group_carrier G) SUBSET
                group_carrier G` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MODULE_ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_setmul; SUBSET; FORALL_IN_GSPEC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN ASM SET_TAC[]]);;

let MODULE_SEQ_SPAN_PERM = prove
 (`!r G (e:A->B->B) l l'.
        module r (G,e) /\ l PERMUTED l' /\ ALL (\a. a IN ring_carrier r) l
        ==> !n. n SUBSET group_carrier G
                ==> module_seq_span (G,e) n l = module_seq_span (G,e) n l'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`l':A list`,`l':A list`) THEN SPEC_TAC(`l:A list`,`l:A list`) THEN
  SUBGOAL_THEN
   `!l l'. l PERMUTED l'
           ==> ALL (\a:A. a IN ring_carrier r) l
               ==> ALL (\a. a IN ring_carrier r) l' /\
                   !n. n SUBSET group_carrier G
                       ==> module_seq_span (G,(e:A->B->B)) n l =
                           module_seq_span (G,e) n l'`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC PERMUTED_INDUCT THEN
  REWRITE_TAC[module_seq_span; ALL; FST; SND] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`h:A`; `l:A list`; `l':A list`] THEN
    DISCH_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[SETMUL_IMAGE_SMUL_SUBSET];
    MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `l:A list`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:B->bool` THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC GROUP_SETMUL_SWAP THEN
    ASM_MESON_TAC[SETMUL_IMAGE_SMUL_SUBSET; MODULE_IMP_ABELIAN_GROUP]]);;

let MODULE_WEAKLY_REGULAR_FROM_PERM = prove
 (`!r G (e:A->B->B) l l'.
        noetherian_ring r /\ module r (G,e) /\
        finitely_generated_module r (G,e) /\
        l PERMUTED l' /\ ALL (\a. a IN jacobson_radical r) l
        ==> !n. submodule r (G,e) n /\
                module_weakly_regular_from r (G,e) n l
                ==> module_weakly_regular_from r (G,e) n l'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`l':A list`,`l':A list`) THEN SPEC_TAC(`l:A list`,`l:A list`) THEN
  SUBGOAL_THEN
   `!l l'. l PERMUTED l'
           ==> ALL (\a:A. a IN jacobson_radical r) l
               ==> ALL (\a. a IN jacobson_radical r) l' /\
                   !n. submodule r (G,e) n /\
                       module_weakly_regular_from r (G,(e:A->B->B)) n l
                       ==> module_weakly_regular_from r (G,e) n l'`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC PERMUTED_INDUCT THEN
  REWRITE_TAC[module_weakly_regular_from; ALL; FST; SND] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`h:A`; `l:A list`; `l':A list`] THEN
    DISCH_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBMODULE_SETMUL_IMAGE_SMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[JACOBSON_RADICAL_SUBSET; SUBSET];
    MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `l:A list`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`;
                   `x:A`; `y:A`] MODULE_REGULAR_MOD_SWAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_setmul G (group_setmul G n (IMAGE ((e:A->B->B) y)
                                              (group_carrier G)))
                     (IMAGE (e x) (group_carrier G)) =
      group_setmul G (group_setmul G n (IMAGE (e x) (group_carrier G)))
                     (IMAGE (e y) (group_carrier G))`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC GROUP_SETMUL_SWAP THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier r /\ (y:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[JACOBSON_RADICAL_SUBSET; SUBSET]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET o check (fun th ->
      name_of(fst(strip_comb(concl th))) = "submodule")) THEN
    ASM_SMT_TAC[SETMUL_IMAGE_SMUL_SUBSET; MODULE_IMP_ABELIAN_GROUP]]);;

let MODULE_REGULAR_SEQUENCE_PERM = prove
 (`!r (M:B group#(A->B->B)) l l'.
        noetherian_ring r /\ module r M /\ finitely_generated_module r M /\
        ALL (\a. a IN jacobson_radical r) l /\ l PERMUTED l'
        ==> (module_weakly_regular r M l ==> module_weakly_regular r M l') /\
            (module_regular_sequence r M l ==>
             module_regular_sequence r M l')`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `l:A list`; `l':A list`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[module_regular_sequence; module_weakly_regular; FST] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `l:A list`;
                 `l':A list`] MODULE_WEAKLY_REGULAR_FROM_PERM) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `l:A list`;
                 `l':A list`] MODULE_SEQ_SPAN_PERM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `ALL (\a:A. a IN jacobson_radical r) l` THEN
    MATCH_MP_TAC MONO_ALL THEN
    MESON_TAC[JACOBSON_RADICAL_SUBSET; SUBSET];
    DISCH_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `{group_id G:B}`) THEN
  ASM_SIMP_TAC[SUBMODULE_TRIVIAL; SING_SUBSET; GROUP_ID]);;

(* ------------------------------------------------------------------------- *)
(* Regular elements and associated primes. If a is regular on M/n, then      *)
(* a x = a y modulo n gives x = y modulo n (REGULAR_MOD_COSET_CANCEL). For r *)
(* Noetherian and M finitely generated, a is regular on M/n iff it lies in   *)
(* no associated prime of M/n (MODULE_REGULAR_MOD_ASSOCIATED_PRIMES), so in  *)
(* no minimal prime over Ann(M/n) (MODULE_REGULAR_MOD_MINIMAL_PRIME); an     *)
(* ideal j consists of zero divisors on M/n iff j z SUBSET n for some z      *)
(* outside n (MODULE_IDEAL_ZERO_DIVISORS_MOD); and an ideal with an element  *)
(* regular modulo each of finitely many submodules has one regular modulo    *)
(* all of them (MODULE_REGULAR_MOD_AVOIDANCE). If x IN m is regular modulo   *)
(* n, each p IN Ass(M/n) lies in some q IN Ass(M/(n + xM)) containing x      *)
(* (ASSOCIATED_PRIMES_QUOTIENT_REGULAR, Matsumura 17.2 in relative form, by  *)
(* Nakayama on the colon {w | p w SUBSET n}).                                *)
(* ------------------------------------------------------------------------- *)

let MODULE_REGULAR_MOD_MINIMAL_PRIME = prove
 (`!r (M:B group#(A->B->B)) n a q.
        noetherian_ring r /\ module r M /\ finitely_generated_module r M /\
        submodule r M n /\ module_regular_mod r M n a /\
        minimal_prime_over r (module_annihilator r (quotient_module M n)) q
        ==> ~(a IN q)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `a:A`; `q:A->bool`] THEN
  REWRITE_TAC[module_regular_mod; FST; SND] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G /\ n subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_module (G,(e:A->B->B)) n`;
                 `q:A->bool`] MINIMAL_PRIME_OVER_ANNIHILATOR_ASSOCIATED) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; FINITELY_GENERATED_QUOTIENT_MODULE] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN UNIONS(associated_primes r (quotient_module (G,(e:A->B->B)) n))`
  MP_TAC THENL
   [REWRITE_TAC[IN_UNIONS] THEN EXISTS_TAC `q:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[UNIONS_ASSOCIATED_PRIMES; MODULE_QUOTIENT_MODULE] THEN
  REWRITE_TAC[quotient_module; FST; SND] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `z:B->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) MP_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    lhs(concl th) = `z:B->bool`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `y:B`] RIGHT_COSET_EQ_SUBGROUP) THEN
  MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `(e:A->B->B) a y`]
    RIGHT_COSET_EQ_SUBGROUP) THEN
  MODULE_ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `~((y:B) IN n)` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let REGULAR_MOD_COSET_CANCEL = prove
 (`!r G (e:A->B->B) n a x y.
        module r (G,e) /\ submodule r (G,e) n /\
        module_regular_mod r (G,e) n a /\
        x IN group_carrier G /\ y IN group_carrier G /\
        right_coset G n (e a x) = right_coset G n (e a y)
        ==> right_coset G n x = right_coset G n y`,
  REWRITE_TAC[module_regular_mod; FST; SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  UNDISCH_TAC
   `right_coset G n ((e:A->B->B) a x) = right_coset G n (e a y)` THEN
  MODULE_ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MODULE_ASM_SIMP_TAC[GROUP_DIV]);;

let MODULE_REGULAR_MOD_ASSOCIATED_PRIMES = prove
 (`!r G (e:A->B->B) n a.
        noetherian_ring r /\ module r (G,e) /\
        finitely_generated_module r (G,e) /\ submodule r (G,e) n /\
        a IN ring_carrier r
        ==> (module_regular_mod r (G,e) n a <=>
             !p. p IN associated_primes r (quotient_module (G,e) n)
                 ==> ~(a IN p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_module (G,(e:A->B->B)) n`]
    UNIONS_ASSOCIATED_PRIMES) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\s:A->bool. (a:A) IN s`) THEN
  REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `a:A`]
    QUOTIENT_MODULE_ZERO_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[module_regular_mod; FST; SND] THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

let MODULE_IDEAL_ZERO_DIVISORS_MOD = prove
 (`!r G (e:A->B->B) n j.
        noetherian_ring r /\ module r (G,e) /\
        finitely_generated_module r (G,e) /\ submodule r (G,e) n /\
        ring_ideal r j
        ==> ((!a. a IN j ==> ~module_regular_mod r (G,e) n a) <=>
             ?z. z IN group_carrier G /\ ~(z IN n) /\
                 !a. a IN j ==> e a z IN n)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[module_regular_mod; FST; SND] THEN
    DISCH_THEN(MP_TAC o SPEC `z:B` o CONJUNCT2) THEN ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_module (G,(e:A->B->B)) n`; `j:A->bool`]
    ZERO_DIVISOR_IDEAL_ANNIHILATES) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; FINITELY_GENERATED_QUOTIENT_MODULE] THEN
  SUBGOAL_THEN `!a:A. a IN j ==> a IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `a:A`]
      QUOTIENT_MODULE_ZERO_DIVISOR) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC
     `!a:A. a IN j ==> ~module_regular_mod r (G,(e:A->B->B)) n a` THEN
    DISCH_THEN(MP_TAC o SPEC `a:A`) THEN
    ASM_SIMP_TAC[module_regular_mod; FST; SND] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G /\ n subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[quotient_module; FST; SND] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; EXISTS_IN_GSPEC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(right_coset G n (z:B) = n)` THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN DISCH_TAC THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MODULE_ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]);;

let MODULE_REGULAR_MOD_AVOIDANCE = prove
 (`!r G (e:A->B->B) j s.
        noetherian_ring r /\ module r (G,e) /\
        finitely_generated_module r (G,e) /\ ring_ideal r j /\ FINITE s /\
        (!n. n IN s
             ==> submodule r (G,e) n /\
                 ?a. a IN j /\ module_regular_mod r (G,e) n a)
        ==> ?z. z IN j /\ !n. n IN s ==> module_regular_mod r (G,e) n z`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `ps = UNIONS {associated_primes r (quotient_module (G,(e:A->B->B)) n) |
                n IN s}` THEN
  SUBGOAL_THEN `FINITE(ps:(A->bool)->bool) /\ !p. p IN ps ==> prime_ideal r p`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN
    REWRITE_TAC[FINITE_UNIONS; FORALL_IN_UNIONS; FORALL_IN_GSPEC] THEN
    ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE; FINITE_ASSOCIATED_PRIMES;
                 MODULE_QUOTIENT_MODULE;
                 FINITELY_GENERATED_QUOTIENT_MODULE] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    SIMP_TAC[IN_ASSOCIATED_PRIMES];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((j:A->bool) SUBSET UNIONS ps)` MP_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `ps:(A->bool)->bool`]
      PRIME_AVOIDANCE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `(p:A->bool) IN ps` THEN EXPAND_TAC "ps" THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:B->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `a:A`]
      MODULE_REGULAR_MOD_ASSOCIATED_PRIMES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `p:A->bool` o REWRITE_RULE[ASSUME
     `module_regular_mod r (G,(e:A->B->B)) n a`]) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `z:A`]
      MODULE_REGULAR_MOD_ASSOCIATED_PRIMES) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; DISCH_THEN SUBST1_TAC] THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC `~((z:A) IN UNIONS ps)` THEN EXPAND_TAC "ps" THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC] THEN ASM_MESON_TAC[]]);;

let ASSOCIATED_PRIMES_QUOTIENT_REGULAR = prove
 (`!r m G (e:A->B->B) n x p.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        submodule r (G,e) n /\ x IN m /\ module_regular_mod r (G,e) n x /\
        p IN associated_primes r (quotient_module (G,e) n)
        ==> ?q. q IN associated_primes r
                  (quotient_module (G,e)
                    (group_setmul G n (IMAGE (e x) (group_carrier G)))) /\
                p SUBSET q /\ x IN q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `module_regular_mod r (G,(e:A->B->B)) n x` THEN
    SIMP_TAC[module_regular_mod];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [submodule]) THEN
  UNDISCH_TAC
   `p IN associated_primes r (quotient_module (G,(e:A->B->B)) n)` THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `n:B->bool`]
    ASSOCIATED_PRIMES_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  SUBGOAL_THEN `(p:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IDEAL_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`;
                 `p:A->bool`] SUBMODULE_IDEAL_COLON) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `k = {w | w IN group_carrier G /\
            !a:A. a IN p ==> (e:A->B->B) a w IN n}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(z:B) IN k` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `{a | a IN ring_carrier r /\ (e:A->B->B) a z IN n} = p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((z:B) IN n)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `prime_ideal r (p:A->bool)` THEN
    UNDISCH_TAC `{a | a IN ring_carrier r /\ (e:A->B->B) a z IN n} = p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `{a | a IN ring_carrier r /\ (e:A->B->B) a z IN n} = ring_carrier r`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `a:A` THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[prime_ideal; proper_ideal; PSUBSET_IRREFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!w:B. w IN k
            ==> ?y u. y IN n /\ u IN k /\
                      w = group_mul G y ((e:A->B->B) x u))`
  MP_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `k:B->bool`;
                   `n:B->bool`; `x:A`] MODULE_NAKAYAMA_JACOBSON) THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] LOCAL_RING_JACOBSON_RADICAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `k:B->bool`]
      FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `k:B->bool`]
      FINITELY_GENERATED_MODULE_SUBMODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> UNDISCH_TAC `~((z:B) IN n)` THEN
      REWRITE_TAC[th] THEN ASM_REWRITE_TAC[]);
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC
   `n' = group_setmul G n (IMAGE ((e:A->B->B) x) (group_carrier G))` THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) n'` ASSUME_TAC THENL
   [EXPAND_TAC "n'" THEN MATCH_MP_TAC SUBMODULE_SETMUL_IMAGE_SMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n':B->bool) subgroup_of G /\ n' normal_subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `n':B->bool`]
      ABELIAN_GROUP_NORMAL_SUBGROUP) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
      MODULE_IMP_ABELIAN_GROUP) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n':B->bool`]
      SUBMODULE_IMP_SUBGROUP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:B) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(w:B) IN k` THEN EXPAND_TAC "k" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((w:B) IN n')` ASSUME_TAC THENL
   [EXPAND_TAC "n'" THEN REWRITE_TAC[IN_SETMUL_IMAGE_SMUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC)) THEN
    UNDISCH_TAC
     `~(?y u. y IN n /\ u IN k /\ w = group_mul G y ((e:A->B->B) x u))` THEN
    REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`y:B`; `v:B`] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "k" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(y:B) IN group_carrier G /\ (e:A->B->B) a y IN n /\
      e a y IN group_carrier G /\ e x v IN group_carrier G /\
      e a v IN group_carrier G /\ e a (e x v) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) a (group_mul G y (e x v)) IN n` MP_TAC THENL
     [UNDISCH_TAC `(w:B) = group_mul G y ((e:A->B->B) x v)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `(w:B) IN k` THEN EXPAND_TAC "k" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    DISCH_TAC THEN
    UNDISCH_TAC `module_regular_mod r (G,(e:A->B->B)) n x` THEN
    REWRITE_TAC[module_regular_mod; FST; SND] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
      MODULE_SMUL_SMUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:A`; `a:A`; `v:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `(e:A->B->B) a (e x v) =
      group_mul G (group_inv G (e a y)) (group_mul G (e a y) (e a (e x v)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[IN_SUBGROUP_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:B->bool) SUBSET n'` ASSUME_TAC THENL
   [EXPAND_TAC "n'" THEN REWRITE_TAC[SUBSET; IN_SETMUL_IMAGE_SMUL] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`y:B`; `group_id G:B`] THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN MODULE_ASM_SIMP_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset G n' (w:B) IN
    group_carrier(FST(quotient_module (G,(e:A->B->B)) n')) /\
    ~(right_coset G n' w = group_id(FST(quotient_module (G,e) n')))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[quotient_module; FST] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; RIGHT_COSET_EQ_SUBGROUP] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_module (G,(e:A->B->B)) n'`;
                 `right_coset G n' (w:B)`] ASSOCIATED_PRIME_EXISTS) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:A->bool` THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `n':B->bool`; `w:B`]
    ELEMENT_ANNIHILATOR_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM])) THEN
  ASM_REWRITE_TAC[SUBSET] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ASSUME `(n:B->bool) SUBSET n'`) THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(w:B) IN k` THEN EXPAND_TAC "k" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "n'" THEN REWRITE_TAC[IN_SETMUL_IMAGE_SMUL] THEN
    MAP_EVERY EXISTS_TAC [`group_id G:B`; `w:B`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN MODULE_ASM_SIMP_TAC[GROUP_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* Sequences and ideals, and lifting bases. module_seq_span M (jM) l is      *)
(* (j + (l))M (MODULE_SEQ_SPAN_IDEAL_PRODUCT). module_basis_mod r M j s says *)
(* that s gives a basis of M/jM over r/j: s spans M modulo jM, and a         *)
(* combination of s lies in jM only if all its coefficients lie in j.        *)
(* MODULE_BASIS_MOD_LIFT lifts this from j + (a) to j when a is in the       *)
(* Jacobson radical and regular on M/jM (r Noetherian, M finitely            *)
(* generated). With j = 0 it is the freeness-lifting lemma                   *)
(* MODULE_BASIS_LIFT, and along a weakly regular sequence it is              *)
(* MODULE_BASIS_MOD_LIFT_SEQUENCE. Over a local ring, for M finitely         *)
(* generated and n a proper submodule, n + aM and n + (l)M are proper for a  *)
(* and l in m, by Nakayama (MODULE_SETMUL_IMAGE_SMUL_PROPER,                 *)
(* MODULE_SEQ_SPAN_PROPER).                                                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_SEQ_SPAN_IDEAL_PRODUCT = prove
 (`!r G (e:A->B->B) j l.
        module r (G,e) /\ ring_ideal r j /\ ALL (\a. a IN ring_carrier r) l
        ==> module_seq_span (G,e)
              (module_ideal_product r (G,e) j (group_carrier G)) l =
            module_ideal_product r (G,e)
              (ideal_generated r (j UNION set_of_list l)) (group_carrier G)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[module_seq_span; ALL; set_of_list; UNION_EMPTY; FST; SND] THENL
   [SIMP_TAC[IDEAL_GENERATED_RING_IDEAL];
    X_GEN_TAC `j:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM MODULE_IDEAL_PRODUCT_INSERT] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ideal_generated r ((h:A) INSERT j)`) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `ideal_generated r (((h:A) INSERT j) UNION set_of_list t)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IDEAL_GENERATED_UNION; IDEAL_GENERATED_BY_IDEAL_GENERATED];
      AP_TERM_TAC THEN SET_TAC[]]]);;

let MODULE_SEQ_SPAN_TRIVIAL = prove
 (`!r (M:B group#(A->B->B)) l.
        module r M /\ ALL (\a. a IN ring_carrier r) l
        ==> module_seq_span M {group_id(FST M)} l =
            module_ideal_product r M (ideal_generated r (set_of_list l))
                                 (group_carrier(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `l:A list`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `{ring_0 r:A}`;
                 `l:A list`] MODULE_SEQ_SPAN_IDEAL_PRODUCT) THEN
  ASM_SIMP_TAC[MODULE_IDEAL_PRODUCT_ZERO; SUBSET_REFL; RING_IDEAL_0] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[SET_RULE `{a:A} UNION s = a INSERT s`] THEN
  REWRITE_TAC[IDEAL_GENERATED_INSERT_ZERO]);;

let MODULE_SETMUL_IMAGE_SMUL_PROPER = prove
 (`!r m G (e:A->B->B) n a.
        local_ring r /\ maximal_ideal r m /\ module r (G,e) /\
        finitely_generated_module r (G,e) /\ submodule r (G,e) n /\
        ~(n = group_carrier G) /\ a IN m
        ==> ~(group_setmul G n (IMAGE (e a) (group_carrier G)) =
              group_carrier G)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~(n:B->bool = group_carrier G)` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_NAKAYAMA_JACOBSON THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `a:A`] THEN
  ASM_SIMP_TAC[SUBMODULE_CARRIER; SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBGROUP_OF_IMP_SUBSET];
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] LOCAL_RING_JACOBSON_RADICAL) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `group_setmul G n (IMAGE ((e:A->B->B) a) (group_carrier G)) =
      group_carrier G` THEN
    REWRITE_TAC[EXTENSION; group_setmul; IN_ELIM_THM; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]]);;

let MODULE_SEQ_SPAN_PROPER = prove
 (`!(l:A list) r m G (e:A->B->B) n.
        local_ring r /\ maximal_ideal r m /\ module r (G,e) /\
        finitely_generated_module r (G,e) /\ submodule r (G,e) n /\
        ~(n = group_carrier G) /\ ALL (\a. a IN m) l
        ==> ~(module_seq_span (G,e) n l = group_carrier G)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[module_seq_span; ALL; FST; SND] THENL
   [SIMP_TAC[]; REPEAT GEN_TAC THEN STRIP_TAC] THEN
  SUBGOAL_THEN `(h:A) IN ring_carrier r` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] MAXIMAL_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `m:A->bool`] THEN
  ASM_SIMP_TAC[SUBMODULE_SETMUL_IMAGE_SMUL] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`;
                 `n:B->bool`; `h:A`] MODULE_SETMUL_IMAGE_SMUL_PROPER) THEN
  ASM_REWRITE_TAC[]);;

let module_basis_mod = new_definition
 `module_basis_mod r (M:B group#(A->B->B)) j s <=>
        s SUBSET group_carrier(FST M) /\
        group_setmul (FST M) (module_span r M s)
          (module_ideal_product r M j (group_carrier(FST M))) =
        group_carrier(FST M) /\
        !t c. FINITE t /\ t SUBSET s /\
              (!x. x IN t ==> c x IN ring_carrier r) /\
              group_sum (FST M) t (\x. SND M (c x) x) IN
              module_ideal_product r M j (group_carrier(FST M))
              ==> !x. x IN t ==> c x IN j`;;

let MODULE_BASIS_MOD_ZERO = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M
        ==> (module_basis_mod r M {ring_0 r} s <=> module_basis r M s)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[module_basis_mod; module_basis; module_independent; FST; SND;
               MODULE_IDEAL_PRODUCT_ZERO; SUBSET_REFL; GROUP_SETMUL_RID;
               MODULE_SPAN_SUBSET; IN_SING] THEN
  CONV_TAC TAUT);;

let MODULE_BASIS_MOD_LIFT = prove
 (`!r G (e:A->B->B) j a s.
        noetherian_ring r /\ module r (G,e) /\
        finitely_generated_module r (G,e) /\
        ring_ideal r j /\ a IN jacobson_radical r /\
        module_regular_mod r (G,e)
          (module_ideal_product r (G,e) j (group_carrier G)) a /\
        module_basis_mod r (G,e) (ideal_generated r (a INSERT j)) s
        ==> module_basis_mod r (G,e) j s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[module_basis_mod; module_regular_mod; FST; SND] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[JACOBSON_RADICAL_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`; `a:A`]
         MODULE_IDEAL_PRODUCT_INSERT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  SUBGOAL_THEN
   `submodule r (G,(e:A->B->B))
      (module_ideal_product r (G,e) j (group_carrier G)) /\
    submodule r (G,e) (module_span r (G,e) s) /\
    submodule r (G,e) (IMAGE (e a) (group_carrier G))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT; SUBMODULE_MODULE_SPAN;
                 SUBMODULE_IMAGE_SMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)
      subgroup_of G /\
    module_span r (G,e) s subgroup_of G /\
    IMAGE (e a) (group_carrier G) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                   `group_carrier G:B->bool`;
                   `group_setmul G (module_span r (G,e) s)
                     (module_ideal_product r (G,(e:A->B->B)) j
                        (group_carrier G))`;
                   `a:A`] MODULE_NAKAYAMA_JACOBSON) THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER; SUBGROUP_GENERATED_GROUP_CARRIER;
                 SUBMODULE_GROUP_SETMUL] THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_IMP_SUBSET THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN
      ASM_SIMP_TAC[SUBMODULE_GROUP_SETMUL];
      ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM IN_SETMUL_IMAGE_SMUL] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
     [`G:B group`; `module_span r (G,(e:A->B->B)) s`;
      `module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)`;
      `IMAGE ((e:A->B->B) a) (group_carrier G)`] GROUP_SETMUL_ASSOC)) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN t ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `t:B->bool`] MODULE_FREE_MODULE) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:B->bool`; `G:B group`; `e:A->B->B`;
                 `\x:B. x`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `ph = \d:B->A. group_sum G t (\i. (e:A->B->B) (d i) i)` THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring)
     (free_module (r:A ring) (t:B->bool),(G,(e:A->B->B))) (ph:(B->A)->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ph" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier(FST(free_module (r:A ring) (t:B->bool)))
        ==> (!x. x IN t ==> d x IN ring_carrier r) /\
            (ph:(B->A)->B) d IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    EXPAND_TAC "ph" THEN REWRITE_TAC[GROUP_SUM];
    ALL_TAC] THEN
  ABBREV_TAC
   `K = {d | d IN group_carrier(FST(free_module (r:A ring) (t:B->bool))) /\
             (ph:(B->A)->B) d IN
             module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)}` THEN
  ABBREV_TAC
   `N = {d | d IN group_carrier(FST(free_module (r:A ring) (t:B->bool))) /\
             !x. x IN t ==> d x IN (j:A->bool)}` THEN
  SUBGOAL_THEN
   `submodule r (free_module (r:A ring) (t:B->bool)) K /\
    submodule r (free_module r t) N`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "K" THEN
      MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (t:B->bool))`;
                     `SND(free_module (r:A ring) (t:B->bool))`; `G:B group`;
                     `e:A->B->B`; `ph:(B->A)->B`;
                     `module_ideal_product r (G,(e:A->B->B)) j
                                          (group_carrier G)`]
        SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
      ASM_REWRITE_TAC[PAIR];
      MP_TAC(ISPECL [`r:A ring`; `t:B->bool`; `j:A->bool`; `1`]
        MODULE_IDEAL_POW_FREE_MODULE) THEN
      ASM_SIMP_TAC[module_ideal_pow; IDEAL_POW_1] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N:(B->A)->bool) SUBSET K` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["N"; "K"] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `d:B->A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "ph" THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(BETA_RULE(ISPEC
     `\y:B. y IN module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)`
     GROUP_SUM_CLOSED)) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[subgroup_of];
      ASM_SMT_TAC[subgroup_of];
      X_GEN_TAC `i:B` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN K
        ==> ?y z. y IN N /\ z IN K /\
                  d = group_mul (FST(free_module (r:A ring) (t:B->bool))) y
                        (SND(free_module r t) a z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:B->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `d IN group_carrier(FST(free_module (r:A ring) (t:B->bool))) /\
      (ph:(B->A)->B) d IN
      module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(d:B->A) IN K` THEN EXPAND_TAC "K" THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN t ==> (d:B->A) x IN ideal_generated r (a INSERT j)`
    MP_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `ideal_generated r ((a:A) INSERT j)`))
            (concl th))) THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `module_ideal_product r (G,(e:A->B->B)) j (group_carrier G) SUBSET
        group_setmul G (module_ideal_product r (G,e) j (group_carrier G))
                       (IMAGE (e a) (group_carrier G))`
      MP_TAC THENL [ASM_SIMP_TAC[GROUP_SETMUL_INC]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC
       `(ph:(B->A)->B) d IN
        module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)` THEN
      EXPAND_TAC "ph" THEN REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_INSERT_IDEAL] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B->A` (X_CHOOSE_THEN `y:B->A`
      ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `RESTRICTION t (y:B->A) IN N /\
      RESTRICTION t (b:B->A) IN
      group_carrier(FST(free_module (r:A ring) (t:B->bool)))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "N" THEN
      REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
                   FINITE_RESTRICT] THEN
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `d = group_mul (FST(free_module (r:A ring) (t:B->bool)))
            (RESTRICTION t y) (SND(free_module r t) a (RESTRICTION t b))`
    ASSUME_TAC THENL
     [REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `t:B->bool` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `(d:B->A) IN group_carrier(FST(free_module (r:A ring) (t:B->bool)))`
        THEN REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
        REWRITE_TAC[IN] THEN SIMP_TAC[];
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
        MATCH_MP_TAC RING_ADD_SYM THEN
        ASM_SMT_TAC[RING_MUL; RING_IDEAL_IMP_SUBSET; SUBSET]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`RESTRICTION t (y:B->A)`; `RESTRICTION t (b:B->A)`]
    THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "K" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `RESTRICTION t (y:B->A) IN
      group_carrier(FST(free_module (r:A ring) (t:B->bool))) /\
      (ph:(B->A)->B) (RESTRICTION t y) IN
      module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(N:(B->A)->bool) SUBSET K` THEN
      UNDISCH_TAC `RESTRICTION t (y:B->A) IN N` THEN
      MAP_EVERY EXPAND_TAC ["N"; "K"] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(ASSUME
     `!x:B. x IN group_carrier G /\
            (e:A->B->B) a x IN
            module_ideal_product r (G,e) j (group_carrier G)
            ==> x IN module_ideal_product r (G,e) j (group_carrier G)`) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
      check (fun th -> name_of(fst(strip_comb(concl th))) =
                         "module_homomorphism" &&
                       can (find_term ((=) `ph:(B->A)->B`)) (concl th))) THEN
    REWRITE_TAC[group_homomorphism; SND; FST] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `SND(free_module (r:A ring) (t:B->bool)) a (RESTRICTION t (b:B->A)) IN
      group_carrier(FST(free_module r t))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_SMUL_GEN (ASSUME
        `module (r:A ring) (free_module r (t:B->bool))`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:A->B->B) a ((ph:(B->A)->B) (RESTRICTION t b)) =
      group_mul G (group_inv G (ph (RESTRICTION t y))) (ph d)`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV)
        [check (fun th -> is_eq(concl th) && lhs(concl th) = `d:B->A`) th])
      THEN ASM_SIMP_TAC[] THEN
      W(fun (asl,w) -> let th = GROUP_RULE w in
        MATCH_ACCEPT_TAC th ORELSE
        (MATCH_MP_TAC th THEN ASM_SMT_TAC[MODULE_SMUL]));
      ALL_TAC] THEN
    UNDISCH_TAC
     `module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)
      subgroup_of G` THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (t:B->bool))`;
                 `SND(free_module (r:A ring) (t:B->bool))`; `K:(B->A)->bool`;
                 `N:(B->A)->bool`; `a:A`] MODULE_NAKAYAMA_JACOBSON) THEN
  ASM_REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (t:B->bool))`;
                   `SND(free_module (r:A ring) (t:B->bool))`; `K:(B->A)->bool`]
      FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC FINITELY_GENERATED_MODULE_SUBMODULE THEN
    ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE];
    DISCH_TAC] THEN
  SUBGOAL_THEN `RESTRICTION t (c:B->A) IN N` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      concl th = `N:(B->A)->bool = K`)) THEN
    EXPAND_TAC "K" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
                   FINITE_RESTRICT];
      EXPAND_TAC "ph" THEN REWRITE_TAC[] THEN
      UNDISCH_TAC
       `group_sum G t (\x. (e:A->B->B) (c x) x) IN
        module_ideal_product r (G,e) j (group_carrier G)` THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION]];
    EXPAND_TAC "N" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[RESTRICTION]]);;

let MODULE_BASIS_LIFT = prove
 (`!r (M:B group#(A->B->B)) a s.
        noetherian_ring r /\ module r M /\ finitely_generated_module r M /\
        a IN jacobson_radical r /\
        module_regular_mod r M {group_id(FST M)} a /\
        module_basis_mod r M (ideal_generated r {a}) s
        ==> module_basis r M s`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `a:A`; `s:B->bool`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GSYM MODULE_BASIS_MOD_ZERO] THEN
  MATCH_MP_TAC MODULE_BASIS_MOD_LIFT THEN EXISTS_TAC `a:A` THEN
  ASM_SIMP_TAC[RING_IDEAL_0; MODULE_IDEAL_PRODUCT_ZERO; SUBSET_REFL] THEN
  ONCE_REWRITE_TAC[INSERT_COMM] THEN
  ASM_REWRITE_TAC[IDEAL_GENERATED_INSERT_ZERO]);;

let MODULE_BASIS_MOD_LIFT_SEQUENCE = prove
 (`!r G (e:A->B->B) j l s.
        noetherian_ring r /\ module r (G,e) /\
        finitely_generated_module r (G,e) /\ ring_ideal r j /\
        ALL (\a. a IN jacobson_radical r) l /\
        module_weakly_regular_from r (G,e)
          (module_ideal_product r (G,e) j (group_carrier G)) l /\
        module_basis_mod r (G,e) (ideal_generated r (j UNION set_of_list l)) s
        ==> module_basis_mod r (G,e) j s`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[module_weakly_regular_from; ALL; set_of_list; UNION_EMPTY;
              FST; SND] THENL
   [REPEAT STRIP_TAC THEN ASM_MESON_TAC[IDEAL_GENERATED_RING_IDEAL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:A->bool`; `s:B->bool`] THEN
  REWRITE_TAC[BETA_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(h:A) IN jacobson_radical r` THEN
    SPEC_TAC(`h:A`,`h:A`) THEN
    REWRITE_TAC[GSYM SUBSET; JACOBSON_RADICAL_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_BASIS_MOD_LIFT THEN EXISTS_TAC `h:A` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ideal_generated r ((h:A) INSERT j)`;
                                `s:B->bool`]) THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; MODULE_IDEAL_PRODUCT_INSERT] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC
   `module_basis_mod r (G,(e:A->B->B))
      (ideal_generated r (j UNION h INSERT set_of_list t)) s` THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `ideal_generated r (((h:A) INSERT j) UNION set_of_list t)` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN SET_TAC[];
    REWRITE_TAC[IDEAL_GENERATED_UNION; IDEAL_GENERATED_BY_IDEAL_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* The cotangent space. For a maximal ideal m, cotangent_space r m is m/m^2  *)
(* over r/m (module_mod_ideal of modules.ml, for the ideal module m), and    *)
(* embedding_dimension r is its dimension for the maximal ideal of a local   *)
(* ring.                                                                     *)
(* ------------------------------------------------------------------------- *)

let cotangent_space = new_definition
 `cotangent_space (r:A ring) m =
        module_mod_ideal r
         (subgroup_generated (ring_additive_group r) m,ring_mul r) m`;;

let embedding_dimension = new_definition
 `embedding_dimension (r:A ring) =
        module_dimension (quotient_ring r (@m. maximal_ideal r m))
                         (cotangent_space r (@m. maximal_ideal r m))`;;

let LOCAL_RING_UNIT_ADD_1 = prove
 (`!r m a:A.
        local_ring r /\ maximal_ideal r m /\ a IN m
        ==> ring_unit r (ring_add r (ring_1 r) a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[PROPER_IDEAL_UNIT] o
    MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IDEAL_IMP_SUBSET) THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The embedding dimension is the least number of generators of the          *)
(* maximal ideal (EMBEDDING_DIMENSION_GENERATORS, r Noetherian local).       *)
(* Generators of m span m/m^2 over r/m, so their number bounds the           *)
(* dimension. Conversely, representatives of a basis of m/m^2 generate m     *)
(* modulo m^2, hence generate m by Nakayama.                                 *)
(* ------------------------------------------------------------------------- *)

let EMBEDDING_DIMENSION_GENERATORS = prove
 (`!r m:A->bool.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m
        ==> (!s. FINITE s /\ s SUBSET m /\ ideal_generated r s = m
                 ==> embedding_dimension r <= CARD s) /\
            (?s. FINITE s /\ s SUBSET m /\ ideal_generated r s = m /\
                 CARD s = embedding_dimension r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[embedding_dimension; cotangent_space] THEN
  SUBGOAL_THEN `(@m. maximal_ideal r m) = (m:A->bool)` SUBST1_TAC THENL
   [MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `j:A->bool` THEN
    REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `local_ring(r:A ring)` THEN
      REWRITE_TAC[local_ring; EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBGROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `(subgroup_generated (ring_additive_group r) (m:A->bool),
                   ring_mul r)`; `m:A->bool`] MODULE_MOD_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `subgroup_generated (ring_additive_group r) (m:A->bool)`;
                 `ring_mul (r:A ring)`; `m:A->bool`]
         MODULE_MOD_IDEAL_SPAN) THEN
  ASM_REWRITE_TAC[module_mod_ideal; FST; SND] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               MODULE_SPAN_IDEAL_MODULE] THEN
  ABBREV_TAC `G = subgroup_generated (ring_additive_group r) (m:A->bool)` THEN
  ABBREV_TAC `n = module_ideal_product r (G,ring_mul r) (m:A->bool) m` THEN
  ABBREV_TAC
   `E = coset_action
         (\a c. group_setmul G n (IMAGE (ring_mul (r:A ring) a) c))` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `module r (G:A group,ring_mul r)` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier G = (m:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (G,ring_mul r) (n:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:A->bool) subgroup_of G` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `ring_mul(r:A ring)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:A->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:A group`; `ring_mul(r:A ring)`]
      MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring r (m:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s SUBSET m
        ==> IMAGE (right_coset G n) s SUBSET
            group_carrier(quotient_group G (n:A->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s SUBSET m /\ ideal_generated r s = m
        ==> module_span (quotient_ring r m)
              (quotient_group G n,(E:(A->bool)->(A->bool)->(A->bool)))
              (IMAGE (right_coset G n) s) =
            group_carrier(quotient_group G (n:A->bool))`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `group_carrier G = (m:A->bool)`)) THEN
    ASM_SIMP_TAC[GROUP_SETMUL_CARRIER_SUBGROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `IMAGE (right_coset G (n:A->bool)) s SUBSET
      group_carrier(quotient_group G n) /\
      module_span (quotient_ring r m)
        (quotient_group G n,(E:(A->bool)->(A->bool)->(A->bool)))
        (IMAGE (right_coset G n) s) =
      group_carrier(quotient_group G n)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`quotient_ring r (m:A->bool)`;
      `quotient_group G (n:A->bool)`; `E:(A->bool)->(A->bool)->(A->bool)`;
      `IMAGE (right_coset G (n:A->bool)) s`]
      MODULE_SPANNING_CARD_GE_DIMENSION) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN DISCH_TAC THEN
    TRANS_TAC LE_TRANS `CARD(IMAGE (right_coset G (n:A->bool)) s)` THEN
    ASM_SIMP_TAC[CARD_IMAGE_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s0. FINITE s0 /\ s0 SUBSET m /\ ideal_generated r s0 = (m:A->bool)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `noetherian_ring(r:A ring)` THEN
    REWRITE_TAC[noetherian_ring; finitely_generated_ideal] THEN
    DISCH_THEN(MP_TAC o SPEC `m:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ideal_generated r t = (m:A->bool)`)) THEN
    REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module (quotient_ring r m)
     (quotient_group G (n:A->bool),(E:(A->bool)->(A->bool)->(A->bool)))`
  MP_TAC THENL
   [REWRITE_TAC[finitely_generated_module] THEN
    EXISTS_TAC `IMAGE (right_coset G (n:A->bool)) s0` THEN
    SUBGOAL_THEN
     `IMAGE (right_coset G (n:A->bool)) s0 SUBSET
      group_carrier(quotient_group G n) /\
      module_span (quotient_ring r m)
        (quotient_group G n,(E:(A->bool)->(A->bool)->(A->bool)))
        (IMAGE (right_coset G n) s0) =
      group_carrier(quotient_group G n)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FINITE_IMAGE]];
    ASM_SIMP_TAC[FINITELY_GENERATED_MODULE_FINITE_BASIS] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:(A->bool)->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`quotient_ring r (m:A->bool)`;
    `quotient_group G (n:A->bool)`; `E:(A->bool)->(A->bool)->(A->bool)`;
    `b:(A->bool)->bool`] MODULE_DIMENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `?f. !c. c IN b ==> (f:(A->bool)->A) c IN m /\ c = right_coset G n (f c)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(c:A->bool) IN group_carrier(quotient_group G (n:A->bool))`
    MP_TAC THENL
     [UNDISCH_TAC
       `module_basis (quotient_ring r m)
         (quotient_group G (n:A->bool),(E:(A->bool)->(A->bool)->(A->bool)))
         b` THEN
      REWRITE_TAC[module_basis; module_independent] THEN STRIP_TAC THEN
      UNDISCH_TAC `(c:A->bool) IN b` THEN
      UNDISCH_TAC
       `(b:(A->bool)->bool) SUBSET group_carrier(quotient_group G n)` THEN
      SET_TAC[];
      ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (f:(A->bool)->A) b` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  SUBGOAL_THEN `IMAGE (f:(A->bool)->A) b SUBSET m` ASSUME_TAC THENL
   [UNDISCH_TAC
     `!c. c IN b ==> (f:(A->bool)->A) c IN m /\ c = right_coset G n (f c)`
    THEN SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `!c. c IN b ==> (f:(A->bool)->A) c IN m /\ c = right_coset G n (f c)`
    THEN MESON_TAC[]] THEN
  SUBGOAL_THEN
   `IMAGE (right_coset G n) (IMAGE (f:(A->bool)->A) b) = b`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; o_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `c:A->bool` THEN DISCH_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[SYM(CONJUNCT2(MATCH_MP th
        (ASSUME `(c:A->bool) IN b`)))]) THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `c:A->bool` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> MATCH_ACCEPT_TAC
       (CONJUNCT2(MATCH_MP th (ASSUME `(c:A->bool) IN b`))))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul G (ideal_generated r (IMAGE (f:(A->bool)->A) b)) n =
    (m:A->bool)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `IMAGE (f:(A->bool)->A) b` (ASSUME
     `!s. s SUBSET m
          ==> (module_span (quotient_ring r m)
                (quotient_group G n,(E:(A->bool)->(A->bool)->(A->bool)))
                (IMAGE (right_coset G n) s) =
               group_carrier(quotient_group G (n:A->bool)) <=>
               group_setmul G (ideal_generated r s) n = m)`)) THEN
    REWRITE_TAC[ASSUME `IMAGE (f:(A->bool)->A) b SUBSET m`;
                ASSUME `IMAGE (right_coset G n) (IMAGE (f:(A->bool)->A) b) =
                        b`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `module_basis (quotient_ring r m)
       (quotient_group G (n:A->bool),(E:(A->bool)->(A->bool)->(A->bool)))
       b` THEN
    SIMP_TAC[module_basis];
    ALL_TAC] THEN
  SUBGOAL_THEN `finitely_generated_module r (G:A group,ring_mul r)`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_additive_group (r:A ring)`;
                   `ring_mul (r:A ring)`; `m:A->bool`]
           FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                SUBMODULE_RING_MODULE] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `s0:A->bool` THEN
    ASM_REWRITE_TAC[MODULE_SPAN_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN m ==> ring_unit r (ring_add r (ring_1 r) a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC LOCAL_RING_UNIT_ADD_1 THEN EXISTS_TAC `m:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (G:A group,ring_mul r)
      (ideal_generated r (IMAGE (f:(A->bool)->A) b))`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `IMAGE (f:(A->bool)->A) b`]
      MODULE_SPAN_IDEAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:A group`; `ring_mul(r:A ring)`; `m:A->bool`;
                 `ideal_generated r (IMAGE (f:(A->bool)->A) b)`]
         MODULE_NAKAYAMA) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Depth. module_depth r M j is the least bound on the lengths of the        *)
(* M-regular sequences in j, meaningful when finite_module_depth r M j holds *)
(* (the convention of module_length and krull_dim). For M nonzero the bound  *)
(* is attained (MODULE_DEPTH_ATTAINED), and MODULE_DEPTH_POS characterizes   *)
(* depth at least 1. Regular sequences are closed under prefixes             *)
(* (MODULE_REGULAR_SEQUENCE_APPEND).                                         *)
(* ------------------------------------------------------------------------- *)

let MODULE_REGULAR_SEQUENCE_NIL = prove
 (`!r (M:B group#(A->B->B)).
        module_regular_sequence r M [] <=>
        ~(group_carrier(FST M) = {group_id(FST M)})`,
  REWRITE_TAC[module_regular_sequence; module_weakly_regular;
              module_weakly_regular_from; module_seq_span] THEN
  MESON_TAC[]);;

let MODULE_REGULAR_SEQUENCE_ALT = prove
 (`!r (M:B group#(A->B->B)) l.
        module r M /\ ALL (\a. a IN ring_carrier r) l
        ==> (module_regular_sequence r M l <=>
             module_weakly_regular r M l /\
             ~(module_ideal_product r M (ideal_generated r (set_of_list l))
                 (group_carrier(FST M)) = group_carrier(FST M)))`,
  SIMP_TAC[module_regular_sequence; MODULE_SEQ_SPAN_TRIVIAL]);;

let module_depth = new_definition
 `module_depth r (M:B group#(A->B->B)) j =
        minimal N. !l. module_regular_sequence r M l /\ ALL (\a. a IN j) l
                       ==> LENGTH l <= N`;;

let finite_module_depth = new_definition
 `finite_module_depth r (M:B group#(A->B->B)) j <=>
        ?N. !l. module_regular_sequence r M l /\ ALL (\a. a IN j) l
                ==> LENGTH l <= N`;;

let MODULE_DEPTH = prove
 (`!r (M:B group#(A->B->B)) j.
        finite_module_depth r M j
        ==> (!l. module_regular_sequence r M l /\ ALL (\a. a IN j) l
                 ==> LENGTH l <= module_depth r M j) /\
            (!N. (!l. module_regular_sequence r M l /\ ALL (\a. a IN j) l
                      ==> LENGTH l <= N)
                 ==> module_depth r M j <= N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_module_depth; module_depth] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [MINIMAL]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN ASM_REWRITE_TAC[]);;

let MODULE_DEPTH_ATTAINED = prove
 (`!r (M:B group#(A->B->B)) j.
        finite_module_depth r M j /\
        ~(group_carrier(FST M) = {group_id(FST M)})
        ==> ?l. module_regular_sequence r M l /\ ALL (\a. a IN j) l /\
                LENGTH l = module_depth r M j`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_DEPTH) THEN
  ASM_CASES_TAC `module_depth r (M:B group#(A->B->B)) j = 0` THENL
   [EXISTS_TAC `[]:A list` THEN
    ASM_REWRITE_TAC[MODULE_REGULAR_SEQUENCE_NIL; ALL; LENGTH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!l. module_regular_sequence r (M:B group#(A->B->B)) l /\
          ALL (\a. a IN j) l
          ==> LENGTH l <= module_depth r M j - 1)`
  MP_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `module_depth r (M:B group#(A->B->B)) j - 1`
      o check (fun th -> can (find_term (fun t -> is_var t &&
                fst(dest_var t) = "N")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:A list` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE
     `~((n:num) <= d - 1) /\ n <= d ==> n = d`) THEN
    ASM_SIMP_TAC[]]);;

let MODULE_SEQ_SPAN_SUPERSET = prove
 (`!r (M:B group#(A->B->B)) n l.
        module r M /\ n SUBSET group_carrier(FST M) /\
        ALL (\a. a IN ring_carrier r) l
        ==> n SUBSET module_seq_span M n l`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[module_seq_span; ALL; SUBSET_REFL; FST; SND] THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC SUBSET_TRANS
   `group_setmul G n (IMAGE ((e:A->B->B) h) (group_carrier G))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(CONJUNCT2 GROUP_SETMUL_INC_GEN) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `group_id G:B` THEN
    MODULE_ASM_SIMP_TAC[GROUP_ID];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SETMUL_IMAGE_SMUL_SUBSET]]);;

let MODULE_REGULAR_SEQUENCE_APPEND = prove
 (`!r (M:B group#(A->B->B)) l l'.
        module r M /\ ALL (\a. a IN ring_carrier r) (APPEND l l') /\
        module_regular_sequence r M (APPEND l l')
        ==> module_regular_sequence r M l`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `l:A list`; `l':A list`] THEN
  REWRITE_TAC[module_regular_sequence; module_weakly_regular; FST;
              MODULE_WEAKLY_REGULAR_FROM_APPEND; MODULE_SEQ_SPAN_APPEND;
              ALL_APPEND] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~(module_seq_span (G,(e:A->B->B))
       (module_seq_span (G,e) {group_id G} l) l' = group_carrier G)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_IMP_SUBSET THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                   `group_carrier G:B->bool`; `l':A list`]
      SUBMODULE_MODULE_SEQ_SPAN) THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER];
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                   `group_carrier G:B->bool`; `l':A list`]
      MODULE_SEQ_SPAN_SUPERSET) THEN
    ASM_REWRITE_TAC[FST; SUBSET_REFL]]);;

let MODULE_DEPTH_POS = prove
 (`!r (M:B group#(A->B->B)) j.
        module r M /\ j SUBSET ring_carrier r /\ finite_module_depth r M j /\
        ~(group_carrier(FST M) = {group_id(FST M)})
        ==> (1 <= module_depth r M j <=>
             ?a. a IN j /\ module_regular_sequence r M [a])`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_DEPTH) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `j:A->bool`]
      MODULE_DEPTH_ATTAINED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:A list` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?a t. (l:A list) = CONS a t` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `l:A list` list_CASES) THEN
      DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC) THENL
       [UNDISCH_TAC
         `LENGTH ([]:A list) =
          module_depth (r:A ring) (M:B group#(A->B->B)) j` THEN
        REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC;
        MESON_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `a:A` THEN
    UNDISCH_TAC `ALL (\a:A. a IN j) l` THEN ASM_REWRITE_TAC[ALL] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_REGULAR_SEQUENCE_APPEND THEN
    EXISTS_TAC `t:A list` THEN ASM_REWRITE_TAC[APPEND] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ALL] THEN CONJ_TAC THENL
       [ASM SET_TAC[];
        UNDISCH_TAC `ALL (\a:A. a IN j) t` THEN MATCH_MP_TAC MONO_ALL THEN
        ASM SET_TAC[]];
      ASM_MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `[a:A]` o check (fun th ->
      can (find_term ((=) `LENGTH:A list->num`)) (concl th) &&
      is_forall(concl th) &&
      not(can (find_term (fun t -> is_var t && fst(dest_var t) = "N"))
                         (concl th)))) THEN
    ASM_REWRITE_TAC[ALL; LENGTH; ONE]]);;

(* ------------------------------------------------------------------------- *)
(* A freeness criterion. MODULE_BASIS_MOD_FROM_QUOTIENT turns a basis of     *)
(* M/jM over r/j with injective representatives into a basis of M modulo j   *)
(* (module_basis_mod), so for m maximal and M finitely generated such bases  *)
(* exist (MODULE_BASIS_MOD_EXISTS). MODULE_BASIS_MOD_LIFT_SEQUENCE at        *)
(* j = {0} then gives MODULE_FINITE_BASIS_REGULAR_SEQUENCE: a finitely       *)
(* generated module over a Noetherian local ring whose maximal ideal is      *)
(* generated by an M-regular sequence is free of finite rank.                *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_MOD_FROM_QUOTIENT = prove
 (`!r G (e:A->B->B) j s.
        module r (G,e) /\ ring_ideal r j /\ s SUBSET group_carrier G /\
        (!x y. x IN s /\ y IN s /\
               right_coset G (module_ideal_product r (G,e) j (group_carrier G))
                           x =
               right_coset G (module_ideal_product r (G,e) j (group_carrier G))
                           y
               ==> x = y) /\
        module_basis (quotient_ring r j) (module_mod_ideal r (G,e) j)
         (IMAGE (right_coset G
                  (module_ideal_product r (G,e) j (group_carrier G))) s)
        ==> module_basis_mod r (G,e) j s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_basis_mod; FST; SND] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                   `s:B->bool`] MODULE_MOD_IDEAL_SPAN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `module_basis (quotient_ring r j) (module_mod_ideal r (G,e) j)
       (IMAGE (right_coset G
          (module_ideal_product r (G,(e:A->B->B)) j (group_carrier G))) s)` THEN
    REWRITE_TAC[module_mod_ideal; module_basis; FST; SND] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE]) THEN
  DISCH_THEN(X_CHOOSE_TAC `g:(B->bool)->B`) THEN
  SUBGOAL_THEN
   `!x:B. x IN t
          ==> x IN group_carrier G /\
              (g:(B->bool)->B)
                (right_coset G
                  (module_ideal_product r (G,(e:A->B->B)) j (group_carrier G))
                  x) = x`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `j:A->bool`]
    MODULE_MOD_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`]
    MODULE_MOD_IDEAL_ACTION) THEN
  UNDISCH_TAC
   `module_basis (quotient_ring r j) (module_mod_ideal r (G,e) j)
     (IMAGE (right_coset G
        (module_ideal_product r (G,(e:A->B->B)) j (group_carrier G))) s)` THEN
  ASM_REWRITE_TAC[module_mod_ideal; module_basis; module_independent;
                  FST; SND] THEN
  ABBREV_TAC
   `N = module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)` THEN
  ABBREV_TAC
   `E = coset_action (\a c. group_setmul G N (IMAGE ((e:A->B->B) a) c))` THEN
  DISCH_THEN(MP_TAC o SPECL
   [`IMAGE (right_coset G N) (t:B->bool)`;
    `\y. ring_coset r j ((c:B->A) ((g:(B->bool)->B) y))`] o
   CONJUNCT2 o CONJUNCT1) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REPEAT DISCH_TAC THEN MP_TAC th) THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) N` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N:B->bool) normal_subgroup_of G /\ N subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_SUBSET] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; SIMPLE_IMAGE; ETA_AX;
                   FUN_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`quotient_group G (N:B->bool)`; `right_coset G (N:B->bool)`;
      `\y. (E:(A->bool)->(B->bool)->(B->bool))
             (ring_coset r j ((c:B->A) ((g:(B->bool)->B) y))) y`;
      `t:B->bool`] GROUP_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
      ASM_SMT_TAC[SUBSET];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum (quotient_group G N) t
        (right_coset G N o (\x. (e:A->B->B) (c x) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[o_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:B group`; `quotient_group G (N:B->bool)`; `right_coset G (N:B->bool)`;
      `t:B->bool`; `\x. (e:A->B->B) (c x) x`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; FINITE_RESTRICT] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP; MODULE_SMUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID; RIGHT_COSET_EQ_SUBGROUP; GROUP_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FORALL_IN_IMAGE; QUOTIENT_RING_0] THEN
  DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN
  ASM_SIMP_TAC[RING_COSET_EQ_IDEAL]);;
let MODULE_BASIS_MOD_EXISTS = prove
 (`!r G (e:A->B->B) m.
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        maximal_ideal r m
        ==> ?s. FINITE s /\ module_basis_mod r (G,e) m s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `field(quotient_ring r (m:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s0:B->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [finitely_generated_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `m:A->bool`;
                 `s0:B->bool`] MODULE_MOD_IDEAL_SPAN) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `m:A->bool`]
    MODULE_MOD_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `m:A->bool`]
    MODULE_BASIS_MOD_FROM_QUOTIENT) THEN
  ASM_REWRITE_TAC[module_mod_ideal; FST; SND] THEN
  ABBREV_TAC
   `N = module_ideal_product r (G,(e:A->B->B)) m (group_carrier G)` THEN
  ABBREV_TAC
   `E = coset_action (\a c. group_setmul G N (IMAGE ((e:A->B->B) a) c))` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) N` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N:B->bool) normal_subgroup_of G /\ N subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module (quotient_ring r m)
     (quotient_group G (N:B->bool),(E:(A->bool)->(B->bool)->(B->bool)))`
  MP_TAC THENL
   [REWRITE_TAC[finitely_generated_module] THEN
    EXISTS_TAC `IMAGE (right_coset G (N:B->bool)) s0` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; GROUP_SETMUL_CARRIER_SUBGROUP] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    UNDISCH_TAC `(s0:B->bool) SUBSET group_carrier G` THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ASM_SIMP_TAC[FINITELY_GENERATED_MODULE_FINITE_BASIS] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:(B->bool)->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `?f. !c. c IN b ==> (f:(B->bool)->B) c IN group_carrier G /\
                       c = right_coset G N (f c)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `c:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(c:B->bool) IN group_carrier(quotient_group G (N:B->bool))`
    MP_TAC THENL
     [UNDISCH_TAC
       `module_basis (quotient_ring r m)
         (quotient_group G (N:B->bool),(E:(A->bool)->(B->bool)->(B->bool)))
         b` THEN
      REWRITE_TAC[module_basis; module_independent] THEN STRIP_TAC THEN
      UNDISCH_TAC `(c:B->bool) IN b` THEN
      UNDISCH_TAC
       `(b:(B->bool)->bool) SUBSET group_carrier(quotient_group G N)` THEN
      SET_TAC[];
      ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (right_coset G N) (IMAGE (f:(B->bool)->B) b) = b`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; o_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `c:B->bool` THEN DISCH_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[SYM(CONJUNCT2(MATCH_MP th
        (ASSUME `(c:B->bool) IN b`)))]) THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `c:B->bool` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> MATCH_ACCEPT_TAC
       (CONJUNCT2(MATCH_MP th (ASSUME `(c:B->bool) IN b`))))];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (f:(B->bool)->B) b` THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  UNDISCH_TAC
   `!c. c IN b ==> (f:(B->bool)->B) c IN group_carrier G /\
                   c = right_coset G N (f c)` THEN
  MESON_TAC[]);;

let MODULE_FINITE_BASIS_REGULAR_SEQUENCE = prove
 (`!r (M:B group#(A->B->B)) m l.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        module r M /\ finitely_generated_module r M /\
        ALL (\a. a IN m) l /\ ideal_generated r (set_of_list l) = m /\
        module_weakly_regular r M l
        ==> ?s. FINITE s /\ module_basis r M s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `m:A->bool`; `l:A list`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `m:A->bool`]
    MODULE_BASIS_MOD_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `s:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `s:B->bool`]
    MODULE_BASIS_MOD_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MODULE_BASIS_MOD_LIFT_SEQUENCE THEN
  EXISTS_TAC `l:A list` THEN
  ASM_SIMP_TAC[RING_IDEAL_0; MODULE_IDEAL_PRODUCT_ZERO; SUBSET_REFL] THEN
  ASM_REWRITE_TAC[INSERT_UNION_EQ; UNION_EMPTY;
                  IDEAL_GENERATED_INSERT_ZERO] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] LOCAL_RING_JACOBSON_RADICAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `module_weakly_regular r (G,(e:A->B->B)) l` THEN
  ASM_REWRITE_TAC[module_weakly_regular; FST]);;

(* ------------------------------------------------------------------------- *)
(* Regular local rings. regular_local_ring r says r is Noetherian local with *)
(* krull_dim r = embedding_dimension r, i.e. m is generated by krull_dim r   *)
(* elements (REGULAR_LOCAL_RING_GENERATORS). REGULAR_LOCAL_PRIME_LEMMA: if m *)
(* is generated by t and at most dim r/(t) more elements, then (t) is prime. *)
(* The induction picks z = y + w with w in m^2 outside the minimal primes    *)
(* over (t) (PRIME_AVOIDANCE_ADD of primes.ml, for an antichain of primes),  *)
(* so that z can replace y, and ends with Nakayama. With t empty, a regular  *)
(* local ring is a domain (Matsumura 14.3).                                  *)
(* ------------------------------------------------------------------------- *)

let KRULL_DIM_LE_EMBEDDING_DIMENSION = prove
 (`!r:A ring.
        noetherian_ring r /\ local_ring r
        ==> finite_krull_dim r /\ krull_dim r <= embedding_dimension r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring]) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:A->bool` o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] EMBEDDING_DIMENSION_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `s:A->bool`]
    KRULL_DIM_LOCAL_LE_GENERATORS_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[SUBSET_TRANS; MAXIMAL_IMP_RING_IDEAL;
                  RING_IDEAL_IMP_SUBSET];
    ASM_MESON_TAC[]]);;

let regular_local_ring = new_definition
 `regular_local_ring (r:A ring) <=>
        noetherian_ring r /\ local_ring r /\
        krull_dim r = embedding_dimension r`;;

let REGULAR_LOCAL_RING_GENERATORS = prove
 (`!r m:A->bool.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m
        ==> (regular_local_ring r <=>
             ?s. FINITE s /\ s SUBSET m /\ CARD s = krull_dim r /\
                 ideal_generated r s = m)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[regular_local_ring] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] EMBEDDING_DIMENSION_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `s0:A->bool` STRIP_ASSUME_TAC)) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `s0:A->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[KRULL_DIM_LE_EMBEDDING_DIMENSION];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check
       (fun th -> concl th = `CARD(s:A->bool) = krull_dim(r:A ring)`)) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let REGULAR_LOCAL_RING_GENERATORS_LE = prove
 (`!r m s:A->bool.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        FINITE s /\ s SUBSET m /\ ideal_generated r s = m /\
        CARD s <= krull_dim r
        ==> regular_local_ring r /\ CARD s = krull_dim r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `s:A->bool`]
    KRULL_DIM_LOCAL_LE_GENERATORS_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[SUBSET_TRANS; MAXIMAL_IMP_RING_IDEAL;
                  RING_IDEAL_IMP_SUBSET];
    STRIP_TAC] THEN
  SUBGOAL_THEN `CARD(s:A->bool) = krull_dim(r:A ring)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] REGULAR_LOCAL_RING_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[]);;

let REGULAR_LOCAL_PRIME_LEMMA = prove
 (`!n r m t u:A->bool.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        FINITE t /\ t SUBSET m /\ FINITE u /\ u SUBSET m /\ CARD u = n /\
        ideal_generated r (t UNION u) = m /\
        n <= krull_dim(quotient_ring r (ideal_generated r t))
        ==> prime_ideal r (ideal_generated r t)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `u:A->bool = {}` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[CARD_EQ_0]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[UNION_EMPTY]) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
  SUBGOAL_THEN
   `(m:A->bool) SUBSET ring_carrier r /\ ring_ideal r m /\
    t SUBSET ring_carrier r /\ u SUBSET ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IDEAL_IMP_SUBSET; PRIME_IMP_RING_IDEAL;
                  SUBSET_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `?y:A. y IN u` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[CARD_CLAUSES; NOT_SUC; MEMBER_NOT_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN m /\ y IN ring_carrier r` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `P = ideal_generated r (t:A->bool)` THEN
  SUBGOAL_THEN `ring_ideal r (P:A->bool) /\ P SUBSET m /\ t SUBSET P`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_MINIMAL;
                 IDEAL_GENERATED_SUBSET_CARRIER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(minimal_prime_over r P (m:A->bool))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A->bool`]
      KRULL_DIM_QUOTIENT_MINIMAL_MAXIMAL) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_prod r m (m:A->bool)`;
                 `{p:A->bool | minimal_prime_over r P p}`; `y:A`]
    PRIME_AVOIDANCE_ADD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IDEAL_PROD; IN_ELIM_THM;
                 FINITE_MINIMAL_PRIMES_OVER] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[minimal_prime_over];
      REWRITE_TAC[minimal_prime_over] THEN MESON_TAC[];
      X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [minimal_prime_over]) THEN
      ASM_SIMP_TAC[IDEAL_PROD_SUBSET_PRIME_IDEAL] THEN DISCH_TAC THEN
      SUBGOAL_THEN `p:A->bool = m` ASSUME_TAC THENL
       [UNDISCH_TAC `maximal_ideal r (m:A->bool)` THEN
        REWRITE_TAC[maximal_ideal; PSUBSET; NOT_EXISTS_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `p:A->bool` o CONJUNCT2) THEN
        ASM_SIMP_TAC[PRIME_IMP_PROPER_IDEAL] THEN MESON_TAC[];
        ASM_MESON_TAC[]]];
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(w:A) IN m /\ w IN ring_carrier r` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `m:A->bool`]
      IDEAL_PROD_SUBSET_LEFT) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `z = ring_add r y (w:A)` THEN
  SUBGOAL_THEN `(z:A) IN m /\ z IN ring_carrier r` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[IN_RING_IDEAL_ADD; RING_ADD]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`r:A ring`; `m:A->bool`; `(z:A) INSERT t`; `(u:A->bool) DELETE y`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_DELETE; INSERT_SUBSET] THEN
    REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      ASM_SIMP_TAC[CARD_DELETE] THEN ARITH_TAC;
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM SET_TAC[];
        ALL_TAC] THEN
      ABBREV_TAC
       `K = ideal_generated r (((z:A) INSERT t) UNION (u DELETE y))` THEN
      SUBGOAL_THEN `ring_ideal r (K:A->bool) /\ (z:A) IN K /\
                    !a. a IN t \/ a IN u /\ ~(a = y) ==> a IN K`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "K" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
        CONJ_TAC THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM SET_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `m:A->bool`; `K:A->bool`]
        NAKAYAMA_LEMMA_LOCAL) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_PROD] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[noetherian_ring]; ALL_TAC] THEN
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
        check (fun th -> concl th =
          `ideal_generated r ((t:A->bool) UNION u) = m`)) THEN
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[RING_IDEAL_SETADD; RING_IDEAL_IDEAL_PROD] THEN
      REWRITE_TAC[SUBSET; IN_UNION; ring_setadd; IN_ELIM_THM] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      ASM_CASES_TAC `a:A = y` THENL
       [MAP_EVERY EXISTS_TAC [`z:A`; `ring_neg r w:A`] THEN
        ASM_SIMP_TAC[IN_RING_IDEAL_NEG; RING_IDEAL_IDEAL_PROD] THEN
        EXPAND_TAC "z" THEN
        MATCH_MP_TAC(GSYM(RING_RULE
         `ring_add (r:A ring) (ring_add r y w) (ring_neg r w) = y`)) THEN
        ASM_REWRITE_TAC[];
        MAP_EVERY EXISTS_TAC [`a:A`; `ring_0 r:A`] THEN
        ASM_SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_PROD] THEN
        SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
         [ASM SET_TAC[]; ASM_SIMP_TAC[RING_ADD_RZERO]]];
      MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A->bool`; `{z:A}`]
        KRULL_DIM_QUOTIENT_UNION_GE) THEN
      ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; CARD_SING] THEN
      REWRITE_TAC[SET_RULE `t UNION {z:A} = z INSERT t`] THEN
      ASM_ARITH_TAC];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
                 `ideal_generated r ((z:A) INSERT t)`]
    MINIMAL_PRIME_OVER_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "P" THEN
    MATCH_MP_TAC IDEAL_GENERATED_MONO THEN SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [minimal_prime_over]) THEN
  SUBGOAL_THEN `~((z:A) IN p)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) && free_in `z:A` (concl th))) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:A->bool) SUBSET
    ring_setadd r P (ideal_prod r (ideal_generated r {z}) p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ideal_generated r (z INSERT P)` MP_TAC THENL
     [SUBGOAL_THEN `(a:A) IN ideal_generated r (z INSERT t)` MP_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      SPEC_TAC(`a:A`,`a:A`) THEN REWRITE_TAC[GSYM SUBSET] THEN
      MATCH_MP_TAC IDEAL_GENERATED_MONO THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `z:A`; `a:A`]
      IN_IDEAL_GENERATED_INSERT_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier r /\ (c:A) IN p` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(b:A) IN p` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `z:A`; `b:A`]
        RING_MUL_IN_PRIME_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `c:A`;
                     `ring_mul r z b:A`] RING_IDEAL_ADD_IN_EQ) THEN
      ASM_SIMP_TAC[RING_MUL; PRIME_IMP_RING_IDEAL] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      UNDISCH_TAC `(a:A) IN p` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ring_setadd; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`c:A`; `ring_mul r z b:A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_INC; SING_SUBSET; IN_SING] THEN
      ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; PRIME_IMP_RING_IDEAL; SUBSET];
      ASM_SMT_TAC[RING_ADD_SYM; RING_MUL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {z:A}`; `p:A->bool`;
                 `P:A->bool`] NAKAYAMA_LEMMA_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[PROPER_IDEAL; RING_IDEAL_IDEAL_GENERATED] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `ideal_generated r {z:A} SUBSET m` MP_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM SET_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `proper_ideal r (m:A->bool)` THEN
      REWRITE_TAC[PROPER_IDEAL] THEN ASM SET_TAC[];
      ASM_SMT_TAC[noetherian_ring; PRIME_IMP_RING_IDEAL]];
    DISCH_TAC] THEN
  SUBGOAL_THEN `p:A->bool = P` (fun th -> ASM_SMT_TAC[th]) THEN
  ASM_SIMP_TAC[GSYM SUBSET_ANTISYM_EQ]);;

let REGULAR_LOCAL_RING_DOMAIN = prove
 (`!r:A ring. regular_local_ring r ==> integral_domain r`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_local_ring]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring]) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:A->bool` o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] REGULAR_LOCAL_RING_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[GSYM PRIME_IDEAL_0; GSYM IDEAL_GENERATED_EMPTY] THEN
  MATCH_MP_TAC REGULAR_LOCAL_PRIME_LEMMA THEN
  MAP_EVERY EXISTS_TAC [`CARD(s:A->bool)`; `m:A->bool`; `s:A->bool`] THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; UNION_EMPTY] THEN
  MP_TAC(ISPEC `r:A ring` SYSTEM_OF_PARAMETERS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `s0:A->bool`) THEN
  MP_TAC(ISPECL [`r:A ring`; `s0:A->bool`; `{}:A->bool`]
    KRULL_DIM_QUOTIENT_PARAMETERS) THEN
  ASM_REWRITE_TAC[EMPTY_SUBSET; CARD_CLAUSES; SUB_0] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Quotients and regular sequences. LOCAL_RING_GENERATORS_EXCHANGE           *)
(* (ANT/ideal_arith.ml): an element x of m DIFF m^2 can replace one of any   *)
(* finite set generating m. So r/(x) is regular of dimension d - 1           *)
(* (REGULAR_LOCAL_RING_QUOTIENT), and by REGULAR_LOCAL_PRIME_LEMMA along the *)
(* list, a regular system of parameters is a regular sequence on r           *)
(* (REGULAR_LOCAL_RING_REGULAR_SEQUENCE). The freeness criterion for a       *)
(* regular local ring is MODULE_FINITE_BASIS_REGULAR_LOCAL_RING.             *)
(* ------------------------------------------------------------------------- *)

let REGULAR_LOCAL_RING_QUOTIENT = prove
 (`!r m x:A.
        regular_local_ring r /\ maximal_ideal r m /\
        x IN m DIFF ideal_pow r m 2
        ==> regular_local_ring(quotient_ring r (ideal_generated r {x})) /\
            krull_dim(quotient_ring r (ideal_generated r {x})) =
            krull_dim r - 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_local_ring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `ideal_pow r m 2 = ideal_prod r m (m:A->bool)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[num_CONV `2`; ideal_pow; IDEAL_POW_1]; ALL_TAC] THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] REGULAR_LOCAL_RING_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `s:A->bool`; `x:A`]
    LOCAL_RING_GENERATORS_EXCHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `j = ideal_generated r {x:A}` THEN
  SUBGOAL_THEN `ring_ideal r (j:A->bool) /\ j SUBSET m /\ (x:A) IN j`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM SET_TAC[];
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `j:A->bool`]
    NOETHERIAN_LOCAL_QUOTIENT_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `{x:A}`]
    KRULL_DIM_QUOTIENT_GENERATED_GE) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; CARD_SING] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `CARD(IMAGE (ring_coset r j) ((s:A->bool) DELETE y)) <= krull_dim r - 1`
  ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `CARD((s:A->bool) DELETE y)` THEN
    ASM_SIMP_TAC[CARD_IMAGE_LE; FINITE_DELETE; CARD_DELETE; LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring r (j:A->bool)`;
                 `IMAGE (ring_coset r j) (m:A->bool)`;
                 `IMAGE (ring_coset r j) ((s:A->bool) DELETE y)`]
    REGULAR_LOCAL_RING_GENERATORS_LE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DELETE] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_SUBSET THEN ASM SET_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (j:A->bool)`;
                     `ring_coset r (j:A->bool)`; `(x:A) INSERT (s DELETE y)`]
        IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; IMAGE_CLAUSES] THEN
      ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      SUBGOAL_THEN `ring_coset r j (x:A) = ring_0(quotient_ring r j)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL];
        REWRITE_TAC[IDEAL_GENERATED_INSERT_ZERO]];
      ASM_ARITH_TAC];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let REGULAR_LOCAL_WEAKLY_REGULAR_LEMMA = prove
 (`!(l:A list) r m k.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        FINITE k /\ k SUBSET m /\ ALL (\a. a IN m) l /\
        ideal_generated r (k UNION set_of_list l) = m /\
        LENGTH l <= krull_dim(quotient_ring r (ideal_generated r k))
        ==> module_weakly_regular_from r (ring_module r)
              (ideal_generated r k) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[module_weakly_regular_from] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `m:A->bool`; `k:A->bool`] THEN
  REWRITE_TAC[ALL; set_of_list; LENGTH] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `(m:A->bool) SUBSET ring_carrier r /\ k SUBSET ring_carrier r /\
    (h:A) IN ring_carrier r /\ set_of_list t SUBSET m`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_SET_OF_LIST] THEN
    UNDISCH_TAC `ALL (\a:A. a IN m) t` THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal r (ideal_generated r (k:A->bool))` ASSUME_TAC THENL
   [MATCH_MP_TAC REGULAR_LOCAL_PRIME_LEMMA THEN
    MAP_EVERY EXISTS_TAC
     [`CARD((h:A) INSERT set_of_list t)`; `m:A->bool`;
      `(h:A) INSERT set_of_list t`] THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_SET_OF_LIST; INSERT_SUBSET] THEN
    TRANS_TAC LE_TRANS `SUC(LENGTH(t:A list))` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CARD_CLAUSES; FINITE_SET_OF_LIST] THEN
    MP_TAC(ISPEC `t:A list` CARD_SET_OF_LIST_LE) THEN
    COND_CASES_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A) IN ideal_generated r k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ideal_generated r ((k:A->bool) UNION set_of_list t) = m`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
        ASM_REWRITE_TAC[UNION_SUBSET];
        FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
          check (fun th -> concl th =
           `ideal_generated r ((k:A->bool) UNION (h INSERT set_of_list t)) =
            m`)) THEN
        SUBGOAL_THEN
         `(k:A->bool) UNION set_of_list t SUBSET ring_carrier r`
        ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
        MP_TAC(ISPECL [`r:A ring`; `(k:A->bool) UNION set_of_list t`]
          IDEAL_GENERATED_SUBSET_CARRIER_SUBSET) THEN
        MP_TAC(ISPECL [`r:A ring`; `k:A->bool`;
                       `(k:A->bool) UNION set_of_list t`]
          IDEAL_GENERATED_MONO) THEN
        ASM_REWRITE_TAC[SUBSET_UNION] THEN
        UNDISCH_TAC `(h:A) IN ideal_generated r k` THEN SET_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:A->bool`;
                   `set_of_list(t:A list)`] KRULL_DIM_QUOTIENT_UNION_GE) THEN
    ASM_REWRITE_TAC[FINITE_SET_OF_LIST] THEN
    SUBGOAL_THEN `krull_dim(quotient_ring r (m:A->bool)) = 0` SUBST1_TAC THENL
     [ASM_MESON_TAC[KRULL_DIM_FIELD; FIELD_QUOTIENT_RING]; ALL_TAC] THEN
    MP_TAC(ISPEC `t:A list` CARD_SET_OF_LIST_LE) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[module_regular_mod; ring_module; RING_ADDITIVE_GROUP;
                FST; SND] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_generated r (k:A->bool)`; `h:A`;
                   `y:A`] RING_MUL_IN_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r (k:A->bool)`; `h:A`]
    RING_MODULE_SETMUL_IDEAL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ideal_generated r ((h:A) INSERT ideal_generated r k) =
    ideal_generated r (h INSERT k)`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[IDEAL_GENERATED_INSERT] THEN
    SIMP_TAC[IDEAL_GENERATED_RING_IDEAL; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `m:A->bool` THEN
  ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET] THEN CONJ_TAC THENL
   [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
      check (fun th -> concl th =
       `ideal_generated r ((k:A->bool) UNION (h INSERT set_of_list t)) =
        m`)) THEN
    AP_TERM_TAC THEN SET_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:A->bool`; `{h:A}`]
      KRULL_DIM_QUOTIENT_UNION_GE) THEN
    ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; CARD_SING] THEN
    REWRITE_TAC[SET_RULE `k UNION {h:A} = h INSERT k`] THEN ASM_ARITH_TAC]);;

let REGULAR_LOCAL_RING_REGULAR_SEQUENCE = prove
 (`!r m (l:A list).
        regular_local_ring r /\ maximal_ideal r m /\
        ALL (\a. a IN m) l /\ LENGTH l = krull_dim r /\
        ideal_generated r (set_of_list l) = m
        ==> module_regular_sequence r (ring_module r) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_local_ring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module(r:A ring)`; `l:A list`]
    MODULE_REGULAR_SEQUENCE_ALT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MODULE_RING_MODULE] THEN MATCH_MP_TAC ALL_IMP THEN
    EXISTS_TAC `\a:A. a IN m` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[module_weakly_regular] THEN
    SUBGOAL_THEN
     `{group_id(FST(ring_module r))} = ideal_generated r ({}:A->bool)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP;
                  IDEAL_GENERATED_EMPTY];
      ALL_TAC] THEN
    MATCH_MP_TAC REGULAR_LOCAL_WEAKLY_REGULAR_LEMMA THEN
    EXISTS_TAC `m:A->bool` THEN
    ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; UNION_EMPTY] THEN
    MP_TAC(ISPEC `r:A ring` SYSTEM_OF_PARAMETERS_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `s0:A->bool`) THEN
    MP_TAC(ISPECL [`r:A ring`; `s0:A->bool`; `{}:A->bool`]
      KRULL_DIM_QUOTIENT_PARAMETERS) THEN
    ASM_REWRITE_TAC[EMPTY_SUBSET; CARD_CLAUSES; SUB_0] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_REFL];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `module_ideal_product r (ring_module r) m
        (group_carrier(FST(ring_module r))) SUBSET (m:A->bool)`
    MP_TAC THENL
     [REWRITE_TAC[ring_module; FST] THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
      REWRITE_TAC[GSYM ring_module; SUBMODULE_RING_MODULE;
                  RING_ADDITIVE_GROUP] THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_RMUL];
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN
      UNDISCH_TAC `proper_ideal r (m:A->bool)` THEN
      REWRITE_TAC[proper_ideal] THEN SET_TAC[]]]);;

let MODULE_FINITE_BASIS_REGULAR_LOCAL_RING = prove
 (`!r m (M:B group#(A->B->B)) l.
        regular_local_ring r /\ maximal_ideal r m /\
        module r M /\ finitely_generated_module r M /\
        ALL (\a. a IN m) l /\ LENGTH l = krull_dim r /\
        ideal_generated r (set_of_list l) = m /\
        module_weakly_regular r M l
        ==> ?s. FINITE s /\ module_basis r M s`,
  REWRITE_TAC[FORALL_PAIR_THM; regular_local_ring] THEN
  MESON_TAC[MODULE_FINITE_BASIS_REGULAR_SEQUENCE]);;

(* ------------------------------------------------------------------------- *)
(* Power series. For r local with maximal ideal m generated by g, the        *)
(* maximal ideal of powser_ring r {v} is generated by poly_var r v and the   *)
(* constants in g (POWSER_RING_MAXIMAL_IDEAL_GENERATORS). So r[[v]] is       *)
(* regular of dimension d + 1 as soon as its dimension is at least d + 1     *)
(* (REGULAR_LOCAL_POWSER_RING). That lower bound is from dimension.ml.       *)
(* ------------------------------------------------------------------------- *)

let POWSER_RING_MAXIMAL_IDEAL_GENERATORS = prove
 (`!r m (g:A->bool) (v:V).
        local_ring r /\ maximal_ideal r m /\ g SUBSET m /\
        ideal_generated r g = m
        ==> maximal_ideal (powser_ring r {v})
             (ideal_generated (powser_ring r {v})
               (poly_var r v INSERT IMAGE (poly_const r) g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `local_ring(powser_ring (r:A ring) {v:V})` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOCAL_POWSER_RING]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring] o
    check (fun th ->
      concl th = `local_ring(powser_ring (r:A ring) {v:V})`)) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:((V->num)->A)->bool` o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ideal_generated (powser_ring r {v:V})
      (poly_var r v INSERT IMAGE (poly_const r) g) =
    (M:((V->num)->A)->bool)`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `!c:A. c IN ring_carrier r ==> (~ring_unit r c <=> c IN m)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] LOCAL_RING_JACOBSON_RADICAL) THEN
    ASM_SIMP_TAC[JACOBSON_RADICAL_LOCAL_RING] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN M <=>
        p IN ring_carrier(powser_ring r {v:V}) /\
        (p:(V->num)->A) monomial_1 IN m`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (r:A ring) {v:V}`;
                   `M:((V->num)->A)->bool`] LOCAL_RING_JACOBSON_RADICAL) THEN
    ASM_SIMP_TAC[JACOBSON_RADICAL_LOCAL_RING; RING_UNIT_POWSER_RING] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    X_GEN_TAC `p:(V->num)->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(p:(V->num)->A) IN ring_carrier(powser_ring r {v:V})` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(powser_ring r {v:V})` THEN
    SIMP_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var (r:A ring) v INSERT IMAGE (poly_const r) (g:A->bool) SUBSET
    ring_carrier(powser_ring r {v:V})`
  ASSUME_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; POWSER_VAR;
                POWSER_CONST; IN_SING] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[POWSER_VAR; POWSER_CONST; IN_SING] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[poly_var] THEN
      SUBGOAL_THEN `~(monomial_1 = monomial_var(v:V))`
       (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[monomial_1; monomial_var; FUN_EQ_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `v:V`) THEN REWRITE_TAC[] THEN ARITH_TAC;
        ASM_SIMP_TAC[IN_RING_IDEAL_0]];
      REWRITE_TAC[poly_const] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:(V->num)->A` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_powerseries r (p:(V->num)->A) /\ poly_vars r p SUBSET {v:V}`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(powser_ring r {v:V})` THEN
    SIMP_TAC[POWSER_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:(V->num)->A) monomial_1 IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `q = \mm:V->num. (p:(V->num)->A) (monomial_mul mm (monomial_var v))` THEN
  SUBGOAL_THEN `ring_powerseries r (q:(V->num)->A)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_powerseries r (p:(V->num)->A)` THEN
    EXPAND_TAC "q" THEN REWRITE_TAC[ring_powerseries] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `mm:V->num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC INFINITE_SUPERSET THEN
    EXISTS_TAC `monomial_vars(mm:V->num)` THEN
    ASM_REWRITE_TAC[MONOMIAL_VARS_MUL; SUBSET_UNION];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:(V->num)->A) IN ring_carrier(powser_ring r {v})`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POWSER_RING; IN_ELIM_THM] THEN
    REWRITE_TAC[poly_vars; UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `mm:V->num` THEN EXPAND_TAC "q" THEN REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `poly_vars r (p:(V->num)->A) SUBSET {v}` THEN
    REWRITE_TAC[poly_vars; UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
    DISCH_THEN(MP_TAC o SPEC `monomial_mul mm (monomial_var(v:V))`) THEN
    ASM_REWRITE_TAC[MONOMIAL_VARS_MUL] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p = ring_add (powser_ring r {v}) (poly_const r (p monomial_1))
         (ring_mul (powser_ring r {v}) (poly_var r v) (q:(V->num)->A))`
  SUBST1_TAC THENL
   [REWRITE_TAC[POWSER_RING] THEN ASM_SIMP_TAC[POWSER_VAR_MUL] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `mm:V->num` THEN
    REWRITE_TAC[poly_add; poly_const] THEN EXPAND_TAC "q" THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `mm = (monomial_1:V->num)` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `~monomial_divides (monomial_var(v:V)) monomial_1`
       (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[MONOMIAL_VAR_DIVIDES; monomial_vars; monomial_1;
                    IN_ELIM_THM];
        ASM_SIMP_TAC[RING_ADD_RZERO]];
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN
       `monomial_mul (monomial_div mm (monomial_var v)) (monomial_var v) =
        (mm:V->num)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `monomial_divides (monomial_var(v:V)) mm` THEN
        REWRITE_TAC[monomial_mul; monomial_div; monomial_var;
                    monomial_divides; FUN_EQ_THM] THEN
        DISCH_TAC THEN X_GEN_TAC `i:V` THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `i:V`) THEN
        COND_CASES_TAC THEN ARITH_TAC;
        MATCH_MP_TAC(GSYM RING_ADD_LZERO) THEN
        ASM_SMT_TAC[ring_powerseries]];
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_0] THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      UNDISCH_TAC `~monomial_divides (monomial_var(v:V)) mm` THEN
      REWRITE_TAC[MONOMIAL_VAR_DIVIDES] THEN
      SUBGOAL_THEN `monomial_vars (mm:V->num) SUBSET {v}` MP_TAC THENL
       [UNDISCH_TAC `poly_vars r (p:(V->num)->A) SUBSET {v}` THEN
        REWRITE_TAC[poly_vars; UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `~(mm = (monomial_1:V->num))` THEN
      REWRITE_TAC[GSYM MONOMIAL_VARS_EQ_EMPTY] THEN SET_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `J = ideal_generated (powser_ring r {v:V})
          (poly_var r v INSERT IMAGE (poly_const r) (g:A->bool))` THEN
  SUBGOAL_THEN `ring_ideal (powser_ring r {v:V}) (J:((V->num)->A)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `powser_ring (r:A ring) {v:V}`;
                   `poly_const r:A->(V->num)->A`; `g:A->bool`]
      IDEAL_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET_TRANS]; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`powser_ring (r:A ring) {v:V}`;
                   `IMAGE (poly_const r:A->(V->num)->A) g`;
                   `poly_var (r:A ring) (v:V) INSERT IMAGE (poly_const r) g`]
      IDEAL_GENERATED_MONO) THEN
    ASM_REWRITE_TAC[SET_RULE `(s:((V->num)->A)->bool) SUBSET a INSERT s`] THEN
    UNDISCH_TAC `(p:(V->num)->A) monomial_1 IN m` THEN SET_TAC[];
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "J" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_INSERT]]);;

let REGULAR_LOCAL_POWSER_RING = prove
 (`!(r:A ring) (v:V).
        regular_local_ring r /\
        krull_dim r + 1 <= krull_dim(powser_ring r {v})
        ==> regular_local_ring(powser_ring r {v}) /\
            krull_dim(powser_ring r {v}) = krull_dim r + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_local_ring]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring] o
    check (fun th -> concl th = `local_ring(r:A ring)`)) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:A->bool` o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] REGULAR_LOCAL_RING_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(g:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET;
                  SUBSET_TRANS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `g:A->bool`; `v:V`]
    POWSER_RING_MAXIMAL_IDEAL_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(poly_var r (v:V) INSERT IMAGE (poly_const r) (g:A->bool)) /\
    CARD(poly_var r (v:V) INSERT IMAGE (poly_const r) g) <= CARD g + 1`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; CARD_CLAUSES;
             ASSUME `FINITE(g:A->bool)`] THEN
    MP_TAC(ISPECL [`poly_const r:A->(V->num)->A`; `g:A->bool`]
      CARD_IMAGE_LE) THEN
    REWRITE_TAC[ASSUME `FINITE(g:A->bool)`] THEN
    COND_CASES_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `t = poly_var r (v:V) INSERT IMAGE (poly_const r) (g:A->bool)` THEN
  SUBGOAL_THEN `t SUBSET ring_carrier(powser_ring (r:A ring) {v:V})`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; POWSER_VAR;
                POWSER_CONST; IN_SING] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`powser_ring (r:A ring) {v:V}`;
    `ideal_generated (powser_ring (r:A ring) {v:V}) t`; `t:((V->num)->A)->bool`]
   REGULAR_LOCAL_RING_GENERATORS_LE) THEN
  ASM_SIMP_TAC[NOETHERIAN_POWSER_RING; LOCAL_POWSER_RING; FINITE_SING;
               IDEAL_GENERATED_SUBSET_CARRIER_SUBSET] THEN
  ANTS_TAC THENL
   [ASM_ARITH_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Regularity of power series. REGULAR_LOCAL_POWSER_RING_SING uses the       *)
(* dimension of r[[v]] from dimension.ml (KRULL_DIM_POWSER_RING_LOCAL).      *)
(* Regularity is invariant under ring isomorphism                            *)
(* (ISOMORPHIC_RING_REGULAR_LOCAL), so ISOMORPHIC_RING_POWSER_POWSER gives   *)
(* the finite case by induction (REGULAR_LOCAL_POWSER_RING_FINITE). A local  *)
(* PID that is not a field, i.e. ANT's DVR, is regular of dimension 1        *)
(* (REGULAR_LOCAL_RING_PID).                                                 *)
(* ------------------------------------------------------------------------- *)

let REGULAR_LOCAL_POWSER_RING_SING = prove
 (`!(r:A ring) (v:V).
        regular_local_ring r
        ==> regular_local_ring(powser_ring r {v}) /\
            krull_dim(powser_ring r {v}) = krull_dim r + 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC REGULAR_LOCAL_POWSER_RING THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_local_ring]) THEN
  MP_TAC(ISPEC `r:A ring` KRULL_DIM_POWSER_RING_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `{v:V}`) THEN
  REWRITE_TAC[FINITE_SING; CARD_SING] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LE_REFL]);;

let ISOMORPHIC_RING_REGULAR_LOCAL = prove
 (`!(r:A ring) (r':B ring).
        r isomorphic_ring r'
        ==> (regular_local_ring r <=> regular_local_ring r')`,
  let lemma = prove
   (`!(r:A ring) (r':B ring).
        r isomorphic_ring r' /\ regular_local_ring r
        ==> regular_local_ring r'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_local_ring]) THEN
    SUBGOAL_THEN
     `noetherian_ring(r':B ring) /\ local_ring r' /\
      krull_dim r' = krull_dim(r:A ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ISOMORPHIC_RING_NOETHERIANNESS; ISOMORPHIC_RING_LOCALITY;
                    ISOMORPHIC_RING_KRULL_DIM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `f:A->B` o
      GEN_REWRITE_RULE I [isomorphic_ring]) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring] o
      check (fun th -> concl th = `local_ring(r:A ring)`)) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:A->bool` o CONJUNCT1) THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] REGULAR_LOCAL_RING_GENERATORS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r /\ s SUBSET ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET;
                    SUBSET_TRANS];
      ALL_TAC] THEN
    SUBGOAL_THEN `ideal_generated r' (IMAGE (f:A->B) s) = IMAGE f m`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE;
                    RING_ISOMORPHISM_IMP_EPIMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `CARD(IMAGE (f:A->B) s) = CARD s` ASSUME_TAC THENL
     [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_isomorphism(r,r') (f:A->B)` THEN
      REWRITE_TAC[RING_ISOMORPHISM] THEN
      UNDISCH_TAC `(s:A->bool) SUBSET ring_carrier r` THEN
      MESON_TAC[SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r':B ring`; `IMAGE (f:A->B) m`]
      REGULAR_LOCAL_RING_GENERATORS) THEN
    ASM_SIMP_TAC[MAXIMAL_IDEAL_ISOMORPHIC_IMAGE_EQ] THEN
    DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `IMAGE (f:A->B) s` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_SUBSET]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r':B ring`; `r:A ring`] lemma) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`] lemma) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`] ISOMORPHIC_RING_SYM) THEN
  ASM_MESON_TAC[]);;

let REGULAR_LOCAL_POWSER_RING_FINITE = prove
 (`!(r:A ring) (s:V->bool).
        regular_local_ring r /\ FINITE s
        ==> regular_local_ring(powser_ring r s) /\
            krull_dim(powser_ring r s) = krull_dim r + CARD s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_local_ring]) THEN
    MP_TAC(ISPEC `r:A ring` KRULL_DIM_POWSER_RING_LOCAL) THEN
    ASM_SIMP_TAC[]] THEN
  UNDISCH_TAC `FINITE(s:V->bool)` THEN SPEC_TAC(`s:V->bool`,`s:V->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (r:A ring) ({}:V->bool)`; `r:A ring`]
      ISOMORPHIC_RING_REGULAR_LOCAL) THEN
    ASM_REWRITE_TAC[ISOMORPHIC_POWSER_RING_TRIVIAL];
    MAP_EVERY X_GEN_TAC [`v:V`; `s:V->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `{v:V}`]
      ISOMORPHIC_RING_POWSER_POWSER) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SET_RULE `s UNION {v:V} = v INSERT s`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_REGULAR_LOCAL) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`; `v:V`]
      REGULAR_LOCAL_POWSER_RING_SING) THEN
    ASM_SIMP_TAC[]]);;

let REGULAR_LOCAL_RING_PID = prove
 (`!r:A ring.
        PID r /\ local_ring r /\ ~field r
        ==> regular_local_ring r /\ krull_dim r = 1`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_NOETHERIAN_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring] o
    check (fun th -> concl th = `local_ring(r:A ring)`)) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:A->bool` o CONJUNCT1) THEN
  SUBGOAL_THEN `?a:A. a IN ring_carrier r /\ ideal_generated r {a} = m`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `PID(r:A ring)` THEN REWRITE_TAC[PID; principal_ideal] THEN
    ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN m` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ideal_generated r {a:A} = m`)) THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `{a:A}`]
    KRULL_DIM_LOCAL_LE_GENERATORS_MAXIMAL) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; CARD_SING] THEN STRIP_TAC THEN
  SUBGOAL_THEN `krull_dim(r:A ring) = 1` ASSUME_TAC THENL
   [MP_TAC(ISPEC `r:A ring` INTEGRAL_DOMAIN_KRULL_DIM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `{a:A}`]
    REGULAR_LOCAL_RING_GENERATORS_LE) THEN
  ASM_SIMP_TAC[FINITE_SING; SING_SUBSET; CARD_SING; LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Depth of the ring. A regular element modulo j lies in no minimal prime    *)
(* over j, since those are associated primes of r/j                          *)
(* (MINIMAL_PRIME_OVER_REGULAR_ELEMENT, primary.ml). So cutting by it lowers *)
(* the dimension of r/(t) by at least 1                                      *)
(* (KRULL_DIM_QUOTIENT_REGULAR_ELEMENT, dimension.ml): a chain in r/(a,t) is *)
(* extended by a minimal prime below its bottom. Hence a weakly regular      *)
(* sequence in m has length at most krull_dim r, and the depth of r at m is  *)
(* finite and at most krull_dim r (MODULE_DEPTH_LE_KRULL_DIM).               *)
(* ------------------------------------------------------------------------- *)

let REGULAR_SEQUENCE_LENGTH_LEMMA = prove
 (`!(l:A list) r m k.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        FINITE k /\ k SUBSET m /\ ALL (\a. a IN m) l /\
        module_weakly_regular_from r (ring_module r) (ideal_generated r k) l
        ==> LENGTH l <= krull_dim(quotient_ring r (ideal_generated r k))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LE_0] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `m:A->bool`; `k:A->bool`] THEN
  REWRITE_TAC[ALL; module_weakly_regular_from] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_regular_mod] o
    check (fun th -> can (find_term ((=) `module_regular_mod:A ring->
      (A group#(A->A->A))->(A->bool)->A->bool`)) (concl th))) THEN
  REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r (k:A->bool)`; `h:A`]
    RING_MODULE_SETMUL_IDEAL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  SUBGOAL_THEN
   `ideal_generated r ((h:A) INSERT ideal_generated r k) =
    ideal_generated r (h INSERT k)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ONCE_REWRITE_TAC[IDEAL_GENERATED_INSERT] THEN
    SIMP_TAC[IDEAL_GENERATED_RING_IDEAL; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`r:A ring`; `m:A->bool`; `(h:A) INSERT k`]) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:A->bool`; `h:A`]
    KRULL_DIM_QUOTIENT_REGULAR_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let REGULAR_SEQUENCE_LENGTH_LE_KRULL_DIM = prove
 (`!r m (l:A list).
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        ALL (\a. a IN m) l /\ module_weakly_regular r (ring_module r) l
        ==> LENGTH l <= krull_dim r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A list`; `r:A ring`; `m:A->bool`; `{}:A->bool`]
    REGULAR_SEQUENCE_LENGTH_LEMMA) THEN
  UNDISCH_TAC `module_weakly_regular r (ring_module r) (l:A list)` THEN
  REWRITE_TAC[module_weakly_regular] THEN
  SUBGOAL_THEN
   `{group_id(FST(ring_module r))} = ideal_generated r ({}:A->bool)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP; IDEAL_GENERATED_EMPTY];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET] THEN
  MP_TAC(ISPEC `r:A ring` SYSTEM_OF_PARAMETERS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `s0:A->bool`) THEN
  MP_TAC(ISPECL [`r:A ring`; `s0:A->bool`; `{}:A->bool`]
    KRULL_DIM_QUOTIENT_PARAMETERS) THEN
  ASM_REWRITE_TAC[EMPTY_SUBSET; CARD_CLAUSES; SUB_0] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let MODULE_DEPTH_LE_KRULL_DIM = prove
 (`!r m:A->bool.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m
        ==> finite_module_depth r (ring_module r) m /\
            module_depth r (ring_module r) m <= krull_dim r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. module_regular_sequence r (ring_module r) l /\ ALL (\a:A. a IN m) l
        ==> LENGTH l <= krull_dim r`
  ASSUME_TAC THENL
   [REWRITE_TAC[module_regular_sequence] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REGULAR_SEQUENCE_LENGTH_LE_KRULL_DIM THEN
    EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_module_depth r (ring_module r) (m:A->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[finite_module_depth] THEN
    EXISTS_TAC `krull_dim(r:A ring)` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o MATCH_MP MODULE_DEPTH) THEN
    ASM_REWRITE_TAC[]]);;
