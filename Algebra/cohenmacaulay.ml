(* ========================================================================= *)
(* Cohen-Macaulay modules and the dimension lemmas behind patching.          *)
(*                                                                           *)
(* module_krull_dim r M is the Krull dimension of r/Ann(M), which for M      *)
(* finitely generated is the dimension of its support. Over a Noetherian     *)
(* local ring the depth of a nonzero f.g. module is at most its dimension    *)
(* (MODULE_DEPTH_LE_MODULE_KRULL_DIM, Matsumura 17.2), maximal regular       *)
(* sequences in an ideal have equal length (Rees,                            *)
(* MODULE_MAXIMAL_REGULAR_LENGTH), and a system of parameters of a           *)
(* Cohen-Macaulay module is a regular sequence (Matsumura 17.4).             *)
(* cohen_macaulay_module and maximal_cohen_macaulay_module record equality   *)
(* of depth and dimension; a maximal Cohen-Macaulay module over a regular    *)
(* local ring is free (MAXIMAL_COHEN_MACAULAY_REGULAR_LOCAL_FREE). The       *)
(* patching numerology: a surjection from a regular local power series ring  *)
(* onto a nontrivial ring of at least its dimension is an isomorphism        *)
(* (POWSER_RING_EPIMORPHISM_REGULAR).                                        *)
(* ========================================================================= *)

needs "Algebra/regular.ml";;

(* ------------------------------------------------------------------------- *)
(* Dimension of a module. KRULL_DIM_QUOTIENT_AVOIDING (dimension.ml) is the  *)
(* dimension drop for ideals j SUBSET k SUBSET m: if a IN k lies in no       *)
(* minimal prime over j, then dim r/k + 1 <= dim r/j, by extending a chain   *)
(* above k with a minimal prime over j below its bottom.                     *)
(* MODULE_ANNIHILATOR_QUOTIENT_MODULE (modules.ml) identifies Ann(M/n) with  *)
(* {a | a M SUBSET n}.                                                       *)
(* ------------------------------------------------------------------------- *)

let module_krull_dim = new_definition
 `module_krull_dim r (M:B group#(A->B->B)) =
        krull_dim(quotient_ring r (module_annihilator r M))`;;

let finite_module_krull_dim = new_definition
 `finite_module_krull_dim r (M:B group#(A->B->B)) <=>
        finite_krull_dim(quotient_ring r (module_annihilator r M))`;;

let MODULE_KRULL_DIM_LE = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finite_krull_dim r
        ==> finite_module_krull_dim r M /\ module_krull_dim r M <= krull_dim r`,
  SIMP_TAC[module_krull_dim; finite_module_krull_dim; KRULL_DIM_QUOTIENT_RING;
           RING_IDEAL_MODULE_ANNIHILATOR]);;

let FINITE_MODULE_KRULL_DIM_NOETHERIAN_LOCAL = prove
 (`!r (M:B group#(A->B->B)).
        noetherian_ring r /\ local_ring r /\ module r M
        ==> finite_module_krull_dim r M`,
  MESON_TAC[MODULE_KRULL_DIM_LE; FINITE_KRULL_DIM_NOETHERIAN_LOCAL]);;

let MODULE_KRULL_DIM_RING_MODULE = prove
 (`!r:A ring.
        (finite_module_krull_dim r (ring_module r) <=> finite_krull_dim r) /\
        module_krull_dim r (ring_module r) = krull_dim r`,
  GEN_TAC THEN
  REWRITE_TAC[module_krull_dim; finite_module_krull_dim;
              MODULE_ANNIHILATOR_RING_MODULE] THEN
  MATCH_MP_TAC ISOMORPHIC_RING_KRULL_DIM THEN
  REWRITE_TAC[QUOTIENT_RING_ZERO_ISOMORPHIC]);;

let MODULE_KRULL_DIM_QUOTIENT_RING_MODULE = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> (finite_module_krull_dim r (quotient_module (ring_module r) j) <=>
             finite_krull_dim(quotient_ring r j)) /\
            module_krull_dim r (quotient_module (ring_module r) j) =
            krull_dim(quotient_ring r j)`,
  SIMP_TAC[module_krull_dim; finite_module_krull_dim;
           MODULE_ANNIHILATOR_QUOTIENT_RING]);;

(* ------------------------------------------------------------------------- *)
(* Depth and dimension. An element regular on M/n lies in no minimal prime   *)
(* over Ann(M/n), since those are associated primes of M/n                   *)
(* (MODULE_REGULAR_MOD_MINIMAL_PRIME, regular.ml). So dim M/(n + aM) + 1 <=  *)
(* dim M/n (MODULE_KRULL_DIM_QUOTIENT_REGULAR), and by induction along the   *)
(* sequence, depth M <= dim M for a nonzero f.g. M over a Noetherian local   *)
(* ring.                                                                     *)
(* ------------------------------------------------------------------------- *)

let MODULE_KRULL_DIM_QUOTIENT_REGULAR = prove
 (`!r m (M:B group#(A->B->B)) n a.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        module r M /\ finitely_generated_module r M /\ submodule r M n /\
        ~(n = group_carrier(FST M)) /\ a IN m /\ module_regular_mod r M n a
        ==> module_krull_dim r
             (quotient_module M
               (group_setmul (FST M) n
                 (IMAGE (SND M a) (group_carrier(FST M))))) + 1 <=
            module_krull_dim r (quotient_module M n)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`; `n:B->bool`; `a:A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`;
                 `n:B->bool`; `a:A`] MODULE_SETMUL_IMAGE_SMUL_PROPER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `a:A`]
    SUBMODULE_SETMUL_IMAGE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `n' = group_setmul G n (IMAGE ((e:A->B->B) a) (group_carrier G))` THEN
  SUBGOAL_THEN
   `(n:B->bool) SUBSET n' /\
    !x. x IN group_carrier G ==> (e:A->B->B) a x IN n'`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(n:B->bool) subgroup_of G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
    EXPAND_TAC "n'" THEN
    REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM; IN_IMAGE] THEN
    CONJ_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THENL
     [MAP_EVERY EXISTS_TAC [`x:B`; `group_id G:B`] THEN
      SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID] THEN EXISTS_TAC `group_id G:B` THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID th]) THEN
      REWRITE_TAC[GROUP_ID];
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `(e:A->B->B) a x`] THEN
      MODULE_ASM_SIMP_TAC[GROUP_MUL_LID] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[subgroup_of];
        EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[module_krull_dim] THEN
  MATCH_MP_TAC KRULL_DIM_QUOTIENT_AVOIDING THEN
  MAP_EVERY EXISTS_TAC [`m:A->bool`; `a:A`] THEN
  ASM_SIMP_TAC[RING_IDEAL_MODULE_ANNIHILATOR; MODULE_QUOTIENT_MODULE] THEN
  ASM_SIMP_TAC[MODULE_ANNIHILATOR_QUOTIENT_MODULE; FST; SND] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(n:B->bool) SUBSET n'` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    SUBGOAL_THEN
     `proper_ideal r
       (module_annihilator r (quotient_module (G,(e:A->B->B)) n'))`
    MP_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `n':B->bool`]
        QUOTIENT_MODULE_TRIVIAL) THEN
      ASM_SIMP_TAC[PROPER_MODULE_ANNIHILATOR; MODULE_QUOTIENT_MODULE; FST];
      ASM_SIMP_TAC[MODULE_ANNIHILATOR_QUOTIENT_MODULE; FST; SND]] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MAXIMAL_SUPERIDEAL_EXISTS) THEN
    DISCH_THEN(X_CHOOSE_THEN `m':A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `m':A->bool = m` (fun th -> ASM_SMT_TAC[th]) THEN
    UNDISCH_TAC `local_ring(r:A ring)` THEN
    REWRITE_TAC[local_ring; EXISTS_UNIQUE_THM] THEN ASM_SMT_TAC[];
    ASM_REWRITE_TAC[IN_ELIM_THM];
    X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_REGULAR_MOD_MINIMAL_PRIME THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `(G:B group,(e:A->B->B))`; `n:B->bool`] THEN
    ASM_SIMP_TAC[MODULE_ANNIHILATOR_QUOTIENT_MODULE; FST; SND]]);;

let MODULE_REGULAR_SEQUENCE_LENGTH_LEMMA = prove
 (`!(l:A list) r m (M:B group#(A->B->B)) n.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        module r M /\ finitely_generated_module r M /\ submodule r M n /\
        ~(n = group_carrier(FST M)) /\ ALL (\a. a IN m) l /\
        module_weakly_regular_from r M n l
        ==> LENGTH l <= module_krull_dim r (quotient_module M n)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LE_0] THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`; `n:B->bool`] THEN
  REWRITE_TAC[ALL; module_weakly_regular_from; FST; SND] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(h:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `(G:B group,(e:A->B->B))`;
                 `n:B->bool`; `h:A`] MODULE_KRULL_DIM_QUOTIENT_REGULAR) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`r:A ring`; `m:A->bool`; `(G:B group,(e:A->B->B))`;
    `group_setmul G n (IMAGE ((e:A->B->B) h) (group_carrier G))`]) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ASM_SIMP_TAC[SUBMODULE_SETMUL_IMAGE_SMUL] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`;
                 `n:B->bool`; `h:A`] MODULE_SETMUL_IMAGE_SMUL_PROPER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let MODULE_DEPTH_LE_MODULE_KRULL_DIM = prove
 (`!r m (M:B group#(A->B->B)).
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        module r M /\ finitely_generated_module r M /\
        ~(group_carrier(FST M) = {group_id(FST M)})
        ==> finite_module_depth r M m /\
            module_depth r M m <= module_krull_dim r M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. module_regular_sequence r M l /\ ALL (\a:A. a IN m) l
        ==> LENGTH l <= module_krull_dim r (M:B group#(A->B->B))`
  ASSUME_TAC THENL
   [REWRITE_TAC[module_regular_sequence; module_weakly_regular] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:A list`; `r:A ring`; `m:A->bool`;
                   `M:B group#(A->B->B)`;
                   `{group_id(FST(M:B group#(A->B->B)))}`]
      MODULE_REGULAR_SEQUENCE_LENGTH_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `submodule r (M:B group#(A->B->B)) {group_id(FST M)}`
    ASSUME_TAC THENL
     [UNDISCH_TAC `module r (M:B group#(A->B->B))` THEN
      SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; FST; SUBMODULE_TRIVIAL];
      ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[module_krull_dim] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[MODULE_ANNIHILATOR_QUOTIENT_MODULE; MODULE_ANNIHILATOR_ALT;
                 IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_module_depth r (M:B group#(A->B->B)) m` ASSUME_TAC THENL
   [REWRITE_TAC[finite_module_depth] THEN
    EXISTS_TAC `module_krull_dim r (M:B group#(A->B->B))` THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o MATCH_MP MODULE_DEPTH) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Cohen-Macaulay modules and the patching numerology. A proper nonzero      *)
(* ideal of a Noetherian local domain lowers the dimension                   *)
(* (KRULL_DIM_QUOTIENT_DOMAIN_LT), so a surjection from such a domain onto a *)
(* nontrivial ring of at least its dimension is an isomorphism               *)
(* (RING_EPIMORPHISM_KRULL_DIM_ISOMORPHISM; both in dimension.ml); with      *)
(* REGULAR_LOCAL_POWSER_RING_FINITE this gives the numerology for            *)
(* O[[x_1..x_g]]. A regular local ring is maximal Cohen-Macaulay over        *)
(* itself, and an MCM module is CM of dimension krull_dim r.                 *)
(* ------------------------------------------------------------------------- *)

let POWSER_RING_EPIMORPHISM_REGULAR = prove
 (`!(r:A ring) (s:V->bool) (r':B ring) f.
        regular_local_ring r /\ FINITE s /\
        ring_epimorphism(powser_ring r s,r') f /\ ~trivial_ring r' /\
        krull_dim r + CARD s <= krull_dim r'
        ==> ring_isomorphism(powser_ring r s,r') f /\ regular_local_ring r'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`] REGULAR_LOCAL_POWSER_RING_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_isomorphism(powser_ring r s,r') (f:((V->num)->A)->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_EPIMORPHISM_KRULL_DIM_ISOMORPHISM THEN
    ASM_SIMP_TAC[REGULAR_LOCAL_RING_DOMAIN] THEN
    ASM_MESON_TAC[regular_local_ring];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`; `r':B ring`]
    ISOMORPHIC_RING_REGULAR_LOCAL) THEN
  ASM_MESON_TAC[RING_ISOMORPHISM_IMP_ISOMORPHIC]);;

let cohen_macaulay_module = new_definition
 `cohen_macaulay_module r (M:B group#(A->B->B)) <=>
        group_carrier(FST M) = {group_id(FST M)} \/
        module_depth r M (@m. maximal_ideal r m) = module_krull_dim r M`;;

let maximal_cohen_macaulay_module = new_definition
 `maximal_cohen_macaulay_module r (M:B group#(A->B->B)) <=>
        ~(group_carrier(FST M) = {group_id(FST M)}) /\
        module_depth r M (@m. maximal_ideal r m) = krull_dim r`;;

let MAXIMAL_COHEN_MACAULAY_IMP_COHEN_MACAULAY = prove
 (`!r (M:B group#(A->B->B)).
        noetherian_ring r /\ local_ring r /\ module r M /\
        finitely_generated_module r M /\ maximal_cohen_macaulay_module r M
        ==> cohen_macaulay_module r M /\ module_krull_dim r M = krull_dim r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[maximal_cohen_macaulay_module; cohen_macaulay_module] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring] o
    check (fun th -> concl th = `local_ring(r:A ring)`)) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:A->bool` o CONJUNCT1) THEN
  SUBGOAL_THEN `(@m. maximal_ideal r m) = (m:A->bool)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `local_ring(r:A ring)` THEN
    REWRITE_TAC[local_ring; EXISTS_UNIQUE_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `M:B group#(A->B->B)`]
    MODULE_DEPTH_LE_MODULE_KRULL_DIM) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_KRULL_DIM_LE) THEN
  ASM_SIMP_TAC[FINITE_KRULL_DIM_NOETHERIAN_LOCAL] THEN ARITH_TAC);;

let REGULAR_LOCAL_RING_MAXIMAL_COHEN_MACAULAY = prove
 (`!r:A ring.
        regular_local_ring r
        ==> maximal_cohen_macaulay_module r (ring_module r)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_local_ring]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring] o
    check (fun th -> concl th = `local_ring(r:A ring)`)) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:A->bool`) ASSUME_TAC) THEN
  REWRITE_TAC[maximal_cohen_macaulay_module] THEN
  SUBGOAL_THEN `(@m. maximal_ideal r m) = (m:A->bool)` SUBST1_TAC THENL
   [MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN
    DISCH_TAC THEN
    MP_TAC(ISPEC `r:A ring` MAXIMAL_IDEAL_EXISTS) THEN
    REWRITE_TAC[trivial_ring] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] MODULE_DEPTH_LE_KRULL_DIM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] REGULAR_LOCAL_RING_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `s:A->bool` LIST_OF_SET_PROPERTIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `list_of_set(s:A->bool)`]
    REGULAR_LOCAL_RING_REGULAR_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM; GSYM IN_SET_OF_LIST] THEN ASM SET_TAC[];
    DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP MODULE_DEPTH) THEN
  DISCH_THEN(MP_TAC o SPEC `list_of_set(s:A->bool)`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM; GSYM IN_SET_OF_LIST] THEN ASM SET_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Maximal regular sequences have equal length (Rees). Congruences modulo n  *)
(* are taken through right cosets (RIGHT_COSET_SMUL_CONG and                 *)
(* IN_SETMUL_IMAGE_SMUL_COSET of modules.ml, REGULAR_MOD_COSET_CANCEL of     *)
(* regular.ml). MODULE_SOCLE_TRANSFER: for x and y regular modulo n, j       *)
(* consists of zero divisors modulo n + xM iff it does modulo n + yM. With   *)
(* an element regular modulo finitely many submodules                        *)
(* (MODULE_REGULAR_MOD_AVOIDANCE, regular.ml) and the permutation of regular *)
(* sequences, MODULE_MAXIMAL_REGULAR_LENGTH bounds every regular sequence in *)
(* j by a maximal one. So depth drops by at most 1 modulo a regular element  *)
(* (MODULE_REGULAR_SEQUENCE_DROP).                                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_SOCLE_TRANSFER = prove
 (`!r G (e:A->B->B) n j x y.
        module r (G,e) /\ submodule r (G,e) n /\ j SUBSET ring_carrier r /\
        x IN j /\ y IN j /\
        module_regular_mod r (G,e) n x /\ module_regular_mod r (G,e) n y /\
        (?z. z IN group_carrier G /\
             ~(z IN group_setmul G n (IMAGE (e x) (group_carrier G))) /\
             !a. a IN j
                 ==> e a z IN group_setmul G n (IMAGE (e x) (group_carrier G)))
        ==> ?w. w IN group_carrier G /\
                ~(w IN group_setmul G n (IMAGE (e y) (group_carrier G))) /\
                !a. a IN j
                    ==> e a w IN
                        group_setmul G n (IMAGE (e y) (group_carrier G))`,
  let MEM t1 t2 =
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`;
                   t1; t2] IN_SETMUL_IMAGE_SMUL_COSET) THEN
    MODULE_ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC
  and SYM t1 t2 t3 =
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
      MODULE_SMUL_SMUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [t1; t2; t3]) THEN
    MODULE_ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC
  and CONG t1 t2 t3 =
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`;
                   t1; t2; t3] RIGHT_COSET_SMUL_CONG) THEN
    MODULE_ASM_SIMP_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r /\ (y:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?w. w IN group_carrier G /\
        right_coset G n ((e:A->B->B) y z) = right_coset G n (e x w)`
  STRIP_ASSUME_TAC THENL
   [MEM `x:A` `(e:A->B->B) y z` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MEM `y:A` `w:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `w':B` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `~(z IN group_setmul G n (IMAGE ((e:A->B->B) x) (group_carrier G)))` THEN
    MEM `x:A` `z:B` THEN REWRITE_TAC[] THEN EXISTS_TAC `w':B` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REGULAR_MOD_COSET_CANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`; `y:A`] THEN
    MODULE_ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS `right_coset G n ((e:A->B->B) x w)` THEN
    ASM_REWRITE_TAC[] THEN SYM `y:A` `x:A` `w':B` THEN
    CONG `x:A` `w:B` `(e:A->B->B) y w'`;
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?v. v IN group_carrier G /\
          right_coset G n ((e:A->B->B) a z) = right_coset G n (e x v)`
    STRIP_ASSUME_TAC THENL
     [MEM `x:A` `(e:A->B->B) a z` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MEM `y:A` `(e:A->B->B) a w` THEN EXISTS_TAC `v:B` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REGULAR_MOD_COSET_CANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`; `x:A`] THEN
    MODULE_ASM_SIMP_TAC[] THEN
    SYM `x:A` `a:A` `w:B` THEN SYM `x:A` `y:A` `v:B` THEN
    TRANS_TAC EQ_TRANS `right_coset G n ((e:A->B->B) a (e y z))` THEN
    CONJ_TAC THENL
     [CONG `a:A` `(e:A->B->B) x w` `(e:A->B->B) y z`;
      SYM `a:A` `y:A` `z:B` THEN
      CONG `y:A` `(e:A->B->B) a z` `(e:A->B->B) x v`]]);;

let MODULE_WEAKLY_REGULAR_FROM_PREFIX = prove
 (`!r (M:B group#(A->B->B)) n l p a q.
        module_weakly_regular_from r M n l /\ l = APPEND p (CONS a q)
        ==> module_regular_mod r M (module_seq_span M n p) a`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  SIMP_TAC[MODULE_WEAKLY_REGULAR_FROM_APPEND; module_weakly_regular_from]);;

let MODULE_MAXIMAL_REGULAR_LENGTH = prove
 (`!k r G (e:A->B->B) j n l l'.
        noetherian_ring r /\ module r (G,e) /\
        finitely_generated_module r (G,e) /\
        ring_ideal r j /\ j SUBSET jacobson_radical r /\
        submodule r (G,e) n /\ LENGTH l = k /\
        module_weakly_regular_from r (G,e) n l /\ ALL (\a. a IN j) l /\
        (!a. a IN j
             ==> ~module_regular_mod r (G,e) (module_seq_span (G,e) n l) a) /\
        module_weakly_regular_from r (G,e) n l' /\ ALL (\a. a IN j) l'
        ==> LENGTH l' <= k`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH_EQ_NIL] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `l:A list = []`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[module_seq_span]) THEN
    DISJ_CASES_THEN2 SUBST_ALL_TAC
     (X_CHOOSE_THEN `h:A` (X_CHOOSE_THEN `t:A list` SUBST_ALL_TAC))
     (ISPEC `l':A list` list_CASES) THEN
    REWRITE_TAC[LENGTH; LE_REFL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[module_weakly_regular_from; ALL]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j SUBSET ring_carrier r /\ jacobson_radical r SUBSET
                ring_carrier(r:A ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; JACOBSON_RADICAL_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPEC `l:A list` LIST_SNOC_EXISTS) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[LENGTH; NOT_SUC]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:A list` (X_CHOOSE_THEN `x:A`
    STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC `l':A list = []` THEN ASM_REWRITE_TAC[LENGTH; LE_0] THEN
  MP_TAC(ISPEC `l':A list` LIST_SNOC_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l0':A list` (X_CHOOSE_THEN `y:A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
    `IMAGE (module_seq_span (G,(e:A->B->B)) n)
       ({p | ?a q. l = APPEND p (CONS a q)} UNION
        {p | ?a q. l' = APPEND p (CONS a q)})`]
   MODULE_REGULAR_MOD_AVOIDANCE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_UNION; FINITE_PROPER_PREFIXES] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_UNION; IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `p:A list` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_TAC `q:A list`)) THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC SUBMODULE_MODULE_SEQ_SPAN THEN ASM_REWRITE_TAC[] THEN
       UNDISCH_TAC `ALL (\a:A. a IN j) l` THEN
       UNDISCH_TAC `ALL (\a:A. a IN j) l'` THEN ASM_REWRITE_TAC[] THEN
       REWRITE_TAC[ALL_APPEND; ALL] THEN
       REPEAT STRIP_TAC THEN MATCH_MP_TAC ALL_IMP THEN
       EXISTS_TAC `\a:A. a IN j` THEN ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
       EXISTS_TAC `a:A` THEN CONJ_TAC THENL
        [UNDISCH_TAC `ALL (\a:A. a IN j) l` THEN
         UNDISCH_TAC `ALL (\a:A. a IN j) l'` THEN ASM_REWRITE_TAC[] THEN
         REWRITE_TAC[ALL_APPEND; ALL] THEN MESON_TAC[];
         MATCH_MP_TAC MODULE_WEAKLY_REGULAR_FROM_PREFIX THEN ASM_SMT_TAC[]]]);
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_UNION; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_regular_mod r (G,(e:A->B->B)) (module_seq_span (G,e) n l0) z /\
    module_regular_mod r (G,e) (module_seq_span (G,e) n l0') z`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `x:A` (concl th))) THEN
      MAP_EVERY EXISTS_TAC [`x:A`; `[]:A list`] THEN REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `y:A` (concl th))) THEN
      MAP_EVERY EXISTS_TAC [`y:A`; `[]:A list`] THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN j /\ ALL (\a:A. a IN j) l0 /\
                ALL (\a:A. a IN j) l0'`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ALL (\a:A. a IN j) l` THEN
    UNDISCH_TAC `ALL (\a:A. a IN j) l'` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ALL_APPEND; ALL] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_weakly_regular_from r (G,(e:A->B->B)) n l0 /\
    module_weakly_regular_from r (G,e) n l0' /\ LENGTH(l0:A list) = k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `module_weakly_regular_from r (G,(e:A->B->B)) n l` THEN
    UNDISCH_TAC `module_weakly_regular_from r (G,(e:A->B->B)) n l'` THEN
    ASM_REWRITE_TAC[MODULE_WEAKLY_REGULAR_FROM_APPEND] THEN
    SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
    UNDISCH_TAC `LENGTH(l:A list) = SUC k` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r /\ (z:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:A) IN j` THEN UNDISCH_TAC `(z:A) IN j` THEN
    UNDISCH_TAC `j SUBSET ring_carrier(r:A ring)` THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `N0 = module_seq_span (G,(e:A->B->B)) n l0` THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) N0` ASSUME_TAC THENL
   [EXPAND_TAC "N0" THEN MATCH_MP_TAC SUBMODULE_MODULE_SEQ_SPAN THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALL_IMP THEN
    EXISTS_TAC `\a:A. a IN j` THEN ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN j ==> ~module_regular_mod r (G,(e:A->B->B))
                     (group_setmul G N0 (IMAGE (e z) (group_carrier G))) a`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
      `group_setmul G N0 (IMAGE ((e:A->B->B) z) (group_carrier G))`;
      `j:A->bool`] MODULE_IDEAL_ZERO_DIVISORS_MOD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBMODULE_SETMUL_IMAGE_SMUL]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC MODULE_SOCLE_TRANSFER THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `x:A`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `module_weakly_regular_from r (G,(e:A->B->B)) n l` THEN
      ASM_REWRITE_TAC[MODULE_WEAKLY_REGULAR_FROM_APPEND] THEN
      SIMP_TAC[module_weakly_regular_from];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
      `group_setmul G N0 (IMAGE ((e:A->B->B) x) (group_carrier G))`;
      `j:A->bool`] MODULE_IDEAL_ZERO_DIVISORS_MOD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBMODULE_SETMUL_IMAGE_SMUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    UNDISCH_TAC
     `!a. a IN j
          ==> ~module_regular_mod r (G,(e:A->B->B))
                (module_seq_span (G,e) n l) a` THEN
    ASM_REWRITE_TAC[MODULE_SEQ_SPAN_APPEND; module_seq_span; FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (\a:A. a IN jacobson_radical r) (APPEND l0 [z]) /\
    ALL (\a:A. a IN jacobson_radical r) (APPEND l0' [z]) /\
    ALL (\a:A. a IN ring_carrier r) (APPEND l0 [z])`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ALL_APPEND; ALL] THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC ALL_IMP THEN EXISTS_TAC `\a:A. a IN j`) THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_weakly_regular_from r (G,(e:A->B->B)) n (CONS z l0) /\
    module_weakly_regular_from r (G,e) n (CONS z l0')`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                     `APPEND l0 [z:A]`; `CONS (z:A) l0`]
        MODULE_WEAKLY_REGULAR_FROM_PERM);
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                     `APPEND l0' [z:A]`; `CONS (z:A) l0'`]
        MODULE_WEAKLY_REGULAR_FROM_PERM)] THEN
    ASM_REWRITE_TAC[REWRITE_RULE[APPEND]
      (ISPECL [`l:A list`; `[z:A]`] PERMUTED_APPEND_SWAP)] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[MODULE_WEAKLY_REGULAR_FROM_APPEND;
                    module_weakly_regular_from];
    REWRITE_TAC[module_weakly_regular_from; FST; SND] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `APPEND l0 [z:A]`; `CONS (z:A) l0`] MODULE_SEQ_SPAN_PERM) THEN
  ASM_REWRITE_TAC[REWRITE_RULE[APPEND]
    (ISPECL [`l:A list`; `[z:A]`] PERMUTED_APPEND_SWAP)] THEN
  DISCH_THEN(MP_TAC o SPEC `n:B->bool`) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    SUBMODULE_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[MODULE_SEQ_SPAN_APPEND; module_seq_span; FST; SND] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
    `group_setmul G n (IMAGE ((e:A->B->B) z) (group_carrier G))`;
    `l0:A list`; `l0':A list`]) THEN
  ASM_SIMP_TAC[SUBMODULE_SETMUL_IMAGE_SMUL] THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(rhs(concl th)) &&
      fst(strip_comb(rhs(concl th))) = `module_seq_span:
        (B group#(A->B->B))->(B->bool)->A list->B->bool`)) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let MODULE_REGULAR_SEQUENCE_DROP = prove
 (`!r m G (e:A->B->B) n x l.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        submodule r (G,e) n /\ ~(n = group_carrier G) /\
        x IN m /\ module_regular_mod r (G,e) n x /\
        module_weakly_regular_from r (G,e) n l /\ ALL (\a. a IN m) l
        ==> ?l'. module_weakly_regular_from r (G,e)
                   (group_setmul G n (IMAGE (e x) (group_carrier G))) l' /\
                 ALL (\a. a IN m) l' /\ LENGTH l <= LENGTH l' + 1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`;
                 `n:B->bool`; `x:A`] MODULE_SETMUL_IMAGE_SMUL_PROPER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `x:A`]
    SUBMODULE_SETMUL_IMAGE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `n' = group_setmul G n (IMAGE ((e:A->B->B) x) (group_carrier G))` THEN
  MP_TAC(ISPEC
   `\k. ?l'. module_weakly_regular_from r (G,(e:A->B->B)) n' l' /\
             ALL (\a:A. a IN m) l' /\ LENGTH l' = k` num_MAX) THEN
  REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`0`; `[]:A list`] THEN
      REWRITE_TAC[module_weakly_regular_from; ALL; LENGTH];
      EXISTS_TAC `module_krull_dim r (quotient_module (G,(e:A->B->B)) n')` THEN
      X_GEN_TAC `k:num` THEN
      DISCH_THEN(X_CHOOSE_THEN `l':A list` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `LENGTH(l':A list) = k`)) THEN
      MATCH_MP_TAC MODULE_REGULAR_SEQUENCE_LENGTH_LEMMA THEN
      EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[FST]];
    DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `l':A list` STRIP_ASSUME_TAC) ASSUME_TAC))] THEN
  EXISTS_TAC `l':A list` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`LENGTH(CONS (x:A) l')`; `r:A ring`; `G:B group`;
                 `e:A->B->B`; `m:A->bool`; `n:B->bool`; `CONS (x:A) l'`;
                 `l:A list`] MODULE_MAXIMAL_REGULAR_LENGTH) THEN
  REWRITE_TAC[LENGTH; module_weakly_regular_from; ALL; module_seq_span;
              FST; SND] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] LOCAL_RING_JACOBSON_RADICAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUBSET_REFL] THEN ANTS_TAC THENL
   [X_GEN_TAC `a:A` THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC k`) THEN REWRITE_TAC[NOT_IMP] THEN
    CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
    EXISTS_TAC `APPEND l' [a:A]` THEN
    ASM_REWRITE_TAC[MODULE_WEAKLY_REGULAR_FROM_APPEND; ALL_APPEND; ALL;
                    LENGTH_APPEND; LENGTH; module_weakly_regular_from] THEN
    ARITH_TAC;
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Associated primes along a regular sequence (Matsumura 17.2, relative      *)
(* form). If x IN m is regular modulo n, each p IN Ass(M/n) lies in some q   *)
(* IN Ass(M/(n + xM)) containing x (ASSOCIATED_PRIMES_QUOTIENT_REGULAR of    *)
(* regular.ml, by Nakayama on the colon {w | p w SUBSET n}). So a weakly     *)
(* regular sequence from n in m has length at most dim r/p for each p IN     *)
(* Ass(M/n). The support step: if Ann(M/n) SUBSET p and x IN p for a prime   *)
(* p, then Ann(M/(n + xM)) SUBSET p                                          *)
(* (MODULE_ANNIHILATOR_QUOTIENT_SETMUL_PRIME).                               *)
(* ------------------------------------------------------------------------- *)

let MODULE_REGULAR_SEQUENCE_LENGTH_ASSOCIATED = prove
 (`!(l:A list) r m G (e:A->B->B) n p.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        submodule r (G,e) n /\ ALL (\a. a IN m) l /\
        module_weakly_regular_from r (G,e) n l /\
        p IN associated_primes r (quotient_module (G,e) n)
        ==> LENGTH l <= krull_dim(quotient_ring r p)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LE_0] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`; `n:B->bool`;
    `p:A->bool`] THEN
  REWRITE_TAC[ALL; module_weakly_regular_from; FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `module_regular_mod r (G,(e:A->B->B)) n h` THEN
    SIMP_TAC[module_regular_mod];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`;
                 `n:B->bool`; `h:A`; `p:A->bool`]
    ASSOCIATED_PRIMES_QUOTIENT_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`;
    `group_setmul G n (IMAGE ((e:A->B->B) h) (group_carrier G))`;
    `q:A->bool`]) THEN
  ASM_SIMP_TAC[SUBMODULE_SETMUL_IMAGE_SMUL] THEN
  SUBGOAL_THEN `prime_ideal r (p:A->bool) /\ prime_ideal r (q:A->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `p IN associated_primes r (quotient_module (G,(e:A->B->B)) n)`;
      UNDISCH_TAC
       `q IN associated_primes r
          (quotient_module (G,(e:A->B->B))
            (group_setmul G n (IMAGE (e h) (group_carrier G))))`] THEN
    SIMP_TAC[IN_ASSOCIATED_PRIMES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `p:A->bool`; `q:A->bool`; `h:A`]
    KRULL_DIM_QUOTIENT_AVOIDING) THEN
  ANTS_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `q:A->bool`]
      LOCAL_RING_PRIME_SUBSET_MAXIMAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `q':A->bool` THEN REWRITE_TAC[minimal_prime_over] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool`) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `h:A`]
    MODULE_REGULAR_MOD_ASSOCIATED_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let MODULE_ANNIHILATOR_QUOTIENT_SETMUL_PRIME = prove
 (`!r G (e:A->B->B) n x p.
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        submodule r (G,e) n /\ x IN ring_carrier r /\ prime_ideal r p /\
        module_annihilator r (quotient_module (G,e) n) SUBSET p /\ x IN p
        ==> module_annihilator r
             (quotient_module (G,e)
               (group_setmul G n (IMAGE (e x) (group_carrier G)))) SUBSET p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `n:B->bool`]
      ABELIAN_GROUP_NORMAL_SUBGROUP) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
      MODULE_IMP_ABELIAN_GROUP) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
      SUBMODULE_IMP_SUBGROUP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `N = quotient_module (G,(e:A->B->B)) n` THEN
  SUBGOAL_THEN
   `module r (N:(B->bool)group#(A->(B->bool)->(B->bool))) /\
    finitely_generated_module r N`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; FINITELY_GENERATED_QUOTIENT_MODULE];
    ALL_TAC] THEN
  ABBREV_TAC `j = ideal_generated r {x:A}` THEN
  SUBGOAL_THEN `ring_ideal r (j:A->bool) /\ x IN j /\ j SUBSET p`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SING_SUBSET; PRIME_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  ABBREV_TAC
   `n2 = module_ideal_product r
          (N:(B->bool)group#(A->(B->bool)->(B->bool)))
          j (group_carrier(FST N))` THEN
  SUBGOAL_THEN
   `submodule r (N:(B->bool)group#(A->(B->bool)->(B->bool))) n2`
  ASSUME_TAC THENL
   [EXPAND_TAC "n2" THEN MATCH_MP_TAC SUBMODULE_MODULE_IDEAL_PRODUCT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `module_annihilator r
     (quotient_module (N:(B->bool)group#(A->(B->bool)->(B->bool))) n2)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN
     `p IN module_support r
        (quotient_module (N:(B->bool)group#(A->(B->bool)->(B->bool))) n2)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`;
        `N:(B->bool)group#(A->(B->bool)->(B->bool))`; `j:A->bool`]
        MODULE_SUPPORT_QUOTIENT_IDEAL_PRODUCT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`r:A ring`;
        `N:(B->bool)group#(A->(B->bool)->(B->bool))`]
        MODULE_SUPPORT_ANNIHILATOR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      MP_TAC(ISPECL [`r:A ring`;
        `quotient_module (N:(B->bool)group#(A->(B->bool)->(B->bool))) n2`]
        MODULE_SUPPORT_ANNIHILATOR) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE;
                     FINITELY_GENERATED_QUOTIENT_MODULE];
        DISCH_THEN SUBST1_TAC THEN SIMP_TAC[IN_ELIM_THM]]]] THEN
  MP_TAC(ISPECL [`r:A ring`; `N:(B->bool)group#(A->(B->bool)->(B->bool))`;
                 `n2:(B->bool)->bool`] MODULE_ANNIHILATOR_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
     `group_setmul G n (IMAGE ((e:A->B->B) x) (group_carrier G))`]
     MODULE_ANNIHILATOR_QUOTIENT_MODULE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_SETMUL_IMAGE_SMUL]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; FST; SND] THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "N" THEN REWRITE_TAC[quotient_module; FST; SND] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:B`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `x:A`;
                 `(e:A->B->B) a z`] IN_SETMUL_IMAGE_SMUL_COSET) THEN
  ANTS_TAC THENL [MODULE_ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:A`; `u:B`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(N:(B->bool)group#(A->(B->bool)->(B->bool)))`;
    `SND(N:(B->bool)group#(A->(B->bool)->(B->bool)))`; `j:A->bool`;
    `group_carrier(FST(N:(B->bool)group#(A->(B->bool)->(B->bool))))`;
    `x:A`; `right_coset G n (u:B)`] MODULE_IDEAL_PRODUCT_INC) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "N" THEN REWRITE_TAC[quotient_module; FST; SND] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `u:B` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Dimension along a sequence and systems of parameters (Matsumura 17.4).    *)
(* For x IN m and n proper, dim M/n <= dim M/(n + xM) + 1                    *)
(* (MODULE_KRULL_DIM_QUOTIENT_ELEMENT): write Ann(M/n) as (t), then use      *)
(* KRULL_DIM_QUOTIENT_UNION_GE and the support step. If dim M/(n + (l)M) +   *)
(* LENGTH l = dim M/n and some weakly regular sequence from n in m has       *)
(* length at least dim M/n, then l is weakly regular from n                  *)
(* (MODULE_WEAKLY_REGULAR_FROM_KRULL_DIM): a zero divisor would lie in some  *)
(* p IN Ass(M/n), and dim r/p < dim M/n. A system of parameters of M is a    *)
(* list in m of length dim M with dim M/(l)M = 0. For M Cohen-Macaulay every *)
(* one is weakly regular, and a regular sequence if M is nonzero.            *)
(* ------------------------------------------------------------------------- *)

let MODULE_KRULL_DIM_QUOTIENT_ELEMENT = prove
 (`!r m G (e:A->B->B) n x.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        submodule r (G,e) n /\ ~(n = group_carrier G) /\ x IN m
        ==> module_krull_dim r (quotient_module (G,e) n) <=
            module_krull_dim r
             (quotient_module (G,e)
               (group_setmul G n (IMAGE (e x) (group_carrier G)))) + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] MAXIMAL_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `n' = group_setmul G n (IMAGE ((e:A->B->B) x) (group_carrier G))` THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) n'` ASSUME_TAC THENL
   [EXPAND_TAC "n'" THEN MATCH_MP_TAC SUBMODULE_SETMUL_IMAGE_SMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[module_krull_dim] THEN
  SUBGOAL_THEN
   `ring_ideal r
      (module_annihilator r (quotient_module (G,(e:A->B->B)) n)) /\
    proper_ideal r (module_annihilator r (quotient_module (G,e) n)) /\
    ring_ideal r (module_annihilator r (quotient_module (G,e) n')) /\
    finite_krull_dim
     (quotient_ring r (module_annihilator r (quotient_module (G,e) n')))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_MODULE_ANNIHILATOR; MODULE_QUOTIENT_MODULE] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `quotient_module (G,(e:A->B->B)) n`]
        PROPER_MODULE_ANNIHILATOR) THEN
      MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `n:B->bool`]
        QUOTIENT_MODULE_TRIVIAL) THEN
      ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; FST];
      MP_TAC(ISPECL [`r:A ring`; `quotient_module (G,(e:A->B->B)) n'`]
        FINITE_MODULE_KRULL_DIM_NOETHERIAN_LOCAL) THEN
      ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; finite_module_krull_dim]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `module_annihilator r (quotient_module (G,(e:A->B->B)) n)` o
   GEN_REWRITE_RULE I [noetherian_ring]) THEN
  ASM_REWRITE_TAC[finitely_generated_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t:A->bool) SUBSET m` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `module_annihilator r (quotient_module (G,(e:A->B->B)) n)` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `ideal_generated r t =
        module_annihilator r (quotient_module (G,(e:A->B->B)) n)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IDEAL_GENERATED_SUBSET_CARRIER_SUBSET THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `m:A->bool`;
        `module_annihilator r (quotient_module (G,(e:A->B->B)) n)`]
        LOCAL_RING_PROPER_IDEAL_SUBSET_MAXIMAL) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A->bool`; `{x:A}`]
    KRULL_DIM_QUOTIENT_UNION_GE) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; CARD_SING] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r (t UNION {x:A})`;
     `module_annihilator r (quotient_module (G,(e:A->B->B)) n')`]
    KRULL_DIM_QUOTIENT_LE_PRIMES) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(MP_TAC o CONJUNCT2) THEN ARITH_TAC] THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  EXPAND_TAC "n'" THEN
  MATCH_MP_TAC MODULE_ANNIHILATOR_QUOTIENT_SETMUL_PRIME THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(t UNION {x:A}) SUBSET P` MP_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ideal_generated r (t UNION {x:A})` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IDEAL_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET];
    REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ideal_generated r t =
      module_annihilator r (quotient_module (G,(e:A->B->B)) n)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]]);;

let MODULE_KRULL_DIM_QUOTIENT_SEQ_SPAN = prove
 (`!(l:A list) r m G (e:A->B->B) n.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        submodule r (G,e) n /\ ~(n = group_carrier G) /\ ALL (\a. a IN m) l
        ==> module_krull_dim r (quotient_module (G,e) n) <=
            module_krull_dim r
             (quotient_module (G,e) (module_seq_span (G,e) n l)) +
            LENGTH l`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[module_seq_span; LENGTH; ADD_CLAUSES; LE_REFL; ALL; FST; SND] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A) IN ring_carrier r` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] MAXIMAL_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`;
    `group_setmul G n (IMAGE ((e:A->B->B) h) (group_carrier G))`]) THEN
  ASM_SIMP_TAC[SUBMODULE_SETMUL_IMAGE_SMUL] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`;
                   `n:B->bool`; `h:A`] MODULE_SETMUL_IMAGE_SMUL_PROPER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`;
                 `n:B->bool`; `h:A`] MODULE_KRULL_DIM_QUOTIENT_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let MODULE_WEAKLY_REGULAR_FROM_KRULL_DIM = prove
 (`!(l:A list) r m G (e:A->B->B) n y.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        submodule r (G,e) n /\ ~(n = group_carrier G) /\
        module_weakly_regular_from r (G,e) n y /\ ALL (\a. a IN m) y /\
        module_krull_dim r (quotient_module (G,e) n) <= LENGTH y /\
        ALL (\a. a IN m) l /\
        module_krull_dim r
         (quotient_module (G,e) (module_seq_span (G,e) n l)) + LENGTH l =
        module_krull_dim r (quotient_module (G,e) n)
        ==> module_weakly_regular_from r (G,e) n l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[module_weakly_regular_from] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`; `n:B->bool`;
    `y:A list`] THEN
  REWRITE_TAC[ALL; module_seq_span; LENGTH; FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A) IN ring_carrier r` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] MAXIMAL_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `n' = group_setmul G n (IMAGE ((e:A->B->B) h) (group_carrier G))` THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) n' /\ ~(n' = group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n'" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_SETMUL_IMAGE_SMUL THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`;
                     `n:B->bool`; `h:A`] MODULE_SETMUL_IMAGE_SMUL_PROPER) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_krull_dim r (quotient_module (G,(e:A->B->B)) n) =
    module_krull_dim r (quotient_module (G,e) n') + 1 /\
    module_krull_dim r
     (quotient_module (G,e) (module_seq_span (G,e) n' t)) + LENGTH t =
    module_krull_dim r (quotient_module (G,e) n')`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`t:A list`; `r:A ring`; `m:A->bool`; `G:B group`;
                   `e:A->B->B`; `n':B->bool`]
      MODULE_KRULL_DIM_QUOTIENT_SEQ_SPAN) THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`;
                   `n:B->bool`; `h:A`] MODULE_KRULL_DIM_QUOTIENT_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `module_krull_dim r
       (quotient_module (G,(e:A->B->B)) (module_seq_span (G,e) n' t)) +
      SUC(LENGTH(t:A list)) =
      module_krull_dim r (quotient_module (G,e) n)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `module_regular_mod r (G,(e:A->B->B)) n h` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `h:A`]
      MODULE_REGULAR_MOD_ASSOCIATED_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `p:A->bool` THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `prime_ideal r (p:A->bool)` ASSUME_TAC THENL
     [UNDISCH_TAC
       `p IN associated_primes r (quotient_module (G,(e:A->B->B)) n)` THEN
      SIMP_TAC[IN_ASSOCIATED_PRIMES];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_annihilator r (quotient_module (G,(e:A->B->B)) n') SUBSET p`
    ASSUME_TAC THENL
     [EXPAND_TAC "n'" THEN
      MATCH_MP_TAC MODULE_ANNIHILATOR_QUOTIENT_SETMUL_PRIME THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_ANNIHILATOR_SUBSET_ASSOCIATED_PRIME THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`y:A list`; `r:A ring`; `m:A->bool`; `G:B group`;
                   `e:A->B->B`; `n:B->bool`; `p:A->bool`]
      MODULE_REGULAR_SEQUENCE_LENGTH_ASSOCIATED) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`;
      `module_annihilator r (quotient_module (G,(e:A->B->B)) n')`]
      KRULL_DIM_QUOTIENT_LE_PRIMES) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_MODULE_ANNIHILATOR;
                   MODULE_QUOTIENT_MODULE] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `quotient_module (G,(e:A->B->B)) n'`]
          FINITE_MODULE_KRULL_DIM_NOETHERIAN_LOCAL) THEN
        ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; finite_module_krull_dim];
        X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
        MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `p:A->bool` THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      UNDISCH_TAC
       `module_krull_dim r (quotient_module (G,(e:A->B->B)) n) <=
        LENGTH(y:A list)` THEN
      UNDISCH_TAC
       `module_krull_dim r (quotient_module (G,(e:A->B->B)) n) =
        module_krull_dim r (quotient_module (G,e) n') + 1` THEN
      REWRITE_TAC[module_krull_dim] THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`;
                 `n:B->bool`; `h:A`; `y:A list`]
    MODULE_REGULAR_SEQUENCE_DROP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y':A list` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
  MAP_EVERY EXISTS_TAC [`m:A->bool`; `y':A list`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `LENGTH(y:A list) <= LENGTH(y':A list) + 1` THEN
  UNDISCH_TAC
   `module_krull_dim r (quotient_module (G,(e:A->B->B)) n) <=
    LENGTH(y:A list)` THEN
  UNDISCH_TAC
   `module_krull_dim r (quotient_module (G,(e:A->B->B)) n) =
    module_krull_dim r (quotient_module (G,e) n') + 1` THEN
  ARITH_TAC);;

let MODULE_KRULL_DIM_TRIVIAL = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ group_carrier(FST M) = {group_id(FST M)}
        ==> module_krull_dim r M = 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_krull_dim] THEN
  MP_TAC(ISPEC `quotient_ring r (module_annihilator r (M:B group#(A->B->B)))`
    KRULL_DIM_TRIVIAL_RING) THEN
  ASM_SIMP_TAC[TRIVIAL_QUOTIENT_RING; RING_IDEAL_MODULE_ANNIHILATOR;
               PROPER_MODULE_ANNIHILATOR]);;

let MODULE_KRULL_DIM_QUOTIENT_ZERO = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> module_krull_dim r (quotient_module M {group_id(FST M)}) =
            module_krull_dim r M`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_krull_dim] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[MODULE_ANNIHILATOR_QUOTIENT_MODULE; MODULE_ANNIHILATOR_ALT;
               SUBMODULE_TRIVIAL; IN_SING; FST; SND]);;

let module_system_of_parameters = new_definition
 `module_system_of_parameters r (M:B group#(A->B->B)) l <=>
        ALL (\a. a IN (@m. maximal_ideal r m)) l /\
        LENGTH l = module_krull_dim r M /\
        module_krull_dim r
         (quotient_module M (module_seq_span M {group_id(FST M)} l)) = 0`;;

let COHEN_MACAULAY_MODULE_SYSTEM_OF_PARAMETERS = prove
 (`!r (M:B group#(A->B->B)) l.
        noetherian_ring r /\ local_ring r /\ module r M /\
        finitely_generated_module r M /\ cohen_macaulay_module r M /\
        module_system_of_parameters r M l
        ==> module_weakly_regular r M l`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `l:A list`] THEN
  REWRITE_TAC[cohen_macaulay_module; module_system_of_parameters;
              module_weakly_regular; FST] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring] o
    check (fun th -> concl th = `local_ring(r:A ring)`)) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:A->bool` o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] LOCAL_RING_SELECT_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  ASM_CASES_TAC `group_carrier G = {group_id G:B}` THENL
   [SUBGOAL_THEN `l:A list = []` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_KRULL_DIM_TRIVIAL THEN ASM_REWRITE_TAC[FST];
      REWRITE_TAC[module_weakly_regular_from]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `(G:B group,(e:A->B->B))`]
    MODULE_DEPTH_LE_MODULE_KRULL_DIM) THEN
  ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `m:A->bool`]
    MODULE_DEPTH_ATTAINED) THEN
  ASM_REWRITE_TAC[FST; module_regular_sequence; module_weakly_regular] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A list` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MODULE_WEAKLY_REGULAR_FROM_KRULL_DIM THEN
  MAP_EVERY EXISTS_TAC [`m:A->bool`; `y:A list`] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`]
    MODULE_KRULL_DIM_QUOTIENT_ZERO) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SUBMODULE_TRIVIAL; ADD_CLAUSES; LE_REFL]);;

let COHEN_MACAULAY_MODULE_SYSTEM_OF_PARAMETERS_REGULAR = prove
 (`!r (M:B group#(A->B->B)) l.
        noetherian_ring r /\ local_ring r /\ module r M /\
        finitely_generated_module r M /\ cohen_macaulay_module r M /\
        ~(group_carrier(FST M) = {group_id(FST M)}) /\
        module_system_of_parameters r M l
        ==> module_regular_sequence r M l`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `l:A list`] THEN
  STRIP_TAC THEN REWRITE_TAC[module_regular_sequence; FST] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COHEN_MACAULAY_MODULE_SYSTEM_OF_PARAMETERS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring] o
    check (fun th -> concl th = `local_ring(r:A ring)`)) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:A->bool` o CONJUNCT1) THEN
  UNDISCH_TAC `module_system_of_parameters r (G,(e:A->B->B)) l` THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] LOCAL_RING_SELECT_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[module_system_of_parameters] THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_SEQ_SPAN_PROPER THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `m:A->bool`] THEN
  ASM_SIMP_TAC[SUBMODULE_TRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* Maximal Cohen-Macaulay modules over a regular local ring are free. A      *)
(* regular system of parameters generates m, so it is a system of parameters *)
(* of M (MODULE_KRULL_DIM_QUOTIENT_MAXIMAL), hence weakly M-regular, and     *)
(* MODULE_FINITE_BASIS_REGULAR_LOCAL_RING gives a finite basis               *)
(* (MAXIMAL_COHEN_MACAULAY_REGULAR_LOCAL_FREE).                              *)
(* ------------------------------------------------------------------------- *)

let MODULE_KRULL_DIM_QUOTIENT_MAXIMAL = prove
 (`!r m (M:B group#(A->B->B)).
        maximal_ideal r m /\ module r M
        ==> module_krull_dim r
             (quotient_module M
               (module_ideal_product r M m (group_carrier(FST M)))) = 0`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `n = module_ideal_product r (G,(e:A->B->B)) m (group_carrier G)` THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN MATCH_MP_TAC SUBMODULE_MODULE_IDEAL_PRODUCT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[module_krull_dim; ARITH_RULE `x = 0 <=> x <= 0`] THEN
  SUBGOAL_THEN
   `finite_krull_dim(quotient_ring r (m:A->bool)) /\
    krull_dim(quotient_ring r m) = 0`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC KRULL_DIM_FIELD THEN
    ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
     `module_annihilator r (quotient_module (G,(e:A->B->B)) n)`;
     `m:A->bool`] KRULL_DIM_QUOTIENT_LE_PRIMES) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  ASM_SIMP_TAC[RING_IDEAL_MODULE_ANNIHILATOR; MODULE_QUOTIENT_MODULE;
               MAXIMAL_IMP_RING_IDEAL] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `module_annihilator r (quotient_module (G,(e:A->B->B)) n)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `n:B->bool`]
    MODULE_ANNIHILATOR_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; FST; SND] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] MAXIMAL_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN EXPAND_TAC "n" THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]]);;

let MAXIMAL_COHEN_MACAULAY_REGULAR_LOCAL_FREE = prove
 (`!r (M:B group#(A->B->B)).
        regular_local_ring r /\ module r M /\ finitely_generated_module r M /\
        maximal_cohen_macaulay_module r M
        ==> ?s. FINITE s /\ module_basis r M s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_ring(r:A ring) /\ local_ring r`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `regular_local_ring(r:A ring)` THEN
    SIMP_TAC[regular_local_ring];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring] o
    check (fun th -> concl th = `local_ring(r:A ring)`)) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:A->bool` o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] REGULAR_LOCAL_RING_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `s:A->bool` LIST_OF_SET_PROPERTIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\a:A. a IN m) (list_of_set s)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM; GSYM IN_SET_OF_LIST] THEN
    ASM_REWRITE_TAC[GSYM SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
    MAXIMAL_COHEN_MACAULAY_IMP_COHEN_MACAULAY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_FINITE_BASIS_REGULAR_LOCAL_RING THEN
  MAP_EVERY EXISTS_TAC [`m:A->bool`; `list_of_set(s:A->bool)`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC COHEN_MACAULAY_MODULE_SYSTEM_OF_PARAMETERS THEN
  ASM_REWRITE_TAC[module_system_of_parameters] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] LOCAL_RING_SELECT_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `list_of_set(s:A->bool)`]
    MODULE_SEQ_SPAN_TRIVIAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ALL (\a:A. a IN m) (list_of_set s)` THEN
    MATCH_MP_TAC MONO_ALL THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] MAXIMAL_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_KRULL_DIM_QUOTIENT_MAXIMAL THEN
  ASM_REWRITE_TAC[]);;
