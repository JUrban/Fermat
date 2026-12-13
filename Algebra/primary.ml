(* ========================================================================= *)
(* Associated primes and primary decomposition of modules over Noetherian    *)
(* rings (Atiyah-Macdonald chapters 4 and 7, Eisenbud chapter 3).            *)
(* ========================================================================= *)

needs "Algebra/primes.ml";;

(* ------------------------------------------------------------------------- *)
(* The annihilator of an element and the associated primes of a module       *)
(* (Eisenbud section 3.1, Matsumura section 6).                              *)
(* ------------------------------------------------------------------------- *)

let associated_primes = new_definition
 `associated_primes (r:A ring) (M:B group#(A->B->B)) =
        {p | prime_ideal r p /\
             ?x. x IN group_carrier(FST M) /\ element_annihilator r M x = p}`;;

let IN_ELEMENT_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)) x a.
        a IN element_annihilator r M x <=>
        a IN ring_carrier r /\ SND M a x = group_id(FST M)`,
  REWRITE_TAC[element_annihilator; IN_ELIM_THM]);;

let IN_ASSOCIATED_PRIMES = prove
 (`!r (M:B group#(A->B->B)) p.
        p IN associated_primes r M <=>
        prime_ideal r p /\
        ?x. x IN group_carrier(FST M) /\ element_annihilator r M x = p`,
  REWRITE_TAC[associated_primes; IN_ELIM_THM]);;

let ELEMENT_ANNIHILATOR_SUBSET = prove
 (`!r (M:B group#(A->B->B)) x.
        element_annihilator r M x SUBSET ring_carrier r`,
  REWRITE_TAC[element_annihilator; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]);;

let ELEMENT_ANNIHILATOR_EQ_CARRIER = prove
 (`!r (M:B group#(A->B->B)) x.
        module r M /\ x IN group_carrier(FST M)
        ==> (element_annihilator r M x = ring_carrier r <=>
             x = group_id(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`] THEN
  STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELEMENT_ANNIHILATOR; FST; SND] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `ring_1 r:A`) THEN MODULE_ASM_SIMP_TAC[RING_1];
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `a:A` THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN MODULE_ASM_SIMP_TAC[]]);;

let ELEMENT_ANNIHILATOR_ID = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> element_annihilator r M (group_id(FST M)) = ring_carrier r`,
  SIMP_TAC[ELEMENT_ANNIHILATOR_EQ_CARRIER; GROUP_ID]);;

let ELEMENT_ANNIHILATOR_PRIME_NONZERO = prove
 (`!r (M:B group#(A->B->B)) x.
        module r M /\ prime_ideal r (element_annihilator r M x)
        ==> ~(x = group_id(FST M))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC
   `prime_ideal r (element_annihilator r (M:B group#(A->B->B)) x)` THEN
  ASM_SIMP_TAC[ELEMENT_ANNIHILATOR_ID] THEN
  MESON_TAC[PRIME_IDEAL_IMP_PSUBSET; PSUBSET_IRREFL]);;

let ELEMENT_ANNIHILATOR_SMUL = prove
 (`!r (M:B group#(A->B->B)) b x.
        module r M /\ b IN ring_carrier r /\ x IN group_carrier(FST M)
        ==> element_annihilator r M (SND M b x) =
            {a | a IN ring_carrier r /\
                 ring_mul r a b IN element_annihilator r M x}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `b:A`; `x:B`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELEMENT_ANNIHILATOR; IN_ELIM_THM; FST; SND] THEN
  X_GEN_TAC `a:A` THEN ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN
  MODULE_ASM_SIMP_TAC[RING_MUL]);;

let ELEMENT_ANNIHILATOR_SMUL_PRIME = prove
 (`!r (M:B group#(A->B->B)) b x.
        module r M /\ b IN ring_carrier r /\ x IN group_carrier(FST M) /\
        prime_ideal r (element_annihilator r M x) /\
        ~(b IN element_annihilator r M x)
        ==> element_annihilator r M (SND M b x) = element_annihilator r M x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ELEMENT_ANNIHILATOR_SMUL] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THENL
   [EQ_TAC THENL
     [ASM_MESON_TAC[prime_ideal];
      ASM_MESON_TAC[PRIME_IMP_RING_IDEAL; IN_RING_IDEAL_RMUL]];
    ASM_MESON_TAC[ELEMENT_ANNIHILATOR_SUBSET; SUBSET]]);;

let MODULE_ANNIHILATOR_SUBSET_ASSOCIATED_PRIME = prove
 (`!r (M:B group#(A->B->B)) p.
        p IN associated_primes r M ==> module_annihilator r M SUBSET p`,
  REWRITE_TAC[IN_ASSOCIATED_PRIMES] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[MODULE_ANNIHILATOR_ALT; SUBSET; IN_ELIM_THM;
              IN_ELEMENT_ANNIHILATOR] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A maximal annihilator of a nonzero element is prime, so over a Noetherian *)
(* ring Ass M is nonempty for M <> 0, and its union is the set of zero       *)
(* divisors on M (Eisenbud 3.4, 3.5 a and 3.1 b).                            *)
(* ------------------------------------------------------------------------- *)

let PRIME_IDEAL_MAXIMAL_ELEMENT_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)) x.
        module r M /\ x IN group_carrier(FST M) /\ ~(x = group_id(FST M)) /\
        (!y. y IN group_carrier(FST M) /\ ~(y = group_id(FST M)) /\
             element_annihilator r M x SUBSET element_annihilator r M y
             ==> element_annihilator r M y = element_annihilator r M x)
        ==> prime_ideal r (element_annihilator r M x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (element_annihilator r (M:B group#(A->B->B)) x)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_ELEMENT_ANNIHILATOR]; ALL_TAC] THEN
  ASM_REWRITE_TAC[prime_ideal; PROPER_IDEAL] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELEMENT_ANNIHILATOR; RING_1] THEN
    ASM_SIMP_TAC[MODULE_1_SMUL_GEN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(b:A) IN element_annihilator r M (x:B)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `element_annihilator r M (SND M b x) =
    {c | c IN ring_carrier r /\
         ring_mul r c b IN element_annihilator r (M:B group#(A->B->B)) x}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ELEMENT_ANNIHILATOR_SMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SND (M:B group#(A->B->B)) b x`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[MODULE_SMUL_GEN];
      UNDISCH_TAC `~((b:A) IN element_annihilator r M (x:B))` THEN
      ASM_REWRITE_TAC[IN_ELEMENT_ANNIHILATOR];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `c:A` THEN
      DISCH_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[ELEMENT_ANNIHILATOR_SUBSET; SUBSET];
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]];
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

let ASSOCIATED_PRIME_EXISTS = prove
 (`!r (M:B group#(A->B->B)) x.
        noetherian_ring r /\ module r M /\
        x IN group_carrier(FST M) /\ ~(x = group_id(FST M))
        ==> ?p. p IN associated_primes r M /\
                element_annihilator r M x SUBSET p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `{element_annihilator r (M:B group#(A->B->B)) y | y |
     y IN group_carrier(FST M) /\ ~(y = group_id(FST M)) /\
     element_annihilator r M x SUBSET element_annihilator r M y}` o
   GEN_REWRITE_RULE I [NOETHERIAN_RING_EQ_MAXIMAL]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `element_annihilator r (M:B group#(A->B->B)) x` THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[SUBSET_REFL];
      REWRITE_TAC[FORALL_IN_GSPEC] THEN
      ASM_SIMP_TAC[RING_IDEAL_ELEMENT_ANNIHILATOR]];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_GSPEC; FORALL_IN_GSPEC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `element_annihilator r (M:B group#(A->B->B)) y` THEN
  ASM_REWRITE_TAC[IN_ASSOCIATED_PRIMES] THEN
  CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC PRIME_IDEAL_MAXIMAL_ELEMENT_ANNIHILATOR THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:B`) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SUBSET_TRANS]; ASM SET_TAC[]]);;

let ASSOCIATED_PRIMES_EQ_EMPTY = prove
 (`!r (M:B group#(A->B->B)).
        noetherian_ring r /\ module r M
        ==> (associated_primes r M = {} <=> trivial_group(FST M))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING; NOT_FORALL_THM;
                NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `x:B`]
      ASSOCIATED_PRIME_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    REWRITE_TAC[trivial_group] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[NOT_IN_EMPTY; IN_ASSOCIATED_PRIMES] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_MESON_TAC[ELEMENT_ANNIHILATOR_PRIME_NONZERO; IN_SING]]);;

let UNIONS_ASSOCIATED_PRIMES = prove
 (`!r (M:B group#(A->B->B)).
        noetherian_ring r /\ module r M
        ==> UNIONS(associated_primes r M) =
            {a | a IN ring_carrier r /\
                 ?x. x IN group_carrier(FST M) /\ ~(x = group_id(FST M)) /\
                     SND M a x = group_id(FST M)}`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `a:A` THEN REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN EQ_TAC THENL
   [REWRITE_TAC[IN_ASSOCIATED_PRIMES; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `p:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) MP_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    REWRITE_TAC[IN_ELEMENT_ANNIHILATOR] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `x:B` THEN
    ASM_MESON_TAC[ELEMENT_ANNIHILATOR_PRIME_NONZERO];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `x:B`]
      ASSOCIATED_PRIME_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_ELEMENT_ANNIHILATOR]]);;

let ASSOCIATED_PRIMES_SUBSET_SUPPORT = prove
 (`!r (M:B group#(A->B->B)).
        module r M ==> associated_primes r M SUBSET module_support r M`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; IN_ASSOCIATED_PRIMES; IN_MODULE_SUPPORT] THEN
  X_GEN_TAC `p:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
  REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING; NOT_FORALL_THM;
              NOT_IMP] THEN
  EXISTS_TAC `module_fractionate r
               (ring_carrier r DIFF element_annihilator r M x)
               (M:B group#(A->B->B)) x` THEN
  ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER; MODULE_FRACTIONATE_EQ_0] THEN
  REWRITE_TAC[IN_DIFF; IN_ELEMENT_ANNIHILATOR] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Associated primes along monomorphisms and short exact sequences           *)
(* (Eisenbud 3.6 b), and Ass(r/p) = {p} for a prime p.                       *)
(* ------------------------------------------------------------------------- *)

let ELEMENT_ANNIHILATOR_MONOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f x.
        module r M /\ module_monomorphism r (M,N) f /\
        x IN group_carrier(FST M)
        ==> element_annihilator r N (f x) = element_annihilator r M x`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`; `x:B`] THEN
  REWRITE_TAC[module_monomorphism; module_homomorphism; group_monomorphism;
              group_homomorphism] THEN
  STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELEMENT_ANNIHILATOR; FST; SND] THEN
  X_GEN_TAC `a:A` THEN ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(e':A->C->C) a (f x) = f((e:A->B->B) a x)` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[MODULE_SMUL; GROUP_ID]);;

let ASSOCIATED_PRIMES_MONOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module_monomorphism r (M,N) f
        ==> associated_primes r M SUBSET associated_primes r N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_ASSOCIATED_PRIMES] THEN
  X_GEN_TAC `p:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `(f:B->C) x` THEN
  ASM_SIMP_TAC[ELEMENT_ANNIHILATOR_MONOMORPHISM] THEN
  UNDISCH_TAC
   `module_monomorphism r (M:B group#(A->B->B),N:C group#(A->C->C)) f` THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN;
              group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let ASSOCIATED_PRIMES_ISOMORPHIC = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\ isomorphic_module r (M,N)
        ==> associated_primes r M = associated_primes r N`,
  let lemma = prove
   (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_isomorphism r (M,N) f ==> module_monomorphism r (M,N) f`,
    REWRITE_TAC[FORALL_PAIR_THM; module_isomorphism; module_monomorphism] THEN
    MESON_TAC[GROUP_ISOMORPHISM_IMP_MONOMORPHISM]) in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC ASSOCIATED_PRIMES_MONOMORPHISM THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC
     `isomorphic_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    SUBGOAL_THEN
     `isomorphic_module r (N:C group#(A->C->C),M:B group#(A->B->B))`
    MP_TAC THENL [ASM_MESON_TAC[ISOMORPHIC_MODULE_SYM]; ALL_TAC]] THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN MESON_TAC[lemma]);;

let ASSOCIATED_PRIME_SUBMODULE_CASES = prove
 (`!r (M:B group#(A->B->B)) n y.
        module r M /\ submodule r M n /\ y IN group_carrier(FST M) /\
        prime_ideal r (element_annihilator r M y)
        ==> (?z. z IN n /\
                 element_annihilator r M z = element_annihilator r M y) \/
            {a | a IN ring_carrier r /\ SND M a y IN n} =
            element_annihilator r M y`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `y:B`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC
   `?c. c IN ring_carrier r /\ (e:A->B->B) c y IN n /\ ~(e c y = group_id G)`
  THENL
   [DISJ1_TAC THEN FIRST_X_ASSUM(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(e:A->B->B) c y` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `c:A`; `y:B`]
      ELEMENT_ANNIHILATOR_SMUL_PRIME) THEN
    ASM_REWRITE_TAC[FST; SND; IN_ELEMENT_ANNIHILATOR];
    DISJ2_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[NOT_EXISTS_THM]) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_ELEMENT_ANNIHILATOR; FST; SND] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of] THEN ASM_MESON_TAC[]]);;

let ASSOCIATED_PRIMES_SHORT_EXACT_SEQUENCE = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     u v.
        module r M1 /\ module r M2 /\ module r M3 /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> associated_primes r M1 SUBSET associated_primes r M2 /\
            associated_primes r M2 SUBSET
            associated_primes r M1 UNION associated_primes r M3`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
    `G3:D group`; `e3:A->D->D`; `u:B->C`; `v:C->D`] THEN
  REWRITE_TAC[short_exact_module_sequence; module_exactness] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ASSOCIATED_PRIMES_MONOMORPHISM THEN
    EXISTS_TAC `u:B->C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ASSOCIATED_PRIMES; FST; SND] THEN
  X_GEN_TAC `q:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G2:C group,e2:A->C->C)`;
                 `group_kernel (G2,G3) (v:C->D)`; `y:C`]
    ASSOCIATED_PRIME_SUBMODULE_CASES) THEN
  ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_KERNEL THEN EXISTS_TAC `e3:A->D->D` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN UNDISCH_TAC `(z:C) IN group_kernel (G2,G3) (v:C->D)` THEN
    UNDISCH_TAC
     `group_image (G1,G2) (u:B->C) = group_kernel (G2,G3) (v:C->D)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[group_image; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ELEMENT_ANNIHILATOR_MONOMORPHISM THEN ASM_REWRITE_TAC[FST];
    DISJ2_TAC THEN EXISTS_TAC `(v:C->D) y` THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                  SUBSET; FORALL_IN_IMAGE]) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[group_kernel] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
      REWRITE_TAC[IN_ELEMENT_ANNIHILATOR; IN_ELIM_THM; FST; SND] THEN
      ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism]) THEN
      MODULE_ASM_SIMP_TAC[]]]);;

let ELEMENT_ANNIHILATOR_QUOTIENT_RING = prove
 (`!r j b:A.
        ring_ideal r j /\ b IN ring_carrier r
        ==> element_annihilator r (quotient_module (ring_module r) j)
              (right_coset (ring_additive_group r) j b) =
            {a | a IN ring_carrier r /\ ring_mul r a b IN j}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QUOTIENT_RING_MODULE_CLAUSES) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
  ASM_REWRITE_TAC[IN_ELEMENT_ANNIHILATOR; IN_ELIM_THM] THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_SIMP_TAC[RING_MUL]);;

let ASSOCIATED_PRIMES_QUOTIENT_RING_PRIME = prove
 (`!r p:A->bool.
        prime_ideal r p
        ==> associated_primes r (quotient_module (ring_module r) p) = {p}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QUOTIENT_RING_MODULE_CLAUSES) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `q:A->bool` THEN
  ASM_REWRITE_TAC[IN_ASSOCIATED_PRIMES; IN_SING; EXISTS_IN_GSPEC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier r
        ==> {a | a IN ring_carrier r /\ ring_mul r a b IN p} =
            if b IN p then ring_carrier r else (p:A->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
    REWRITE_TAC[IN_ELIM_THM] THENL
     [ASM_SMT_TAC[IN_RING_IDEAL_LMUL];
      ASM_SMT_TAC[prime_ideal; IN_RING_IDEAL_RMUL; PRIME_IDEAL_IMP_SUBSET;
                    SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 r IN (p:A->bool))` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
    UNDISCH_TAC `prime_ideal r (q:A->bool)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[ELEMENT_ANNIHILATOR_QUOTIENT_RING] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MESON_TAC[PRIME_IDEAL_IMP_PSUBSET; PSUBSET_IRREFL];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_1 r:A` THEN
    ASM_SIMP_TAC[RING_1; ELEMENT_ANNIHILATOR_QUOTIENT_RING]]);;

(* ------------------------------------------------------------------------- *)
(* Ass M is finite for finitely generated M over a Noetherian ring           *)
(* (Eisenbud 3.1 a, through the filtration argument of 3.6 b and 3.7).       *)
(* ------------------------------------------------------------------------- *)

let ELEMENT_ANNIHILATOR_QUOTIENT_MODULE = prove
 (`!r (M:B group#(A->B->B)) n x.
        module r M /\ submodule r M n /\ x IN group_carrier(FST M)
        ==> element_annihilator r (quotient_module M n)
              (right_coset (FST M) n x) =
            {a | a IN ring_carrier r /\ SND M a x IN n}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `x:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
  REWRITE_TAC[IN_ELEMENT_ANNIHILATOR; IN_ELIM_THM; quotient_module;
              FST; SND] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RIGHT_COSET_EQ_SUBGROUP THEN ASM_REWRITE_TAC[] THEN
  MODULE_ASM_SIMP_TAC[]);;

let ASSOCIATED_PRIMES_SPAN_INSERT = prove
 (`!r (M:B group#(A->B->B)) n x p y.
        module r M /\ submodule r M n /\ x IN group_carrier(FST M) /\
        prime_ideal r p /\ {a | a IN ring_carrier r /\ SND M a x IN n} = p /\
        y IN module_span r M (x INSERT n) /\
        prime_ideal r (element_annihilator r M y)
        ==> element_annihilator r M y = p \/
            ?z. z IN n /\
                element_annihilator r M z = element_annihilator r M y`,
  let lemma = prove
   (`!G n g h:B.
        n subgroup_of G /\ g IN group_carrier G /\ h IN n
        ==> (group_mul G g h IN n <=> g IN n)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(h:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `g = group_div G (group_mul G g h) (h:B)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                   GROUP_MUL_RINV; GROUP_MUL_RID];
      ASM_SIMP_TAC[IN_SUBGROUP_DIV]]) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `x:B`; `p:A->bool`;
    `y:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`; `y:B`]
    ASSOCIATED_PRIME_SUBMODULE_CASES) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> r \/ q ==> p \/ r`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `x:B`]
    MODULE_SPAN_INSERT_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:B`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(w:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> ((e:A->B->B) a y IN n <=> ring_mul r a c IN p)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e:A->B->B) a w IN n` ASSUME_TAC THENL
     [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
    UNDISCH_TAC `{a | a IN ring_carrier r /\ (e:A->B->B) a x IN n} = p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[lemma; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `element_annihilator r (G:B group,e:A->B->B) y =
    {a | a IN ring_carrier r /\ ring_mul r a c IN p}`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `prime_ideal r (element_annihilator r (G:B group,e:A->B->B) y)` THEN
  ASM_SIMP_TAC[PRIME_IDEAL_COLON_SING] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MESON_TAC[PRIME_IDEAL_IMP_PSUBSET; PSUBSET_IRREFL]);;

let FINITE_ASSOCIATED_PRIMES = prove
 (`!r (M:B group#(A->B->B)).
        noetherian_ring r /\ module r M /\ finitely_generated_module r M
        ==> FINITE(associated_primes r M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_module r (G:B group,e:A->B->B)` MP_TAC THENL
   [ASM_MESON_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED]; ALL_TAC] THEN
  ASM_SIMP_TAC[NOETHERIAN_MODULE_EQ_MAXIMAL] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{n | submodule r (G:B group,e:A->B->B) n /\
         FINITE {p | prime_ideal r p /\
                     ?x. x IN n /\ element_annihilator r (G,e) x = p}}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [SIMP_TAC[] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `{group_id G:B}` THEN ASM_SIMP_TAC[SUBMODULE_TRIVIAL] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{ring_carrier r:A->bool}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
      ELEMENT_ANNIHILATOR_ID) THEN
    ASM_REWRITE_TAC[FST] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:B->bool` (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN `n = group_carrier(G:B group)` ASSUME_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC
     `FINITE {p | prime_ideal r p /\
                  ?x:B. x IN n /\
                        element_annihilator r (G:B group,e:A->B->B) x = p}` THEN
    ASM_REWRITE_TAC[associated_primes; FST]] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `?x:B. x IN group_carrier G /\ ~(x IN n)` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_module (G:B group,e:A->B->B) n`;
                 `right_coset G n (x:B)`] ASSOCIATED_PRIME_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
    REWRITE_TAC[quotient_module; FST] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; QUOTIENT_GROUP_ID;
                 RIGHT_COSET_EQ_SUBGROUP] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ASSOCIATED_PRIMES; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `p:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC)) (K ALL_TAC)) THEN
  SUBGOAL_THEN `?x1:B. x1 IN group_carrier G /\ c = right_coset G n x1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c:B->bool) IN
      group_carrier(FST(quotient_module (G:B group,e:A->B->B) n))` THEN
    REWRITE_TAC[quotient_module; FST] THEN ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`; `x1:B`]
    ELEMENT_ANNIHILATOR_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `~((x1:B) IN n)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_1 r IN (p:A->bool)` MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM; RING_1] THEN
      MODULE_ASM_SIMP_TAC[];
      ASM_MESON_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `module_span r (G:B group,e:A->B->B) (x1 INSERT n)`) THEN
  REWRITE_TAC[TAUT `((p ==> ~q) ==> F) <=> p /\ q`] THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `(p:A->bool) INSERT
      {q | prime_ideal r q /\
           ?z:B. z IN n /\
                 element_annihilator r (G:B group,e:A->B->B) z = q}` THEN
    ASM_REWRITE_TAC[FINITE_INSERT] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT] THEN X_GEN_TAC `q:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`; `x1:B`;
                   `p:A->bool`; `y:B`] ASSOCIATED_PRIMES_SPAN_INSERT) THEN
    ASM_REWRITE_TAC[FST; SND] THEN ASM_MESON_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `(x1:B) INSERT n`]
      MODULE_SPAN_SUPERSET) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ASM SET_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Associated primes of a localization (Eisenbud 3.1 c), and the minimal     *)
(* primes of the support are associated (Eisenbud 3.1 a). So only finitely   *)
(* many primes are minimal over an ideal of a Noetherian ring, and an        *)
(* element regular modulo j lies in none of them.                            *)
(* ------------------------------------------------------------------------- *)

let ELEMENT_ANNIHILATOR_FRACTIONATE = prove
 (`!r s (M:B group#(A->B->B)) x.
        ring_multsys r s /\ module r M /\ x IN group_carrier(FST M)
        ==> element_annihilator (ring_localization r s)
              (module_localization r s M) (module_fractionate r s M x) =
            {ring_localequiv r s (a,b) | a,b |
             a IN element_annihilator r M x /\ b IN s}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`; `x:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  SUBGOAL_THEN `ring_1 r IN (s:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_1_IN_MULTSYS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
    MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:A#A->bool` THEN
  GEN_REWRITE_TAC LAND_CONV [IN_ELEMENT_ANNIHILATOR] THEN
  ASM_CASES_TAC `z IN ring_carrier(ring_localization r (s:A->bool))` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `?a t:A. a IN ring_carrier r /\ t IN s /\ z = ring_localequiv r s (a,t)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `z IN ring_carrier(ring_localization r (s:A->bool))` THEN
      ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[module_fractionate; RING_LOCALEQUIV_IN_LOCALIZATION_IDEAL;
                 RING_IDEAL_ELEMENT_ANNIHILATOR; FST] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`;
                   `(e:A->B->B) a x`; `ring_mul r (t:A) (ring_1 r)`]
      MODULE_LOCALEQUIV_EQ_0) THEN
    ASM_SIMP_TAC[FST; SND; RING_MUL_IN_MULTSYS] THEN
    MODULE_ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELEMENT_ANNIHILATOR; FST; SND] THEN
    ASM_SMT_TAC[MODULE_MUL_SMUL; RING_MUL; SUBSET];
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_LOCALEQUIV_IN_CARRIER; ELEMENT_ANNIHILATOR_SUBSET;
                  SUBSET]]);;

let ASSOCIATED_PRIMES_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        noetherian_ring r /\ ring_multsys r s /\ module r M
        ==> associated_primes (ring_localization r s)
                              (module_localization r s M) =
            IMAGE (\p. {ring_localequiv r s (a,b) | a,b | a IN p /\ b IN s})
                  {p | p IN associated_primes r M /\ p INTER s = {}}`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  SUBGOAL_THEN `ring_1 r IN (s:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_1_IN_MULTSYS]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_ASSOCIATED_PRIMES] THEN
    X_GEN_TAC `p:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl)) THEN
    ASM_SIMP_TAC[PRIME_IDEAL_LOCALIZATION_EXTENSION] THEN
    EXISTS_TAC `module_fractionate r s (G:B group,e:A->B->B) x` THEN
    ASM_SIMP_TAC[ELEMENT_ANNIHILATOR_FRACTIONATE; FST;
                 MODULE_FRACTIONATE_IN_CARRIER]] THEN
  REWRITE_TAC[SUBSET; IN_ASSOCIATED_PRIMES; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `P:(A#A->bool)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:B#A->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `P:(A#A->bool)->bool`]
    PRIME_IDEAL_LOCALIZATION_CONTRACTION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `q = {a:A | a IN ring_carrier r /\ ring_fractionate r s a IN P}` THEN
  STRIP_TAC THEN EXISTS_TAC `q:A->bool` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `w IN group_carrier
          (FST(module_localization r s (G:B group,e:A->B->B)))` THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!a. a IN q <=>
        a IN ring_carrier r /\
        ?u. u IN s /\ (e:A->B->B) u (e a x) = group_id G`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN EXPAND_TAC "q" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `element_annihilator (ring_localization r s)
       (module_localization r s (G:B group,e:A->B->B)) w = P` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[IN_ELEMENT_ANNIHILATOR] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
      MODULE_LOCALIZATION) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
    ASM_SIMP_TAC[ring_fractionate; RING_LOCALEQUIV_IN_CARRIER] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`;
                   `(e:A->B->B) a x`; `ring_mul r (ring_1 r) (t:A)`]
      MODULE_LOCALEQUIV_EQ_0) THEN
    ASM_SIMP_TAC[FST; SND; RING_MUL_IN_MULTSYS] THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (q:A->bool)` MP_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> DISCH_THEN(MP_TAC o MATCH_MP
   (GEN_REWRITE_RULE I [noetherian_ring] th))) THEN
  REWRITE_TAC[finitely_generated_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!a. a IN g
        ==> ?u. u IN s /\ (e:A->B->B) u (e a x) = group_id G`
  MP_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN q` MP_TAC THENL
     [UNDISCH_TAC `ideal_generated r g = (q:A->bool)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC `u:A->A` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  SUBGOAL_THEN `!a:A. a IN g ==> (u:A->A) a IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_product r g (u:A->A) IN s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `\x:A. x IN s`; `u:A->A`; `g:A->bool`]
      RING_PRODUCT_CLOSED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[RING_1_IN_MULTSYS; RING_MUL_IN_MULTSYS];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_product r g (u:A->A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `(e:A->B->B) (ring_product r g (u:A->A)) x` THEN
  MODULE_ASM_SIMP_TAC[FST] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELEMENT_ANNIHILATOR; FST; SND] THEN
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_product r g (u:A->A)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
      MODULE_SMUL_SMUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SMT_TAC[th]);
    ALL_TAC] THEN
  UNDISCH_TAC `ideal_generated r g = (q:A->bool)` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_IDEAL_ELEMENT_ANNIHILATOR THEN REWRITE_TAC[FST] THEN
    MODULE_ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[SUBSET; IN_ELEMENT_ANNIHILATOR; FST; SND] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `(e:A->B->B) a (e (ring_product r g (u:A->A)) x) =
    e (ring_product r g u) (e a x)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
      MODULE_SMUL_SMUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `g = (a:A) INSERT (g DELETE a)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE] THEN
  FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[MATCH_MP RING_MUL_SYM
   (CONJ (MP (SPEC `a:A` th) (ASSUME `(a:A) IN g`))
         (ISPECL [`r:A ring`; `g DELETE (a:A)`; `u:A->A`]
                 RING_PRODUCT))]) THEN
  MODULE_ASM_SIMP_TAC[RING_PRODUCT]);;

let ASSOCIATED_PRIMES_MINIMAL_SUPPORT = prove
 (`!r (M:B group#(A->B->B)) p.
        noetherian_ring r /\ module r M /\ p IN module_support r M /\
        (!q. q IN module_support r M /\ q SUBSET p ==> q = p)
        ==> p IN associated_primes r M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_MODULE_SUPPORT]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
  MP_TAC(ISPECL
   [`ring_localization r (ring_carrier r DIFF p):(A#A->bool)ring`;
    `module_localization r (ring_carrier r DIFF p) (M:B group#(A->B->B))`]
   ASSOCIATED_PRIMES_EQ_EMPTY) THEN
  ASM_SIMP_TAC[NOETHERIAN_RING_LOCALIZATION; MODULE_MODULE_LOCALIZATION;
               ASSOCIATED_PRIMES_LOCALIZATION] THEN
  REWRITE_TAC[IMAGE_EQ_EMPTY] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `q:A->bool = p` (fun th -> ASM_MESON_TAC[th]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ASSOCIATED_PRIMES_SUBSET_SUPPORT; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(q:A->bool) SUBSET ring_carrier r` MP_TAC THENL
   [ASM_SMT_TAC[IN_ASSOCIATED_PRIMES; PRIME_IDEAL_IMP_SUBSET];
    UNDISCH_TAC `(q:A->bool) INTER (ring_carrier r DIFF p) = {}` THEN
    SET_TAC[]]);;

let MINIMAL_PRIME_OVER_ANNIHILATOR_ASSOCIATED = prove
 (`!r (M:B group#(A->B->B)) p.
        noetherian_ring r /\ module r M /\ finitely_generated_module r M /\
        minimal_prime_over r (module_annihilator r M) p
        ==> p IN associated_primes r M`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ASSOCIATED_PRIMES_MINIMAL_SUPPORT THEN
  ASM_SIMP_TAC[MODULE_SUPPORT_ANNIHILATOR; IN_ELIM_THM] THEN
  ASM_MESON_TAC[minimal_prime_over]);;

let MODULE_SUPPORT_ASSOCIATED_PRIMES = prove
 (`!r (M:B group#(A->B->B)).
        noetherian_ring r /\ module r M /\ finitely_generated_module r M
        ==> module_support r M =
            {q | prime_ideal r q /\
                 ?p. p IN associated_primes r M /\ p SUBSET q}`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODULE_SUPPORT_ANNIHILATOR] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `q:A->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `prime_ideal r (q:A->bool)` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `module_annihilator r (M:B group#(A->B->B))`;
                   `q:A->bool`] MINIMAL_PRIME_OVER_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MINIMAL_PRIME_OVER_ANNIHILATOR_ASSOCIATED THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[MODULE_ANNIHILATOR_SUBSET_ASSOCIATED_PRIME; SUBSET_TRANS]]);;

let FINITE_MINIMAL_PRIMES_OVER = prove
 (`!r j:A->bool.
        noetherian_ring r /\ ring_ideal r j
        ==> FINITE {p | minimal_prime_over r j p}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `associated_primes r (quotient_module (ring_module r) (j:A->bool))` THEN
  ASM_SIMP_TAC[FINITE_ASSOCIATED_PRIMES; MODULE_QUOTIENT_RING_MODULE;
               FINITELY_GENERATED_QUOTIENT_RING_MODULE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
  DISCH_TAC THEN MATCH_MP_TAC MINIMAL_PRIME_OVER_ANNIHILATOR_ASSOCIATED THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE;
               FINITELY_GENERATED_QUOTIENT_RING_MODULE;
               MODULE_ANNIHILATOR_QUOTIENT_RING]);;

let MINIMAL_PRIME_OVER_REGULAR_ELEMENT = prove
 (`!r j p (a:A).
        noetherian_ring r /\ ring_ideal r j /\ minimal_prime_over r j p /\
        a IN ring_carrier r /\
        (!y. y IN ring_carrier r /\ ring_mul r a y IN j ==> y IN j)
        ==> ~(a IN p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_module (ring_module r) (j:A->bool)`;
                 `p:A->bool`] MINIMAL_PRIME_OVER_ANNIHILATOR_ASSOCIATED) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE;
               FINITELY_GENERATED_QUOTIENT_RING_MODULE;
               MODULE_ANNIHILATOR_QUOTIENT_RING] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN UNIONS(associated_primes r (quotient_module (ring_module r) j))`
  MP_TAC THENL
   [REWRITE_TAC[IN_UNIONS] THEN EXISTS_TAC `p:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[UNIONS_ASSOCIATED_PRIMES; MODULE_QUOTIENT_RING_MODULE] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QUOTIENT_RING_MODULE_CLAUSES o
    check (fun th -> concl th = `ring_ideal r (j:A->bool)`)) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `x:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) MP_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    lhs(concl th) = `x:A->bool`)) THEN
  ASM_SIMP_TAC[RING_MUL] THEN STRIP_TAC THEN
  UNDISCH_TAC `~((y:A) IN j)` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Primary ideals and primary submodules (Atiyah-Macdonald 4.1-4.2; the      *)
(* module form as in Matsumura section 6 and Eisenbud section 3.3).          *)
(* ------------------------------------------------------------------------- *)

let primary_ideal = new_definition
 `primary_ideal (r:A ring) q <=>
        proper_ideal r q /\
        !x y. x IN ring_carrier r /\ y IN ring_carrier r /\
              ring_mul r x y IN q /\ ~(x IN q)
              ==> y IN radical r q`;;

let primary_submodule = new_definition
 `primary_submodule (r:A ring) (M:B group#(A->B->B)) q <=>
        submodule r M q /\ ~(q = group_carrier(FST M)) /\
        !a x. a IN ring_carrier r /\ x IN group_carrier(FST M) /\
              SND M a x IN q /\ ~(x IN q)
              ==> ?k. !y. y IN group_carrier(FST M)
                          ==> SND M (ring_pow r a k) y IN q`;;

let PRIME_IMP_PRIMARY_IDEAL = prove
 (`!r p:A->bool. prime_ideal r p ==> primary_ideal r p`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[primary_ideal; PRIME_IMP_PROPER_IDEAL; RADICAL_PRIME_IDEAL] THEN
  ASM_MESON_TAC[prime_ideal]);;

let PRIMARY_IDEAL_RADICAL_PRIME = prove
 (`!r q:A->bool. primary_ideal r q ==> prime_ideal r (radical r q)`,
  REWRITE_TAC[primary_ideal; PROPER_IDEAL] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[prime_ideal; PROPER_IDEAL] THEN
  ASM_SIMP_TAC[RING_IDEAL_RADICAL; RADICAL_ALT; IN_ELIM_THM; RING_1;
               RING_POW_ONE] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`)))) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ring_pow r x n IN (q:A->bool)` THENL
   [ASM_MESON_TAC[]; DISJ2_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ring_pow r x n:A`; `ring_pow r y n:A`]) THEN
  ASM_SIMP_TAC[RING_POW; GSYM RING_MUL_POW; RADICAL_ALT; IN_ELIM_THM;
               RING_POW_POW] THEN
  MESON_TAC[]);;

let MAXIMAL_RADICAL_IMP_PRIMARY_IDEAL = prove
 (`!(r:A ring) q.
        ring_ideal r q /\ maximal_ideal r (radical r q) ==> primary_ideal r q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[primary_ideal] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[PROPER_IDEAL] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
    ASM_SIMP_TAC[PROPER_IDEAL; RING_IDEAL_RADICAL] THEN
    SUBGOAL_THEN `q = ring_carrier r:A->bool` SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_EQ_CARRIER]; ALL_TAC] THEN
    SIMP_TAC[radical; IN_ELIM_THM; RING_1] THEN
    EXISTS_TAC `1` THEN SIMP_TAC[RING_POW_1; RING_1; ARITH_EQ];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?b z:A. b IN radical r q /\ z IN ring_carrier r /\
            ring_add r b (ring_mul r y z) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [maximal_ideal]) THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_setadd r (radical r q) (ideal_generated r {y:A})` o CONJUNCT2) THEN
    ASM_SIMP_TAC[PROPER_IDEAL; RING_IDEAL_SETADD; RING_IDEAL_RADICAL;
                 RING_IDEAL_IDEAL_GENERATED] THEN
    ASM_SIMP_TAC[ring_setadd; IDEAL_GENERATED_SING_ALT; IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (~(~p /\ q) ==> r)`) THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    SUBGOAL_THEN `radical r q SUBSET ring_carrier (r:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_RADICAL; RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[PSUBSET_ALT; SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:A` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`w:A`; `ring_0 r:A`] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `ring_0 r:A` THEN ASM_SIMP_TAC[RING_0; RING_MUL_RZERO];
        ASM_MESON_TAC[RING_ADD_RZERO; SUBSET]];
      EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`ring_0 r:A`; `y:A`] THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; IN_RING_IDEAL_0; RING_IDEAL_RADICAL] THEN
      EXISTS_TAC `ring_1 r:A` THEN ASM_SIMP_TAC[RING_1; RING_MUL_RID]];
    ALL_TAC] THEN
  UNDISCH_TAC `(b:A) IN radical r q` THEN REWRITE_TAC[radical; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_sub r x (ring_mul r x b) IN (q:A->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_sub r x (ring_mul r x b) =
                  ring_mul r (ring_mul r x y) (z:A)` SUBST1_TAC THENL
     [UNDISCH_TAC `ring_add r b (ring_mul r y z) = ring_1 r:A` THEN RING_TAC;
      ASM_SIMP_TAC[IN_RING_IDEAL_RMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. ring_sub r x (ring_mul r x (ring_pow r b k)) IN (q:A->bool)`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[ring_pow; RING_MUL_RID; RING_SUB_REFL; IN_RING_IDEAL_0];
      SUBGOAL_THEN
       `ring_sub r x (ring_mul r x (ring_pow r b (SUC k))) =
        ring_add r (ring_sub r x (ring_mul r x (ring_pow r b k)))
                   (ring_mul r (ring_sub r x (ring_mul r x b))
                               (ring_pow r b k:A))`
      SUBST1_TAC THENL
       [REWRITE_TAC[ring_pow] THEN RING_TAC;
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
        ASM_SIMP_TAC[IN_RING_IDEAL_RMUL; RING_POW]]];
    DISCH_THEN(MP_TAC o SPEC `n:num`)] THEN
  SUBGOAL_THEN `ring_mul r x (ring_pow r b n) IN (q:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_RING_IDEAL_LMUL]; ALL_TAC] THEN
  DISCH_TAC THEN UNDISCH_TAC `~((x:A) IN q)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `x = ring_add r (ring_sub r x (ring_mul r x (ring_pow r b n)))
                   (ring_mul r x (ring_pow r b n):A)`
  SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[IN_RING_IDEAL_ADD]]);;

let PRIMARY_IDEAL_POW_MAXIMAL = prove
 (`!(r:A ring) m n.
        maximal_ideal r m /\ ~(n = 0) ==> primary_ideal r (ideal_pow r m n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MAXIMAL_RADICAL_IMP_PRIMARY_IDEAL THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; MAXIMAL_IMP_RING_IDEAL;
               RADICAL_PRIME_IDEAL_POW; MAXIMAL_IMP_PRIME_IDEAL]);;

let PRIMARY_IDEAL_SUBMODULE = prove
 (`!r q:A->bool. primary_ideal r q <=> primary_submodule r (ring_module r) q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[primary_ideal; primary_submodule] THEN
  REWRITE_TAC[SUBMODULE_RING_MODULE] THEN
  REWRITE_TAC[ring_module; FST; SND; RING_ADDITIVE_GROUP] THEN
  ASM_CASES_TAC `ring_ideal r (q:A->bool)` THENL
   [ALL_TAC; ASM_MESON_TAC[PROPER_IMP_RING_IDEAL]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[proper_ideal; PSUBSET] THEN
  ASM_CASES_TAC `q = ring_carrier(r:A ring)` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RADICAL_ALT; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r
          ==> ((?k. ring_pow r a k IN q) <=>
               (?k. !y. y IN ring_carrier r
                        ==> ring_mul r (ring_pow r a k) y IN q))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THEN MATCH_MP_TAC MONO_EXISTS THENL
     [ASM_MESON_TAC[IN_RING_IDEAL_RMUL];
      X_GEN_TAC `k:num` THEN DISCH_THEN(MP_TAC o SPEC `ring_1 r:A`) THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_RID; RING_POW]];
    ALL_TAC] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `a:A`]) THEN
    ASM_SIMP_TAC[] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`y:A`; `x:A`]) THEN
    ASM_SIMP_TAC[] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    ASM_MESON_TAC[]]);;

let RING_IDEAL_SUBMODULE_COLON = prove
 (`!r (M:B group#(A->B->B)) q.
        module r M /\ submodule r M q
        ==> ring_ideal r
             {a | a IN ring_carrier r /\
                  !x. x IN group_carrier(FST M) ==> SND M a x IN q}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `q:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN REPEAT STRIP_TAC THEN
  MODULE_ASM_SIMP_TAC[] THENL
   [ASM_MESON_TAC[IN_SUBGROUP_ID];
    ASM_MESON_TAC[IN_SUBGROUP_INV];
    ASM_MESON_TAC[IN_SUBGROUP_MUL];
    ASM_SMT_TAC[submodule]]);;

let PRIMARY_SUBMODULE_COLON = prove
 (`!r (M:B group#(A->B->B)) q.
        module r M /\ primary_submodule r M q
        ==> primary_ideal r
             {a | a IN ring_carrier r /\
                  !x. x IN group_carrier(FST M) ==> SND M a x IN q}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `q:B->bool`] THEN
  REWRITE_TAC[primary_submodule; FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q:B->bool`]
    RING_IDEAL_SUBMODULE_COLON) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[primary_ideal; PROPER_IDEAL; IN_ELIM_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_1] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(q = group_carrier(G:B group))` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET];
      REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[MODULE_1_SMUL]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `a:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x:B. x IN group_carrier G /\ ~((e:A->B->B) b x IN q)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `(e:A->B->B) b x`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MODULE_ASM_SIMP_TAC[];
      SUBGOAL_THEN `(e:A->B->B) a (e b x) = e (ring_mul r b a) x`
      SUBST1_TAC THENL
       [MODULE_ASM_SIMP_TAC[] THEN ASM_SMT_TAC[MODULE_SMUL_SMUL_SYM];
        ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RADICAL_ALT; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SIMP_TAC[RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Lasker-Noether: in a Noetherian module every proper submodule is a finite *)
(* intersection of irreducible, hence primary, submodules (A-M 7.11-7.13).   *)
(* ------------------------------------------------------------------------- *)

let irreducible_submodule = new_definition
 `irreducible_submodule (r:A ring) (M:B group#(A->B->B)) q <=>
        submodule r M q /\ ~(q = group_carrier(FST M)) /\
        !s t. submodule r M s /\ submodule r M t /\ s INTER t = q
              ==> s = q \/ t = q`;;

let NOETHERIAN_MODULE_IRREDUCIBLE_DECOMPOSITION = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ noetherian_module r M /\ submodule r M n /\
        ~(n = group_carrier(FST M))
        ==> ?s. FINITE s /\ ~(s = {}) /\
                (!q. q IN s ==> irreducible_submodule r M q) /\
                INTERS s = n`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[NOETHERIAN_MODULE; WF_IND] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\n:B->bool. submodule r (G:B group,e:A->B->B) n
               ==> ~(n = group_carrier G)
               ==> ?s. FINITE s /\ ~(s = {}) /\
                       (!q. q IN s ==> irreducible_submodule r (G,e) q) /\
                       INTERS s = n`) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `n:B->bool` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `irreducible_submodule r (G:B group,e:A->B->B) n` THENL
   [EXISTS_TAC `{n:B->bool}` THEN
    ASM_REWRITE_TAC[FINITE_SING; NOT_INSERT_EMPTY; IN_SING; INTERS_1] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `~irreducible_submodule r (G:B group,e:A->B->B) n` THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [irreducible_submodule] THEN
  ASM_REWRITE_TAC[FST; NOT_FORALL_THM; NOT_IMP; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` (X_CHOOSE_THEN `t:B->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(s:B->bool) SUBSET group_carrier G /\ (t:B->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  REMOVE_THEN "ih" (fun ih ->
    MP_TAC(SPEC `s:B->bool` ih) THEN MP_TAC(SPEC `t:B->bool` ih)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `v UNION w:(B->bool)->bool` THEN
  ASM_REWRITE_TAC[FINITE_UNION; EMPTY_UNION; IN_UNION; INTERS_UNION] THEN
  ASM_MESON_TAC[]);;

let IRREDUCIBLE_IMP_PRIMARY_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) q.
        module r M /\ noetherian_module r M /\ irreducible_submodule r M q
        ==> primary_submodule r M q`,
  let lemma = prove
   (`!G n g h:B.
        n subgroup_of G /\ g IN n /\ h IN group_carrier G
        ==> (group_mul G g h IN n <=> h IN n)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(g:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `h = group_mul G (group_inv G g) (group_mul G g h:B)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
      ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]]) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `q:B->bool`] THEN
  REWRITE_TAC[irreducible_submodule; primary_submodule; FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "irr"))))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
    NOETHERIAN_MODULE_EQ_ACC) THEN
  ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\k. {y | y IN group_carrier G /\
             (e:A->B->B) (ring_pow r a k) y IN q}`) THEN
  ASM_SIMP_TAC[SUBMODULE_SMUL_PREIMAGE; RING_POW] THEN
  REWRITE_TAC[NOT_FORALL_THM; PSUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` MP_TAC) THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier G /\ (e:A->B->B) (ring_pow r a k) y IN q} SUBSET
    {y | y IN group_carrier G /\ e (ring_pow r a (k + 1)) y IN q}`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; GSYM ADD1; ring_pow] THEN
    MODULE_ASM_SIMP_TAC[RING_POW] THEN ASM_SMT_TAC[submodule];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  EXISTS_TAC `k:num` THEN
  ABBREV_TAC `b = ring_pow r (a:A) k` THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier G /\ (e:A->B->B) a (e b m) IN q ==> e b m IN q`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:B`) THEN
    EXPAND_TAC "b" THEN REWRITE_TAC[GSYM ADD1; ring_pow] THEN
    MODULE_ASM_SIMP_TAC[RING_POW] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "irr" (MP_TAC o SPECL
   [`group_setmul G q (IMAGE ((e:A->B->B) b) (group_carrier G))`;
    `module_span r (G:B group,e:A->B->B) (x INSERT q)`]) THEN
  SUBGOAL_THEN
   `submodule r (G:B group,e:A->B->B) (IMAGE (e b) (group_carrier G))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                   `e:A->B->B`; `(e:A->B->B) b`] SUBMODULE_GROUP_IMAGE) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; group_image];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBMODULE_GROUP_SETMUL; SUBMODULE_MODULE_SPAN] THEN
  SUBGOAL_THEN `(x:B) IN module_span r (G:B group,e:A->B->B) (x INSERT q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `(x:B) INSERT q`]
      MODULE_SPAN_SUPERSET) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; SET_TAC[]];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [DISCH_THEN(SUBST1_TAC o SYM) THEN X_GEN_TAC `m:B` THEN DISCH_TAC THEN
      REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `(e:A->B->B) b m`] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      ASM_SMT_TAC[IN_SUBGROUP_ID; GROUP_MUL_LID; MODULE_SMUL];
      ASM_MESON_TAC[]]] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:B` THEN
  REWRITE_TAC[IN_INTER] THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`z:B`; `group_id G:B`] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      ASM_SMT_TAC[MODULE_SMUL_ID; GROUP_ID; GROUP_MUL_RID; SUBSET];
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `(x:B) INSERT q`]
        MODULE_SPAN_SUPERSET) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ASM SET_TAC[]]]] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `w1:B` (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) MP_TAC) THEN
  UNDISCH_TAC `(y:B) IN IMAGE ((e:A->B->B) b) (group_carrier G)` THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `q:B->bool`; `x:B`]
    MODULE_SPAN_INSERT_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `w2:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(w1:B) IN group_carrier G /\ (w2:B) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->B->B) a (e b m) IN q` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `q:B->bool`; `(e:A->B->B) a w1`;
                   `(e:A->B->B) a (e b m)`] lemma) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[submodule]; MODULE_ASM_SIMP_TAC[]];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN
     `group_mul G ((e:A->B->B) a w1) (e a (e b m)) =
      e a (group_mul G w1 (e b m))`
    SUBST1_TAC THENL [MODULE_ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
    MODULE_ASM_SIMP_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[submodule; MODULE_SMUL_SMUL_SYM];
      ASM_SMT_TAC[submodule]];
    ASM_SMT_TAC[IN_SUBGROUP_MUL]]);;

let NOETHERIAN_MODULE_PRIMARY_DECOMPOSITION = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ noetherian_module r M /\ submodule r M n /\
        ~(n = group_carrier(FST M))
        ==> ?s. FINITE s /\ ~(s = {}) /\
                (!q. q IN s ==> primary_submodule r M q) /\
                INTERS s = n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `n:B->bool`]
    NOETHERIAN_MODULE_IRREDUCIBLE_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  ASM_MESON_TAC[IRREDUCIBLE_IMP_PRIMARY_SUBMODULE]);;

let FINITELY_GENERATED_MODULE_PRIMARY_DECOMPOSITION = prove
 (`!r (M:B group#(A->B->B)) n.
        noetherian_ring r /\ module r M /\ finitely_generated_module r M /\
        submodule r M n /\ ~(n = group_carrier(FST M))
        ==> ?s. FINITE s /\ ~(s = {}) /\
                (!q. q IN s ==> primary_submodule r M q) /\
                INTERS s = n`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NOETHERIAN_MODULE_PRIMARY_DECOMPOSITION THEN
  ASM_MESON_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED]);;

let NOETHERIAN_RING_PRIMARY_DECOMPOSITION = prove
 (`!r j:A->bool.
        noetherian_ring r /\ proper_ideal r j
        ==> ?s. FINITE s /\ ~(s = {}) /\
                (!q. q IN s ==> primary_ideal r q) /\
                INTERS s = j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`; `j:A->bool`]
    NOETHERIAN_MODULE_PRIMARY_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; NOETHERIAN_RING_MODULE;
                  SUBMODULE_RING_MODULE; PRIMARY_IDEAL_SUBMODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN
  ASM_MESON_TAC[proper_ideal; PSUBSET_IRREFL]);;

(* ------------------------------------------------------------------------- *)
(* A primary submodule q has Ass(M/q) = {p}, with p the radical of (q : M),  *)
(* over a Noetherian ring (Eisenbud 3.9).                                    *)
(* ------------------------------------------------------------------------- *)

let ASSOCIATED_PRIMES_QUOTIENT_PRIMARY = prove
 (`!r (M:B group#(A->B->B)) q.
        noetherian_ring r /\ module r M /\ primary_submodule r M q
        ==> associated_primes r (quotient_module M q) =
            {radical r {a | a IN ring_carrier r /\
                            !x. x IN group_carrier(FST M)
                                ==> SND M a x IN q}}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `q:B->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q:B->bool`]
    PRIMARY_SUBMODULE_COLON) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ABBREV_TAC
   `c = {a | a IN ring_carrier r /\
             !x. x IN group_carrier G ==> (e:A->B->B) a x IN q}` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMARY_IDEAL_RADICAL_PRIME) THEN
  SUBGOAL_THEN `ring_ideal r (c:A->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[primary_ideal; PROPER_IMP_RING_IDEAL]; ALL_TAC] THEN
  UNDISCH_TAC `primary_submodule r (G:B group,e:A->B->B) q` THEN
  REWRITE_TAC[primary_submodule; FST; SND] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(q:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `!s a:C. ~(s = {}) /\ (!x. x IN s ==> x = a) ==> s = {a}`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `quotient_module (G:B group,e:A->B->B) q`]
      ASSOCIATED_PRIMES_EQ_EMPTY) THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[quotient_module; FST] THEN
    ASM_SIMP_TAC[TRIVIAL_QUOTIENT_GROUP_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ASSOCIATED_PRIMES] THEN X_GEN_TAC `P:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `d:B->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?x:B. x IN group_carrier G /\ d = right_coset G q x`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(d:B->bool) IN
      group_carrier(FST(quotient_module (G:B group,e:A->B->B) q))` THEN
    REWRITE_TAC[quotient_module; FST] THEN ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q:B->bool`; `x:B`]
    ELEMENT_ANNIHILATOR_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `~((x:B) IN q)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_1 r IN (P:A->bool)` MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM; RING_1] THEN
      MODULE_ASM_SIMP_TAC[];
      ASM_MESON_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl)) THEN
  ASM_SIMP_TAC[RADICAL_ALT] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `x:B`]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    EXPAND_TAC "c" THEN SIMP_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_POW];
    DISCH_THEN(X_CHOOSE_TAC `k:num`)] THEN
  MP_TAC(ISPECL [`r:A ring`; `{a | a IN ring_carrier r /\
                                   (e:A->B->B) a x IN q}`; `a:A`; `k:num`]
    RING_POW_IN_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `(e:A->B->B) (ring_pow r a k) x IN q`
   (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `ring_pow r a k IN (c:A->bool)` THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ASM_SIMP_TAC[RING_POW]]);;

(* ------------------------------------------------------------------------- *)
(* Ass(M/n) through conductors (n : x), and a prime conductor inside a       *)
(* submodule over a Noetherian ring.                                         *)
(* ------------------------------------------------------------------------- *)

let ASSOCIATED_PRIMES_QUOTIENT_MODULE = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n
        ==> associated_primes r (quotient_module M n) =
            {p | prime_ideal r p /\
                 ?x. x IN group_carrier(FST M) /\
                     {a | a IN ring_carrier r /\ SND M a x IN n} = p}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`]
    ELEMENT_ANNIHILATOR_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `p:A->bool` THEN
  REWRITE_TAC[IN_ASSOCIATED_PRIMES; IN_ELIM_THM] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `group_carrier(FST(quotient_module (G:B group,e:A->B->B) n)) =
    IMAGE (right_coset G n) (group_carrier G)`
  SUBST1_TAC THENL
   [REWRITE_TAC[quotient_module; FST] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; SIMPLE_IMAGE; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE] THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(x:B) IN group_carrier G` THEN ASM_SIMP_TAC[]);;

let PRIME_CONDUCTOR_EXISTS = prove
 (`!r (M:B group#(A->B->B)) n s x.
        noetherian_ring r /\ module r M /\ submodule r M n /\
        submodule r M s /\ x IN s /\ ~(x IN n)
        ==> ?y. y IN s /\ ~(y IN n) /\
                prime_ideal r {a | a IN ring_carrier r /\ SND M a y IN n} /\
                {a | a IN ring_carrier r /\ SND M a x IN n} SUBSET
                {a | a IN ring_carrier r /\ SND M a y IN n}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `s:B->bool`; `x:B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN group_carrier G
          ==> ring_ideal r {a | a IN ring_carrier r /\ (e:A->B->B) a y IN n}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`; `y:B`]
      RING_IDEAL_MODULE_CONDUCTOR) THEN
    ASM_REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `{{a | a IN ring_carrier r /\ (e:A->B->B) a y IN n} | y |
     y IN s /\ ~(y IN n) /\
     {a | a IN ring_carrier r /\ e a x IN n} SUBSET
     {a | a IN ring_carrier r /\ e a y IN n}}` o
   GEN_REWRITE_RULE I [NOETHERIAN_RING_EQ_MAXIMAL]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `{a | a IN ring_carrier r /\ (e:A->B->B) a x IN n}` THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[SUBSET_REFL];
      REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_MESON_TAC[SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_GSPEC; FORALL_IN_GSPEC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (LABEL_TAC "max"))) THEN
  EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[prime_ideal; PROPER_IDEAL] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; RING_1] THEN MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(e:A->B->B) b y IN n` THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "max" (MP_TAC o SPEC `(e:A->B->B) b y`) THEN
  SUBGOAL_THEN
   `{c | c IN ring_carrier r /\ (e:A->B->B) c y IN n} SUBSET
    {c | c IN ring_carrier r /\ e c (e b y) IN n}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
      MODULE_SMUL_SMUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SMT_TAC[submodule];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[submodule]; ASM_SMT_TAC[SUBSET_TRANS]];
    ALL_TAC] THEN
  REWRITE_TAC[PSUBSET] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\s:A->bool. (a:A) IN s`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(e:A->B->B) a (e b y) = e (ring_mul r a b) y` SUBST1_TAC THENL
   [MODULE_ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The first uniqueness theorem: for an irredundant primary decomposition    *)
(* n = INTERS Q the primes rad(q : M) are exactly Ass(M/n) (Atiyah-Macdonald *)
(* 4.5 and exercise 4.21, Eisenbud 3.10).                                    *)
(* ------------------------------------------------------------------------- *)

let PRIMARY_SUBMODULE_CONDUCTOR_RADICAL = prove
 (`!r (M:B group#(A->B->B)) q x.
        module r M /\ primary_submodule r M q /\
        x IN group_carrier(FST M) /\ ~(x IN q)
        ==> radical r {a | a IN ring_carrier r /\ SND M a x IN q} =
            radical r {a | a IN ring_carrier r /\
                           !y. y IN group_carrier(FST M) ==> SND M a y IN q}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `q:B->bool`; `x:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[primary_submodule]) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q:B->bool`]
    RING_IDEAL_SUBMODULE_COLON) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q:B->bool`; `x:B`]
    RING_IDEAL_MODULE_CONDUCTOR) THEN
  ASM_REWRITE_TAC[FST; SND] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RADICAL_ALT] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_SIMP_TAC[RING_POW] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
    UNDISCH_TAC `primary_submodule r (G:B group,e:A->B->B) q` THEN
    REWRITE_TAC[primary_submodule; FST; SND] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_pow r (a:A) k`; `x:B`] o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN MESON_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN ASM_SIMP_TAC[]]);;

let ASSOCIATED_PRIMES_PRIMARY_DECOMPOSITION = prove
 (`!r (M:B group#(A->B->B)) n Q.
        noetherian_ring r /\ module r M /\ FINITE Q /\ ~(Q = {}) /\
        (!q. q IN Q ==> primary_submodule r M q) /\ INTERS Q = n /\
        (!q. q IN Q ==> ~(INTERS(Q DELETE q) SUBSET q))
        ==> associated_primes r (quotient_module M n) =
            IMAGE (\q. radical r {a | a IN ring_carrier r /\
                                      !x. x IN group_carrier(FST M)
                                          ==> SND M a x IN q}) Q`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `Q:(B->bool)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!q:B->bool. q IN Q ==> submodule r (G:B group,e:A->B->B) q /\
                           q SUBSET group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[primary_submodule; SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) n` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl)) THEN
    MATCH_MP_TAC SUBMODULE_INTERS THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ASSOCIATED_PRIMES_QUOTIENT_MODULE; FST; SND] THEN
  SUBGOAL_THEN
   `!a y. a IN ring_carrier r /\ y IN group_carrier G
          ==> ((e:A->B->B) a y IN n <=> !q. q IN Q ==> e a y IN q)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl)) THEN
    REWRITE_TAC[IN_INTERS];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `P:A->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `~((x:B) IN n)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `ring_1 r IN (P:A->bool)` MP_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl)) THEN
        REWRITE_TAC[IN_ELIM_THM; RING_1] THEN MODULE_ASM_SIMP_TAC[];
        ASM_MESON_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?q:B->bool. q IN Q /\ ~(x IN q)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~((x:B) IN n)` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
        check (fun th -> type_of(rhs(concl th)) = `:B->bool`)) THEN
      REWRITE_TAC[IN_INTERS] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `P:A->bool`;
      `{{a | a IN ring_carrier r /\ (e:A->B->B) a x IN q} | q |
        q IN Q /\ ~(x IN q)}`] PRIME_AVOIDANCE_INTERS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC FINITE_IMAGE THEN
        ASM_SIMP_TAC[FINITE_RESTRICT];
        REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `q1:B->bool` THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q1:B->bool`;
                       `x:B`] RING_IDEAL_MODULE_CONDUCTOR) THEN
        ASM_SIMP_TAC[FST; SND];
        REWRITE_TAC[SUBSET; INTERS_GSPEC; IN_ELIM_THM] THEN
        X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
          check (fun th -> type_of(rhs(concl th)) = `:A->bool`)) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
         [ASM_MESON_TAC[]; ASM_SIMP_TAC[]] THEN
        X_GEN_TAC `q':B->bool` THEN DISCH_TAC THEN
        ASM_CASES_TAC `(x:B) IN q'` THENL
         [ASM_SMT_TAC[submodule]; ASM_MESON_TAC[]]];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `q0:B->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q0:B->bool`; `x:B`]
      PRIMARY_SUBMODULE_CONDUCTOR_RADICAL) THEN
    ASM_SIMP_TAC[FST; SND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q0:B->bool`; `x:B`]
      RING_IDEAL_MODULE_CONDUCTOR) THEN
    ASM_SIMP_TAC[FST; SND; RADICAL_ALT] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET]; ASM_REWRITE_TAC[]] THEN
      EXISTS_TAC `1` THEN ASM_SIMP_TAC[RING_POW_1; IN_ELIM_THM] THEN
      UNDISCH_TAC `(a:A) IN P` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
        check (fun th -> type_of(rhs(concl th)) = `:A->bool`)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k:num`)) THEN
      MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `a:A`; `k:num`]
        RING_POW_IN_PRIME_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> r`) THEN
      UNDISCH_TAC
       `{a | a IN ring_carrier r /\ (e:A->B->B) a x IN q0} SUBSET P` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ABBREV_TAC
   `p = radical r {a | a IN ring_carrier r /\
                       !x. x IN group_carrier G ==> (e:A->B->B) a x IN q}` THEN
  SUBGOAL_THEN `prime_ideal r (p:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC PRIMARY_IDEAL_RADICAL_PRIME THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q:B->bool`]
      PRIMARY_SUBMODULE_COLON) THEN
    ASM_SIMP_TAC[FST; SND];
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `s = INTERS(group_carrier G INSERT (Q DELETE (q:B->bool)))` THEN
  SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC SUBMODULE_INTERS THEN
    REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; IN_DELETE] THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x:B. x IN s /\ ~(x IN q)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[INTERS_INSERT; IN_INTER] THEN
    ASM_CASES_TAC `Q DELETE (q:B->bool) = {}` THENL
     [ASM_REWRITE_TAC[INTERS_0; IN_UNIV] THEN
      SUBGOAL_THEN
       `~(q = group_carrier G) /\ (q:B->bool) SUBSET group_carrier G`
      MP_TAC THENL
       [ASM_SMT_TAC[primary_submodule; FST]; SET_TAC[]];
      UNDISCH_TAC
       `!q:B->bool. q IN Q ==> ~(INTERS(Q DELETE q) SUBSET q)` THEN
      DISCH_THEN(MP_TAC o SPEC `q:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(Q DELETE (q:B->bool) = {})` THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_DELETE] THEN
      DISCH_THEN(X_CHOOSE_THEN `q':B->bool` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `(y:B) IN INTERS (Q DELETE q)` THEN
      REWRITE_TAC[IN_INTERS; IN_DELETE] THEN
      DISCH_THEN(MP_TAC o SPEC `q':B->bool`) THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN s ==> y IN group_carrier G /\
                                 !q'. q' IN Q /\ ~(q' = q) ==> y IN q'`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_INTERS; FORALL_IN_INSERT; IN_DELETE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`;
                 `s:B->bool`; `x:B`] PRIME_CONDUCTOR_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
      check (fun th -> rand(concl th) = `n:B->bool`)) THEN
    REWRITE_TAC[IN_INTERS] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:B` THEN
  SUBGOAL_THEN `(y:B) IN group_carrier G /\ ~(y IN q)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((y:B) IN n)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
      check (fun th -> rand(concl th) = `n:B->bool`)) THEN
    REWRITE_TAC[IN_INTERS] THEN ASM_SMT_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier r /\ (e:A->B->B) a y IN n} =
    {a | a IN ring_carrier r /\ e a y IN q}`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_SIMP_TAC[] THEN
    EQ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN X_GEN_TAC `q':B->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `q':B->bool = q` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[submodule];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `prime_ideal r {a | a IN ring_carrier r /\ (e:A->B->B) a y IN n}` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RADICAL_PRIME_IDEAL) THEN
  EXPAND_TAC "p" THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q:B->bool`; `y:B`]
    PRIMARY_SUBMODULE_CONDUCTOR_RADICAL) THEN
  ASM_SIMP_TAC[FST; SND]);;

(* ------------------------------------------------------------------------- *)
(* The primary component at an isolated prime p, minimal among the radicals  *)
(* and belonging to no other component, is determined by n and p (Atiyah-    *)
(* Macdonald 4.10 and 4.11).                                                 *)
(* ------------------------------------------------------------------------- *)

let PRIMARY_DECOMPOSITION_ISOLATED_COMPONENT = prove
 (`!r (M:B group#(A->B->B)) n Q q p.
        module r M /\ FINITE Q /\
        (!q. q IN Q ==> primary_submodule r M q) /\ INTERS Q = n /\
        q IN Q /\
        radical r {a | a IN ring_carrier r /\
                       !x. x IN group_carrier(FST M) ==> SND M a x IN q} = p /\
        (!q'. q' IN Q /\ ~(q' = q)
              ==> ~(radical r {a | a IN ring_carrier r /\
                                   !x. x IN group_carrier(FST M)
                                       ==> SND M a x IN q'} SUBSET p))
        ==> q = {x | x IN group_carrier(FST M) /\
                     ?s. s IN ring_carrier r /\ ~(s IN p) /\ SND M s x IN n}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `Q:(B->bool)->bool`;
    `q:B->bool`; `p:A->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!q':B->bool. q' IN Q
                 ==> ring_ideal r {a | a IN ring_carrier r /\
                                       !x. x IN group_carrier G
                                           ==> (e:A->B->B) a x IN q'}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q':B->bool`]
      RING_IDEAL_SUBMODULE_COLON) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[primary_submodule];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal r (p:A->bool)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
      check (fun th -> type_of(rhs(concl th)) = `:A->bool`)) THEN
    MATCH_MP_TAC PRIMARY_IDEAL_RADICAL_PRIME THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `q:B->bool`]
      PRIMARY_SUBMODULE_COLON) THEN
    ASM_SIMP_TAC[FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s. s IN ring_carrier r /\ ~(s IN p) /\
        !q'. q' IN Q /\ ~(q' = q)
             ==> !x. x IN group_carrier G ==> (e:A->B->B) s x IN q'`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `p:A->bool`;
      `ring_carrier r INSERT
       {{a | a IN ring_carrier r /\
             !x. x IN group_carrier G ==> (e:A->B->B) a x IN q'} | q' |
        q' IN Q /\ ~(q' = q)}`] PRIME_AVOIDANCE_INTERS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_INSERT; FORALL_IN_INSERT; RING_IDEAL_CARRIER] THEN
      REPEAT CONJ_TAC THENL
       [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC FINITE_IMAGE THEN
        ASM_SIMP_TAC[FINITE_RESTRICT];
        REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[];
        REWRITE_TAC[SUBSET; INTERS_INSERT; IN_INTER; INTERS_GSPEC;
                    IN_ELIM_THM] THEN
        ASM_MESON_TAC[]];
      REWRITE_TAC[EXISTS_IN_INSERT; EXISTS_IN_GSPEC] THEN STRIP_TAC THENL
       [ASM_SMT_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL; RING_1; SUBSET];
        UNDISCH_TAC
         `!q'. q' IN Q /\ ~(q' = q)
               ==> ~(radical r {a | a IN ring_carrier r /\
                                    !x. x IN group_carrier G
                                        ==> (e:A->B->B) a x IN q'}
                     SUBSET p)` THEN
        DISCH_THEN(MP_TAC o SPEC `q':B->bool`) THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `radical r (p:A->bool)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RADICAL_MONO THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[RADICAL_PRIME_IDEAL; SUBSET_REFL]]]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[primary_submodule; SUBMODULE_IMP_SUBSET; SUBSET];
      ASM_REWRITE_TAC[]] THEN
    EXISTS_TAC `s:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
      check (fun th -> type_of(rhs(concl th)) = `:B->bool`)) THEN
    REWRITE_TAC[IN_INTERS] THEN X_GEN_TAC `q':B->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `q':B->bool = q` THENL
     [ASM_SMT_TAC[primary_submodule; submodule]; ASM_SMT_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~((t:A) IN p)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
      check (fun th -> type_of(rhs(concl th)) = `:A->bool`)) THEN
    ASM_SIMP_TAC[RADICAL_ALT; IN_ELIM_THM; RING_POW] THEN
    SUBGOAL_THEN `primary_submodule r (G:B group,e:A->B->B) q` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[primary_submodule; FST; SND] THEN
    DISCH_THEN(MP_TAC o SPECL [`t:A`; `x:B`] o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(e:A->B->B) t x IN n` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl) o
      check (fun th -> type_of(rhs(concl th)) = `:B->bool`)) THEN
    REWRITE_TAC[IN_INTERS] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Ass of a product (Eisenbud 3.6 a), and an ideal of zero divisors on a     *)
(* finitely generated module annihilates a nonzero element (Eisenbud 3.2).   *)
(* ------------------------------------------------------------------------- *)

let ASSOCIATED_PRIMES_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> associated_primes r (prod_module M N) =
            associated_primes r M UNION associated_primes r N`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. element_annihilator r (prod_module (G,e) (H,f)) (x,y) =
          element_annihilator r (G:B group,e:A->B->B) x INTER
          element_annihilator r (H:C group,f:A->C->C) y`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELEMENT_ANNIHILATOR; prod_module;
                PROD_GROUP; FST; SND; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `p:A->bool` THEN
  REWRITE_TAC[IN_UNION; IN_ASSOCIATED_PRIMES] THEN
  REWRITE_TAC[prod_module; PROD_GROUP; FST; EXISTS_PAIR_THM; IN_CROSS] THEN
  REWRITE_TAC[GSYM prod_module] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `prime_ideal r (p:A->bool)` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`;
                   `{element_annihilator r (G:B group,e:A->B->B) x,
                     element_annihilator r (H:C group,f:A->C->C) y}`]
      PRIME_AVOIDANCE_INTERS) THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY;
                 INTERS_2; RING_IDEAL_ELEMENT_ANNIHILATOR; FST;
                 SUBSET_REFL] THEN
    REWRITE_TAC[EXISTS_IN_INSERT; NOT_IN_EMPTY] THEN
    UNDISCH_TAC
     `element_annihilator r (G:B group,e:A->B->B) x INTER
      element_annihilator r (H:C group,f:A->C->C) y = p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN STRIP_TAC THENL
     [DISJ1_TAC THEN EXISTS_TAC `x:B`;
      DISJ2_TAC THEN EXISTS_TAC `y:C`] THEN
    ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN SET_TAC[];
    STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`x:B`; `group_id H:C`];
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `x:C`]] THEN
    ASM_SIMP_TAC[GROUP_ID] THEN
    MP_TAC(ISPECL [`r:A ring`; `(H:C group,f:A->C->C)`]
      ELEMENT_ANNIHILATOR_ID) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
      ELEMENT_ANNIHILATOR_ID) THEN
    ASM_REWRITE_TAC[FST] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SIMP_TAC[SET_RULE `(s:A->bool) SUBSET t ==> s INTER t = s`;
             SET_RULE `(t:A->bool) SUBSET s ==> s INTER t = t`;
             ELEMENT_ANNIHILATOR_SUBSET]]);;

let ZERO_DIVISOR_IDEAL_ANNIHILATES = prove
 (`!r (M:B group#(A->B->B)) j.
        noetherian_ring r /\ module r M /\ finitely_generated_module r M /\
        ring_ideal r j /\
        (!a. a IN j
             ==> ?x. x IN group_carrier(FST M) /\ ~(x = group_id(FST M)) /\
                     SND M a x = group_id(FST M))
        ==> ?x. x IN group_carrier(FST M) /\ ~(x = group_id(FST M)) /\
                !a. a IN j ==> SND M a x = group_id(FST M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`;
                 `associated_primes r (M:B group#(A->B->B))`]
    PRIME_AVOIDANCE) THEN
  ASM_SIMP_TAC[FINITE_ASSOCIATED_PRIMES; UNIONS_ASSOCIATED_PRIMES] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [SIMP_TAC[IN_ASSOCIATED_PRIMES];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ASSOCIATED_PRIMES] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->bool` (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC))
   ASSUME_TAC)) THEN
  EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ELEMENT_ANNIHILATOR_PRIME_NONZERO THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `(j:A->bool) SUBSET p` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SIMP_TAC[SUBSET; IN_ELEMENT_ANNIHILATOR]]);;
