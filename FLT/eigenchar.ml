(* ========================================================================= *)
(* Eigenvectors and eigencharacters: the four algebraic lemmas of the        *)
(* Deligne-Serre weight-one argument, with the generic lemmas they use.      *)
(* Lemma 1 is MINIMAL_PRIME_IDEAL_EIGENVECTOR, lemma 2                       *)
(* MAXIMAL_IDEAL_ALGEBRAIC_INTEGER_EIGENCHARACTER, lemma 3                   *)
(* INTEGER_MATRIX_EIGENVECTOR_MOD_PRIME and lemma 4                          *)
(* BASE_CHANGE_MODULE_EIGENVECTOR.                                           *)
(*                                                                           *)
(* Lemma 1: a faithful action f of a ring r on a finite-dimensional          *)
(*   space M over an algebraically closed field k, commuting with k; every   *)
(*   minimal prime p of r is the kernel of an eigencharacter chi, with an    *)
(*   eigenvector x whose annihilator in r is p.                              *)
(* Lemma 2: r finite over the integers acting on a finite-dimensional        *)
(*   complex space; every maximal ideal m containing the annihilator is the  *)
(*   inverse image of a maximal ideal n of the algebraic integers under an   *)
(*   eigencharacter chi with values in the algebraic integers.               *)
(* Lemma 3: a common complex eigenvector of integer matrices q i (i IN s),   *)
(*   with eigenvalues alpha i congruent to integers n i modulo a prime m     *)
(*   over p, gives a common eigenvector mod p with the eigenvalues n i mod   *)
(*   p.                                                                      *)
(* Lemma 4: a finite torsion-free module M over a PID r, a faithful          *)
(*   r-algebra s of operators (structure map j, action f), a commutative     *)
(*   group H acting by d commuting with s, and a point lam of s in an        *)
(*   algebraically closed field k containing r (h injective): the base       *)
(*   change of M to k has a common eigenvector w, with eigencharacter lam    *)
(*   for s and a character eps of H into the units of k.                     *)
(*                                                                           *)
(* The action of r is the second module structure module r (FST M,f) on the  *)
(* same group with the commuting condition; faithfulness is                  *)
(* module_annihilator ... = {ring_0 r}; finiteness over the integers is      *)
(* finitely_generated_module integer_ring (algebra_module (integer_ring,r)   *)
(* (ring_of_int r)); the algebraic integers are ring_of_integers             *)
(* complex_ring; the image of an integer matrix in r is ring_matrix_map      *)
(* (ring_of_int r) of it; the base change of a map is base_change_map and    *)
(* the base change of M to k is base_change_module (r,k) h M.                *)
(*                                                                           *)
(* No new constants.                                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 12 theorems of this file are kept.   *)

needs "Multivariate/transcendentals.ml";;
needs "ANT/complex_embeddings.ml";;
needs "Library/representations.ml";;
needs "Algebra/artinian.ml";;
needs "ANT/integral_primes.ml";;

(* ========================================================================= *)
(* Generic lemmas.                                                         *)
(* ========================================================================= *)

let RING_EXISTS_OPERATIONS = prove
 (`!s (z:A) w n a m.
        z IN s /\
        w IN s /\
        (!x. x IN s ==> n x IN s) /\
        (!x y. x IN s /\ y IN s ==> a x y IN s) /\
        (!x y. x IN s /\ y IN s ==> m x y IN s) /\
        (!x y. x IN s /\ y IN s ==> a x y = a y x) /\
        (!x y z. x IN s /\ y IN s /\ z IN s ==> a x (a y z) = a (a x y) z) /\
        (!x. x IN s ==> a z x = x) /\
        (!x. x IN s ==> a (n x) x = z) /\
        (!x y. x IN s /\ y IN s ==> m x y = m y x) /\
        (!x y z. x IN s /\ y IN s /\ z IN s ==> m x (m y z) = m (m x y) z) /\
        (!x. x IN s ==> m w x = x) /\
        (!x y z. x IN s /\ y IN s /\ z IN s
                 ==> m x (a y z) = a (m x y) (m x z))
        ==> ?r. ring_carrier r = s /\ ring_0 r = z /\ ring_1 r = w /\
                ring_neg r = n /\ ring_add r = a /\ ring_mul r = m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `ring(s:A->bool,z:A,w:A,n:A->A,a:A->A->A,m:A->A->A)` THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC `(s:A->bool,z:A,w:A,n:A->A,a:A->A->A,m:A->A->A)`
     (CONJUNCT2 ring_tybij)))) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul]);;

let HOM_MODULE_SPAN_COMMUTING_RING = prove
 (`!k (G:B group) (e:A->B->B) xs.
        module k (G,e) /\
        xs SUBSET group_carrier(FST(hom_module k ((G,e),(G,e)))) /\
        RESTRICTION (group_carrier G) (\x. x) IN xs /\
        (!u v. u IN xs /\ v IN xs
               ==> RESTRICTION (group_carrier G) (u o v) IN xs) /\
        (!u v x. u IN xs /\ v IN xs /\ x IN group_carrier G
                 ==> u(v x) = v(u x))
        ==> ?r. ring_carrier r =
                  module_span k (hom_module k ((G,e),(G,e))) xs /\
                ring_0 r = group_id(FST(hom_module k ((G,e),(G,e)))) /\
                ring_1 r = RESTRICTION (group_carrier G) (\x. x) /\
                ring_neg r = group_inv(FST(hom_module k ((G,e),(G,e)))) /\
                ring_add r = group_mul(FST(hom_module k ((G,e),(G,e)))) /\
                ring_mul r = (\u v. RESTRICTION (group_carrier G) (u o v))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `?HG (He:A->(B->B)->B->B).
        hom_module k ((G:B group,e:A->B->B),(G,e)) = (HG,He)`
  STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR]; ALL_TAC] THEN
  ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN
  SUBGOAL_THEN `module k (HG:(B->B)group,He:A->(B->B)->B->B)` ASSUME_TAC
  THENL
   [MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`;
                   `(G:B group,e:A->B->B)`] MODULE_HOM_MODULE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier HG
        ==> u IN EXTENSIONAL (group_carrier G) /\
            module_homomorphism k ((G:B group,e:A->B->B),(G,e)) u`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`;
                   `(G:B group,e:A->B->B)`] HOM_MODULE_GEN) THEN
    ASM_REWRITE_TAC[FST; SND] THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN group_carrier HG
        ==> module_homomorphism k ((HG,He),(HG,He))
             (\u. RESTRICTION (group_carrier G) ((q:B->B) o u)) /\
            module_homomorphism k
             ((HG:(B->B)group,He:A->(B->B)->B->B),(HG,He))
             (\u. RESTRICTION (group_carrier G) (u o (q:B->B)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                     `e:A->B->B`; `G:B group`; `e:A->B->B`; `q:B->B`]
             HOM_MODULE_POSTCOMPOSE);
      MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                     `e:A->B->B`; `G:B group`; `e:A->B->B`; `q:B->B`]
             HOM_MODULE_PRECOMPOSE)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule k (HG,He) (module_span k (HG,He) (xs:(B->B)->bool)) /\
    module_span k (HG,He) xs SUBSET group_carrier HG /\
    xs SUBSET module_span k (HG:(B->B)group,He:A->(B->B)->B->B) xs`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN; MODULE_SPAN_SUBSET;
                 MODULE_SPAN_SUPERSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!u. u IN xs ==> u IN group_carrier HG) /\
    (!u. u IN xs ==> u IN module_span k (HG,He) xs) /\
    (!u. u IN module_span k (HG:(B->B)group,He:A->(B->B)->B->B) xs
         ==> u IN group_carrier HG)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id HG IN module_span k (HG,He) xs /\
    (!x. x IN module_span k (HG,He) xs
         ==> group_inv HG x IN module_span k (HG,He) xs) /\
    (!x y. x IN module_span k (HG,He) xs /\ y IN module_span k (HG,He) xs
           ==> group_mul HG x y IN
               module_span k (HG:(B->B)group,He:A->(B->B)->B->B) xs)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `submodule k (HG:(B->B)group,He:A->(B->B)->B->B)
                (module_span k (HG,He) (xs:(B->B)->bool))` THEN
    REWRITE_TAC[submodule; subgroup_of] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. u IN xs /\ v IN module_span k (HG,He) xs
          ==> RESTRICTION (group_carrier G) ((u:B->B) o v) IN
              module_span k (HG:(B->B)group,He:A->(B->B)->B->B) xs`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(HG:(B->B)group,He:A->(B->B)->B->B)`;
      `IMAGE (\v:B->B. RESTRICTION (group_carrier (G:B group)) ((u:B->B) o v))
       (xs:(B->B)->bool)`;
      `xs:(B->B)->bool`] MODULE_SPAN_MONO) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `HG:(B->B)group`; `He:A->(B->B)->B->B`; `HG:(B->B)group`;
      `He:A->(B->B)->B->B`;
      `\v:B->B. RESTRICTION (group_carrier (G:B group)) ((u:B->B) o v)`;
      `xs:(B->B)->bool`] MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. u IN module_span k (HG,He) xs /\ v IN module_span k (HG,He) xs
          ==> RESTRICTION (group_carrier G) ((u:B->B) o v) IN
              module_span k (HG:(B->B)group,He:A->(B->B)->B->B) xs`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(HG:(B->B)group,He:A->(B->B)->B->B)`;
      `IMAGE (\u:B->B. RESTRICTION (group_carrier (G:B group)) (u o (v:B->B)))
       (xs:(B->B)->bool)`;
      `module_span k (HG:(B->B)group,He:A->(B->B)->B->B) xs`]
     MODULE_SPAN_MONO) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MODULE_SPAN_SPAN] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `HG:(B->B)group`; `He:A->(B->B)->B->B`; `HG:(B->B)group`;
      `He:A->(B->B)->B->B`;
      `\u:B->B. RESTRICTION (group_carrier (G:B group)) (u o (v:B->B))`;
      `xs:(B->B)->bool`] MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!u x. u IN module_span k (HG,He) xs /\ x IN group_carrier G
           ==> u x IN group_carrier G) /\
    (!u x y. u IN module_span k (HG,He) xs /\
             x IN group_carrier G /\ y IN group_carrier G
             ==> u(group_mul G x y) = group_mul G (u x) (u y)) /\
    (!u x. u IN module_span k (HG:(B->B)group,He:A->(B->B)->B->B) xs /\
           ~(x IN group_carrier (G:B group))
           ==> u x = ARB)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    (SUBGOAL_THEN
      `(u:B->B) IN EXTENSIONAL (group_carrier G) /\
       module_homomorphism k ((G:B group,e:A->B->B),(G,e)) u`
     MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    REWRITE_TAC[IN_EXTENSIONAL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v w. u IN module_span k (HG,He) xs /\
            v IN module_span k (HG,He) xs /\
            w IN module_span k (HG:(B->B)group,He:A->(B->B)->B->B) xs
            ==> RESTRICTION (group_carrier G)
                  ((u:B->B) o RESTRICTION (group_carrier G) (v o w)) =
                RESTRICTION (group_carrier G)
                  (RESTRICTION (group_carrier G) (u o v) o w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `x:B` THEN REWRITE_TAC[RESTRICTION; o_THM] THEN
    ASM_CASES_TAC `(x:B) IN group_carrier G` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN module_span k (HG:(B->B)group,He:A->(B->B)->B->B) xs
        ==> RESTRICTION (group_carrier G)
             (RESTRICTION (group_carrier G) (\x. x) o (u:B->B)) = u`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `x:B` THEN REWRITE_TAC[RESTRICTION; o_THM] THEN
    ASM_CASES_TAC `(x:B) IN group_carrier G` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v w. u IN module_span k (HG,He) xs /\
            v IN module_span k (HG,He) xs /\
            w IN module_span k (HG:(B->B)group,He:A->(B->B)->B->B) xs
            ==> RESTRICTION (group_carrier G) ((u:B->B) o group_mul HG v w) =
                group_mul HG (RESTRICTION (group_carrier G) (u o v))
                             (RESTRICTION (group_carrier G) (u o w))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `x:B` THEN
    MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`;
                   `(G:B group,e:A->B->B)`] HOM_MODULE_MUL_APPLY) THEN
    ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul HG (RESTRICTION (group_carrier G) ((u:B->B) o v))
                   (RESTRICTION (group_carrier G) (u o w)) IN
      module_span k (HG:(B->B)group,He:A->(B->B)->B->B) xs`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(x:B) IN group_carrier G` THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. u IN xs /\
          v IN module_span k (HG:(B->B)group,He:A->(B->B)->B->B) xs
          ==> RESTRICTION (group_carrier G) ((u:B->B) o v) =
              RESTRICTION (group_carrier G) (v o u)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `HG:(B->B)group`; `He:A->(B->B)->B->B`; `HG:(B->B)group`;
      `He:A->(B->B)->B->B`;
      `\v:B->B. RESTRICTION (group_carrier (G:B group)) ((u:B->B) o v)`;
      `\v:B->B. RESTRICTION (group_carrier (G:B group)) (v o (u:B->B))`;
      `xs:(B->B)->bool`] MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN X_GEN_TAC `y:B->B` THEN STRIP_TAC THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
      REWRITE_TAC[RESTRICTION; o_THM] THEN COND_CASES_TAC THEN
      ASM_SMT_TAC[];
      DISCH_THEN(MP_TAC o SPEC `v:B->B`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. u IN module_span k (HG,He) xs /\
          v IN module_span k (HG:(B->B)group,He:A->(B->B)->B->B) xs
          ==> RESTRICTION (group_carrier G) ((u:B->B) o v) =
              RESTRICTION (group_carrier G) (v o u)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `HG:(B->B)group`; `He:A->(B->B)->B->B`; `HG:(B->B)group`;
      `He:A->(B->B)->B->B`;
      `\u:B->B. RESTRICTION (group_carrier (G:B group)) (u o (v:B->B))`;
      `\u:B->B. RESTRICTION (group_carrier (G:B group)) ((v:B->B) o u)`;
      `xs:(B->B)->bool`] MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
      DISCH_THEN(MP_TAC o SPEC `u:B->B`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_EXISTS_OPERATIONS THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LID; GROUP_MUL_LINV] THEN
  MP_TAC(ISPECL [`k:A ring`; `HG:(B->B)group`; `He:A->(B->B)->B->B`]
    MODULE_IMP_ABELIAN_GROUP) THEN
  ASM_REWRITE_TAC[abelian_group] THEN ASM_SMT_TAC[]);;

let HOM_MODULE_RING_ACTION_MODULE = prove
 (`!k (vm:B group#(A->B->B)) (ar:(B->B)ring).
        module k vm /\
        ring_carrier ar SUBSET group_carrier(FST(hom_module k (vm,vm))) /\
        ring_0 ar = group_id(FST(hom_module k (vm,vm))) /\
        ring_1 ar = RESTRICTION (group_carrier(FST vm)) (\x. x) /\
        ring_add ar = group_mul(FST(hom_module k (vm,vm))) /\
        ring_mul ar = (\u v. RESTRICTION (group_carrier(FST vm)) (u o v))
        ==> module ar (FST vm,(\a w. a w)) /\
            (!t c x. t IN ring_carrier ar /\ c IN ring_carrier k /\
                     x IN group_carrier(FST vm)
                     ==> t (SND vm c x) = SND vm c (t x)) /\
            module_annihilator ar (FST vm,(\a w. a w)) = {ring_0 ar}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`k:A ring`; `G:B group`; `e:A->B->B`;
                       `ar:(B->B)ring`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`;
                 `(G:B group,e:A->B->B)`] HOM_MODULE_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `!a:B->B. a IN ring_carrier ar
             ==> a IN EXTENSIONAL (group_carrier G) /\
                 module_homomorphism k ((G,e:A->B->B),(G,e)) a`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:B->B` o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:B->B. a IN ring_carrier ar
             ==> (!x. x IN group_carrier G ==> a x IN group_carrier G) /\
                 (!x y. x IN group_carrier G /\ y IN group_carrier G
                        ==> a (group_mul G x y) = group_mul G (a x) (a y)) /\
                 (!c x. c IN ring_carrier k /\ x IN group_carrier G
                        ==> a ((e:A->B->B) c x) = e c (a x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B->B` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(a:B->B) IN ring_carrier ar`)) THEN
    UNDISCH_TAC `module_homomorphism k ((G:B group,e:A->B->B),(G,e)) a` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[module_def] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
      ASM_SIMP_TAC[RESTRICTION; o_THM]];
    ASM_SIMP_TAC[];
    REWRITE_TAC[module_annihilator] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:B->B` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[HOM_MODULE_ID; FST] THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `group_carrier(G:B group)` THEN
      ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_0] THEN
      ASM_SIMP_TAC[HOM_MODULE_ID; FST; RESTRICTION]]]);;

let INTEGRAL_ELEMENT_FINITELY_GENERATED_INTEGER_MODULE = prove
 (`!(r:A ring) t.
        finitely_generated_module integer_ring
         (algebra_module (integer_ring,r) (ring_of_int r)) /\
        t IN ring_carrier r
        ==> integral_element (integer_ring,r) (ring_of_int r) t`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `r:A ring`; `ring_of_int (r:A ring)`]
    MODULE_ALGEBRA_MODULE) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; algebra_module] THEN
  REWRITE_TAC[finitely_generated_module; RING_ADDITIVE_GROUP] THEN
  DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier r
          ==> ?c. (!i. i IN s ==> c i IN ring_carrier integer_ring) /\
                  y = ring_sum r s (\i. ring_mul r (ring_of_int r (c i)) i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `ring_additive_group(r:A ring)`;
      `\a (x:A). ring_mul r (ring_of_int r a) x`; `s:A->bool`]
      MODULE_SPAN_FREE_MODULE_IMAGE) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(MP_TAC o SPEC `y:A` o GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_IMAGE; CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:B`,`:K`] INTEGRAL_ELEMENT_FINITE_MODULE) THEN
  MAP_EVERY EXISTS_TAC [`s:A->bool`; `\i:A. i`] THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 r:A`) THEN
    REWRITE_TAC[RING_1] THEN MESON_TAC[];
    X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul r (t:A) j`) THEN
    ANTS_TAC THENL [MATCH_MP_TAC RING_MUL THEN ASM SET_TAC[]; MESON_TAC[]]]);;

let MINIMAL_PRIME_IDEAL_EIGENVECTOR =
let lemma_lin = prove
 (`!k G (e:A->B->B) r (f:C->B->B) t.
        module r (G,f) /\
        (!t c x. t IN ring_carrier r /\ c IN ring_carrier k /\
                 x IN group_carrier G
                 ==> f t (e c x) = e c (f t x)) /\
        t IN ring_carrier r
        ==> module_homomorphism k ((G,e),(G,e)) (f t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_homomorphism] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
  EXISTS_TAC `r:C ring` THEN ASM_REWRITE_TAC[]) in
let lemma_nontriv = prove
 (`!r G (f:C->B->B) p.
        module r (G,f) /\
        minimal_prime_over r (module_annihilator r (G,f)) p
        ==> ?x. x IN group_carrier G /\ ~(x = group_id G)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[minimal_prime_over; prime_ideal; proper_ideal; PSUBSET] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module_annihilator r (G,f:C->B->B) = ring_carrier r`
  ASSUME_TAC THENL
   [REWRITE_TAC[module_annihilator; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `a:C` THEN EQ_TAC THEN SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `x:B = group_id G` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; ASM_SMT_TAC[MODULE_SMUL_ID]];
    ASM_MESON_TAC[SUBSET_ANTISYM]]) in
let lemma_schar = prove
 (`!k G (e:A->B->B) r (f:C->B->B) x0.
        field k /\ module k (G,e) /\ module r (G,f) /\
        x0 IN group_carrier G /\ ~(x0 = group_id G) /\
        (!t. t IN ring_carrier r
             ==> ?c. c IN ring_carrier k /\
                     !x. x IN group_carrier G ==> f t x = e c x)
        ==> ?chi. ring_homomorphism(r,k) chi /\
                  ring_kernel(r,k) chi = module_annihilator r (G,f) /\
                  !t x. t IN ring_carrier r /\ x IN group_carrier G
                        ==> f t x = e (chi t) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `chi:C->A`) THEN
  EXISTS_TAC `chi:C->A` THEN
  SUBGOAL_THEN `!t. t IN ring_carrier r ==> (chi:C->A) t IN ring_carrier k`
  (LABEL_TAC "in") THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!t x. t IN ring_carrier r /\ x IN group_carrier G
                      ==> (f:C->B->B) t x = e ((chi:C->A) t) x`
  (LABEL_TAC "ev") THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!t a. t IN ring_carrier r /\ a IN ring_carrier k /\
                      (f:C->B->B) t x0 = e a x0 ==> (chi:C->A) t = a`
  (LABEL_TAC "id") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `(chi:C->A) t`;
                   `a:A`; `x0:B`] MODULE_SMUL_RCANCEL) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun th ->
    ASSUME_TAC(MATCH_MP th (ASSUME `module r (G,f:C->B->B)`)) THEN
    ASSUME_TAC(MATCH_MP th (ASSUME `module k (G,e:A->B->B)`)))
   [MODULE_0_SMUL; MODULE_1_SMUL; MODULE_NEG_SMUL; MODULE_ADD_SMUL;
    MODULE_MUL_SMUL; MODULE_SMUL] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    USE_THEN "in" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    USE_THEN "id" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
    USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th; RING_NEG; RING_ADD; RING_MUL]);
    REWRITE_TAC[ring_kernel; module_annihilator; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `t:C` THEN ASM_CASES_TAC `(t:C) IN ring_carrier r` THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]);
      DISCH_TAC THEN USE_THEN "id" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_0]];
    USE_THEN "ev" MATCH_ACCEPT_TAC]) in
let lemma_casea = prove
 (`!k G (e:A->B->B) r (f:C->B->B) p.
        field k /\ module k (G,e) /\ module r (G,f) /\
        minimal_prime_over r (module_annihilator r (G,f)) p /\
        (!t. t IN ring_carrier r
             ==> ?c. c IN ring_carrier k /\
                     !x. x IN group_carrier G ==> f t x = e c x)
        ==> ?chi. ring_homomorphism(r,k) chi /\ ring_kernel(r,k) chi = p /\
                  ?x. x IN group_carrier G /\ ~(x = group_id G) /\
                      !t. t IN ring_carrier r ==> f t x = e (chi t) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:C ring`; `G:B group`; `f:C->B->B`; `p:C->bool`]
    lemma_nontriv) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `r:C ring`;
                 `f:C->B->B`; `x0:B`] lemma_schar) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi:C->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `chi:C->A` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `x0:B` THEN ASM_SIMP_TAC[]] THEN
  UNDISCH_TAC `minimal_prime_over r (module_annihilator r (G,f:C->B->B)) p` THEN
  REWRITE_TAC[minimal_prime_over] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  MATCH_MP_TAC PRIME_IDEAL_RING_KERNEL THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]) in
let lemma_annsub = prove
 (`!r G (f:C->B->B) w.
        w subgroup_of G
        ==> module_annihilator r (subgroup_generated G w,f) =
            {a | a IN ring_carrier r /\ !x. x IN w ==> f a x = group_id G}`,
  SIMP_TAC[module_annihilator; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
           CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED)]) in
let lemma_split = prove
 (`!k G (e:A->B->B) r (f:C->B->B) p t0.
        algebraically_closed_field k /\
        module k (G,e) /\ finitely_generated_module k (G,e) /\
        module r (G,f) /\
        (!t c x. t IN ring_carrier r /\ c IN ring_carrier k /\
                 x IN group_carrier G
                 ==> f t (e c x) = e c (f t x)) /\
        prime_ideal r p /\ module_annihilator r (G,f) SUBSET p /\
        t0 IN ring_carrier r /\
        ~(?c. c IN ring_carrier k /\
              !x. x IN group_carrier G ==> f t0 x = e c x)
        ==> ?w. submodule k (G,e) w /\ submodule r (G,f) w /\
                finitely_generated_module k (subgroup_generated G w,e) /\
                module_dimension k (subgroup_generated G w,e) <
                module_dimension k (G,e) /\
                module_annihilator r (subgroup_generated G w,f) SUBSET p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `!t. t IN ring_carrier r
                    ==> module_homomorphism k ((G,e:A->B->B),(G,e))
                                            ((f:C->B->B) t)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma_lin THEN
    EXISTS_TAC `r:C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun th ->
    ASSUME_TAC(MATCH_MP th (ASSUME `module r (G,f:C->B->B)`)) THEN
    ASSUME_TAC(MATCH_MP th (ASSUME `module k (G,e:A->B->B)`)))
   [MODULE_SMUL; MODULE_SMUL_ID; MODULE_MUL_SMUL] THEN
  SUBGOAL_THEN `~trivial_group(G:B group)` ASSUME_TAC THENL
   [REWRITE_TAC[trivial_group] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(?c. c IN ring_carrier k /\
                      !x. x IN group_carrier G
                          ==> (f:C->B->B) t0 x = (e:A->B->B) c x)` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `ring_0 k:A` THEN
    ASM_REWRITE_TAC[RING_0; IN_SING] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(G,e):B group#(A->B->B)`; `(f:C->B->B) t0`]
    MODULE_ENDOMORPHISM_EIGENVECTOR) THEN
  ASM_SIMP_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `dl = \x:B. group_div G ((f:C->B->B) t0 x) ((e:A->B->B) c x)` THEN
  SUBGOAL_THEN
   `!x. (dl:B->B) x = group_div G ((f:C->B->B) t0 x) ((e:A->B->B) c x)`
  (LABEL_TAC "dl") THENL [EXPAND_TAC "dl" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `module_homomorphism k ((G,e:A->B->B),(G,e)) (dl:B->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "dl" THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t x. t IN ring_carrier r /\ x IN group_carrier G
                      ==> (dl:B->B) ((f:C->B->B) t x) = f t (dl x)`
  (LABEL_TAC "comm") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "dl" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`r:C ring`; `G:B group`; `f:C->B->B`; `t:C`]
      GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(f:C->B->B) t0 (f t x) = f (ring_mul r t0 t) x /\
                  f t (f t0 x) = f (ring_mul r t t0) x`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_SIMP_TAC[];
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(dl:B->B) v = group_id G` ASSUME_TAC THENL
   [USE_THEN "dl" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[GROUP_DIV_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x1:B. x1 IN group_carrier G /\ ~((dl:B->B) x1 = group_id G)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(?c. c IN ring_carrier k /\
                      !x. x IN group_carrier G
                          ==> (f:C->B->B) t0 x = (e:A->B->B) c x)` THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_THEN(MP_TAC o SPEC `c:A`) THEN
    ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "dl" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[GROUP_DIV_EQ_ID];
    ALL_TAC] THEN
  REMOVE_THEN "dl" (K ALL_TAC) THEN
  ABBREV_TAC `kr = group_kernel (G,G) (dl:B->B)` THEN
  ABBREV_TAC `im = group_image (G,G) (dl:B->B)` THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                 `e:A->B->B`; `dl:B->B`] MODULE_DIMENSION_KERNEL_IMAGE) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                 `e:A->B->B`; `dl:B->B`] SUBMODULE_GROUP_KERNEL) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                 `e:A->B->B`; `dl:B->B`] SUBMODULE_GROUP_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `kr subgroup_of (G:B group) /\ im subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP);
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:B) IN kr /\ (dl:B->B) x1 IN im` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["kr"; "im"] THEN
    REWRITE_TAC[group_kernel; group_image; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(module_dimension k (subgroup_generated G kr,e:A->B->B) = 0) /\
    ~(module_dimension k (subgroup_generated G im,e:A->B->B) = 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `kr:B->bool`]
        SUBMODULE_DIMENSION_EQ_0);
      MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `im:B->bool`]
        SUBMODULE_DIMENSION_EQ_0)] THEN
    ASM_SIMP_TAC[SUBMODULE_GENERATED_OF_SUBMODULE; FST; SND] THEN
    DISCH_TAC THENL
     [UNDISCH_TAC `(v:B) IN kr`; UNDISCH_TAC `(dl:B->B) x1 IN im`] THEN
    ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (G,f:C->B->B) kr` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[submodule] THEN
    EXPAND_TAC "kr" THEN REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "comm" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (G,f:C->B->B) im` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[submodule] THEN
    EXPAND_TAC "im" THEN
    REWRITE_TAC[group_image; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(f:C->B->B) a x` THEN
    USE_THEN "comm" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_annihilator r (subgroup_generated G kr,f:C->B->B) SUBSET p \/
    module_annihilator r (subgroup_generated G im,f) SUBSET p`
  MP_TAC THENL
   [ASM_SIMP_TAC[lemma_annsub] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    REWRITE_TAC[TAUT `p \/ q <=> ~p ==> q`; NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:C` STRIP_ASSUME_TAC) THEN
    X_GEN_TAC `b:C` THEN STRIP_TAC THEN
    UNDISCH_TAC `prime_ideal r (p:C->bool)` THEN REWRITE_TAC[prime_ideal] THEN
    DISCH_THEN(MP_TAC o SPECL [`a:C`; `b:C`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `module_annihilator r (G,f:C->B->B) SUBSET p` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[module_annihilator; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:C->B->B) b x IN kr` ASSUME_TAC THENL
     [EXPAND_TAC "kr" THEN REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
      USE_THEN "comm" (fun th -> ASM_SIMP_TAC[th]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXPAND_TAC "im" THEN REWRITE_TAC[group_image] THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE];
      ASM_SIMP_TAC[]];
    STRIP_TAC THENL [EXISTS_TAC `kr:B->bool`; EXISTS_TAC `im:B->bool`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]) in
let lemma_subann = prove
 (`!k G (e:A->B->B) r (f:C->B->B) p w.
        module k (G,e) /\ module r (G,f) /\
        submodule k (G,e) w /\ submodule r (G,f) w /\
        minimal_prime_over r (module_annihilator r (G,f)) p /\
        module_annihilator r (subgroup_generated G w,f) SUBSET p
        ==> module k (subgroup_generated G w,e) /\
            module r (subgroup_generated G w,f) /\
            group_carrier (subgroup_generated G w) = w /\
            group_id (subgroup_generated G w) = group_id G /\
            w SUBSET group_carrier G /\
            minimal_prime_over r
             (module_annihilator r (subgroup_generated G w,f)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `w subgroup_of (G:B group)` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP);
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED)];
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  UNDISCH_TAC `minimal_prime_over r (module_annihilator r (G,f:C->B->B)) p` THEN
  REWRITE_TAC[minimal_prime_over] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `module_annihilator r (subgroup_generated G w,f:C->B->B)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[lemma_annsub] THEN
  REWRITE_TAC[module_annihilator; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `a:C` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]) in
let lemma_ind = prove
 (`!n k G (e:A->B->B) r (f:C->B->B) p.
        module_dimension k (G,e) = n /\
        algebraically_closed_field k /\
        module k (G,e) /\ finitely_generated_module k (G,e) /\
        module r (G,f) /\
        (!t c x. t IN ring_carrier r /\ c IN ring_carrier k /\
                 x IN group_carrier G
                 ==> f t (e c x) = e c (f t x)) /\
        minimal_prime_over r (module_annihilator r (G,f)) p
        ==> ?chi. ring_homomorphism(r,k) chi /\ ring_kernel(r,k) chi = p /\
                  ?x. x IN group_carrier G /\ ~(x = group_id G) /\
                      !t. t IN ring_carrier r ==> f t x = e (chi t) x`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  MAP_EVERY X_GEN_TAC [`k:A ring`; `G:B group`; `e:A->B->B`; `r:C ring`;
                       `f:C->B->B`; `p:C->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `prime_ideal r (p:C->bool) /\
                module_annihilator r (G,f:C->B->B) SUBSET p`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `minimal_prime_over r (module_annihilator r (G,f:C->B->B)) p` THEN
    SIMP_TAC[minimal_prime_over];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!t. t IN ring_carrier r
        ==> ?c. c IN ring_carrier k /\
                !x. x IN group_carrier G
                    ==> (f:C->B->B) t x = (e:A->B->B) c x` THENL
   [MATCH_MP_TAC lemma_casea THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t0:C` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `r:C ring`;
                 `f:C->B->B`; `p:C->bool`; `t0:C`] lemma_split) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `r:C ring`;
                 `f:C->B->B`; `p:C->bool`; `w:B->bool`] lemma_subann) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC
    `module_dimension k (subgroup_generated G w,e:A->B->B)`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`k:A ring`; `subgroup_generated G (w:B->bool)`; `e:A->B->B`;
    `r:C ring`; `f:C->B->B`; `p:C->bool`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `chi:C->A` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `x:B` THEN ASM_SMT_TAC[SUBSET]) in
  prove
 (`!(k:A ring) (M:B group#(A->B->B)) (r:C ring) (f:C->B->B) (p:C->bool).
        algebraically_closed_field k /\
        module k M /\ finitely_generated_module k M /\
        module r (FST M,f) /\
        (!t c x. t IN ring_carrier r /\ c IN ring_carrier k /\
                 x IN group_carrier(FST M)
                 ==> f t (SND M c x) = SND M c (f t x)) /\
        module_annihilator r (FST M,f) = {ring_0 r} /\
        minimal_prime_ideal r p
        ==> ?chi. ring_homomorphism(r,k) chi /\ ring_kernel(r,k) chi = p /\
                  ?x. x IN group_carrier(FST M) /\ ~(x = group_id(FST M)) /\
                      (!t. t IN p ==> f t x = group_id(FST M)) /\
                      (!t. t IN ring_carrier r /\ f t x = group_id(FST M)
                           ==> t IN p) /\
                      (!t. t IN ring_carrier r ==> f t x = SND M (chi t) x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`k:A ring`; `G:B group`; `e:A->B->B`; `r:C ring`;
                       `f:C->B->B`; `p:C->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`module_dimension k (G:B group,e:A->B->B)`; `k:A ring`;
                 `G:B group`; `e:A->B->B`; `r:C ring`; `f:C->B->B`;
                 `p:C->bool`] lemma_ind) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[minimal_prime_over] THEN
    UNDISCH_TAC `minimal_prime_ideal r (p:C->bool)` THEN
    REWRITE_TAC[MINIMAL_PRIME_IDEAL_OVER; minimal_prime_over; EMPTY_SUBSET] THEN
    MESON_TAC[SING_SUBSET; IN_RING_IDEAL_0; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `chi:C->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:B` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `t:C` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`] MODULE_0_SMUL) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `(chi:C->A) t`;
                   `ring_0 k:A`; `x:B`] MODULE_SMUL_RCANCEL) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_0; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; MODULE_0_SMUL]]);;
