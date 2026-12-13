(* ========================================================================= *)
(* The p-finiteness condition and Mazur's finiteness lemma (Mazur,           *)
(* Deformation theory of Galois representations, in                          *)
(* Cornell-Silverman-Stevens, ch. VIII, section 1, p. 246, and section 21,   *)
(* Proposition 2a, p. 286; Gouvea, Galois deformations, Park City lectures,  *)
(* Lecture 1, Theorem 1.6, p. 243, Lecture 2, p. 253, and Lecture 3,         *)
(* Lemma 3.7, p. 275). A continuous homomorphism from a topological group to *)
(* a group A (continuous_group_homomorphisms) is an extensional homomorphism *)
(* that is continuous into the discrete topology on A. A group satisfies the *)
(* p-finiteness condition (p_finiteness_condition) if each open subgroup has *)
(* only finitely many continuous homomorphisms to Z/p (integer_mod_group p); *)
(* open subgroups inherit it (P_FINITENESS_CONDITION_OPEN_SUBGROUP). It then *)
(* has only finitely many continuous homomorphisms into any finite abelian   *)
(* p-group (FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_PGROUP). Cochains, and so  *)
(* cohomology, of a finite group with finite coefficients are finite         *)
(* (FINITE_GROUP_COCHAINS, FINITE_GROUP_COHOMOLOGY), and H^1_cont is finite  *)
(* when the continuous crossed homomorphisms are                             *)
(* (FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1). Mazur's finiteness lemma: for G   *)
(* profinite with the p-finiteness condition and M a finite discrete         *)
(* G-module whose group is a p-group, H^1_cont(G,M) is finite                *)
(* (FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_PGROUP), in particular when M is    *)
(* killed by p (FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_EXPONENT). For a        *)
(* continuous residual representation over a finite field of characteristic  *)
(* p, ad rho-bar is such a module, and H^1 of it is the tangent space        *)
(* D(k[eps]) (DEFORMATIONS_DUAL_NUMBERS), whose finiteness is Schlessinger's *)
(* (H3).                                                                     *)
(* ========================================================================= *)

needs "FLT/contcohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* Continuous homomorphisms and the p-finiteness condition (Mazur, CSS ch.   *)
(* VIII, section 1, p. 246; Gouvea, Lecture 1, Theorem 1.6, p. 243, and      *)
(* Lecture 2, Condition Phi_p, p. 253). The continuous homomorphisms from    *)
(* (G,top) to A are taken extensional on the carrier of G, so that           *)
(* finiteness of the set is meaningful. They are closed under composition    *)
(* with homomorphisms (CONTINUOUS_GROUP_HOMOMORPHISMS_COMPOSE), under        *)
(* pointwise quotients when A is abelian                                     *)
(* (CONTINUOUS_GROUP_HOMOMORPHISMS_DIV), and those into a subgroup are those *)
(* with image inside it (CONTINUOUS_GROUP_HOMOMORPHISMS_INTO_SUBGROUP). The  *)
(* p-finiteness condition asks for finitely many continuous homomorphisms to *)
(* Z/p from every open subgroup with the subspace topology; for profinite G  *)
(* these are the open subgroups of finite index of Mazur's definition, and   *)
(* an open subgroup of an open subgroup is open, so the condition passes to  *)
(* open subgroups (P_FINITENESS_CONDITION_OPEN_SUBGROUP).                    *)
(* ------------------------------------------------------------------------- *)

let continuous_group_homomorphisms = new_definition
 `continuous_group_homomorphisms (G:K group,top:K topology) (A:B group) =
        {f | f IN EXTENSIONAL (group_carrier G) /\
             group_homomorphism (G,A) f /\
             continuous_map (top,discrete_topology(group_carrier A)) f}`;;

let IN_CONTINUOUS_GROUP_HOMOMORPHISMS = prove
 (`!G (top:K topology) (A:B group) f.
        f IN continuous_group_homomorphisms (G,top) A <=>
        f IN EXTENSIONAL (group_carrier G) /\
        group_homomorphism (G,A) f /\
        continuous_map (top,discrete_topology(group_carrier A)) f`,
  REWRITE_TAC[continuous_group_homomorphisms; IN_ELIM_THM]);;

let CONTINUOUS_GROUP_HOMOMORPHISMS_COMPOSE = prove
 (`!G (top:K topology) (A:B group) (A':C group) u f.
        topological_group G top /\ group_homomorphism (A,A') u /\
        f IN continuous_group_homomorphisms (G,top) A
        ==> RESTRICTION (group_carrier G) (u o f) IN
            continuous_group_homomorphisms (G,top) A'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_CONTINUOUS_GROUP_HOMOMORPHISMS;
              RESTRICTION_IN_EXTENSIONAL] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(u:B->C) o (f:K->B)` THEN
    SIMP_TAC[RESTRICTION] THEN
    ASM_MESON_TAC[GROUP_HOMOMORPHISM_COMPOSE];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `(u:B->C) o (f:K->B)` THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `discrete_topology(group_carrier(A:B group))` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FROM_DISCRETE_TOPOLOGY;
                    TOPSPACE_DISCRETE_TOPOLOGY] THEN
    ASM_SMT_TAC[group_homomorphism]]);;

let CONTINUOUS_GROUP_HOMOMORPHISMS_INTO_SUBGROUP = prove
 (`!G (top:K topology) (A:B group) h f.
        topological_group G top /\ h subgroup_of A
        ==> (f IN continuous_group_homomorphisms (G,top)
                    (subgroup_generated A h) <=>
             f IN continuous_group_homomorphisms (G,top) A /\
             IMAGE f (group_carrier G) SUBSET h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_SIMP_TAC[IN_CONTINUOUS_GROUP_HOMOMORPHISMS;
               GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  SUBGOAL_THEN
   `discrete_topology (h:B->bool) =
    subtopology (discrete_topology(group_carrier A)) h`
  SUBST1_TAC THENL
   [REWRITE_TAC[SUBTOPOLOGY_DISCRETE_TOPOLOGY] THEN AP_TERM_TAC THEN
    ASM SET_TAC[];
    ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN MESON_TAC[]]);;

let CONTINUOUS_GROUP_HOMOMORPHISMS_DIV = prove
 (`!G (top:K topology) (A:B group) f g.
        topological_group G top /\ abelian_group A /\
        f IN continuous_group_homomorphisms (G,top) A /\
        g IN continuous_group_homomorphisms (G,top) A
        ==> RESTRICTION (group_carrier G) (\x. group_div A (f x) (g x)) IN
            continuous_group_homomorphisms (G,top) A`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_CONTINUOUS_GROUP_HOMOMORPHISMS;
              RESTRICTION_IN_EXTENSIONAL] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `\x. group_mul A ((f:K->B) x) (group_inv A ((g:K->B) x))` THEN
    SIMP_TAC[RESTRICTION; group_div] THEN
    MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:K group`; `A:B group`; `A:B group`; `g:K->B`;
                   `group_inv (A:B group)`] GROUP_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION; o_DEF];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\x. group_mul A ((f:K->B) x) (group_inv A ((g:K->B) x))` THEN
    ASM_SIMP_TAC[RESTRICTION; group_div] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_DISCRETE_TOPOLOGY] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_DISCRETE_TOPOLOGY]]);;

let p_finiteness_condition = new_definition
 `p_finiteness_condition p (G:K group) (top:K topology) <=>
        !h. h subgroup_of G /\ open_in top h
            ==> FINITE(continuous_group_homomorphisms
                        (subgroup_generated G h,subtopology top h)
                        (integer_mod_group p))`;;

let P_FINITENESS_CONDITION_OPEN_SUBGROUP = prove
 (`!p G (top:K topology) h.
        p_finiteness_condition p G top /\ h subgroup_of G /\ open_in top h
        ==> p_finiteness_condition p (subgroup_generated G h)
                                     (subtopology top h)`,
  REWRITE_TAC[p_finiteness_condition] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `k:K->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(k:K->bool) SUBSET h` ASSUME_TAC THENL
   [ASM_MESON_TAC[OPEN_IN_IMP_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; SUBTOPOLOGY_SUBTOPOLOGY;
               SET_RULE `(k:K->bool) SUBSET h ==> h INTER k = k`] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBGROUP_OF_SUBGROUP_GENERATED_EQ]) THEN
  ASM_MESON_TAC[OPEN_IN_OPEN_SUBTOPOLOGY]);;


(* ------------------------------------------------------------------------- *)
(* Continuous homomorphisms into finite abelian p-groups (the step from Z/p  *)
(* to finite elementary abelian p-groups left implicit in Gouvea, Lecture 3, *)
(* proof of Lemma 3.7, p. 275, and in Mazur, CSS ch. VIII, section 21, proof *)
(* of Proposition 2a, p. 286). Finiteness passes along isomorphisms of the   *)
(* target (FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_ISOMORPHIC) and holds for a *)
(* trivial target (FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_TRIVIAL). For A     *)
(* abelian and h a subgroup, a continuous homomorphism into A is determined, *)
(* up to a continuous homomorphism into h, by its composite with A -> A/h,   *)
(* so finiteness for h and A/h gives it for A                                *)
(* (FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_EXTENSION). A finite abelian       *)
(* p-group of order p^(n+1) has a subgroup of order p^n (SYLOW_THEOREM) with *)
(* quotient cyclic of order p, so isomorphic to Z/p, and induction on n      *)
(* gives finiteness for every finite abelian p-group from finiteness for Z/p *)
(* (FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_PGROUP). This is the devissage for *)
(* p-power order, done on the homomorphisms rather than through the long     *)
(* exact sequence.                                                           *)
(* ------------------------------------------------------------------------- *)

let FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_ISOMORPHIC = prove
 (`!G (top:K topology) (A:B group) (A':C group).
        topological_group G top /\ A isomorphic_group A' /\
        FINITE(continuous_group_homomorphisms (G,top) A')
        ==> FINITE(continuous_group_homomorphisms (G,top) A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[isomorphic_group; GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `u:B->C` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!f:K->B x. f IN continuous_group_homomorphisms (G,top) A /\
               x IN group_carrier G ==> f x IN group_carrier A`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_CONTINUOUS_GROUP_HOMOMORPHISMS; group_homomorphism;
                SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\f:K->B. RESTRICTION (group_carrier G) ((u:B->C) o f)`;
    `continuous_group_homomorphisms (G,top:K topology) (A:B group)`]
   FINITE_IMAGE_INJ_EQ) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f1:K->B`; `f2:K->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:K` THEN
    ASM_CASES_TAC `(x:K) IN group_carrier G` THENL
     [FIRST_X_ASSUM(MP_TAC o C AP_THM `x:K` o check (fun th ->
        is_eq(concl th) &&
        can (find_term ((=) `f1:K->B`)) (concl th))) THEN
      ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[IN_CONTINUOUS_GROUP_HOMOMORPHISMS; IN_EXTENSIONAL]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `continuous_group_homomorphisms (G,top:K topology)
                  (A':C group)` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_GROUP_HOMOMORPHISMS_COMPOSE THEN
    EXISTS_TAC `A:B group` THEN ASM_REWRITE_TAC[]]);;

let FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_TRIVIAL = prove
 (`!G (top:K topology) (A:B group).
        trivial_group A ==> FINITE(continuous_group_homomorphisms (G,top) A)`,
  REWRITE_TAC[trivial_group] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{RESTRICTION (group_carrier G) (\x:K. group_id(A:B group))}` THEN
  REWRITE_TAC[FINITE_SING; SUBSET; IN_SING;
              IN_CONTINUOUS_GROUP_HOMOMORPHISMS] THEN
  X_GEN_TAC `f:K->B` THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `x:K` THEN
  COND_CASES_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,A) (f:K->B)` THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; IN_SING] THEN
    ASM_MESON_TAC[];
    ASM_SMT_TAC[IN_EXTENSIONAL]]);;

let FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_EXTENSION = prove
 (`!G (top:K topology) (A:B group) h.
        topological_group G top /\ abelian_group A /\ h subgroup_of A /\
        FINITE(continuous_group_homomorphisms (G,top)
                 (subgroup_generated A h)) /\
        FINITE(continuous_group_homomorphisms (G,top) (quotient_group A h))
        ==> FINITE(continuous_group_homomorphisms (G,top) A)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN `(h:B->bool) normal_subgroup_of A` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:K->B x. f IN continuous_group_homomorphisms (G,top) A /\
               x IN group_carrier G ==> f x IN group_carrier A`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_CONTINUOUS_GROUP_HOMOMORPHISMS; group_homomorphism;
                SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_group_homomorphisms (G,top) (A:B group) =
    {f | f IN continuous_group_homomorphisms (G,top) A /\
         RESTRICTION (group_carrier G) (right_coset A (h:B->bool) o f) IN
         continuous_group_homomorphisms (G,top:K topology)
                                        (quotient_group A h)}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(!f:K->B. f IN s ==> P f) ==> s = {f | f IN s /\ P f}`) THEN
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_GROUP_HOMOMORPHISMS_COMPOSE THEN
    EXISTS_TAC `A:B group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_FINITE_PREIMAGE_GENERAL THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:K->B->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `?f0:K->B. f0 IN continuous_group_homomorphisms (G,top) A /\
              RESTRICTION (group_carrier G) (right_coset A h o f0) = y`
  THENL
   [ALL_TAC;
    MATCH_MP_TAC(MESON[FINITE_EMPTY]
     `(s:(K->B)->bool) = {} ==> FINITE s`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `f0:K->B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\c:K->B. RESTRICTION (group_carrier G)
                      (\x. group_mul A (c x) ((f0:K->B) x)))
          (continuous_group_homomorphisms (G,top)
             (subgroup_generated A h))` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `f:K->B` THEN STRIP_TAC THEN
  EXISTS_TAC `RESTRICTION (group_carrier G)
               (\x. group_div A ((f:K->B) x) ((f0:K->B) x))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `x:K` THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                   GROUP_MUL_LINV; GROUP_MUL_RID];
      ASM_SMT_TAC[IN_CONTINUOUS_GROUP_HOMOMORPHISMS; IN_EXTENSIONAL]];
    ASM_SIMP_TAC[CONTINUOUS_GROUP_HOMOMORPHISMS_INTO_SUBGROUP;
                 CONTINUOUS_GROUP_HOMOMORPHISMS_DIV] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:K` o check (fun th ->
      is_eq(concl th) &&
      can (find_term ((=) `right_coset (A:B group) (h:B->bool)`))
          (concl th))) THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM; RIGHT_COSET_EQ]]);;

let FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_PGROUP = prove
 (`!G (top:K topology) (A:B group) p.
        topological_group G top /\ prime p /\
        FINITE(continuous_group_homomorphisms (G,top) (integer_mod_group p)) /\
        abelian_group A /\ FINITE(group_carrier A) /\ pgroup {p} A
        ==> FINITE(continuous_group_homomorphisms (G,top) A)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n (D:B group).
        abelian_group D /\ FINITE(group_carrier D) /\
        CARD(group_carrier D) = p EXP n
        ==> FINITE(continuous_group_homomorphisms (G,top:K topology) D)`
   (fun th -> MP_TAC(ISPECL [`A:B group`; `p:num`] FINITE_PGROUP_SING) THEN
              ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[th]) THEN
  INDUCT_TAC THEN X_GEN_TAC `D:B group` THEN STRIP_TAC THENL
   [MATCH_MP_TAC FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_TRIVIAL THEN
    ASM_REWRITE_TAC[TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE; EXP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`D:B group`; `p:num`; `n:num`] SYLOW_THEOREM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[EXP] THEN MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL];
    DISCH_THEN(X_CHOOSE_THEN `h:B->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(h:B->bool) normal_subgroup_of D` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_EXTENSION THEN
  EXISTS_TAC `h:B->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM_MESON_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(group_carrier(quotient_group D (h:B->bool))) = p`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP; LAGRANGE_THEOREM_RIGHT_DIV] THEN
    REWRITE_TAC[EXP] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    MATCH_MP_TAC DIV_MULT THEN ASM_MESON_TAC[EXP_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `top:K topology`;
                 `quotient_group D (h:B->bool)`; `integer_mod_group p`]
                FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPEC `quotient_group D (h:B->bool)`
               ISOMORPHIC_FINITE_CYCLIC_INTEGER_MOD_GROUP) THEN
  ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN
  ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP]);;


(* ------------------------------------------------------------------------- *)
(* Mazur's finiteness lemma (Mazur, CSS ch. VIII, section 21,                *)
(* Proposition 2a, p. 286; Gouvea, Lecture 3, Lemma 3.7, p. 275). For a      *)
(* trivial action the continuous crossed homomorphisms are continuous        *)
(* homomorphisms (CONTINUOUS_CROSSED_HOMOMORPHISMS_TRIVIAL), and H^1_cont is *)
(* finite when they are, since each continuous 1-cocycle comes from a        *)
(* continuous crossed homomorphism (FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1).   *)
(* For M finite and discrete, the kernel U of the action is a finite         *)
(* intersection of open stabilizers, so open normal; inflation-restriction 0 *)
(* -> H^1(G/U,M^U) -> H^1_cont(G,M) -> H^1_cont(U,M) is exact                *)
(* (GROUP_CONTINUOUS_INFLATION_RESTRICTION); G/U and M^U are finite, and U   *)
(* acts trivially, so its continuous crossed homomorphisms are continuous    *)
(* homomorphisms into the p-group M, finitely many by the p-finiteness       *)
(* condition. Hence H^1_cont(G,M) is finite                                  *)
(* (FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_PGROUP); a finite M killed by p is  *)
(* a p-group, by GROUP_POW_EQ_ID                                             *)
(* (FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_EXPONENT).                          *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_CROSSED_HOMOMORPHISMS_TRIVIAL = prove
 (`!G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
        (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
               ==> act g x = x)
        ==> continuous_crossed_homomorphisms G top M act SUBSET
            continuous_group_homomorphisms (G,top) (FST M)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; continuous_crossed_homomorphisms;
              crossed_homomorphisms; IN_CONTINUOUS_GROUP_HOMOMORPHISMS;
              IN_ELIM_THM] THEN
  X_GEN_TAC `f:K->B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1 = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
        profinite_group G top /\ discrete_group_module r G top M act /\
        FINITE(continuous_crossed_homomorphisms G top M act)
        ==> FINITE(group_carrier
                    (FST(group_continuous_cohomology G top M act 1)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [profinite_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
                SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(group_cochains (G:K group) (M:B group#(A->B->B)) 1)`;
    `SND(group_cochains (G:K group) (M:B group#(A->B->B)) 1)`;
    `group_continuous_cocycles G (top:K topology) (M:B group#(A->B->B))
       (act:K->B->B) 1`] SUBMODULE_IMP_SUBGROUP) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  REWRITE_TAC[group_continuous_cohomology; QUOTIENT_MODULE_ALT; FST] THEN
  MATCH_MP_TAC FINITE_QUOTIENT_GROUP THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\f:K->B. RESTRICTION (group_tuples G 1) (\t. f(t 0)))
                    (continuous_crossed_homomorphisms G (top:K topology)
                       (M:B group#(A->B->B)) (act:K->B->B))` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; IN_IMAGE] THEN
  X_GEN_TAC `c:(num->K)->B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `c:(num->K)->B`]
                GROUP_CONTINUOUS_COCYCLES_1) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MATCH_MP (ISPEC `r:A ring` IN_GROUP_COCHAINS)
                 (ASSUME `module (r:A ring) (M:B group#(A->B->B))`)] THEN
  STRIP_TAC THEN
  EXISTS_TAC `RESTRICTION (group_carrier G) (\g. (c:(num->K)->B) (\i. g))` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `t:num->K` THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `(c:(num->K)->B) IN EXTENSIONAL (group_tuples G 1)` THEN
    REWRITE_TAC[IN_EXTENSIONAL] THEN
    DISCH_THEN(MP_TAC o SPEC `t:num->K`) THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(t:num->K) 0 IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(t:num->K) IN group_tuples G 1` THEN
    SIMP_TAC[IN_GROUP_TUPLES; ARITH_RULE `(i:num) < 1 <=> i = 0`] THEN
    MESON_TAC[];
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SIMP_TAC[ARITH_RULE `(i:num) < 1 <=> i = 0`]);;

let FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_PGROUP = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) p.
        profinite_group G top /\ prime p /\ p_finiteness_condition p G top /\
        discrete_group_module r G top M act /\
        FINITE(group_carrier(FST M)) /\ pgroup {p} (FST M)
        ==> FINITE(group_carrier
                    (FST(group_continuous_cohomology G top M act 1)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [profinite_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  ABBREV_TAC
   `U = {g | g IN group_carrier G /\
             !x. x IN group_carrier(FST(M:B group#(A->B->B)))
                 ==> (act:K->B->B) g x = x}` THEN
  SUBGOAL_THEN `(U:K->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN MATCH_MP_TAC NORMAL_SUBGROUP_ACTION_KERNEL THEN
    ASM_SMT_TAC[group_module];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `open_in top (U:K->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[GROUP_ACTION_KERNEL_POINTWISE] THEN
    COND_CASES_TAC THENL
     [ASM_MESON_TAC[GROUP_ID; NOT_IN_EMPTY]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_IN_INTERS THEN
    ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
                 FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[discrete_group_module];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`]
                GROUP_CONTINUOUS_INFLATION_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] FINITE_GROUP_EXACTNESS) o
    MATCH_MP MODULE_EXACTNESS_IMP_GROUP_EXACTNESS o CONJUNCT2) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_GROUP_COHOMOLOGY THEN EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[GROUP_MODULE_QUOTIENT_GROUP; FST;
                 FINITE_SUBGROUP_GENERATED] THEN
    ASM_MESON_TAC[PROFINITE_GROUP_FINITE_QUOTIENT];
    DISCH_THEN MATCH_MP_TAC] THEN
  MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1 THEN
  EXISTS_TAC `r:A ring` THEN
  ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP;
               DISCRETE_GROUP_MODULE_SUBGROUP] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `continuous_group_homomorphisms
                (subgroup_generated (G:K group) U,
                 subtopology (top:K topology) U)
                (FST(M:B group#(A->B->B)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_PGROUP THEN
    EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[TOPOLOGICAL_GROUP_SUBGROUP] THEN
    ASM_SMT_TAC[p_finiteness_condition];
    MATCH_MP_TAC CONTINUOUS_CROSSED_HOMOMORPHISMS_TRIVIAL THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    EXPAND_TAC "U" THEN SIMP_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;

let FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_EXPONENT = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) p.
        profinite_group G top /\ prime p /\ p_finiteness_condition p G top /\
        discrete_group_module r G top M act /\ FINITE(group_carrier(FST M)) /\
        (!x. x IN group_carrier(FST M)
             ==> group_pow (FST M) x p = group_id(FST M))
        ==> FINITE(group_carrier
                    (FST(group_continuous_cohomology G top M act 1)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_GROUP_CONTINUOUS_COHOMOLOGY_1_PGROUP THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `p:num`] THEN
  ASM_REWRITE_TAC[pgroup; IN_SING] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `x:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `x:B`; `p:num`]
                GROUP_POW_EQ_ID) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ASM_MESON_TAC[DIVIDES_TRANS; DIVIDES_PRIME_PRIME]);;
