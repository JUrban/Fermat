(* ========================================================================= *)
(* Class formations: the vanishing of H^1, the bound on H^2 and its          *)
(* generators, from conditions on subgroups. These are the abstract steps of *)
(* the cohomology of the idele class group, with no number theory in them.   *)
(*                                                                           *)
(* Let G be a finite group and M a G-module such that H^1(H/N, M^N) is       *)
(* trivial whenever N is a normal subgroup of a subgroup H of G with prime   *)
(* index; M^N is the module of N-invariants, a module over H/N by            *)
(* group_quotient_action, as in the Library's inflation-restriction          *)
(* sequence. If G is solvable then H^1(G, M) is trivial                      *)
(* (GROUP_COHOMOLOGY_1_TRIVIAL_SOLVABLE): go down a chain of subgroups, each *)
(* normal of prime index in the one before (the Library's                    *)
(* SOLVABLE_GROUP_PRIME_ORDER_CHAIN), using at each step the exact sequence  *)
(* 0 -> H^1(H/N, M^N) -> H^1(H, M) -> H^1(N, M)                              *)
(* (GROUP_COHOMOLOGY_INFLATION_RESTRICTION) and the Library's                *)
(* EXTREMELY_SHORT_EXACT_SEQUENCE. In particular H^1(P, M) is trivial for    *)
(* every p-subgroup P (GROUP_COHOMOLOGY_1_TRIVIAL_PGROUP_SUBGROUP, since a   *)
(* finite p-group is solvable by FINITE_PGROUP_IMP_SOLVABLE_GROUP). For any  *)
(* finite G, H^1(S, M) is then trivial for every subgroup S                  *)
(* (GROUP_COHOMOLOGY_1_TRIVIAL_SUBGROUPS): restriction to a Sylow subgroup   *)
(* kills each class x, so by GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION (cor *)
(* o res is multiplication by the index) the order of x divides the index of *)
(* every Sylow subgroup of S, and these indices have no common prime factor. *)
(* This is the H^1 half of the class formation axiom; for the idele class    *)
(* group it gives the vanishing of H^1 from the case of prime degree.        *)
(*                                                                           *)
(* In degree 2 assume moreover that H^1(S, M) is trivial for every subgroup  *)
(* S and that H^2(H/N, M^N) is finite with at most [H:N] elements whenever N *)
(* is normal of prime index in a subgroup H. Then H^2(S, M) is finite with   *)
(* at most |S| elements for every subgroup S                                 *)
(* (GROUP_COHOMOLOGY_2_BOUND_SUBGROUPS; for the idele class group this gives *)
(* the finiteness and the bound of H^2 from the case of prime degree). For a *)
(* p-subgroup P this is GROUP_COHOMOLOGY_2_SOLVABLE_CARD_LE, which goes down *)
(* the same chain with the degree-2 inflation-restriction sequence           *)
(* (GROUP_COHOMOLOGY_2_BOUND_PGROUP_SUBGROUP). In general, restriction to    *)
(* one Sylow subgroup for each prime is jointly injective on H^n(S, M) for n *)
(* >= 1 (GROUP_COHOMOLOGY_RESTRICTION_SYLOW_EQ, by cor o res = index, as in  *)
(* degree 1), so H^2(S, M) embeds in the product of the H^2(P_p, M), which   *)
(* has at most the product of the |P_p| = p^(index p |S|) elements, that is  *)
(* |S| (CARD_CARTESIAN_PRODUCT and the Library's PRIME_FACTORIZATION).       *)
(*                                                                           *)
(* If u in H^2(G, M) has order |G| and |H^2(S, M)| <= |S| for every subgroup *)
(* S, then |H^2(S, M)| = |S| and the restriction of u generates H^2(S, M)    *)
(* for every S (GROUP_COHOMOLOGY_2_RESTRICTION_GENERATOR): the corestriction *)
(* of res(u) is u to the power [G:S], whose order is |S|.                    *)
(* This is the step from H^2(G, C_L) cyclic of order [L:K] to the            *)
(* fundamental class.                                                        *)
(*                                                                           *)
(* The file loads FLT/contcohomology.ml, FLT/localfield_solvable.ml and      *)
(* FLT/tate_lattices.ml.                                                     *)
(* ========================================================================= *)

needs "FLT/contcohomology.ml";;
needs "FLT/localfield_solvable.ml";;
needs "FLT/tate_lattices.ml";;

(* ------------------------------------------------------------------------- *)
(* The vanishing of H^1. If H^1(H/N, M^N) is trivial whenever N is normal of *)
(* prime index in a subgroup H, then H^1(S, M) is trivial for every subgroup *)
(* S (GROUP_COHOMOLOGY_1_TRIVIAL_SUBGROUPS).                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_1_TRIVIAL_SOLVABLE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act /\ FINITE(group_carrier G) /\
        solvable_group G /\
        (!H N. H subgroup_of G /\
               N normal_subgroup_of subgroup_generated G H /\
               prime(CARD(group_carrier
                 (quotient_group (subgroup_generated G H) N)))
               ==> trivial_group(FST(group_cohomology
                    (quotient_group (subgroup_generated G H) N)
                    (subgroup_generated (FST M)
                      (group_invariants (subgroup_generated G N) M act),
                     SND M)
                    (group_quotient_action act) 1)))
        ==> trivial_group(FST(group_cohomology G M act 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `G:K group` SOLVABLE_GROUP_PRIME_ORDER_CHAIN) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:num->K->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i <= n ==> (c:num->K->bool) i subgroup_of G`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(c:num->K->bool) i subgroup_of G` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o CONJUNCT1) THEN
    SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j <= n
        ==> trivial_group(FST(group_cohomology
             (subgroup_generated G ((c:num->K->bool)(n - j)))
             (M:B group#(A->B->B)) (act:K->B->B) 1))`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[SUB_0] THEN
      MATCH_MP_TAC TRIVIAL_GROUP_COHOMOLOGY_TRIVIAL_GROUP THEN
      EXISTS_TAC `r:A ring` THEN
      ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; ARITH_EQ] THEN
      MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN
      REWRITE_TAC[SUBSET_REFL];
      ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `?i. n - SUC j = i /\ n - j = SUC i /\ i < n`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `n - SUC j` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `trivial_group(FST(group_cohomology
        (subgroup_generated G ((c:num->K->bool)(n - j)))
        (M:B group#(A->B->B)) (act:K->B->B) 1))` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `prime`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(c:num->K->bool)(SUC i) SUBSET
      group_carrier(subgroup_generated G ((c:num->K->bool) i))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP; SUBGROUP_OF_IMP_SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G ((c:num->K->bool) i)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
                   `(c:num->K->bool)(SUC i)`]
      GROUP_COHOMOLOGY_INFLATION_RESTRICTION) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 SUBGROUP_GENERATED_IDEMPOT_GEN] THEN
    DISCH_THEN(MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] EXTREMELY_SHORT_EXACT_SEQUENCE) o
      MATCH_MP MODULE_EXACTNESS_IMP_GROUP_EXACTNESS o CONJUNCT2) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[LT_IMP_LE];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[LE_REFL; SUB_REFL; SUBGROUP_GENERATED_GROUP_CARRIER]);;

let GROUP_COHOMOLOGY_1_TRIVIAL_PGROUP_SUBGROUP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) P p.
        group_module r G M act /\ FINITE(group_carrier G) /\
        (!H N. H subgroup_of G /\
               N normal_subgroup_of subgroup_generated G H /\
               prime(CARD(group_carrier
                 (quotient_group (subgroup_generated G H) N)))
               ==> trivial_group(FST(group_cohomology
                    (quotient_group (subgroup_generated G H) N)
                    (subgroup_generated (FST M)
                      (group_invariants (subgroup_generated G N) M act),
                     SND M)
                    (group_quotient_action act) 1))) /\
        P subgroup_of G /\ prime p /\ pgroup {p} (subgroup_generated G P)
        ==> trivial_group(FST(group_cohomology
             (subgroup_generated G P) M act 1))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COHOMOLOGY_1_TRIVIAL_SOLVABLE THEN
  EXISTS_TAC `r:A ring` THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; FINITE_SUBGROUP_GENERATED] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PGROUP_IMP_SOLVABLE_GROUP THEN
    EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`H:K->bool`; `N:K->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(H:K->bool) subgroup_of (G:K group) /\
    H SUBSET group_carrier(subgroup_generated G (P:K->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[
   MATCH_MP SUBGROUP_GENERATED_IDEMPOT_GEN (ASSUME
   `H SUBSET group_carrier(subgroup_generated G (P:K->bool))`)]) THEN
  SUBGOAL_THEN
   `(N:K->bool) SUBSET group_carrier(subgroup_generated G (P:K->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `H:K->bool` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
      check (fun th -> can (term_match []
        `(n:K->bool) normal_subgroup_of (g:K group)`) (concl th)))
    THEN DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT_GEN]);;

let GROUP_COHOMOLOGY_1_TRIVIAL_SUBGROUPS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act /\ FINITE(group_carrier G) /\
        (!H N. H subgroup_of G /\
               N normal_subgroup_of subgroup_generated G H /\
               prime(CARD(group_carrier
                 (quotient_group (subgroup_generated G H) N)))
               ==> trivial_group(FST(group_cohomology
                    (quotient_group (subgroup_generated G H) N)
                    (subgroup_generated (FST M)
                      (group_invariants (subgroup_generated G N) M act),
                     SND M)
                    (group_quotient_action act) 1)))
        ==> !S. S subgroup_of G
                ==> trivial_group(FST(group_cohomology
                     (subgroup_generated G S) M act 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `S:K->bool` THEN DISCH_TAC THEN
  ABBREV_TAC
   `C = FST(group_cohomology (subgroup_generated G (S:K->bool))
             (M:B group#(A->B->B)) (act:K->B->B) 1)` THEN
  SUBGOAL_THEN
   `!x h. x IN group_carrier C /\ h subgroup_of subgroup_generated G S /\
          trivial_group(FST(group_cohomology (subgroup_generated G h)
                              (M:B group#(A->B->B)) (act:K->B->B) 1))
          ==> group_element_order C (x:((num->K)->B)->bool) divides
              CARD {left_coset (subgroup_generated G S) g h |g|
                    g IN group_carrier(subgroup_generated G (S:K->bool))}`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:((num->K)->B)->bool`; `h:K->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `h SUBSET group_carrier(subgroup_generated G (S:K->bool))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (S:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `h:K->bool`; `1`]
      GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 SUBGROUP_GENERATED_IDEMPOT_GEN] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
      ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)`
      (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `x:((num->K)->B)->bool`))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (S:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `h:K->bool`; `1`]
      GROUP_COHOMOLOGY_RESTRICTION) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 SUBGROUP_GENERATED_IDEMPOT_GEN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
               CONJUNCT1) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((num->K)->B)->bool` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `trivial_group(FST(group_cohomology (subgroup_generated G (h:K->bool))
                    (M:B group#(A->B->B)) (act:K->B->B) 1))` THEN
    REWRITE_TAC[trivial_group] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (can (find_term ((=)
        `cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)`)) o concl)) THEN
    ASM_SIMP_TAC[group_homomorphism] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[trivial_group] THEN
  MATCH_MP_TAC(SET_RULE
   `(z:A) IN s /\ (!x. x IN s ==> x = z) ==> s = {z}`) THEN
  REWRITE_TAC[GROUP_ID] THEN
  X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM GROUP_ELEMENT_ORDER_EQ_1] THEN
  SUBGOAL_THEN `FINITE(S:K->bool) /\ ~(CARD(S:K->bool) = 0)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET];
      ASM_SIMP_TAC[CARD_EQ_0] THEN ASM_MESON_TAC[SUBGROUP_OF_IMP_NONEMPTY]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order C (x:((num->K)->B)->bool) divides CARD(S:K->bool)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`x:((num->K)->B)->bool`; `{group_id(G:K group)}`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPEC `subgroup_generated G (S:K->
           bool)` TRIVIAL_SUBGROUP_OF) THEN
        REWRITE_TAC[SUBGROUP_GENERATED];
        MATCH_MP_TAC TRIVIAL_GROUP_COHOMOLOGY_TRIVIAL_GROUP THEN
        EXISTS_TAC `r:A ring` THEN
        ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; ARITH_EQ] THEN
        MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN
        REWRITE_TAC[SUBSET_REFL]];
      ALL_TAC] THEN
    MATCH_MP_TAC(NUMBER_RULE `(m:num) = n ==> d divides m ==> d divides n`) THEN
    MP_TAC(ISPECL [`subgroup_generated G (S:K->bool)`; `{group_id(G:K group)}`]
      LAGRANGE_THEOREM_LEFT) THEN
    ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CARD_SING; MULT_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `subgroup_generated G (S:K->bool)` TRIVIAL_SUBGROUP_OF) THEN
    REWRITE_TAC[SUBGROUP_GENERATED];
    ALL_TAC] THEN
  ASM_CASES_TAC `group_element_order C (x:((num->K)->B)->bool) = 1` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  MP_TAC(ISPECL [`subgroup_generated G (S:K->bool)`; `q:num`;
                 `index q (CARD(S:K->bool))`] SYLOW_THEOREM) THEN
  ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               PRIMEPOW_DIVIDES_INDEX; LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:K->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(P:K->bool) subgroup_of G /\ P SUBSET S` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(P:K->bool) subgroup_of subgroup_generated G S` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `trivial_group(FST(group_cohomology (subgroup_generated G (P:K->bool))
                   (M:B group#(A->B->B)) (act:K->B->B) 1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_COHOMOLOGY_1_TRIVIAL_PGROUP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `q:num`] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FINITE_PGROUP; FINITE_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP; IN_SING] THEN
    ASM_SMT_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:((num->K)->B)->bool`; `P:K->bool`] o
    check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (S:K->bool)`; `P:K->bool`]
    LAGRANGE_THEOREM_LEFT) THEN
  ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED;
    CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
    (ASSUME `(S:K->bool) subgroup_of G`)]) THEN
  SUBGOAL_THEN
   `q * q EXP index q (CARD(S:K->bool)) divides CARD(S:K->bool)`
  MP_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!q d i e n:num. q divides d /\ d divides i /\ i * e = n
                      ==> q * e divides n`) THEN
    MAP_EVERY EXISTS_TAC
     [`group_element_order C (x:((num->K)->B)->bool)`;
      `CARD {left_coset (subgroup_generated G S) g P |g| g IN (S:K->
          bool)}`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN
  MP_TAC(SPECL [`CARD(S:K->bool)`; `q:num`; `SUC(index q (CARD(S:K->bool)))`]
    PRIMEPOW_DIVIDES_INDEX) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(SUC k <= k)`] THEN
  ASM_SMT_TAC[PRIME_1]);;

(* ------------------------------------------------------------------------- *)
(* The bound on H^2. If H^1(S, M) is trivial for every subgroup S and        *)
(* H^2(H/N, M^N) has at most [H:N] elements whenever N is normal of prime    *)
(* index in a subgroup H, then H^2(S, M) has at most |S| elements for every  *)
(* subgroup S (GROUP_COHOMOLOGY_2_BOUND_SUBGROUPS).                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_2_BOUND_PGROUP_SUBGROUP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) P p.
        group_module r G M act /\ FINITE(group_carrier G) /\
        (!S. S subgroup_of G
             ==> trivial_group(FST(group_cohomology
                  (subgroup_generated G S) M act 1))) /\
        (!H N. H subgroup_of G /\
               N normal_subgroup_of subgroup_generated G H /\
               prime(CARD(group_carrier
                 (quotient_group (subgroup_generated G H) N)))
               ==> FINITE(group_carrier(FST(group_cohomology
                    (quotient_group (subgroup_generated G H) N)
                    (subgroup_generated (FST M)
                      (group_invariants (subgroup_generated G N) M act),
                     SND M)
                    (group_quotient_action act) 2))) /\
                   CARD(group_carrier(FST(group_cohomology
                    (quotient_group (subgroup_generated G H) N)
                    (subgroup_generated (FST M)
                      (group_invariants (subgroup_generated G N) M act),
                     SND M)
                    (group_quotient_action act) 2))) <=
                   CARD(group_carrier
                    (quotient_group (subgroup_generated G H) N))) /\
        P subgroup_of G /\ prime p /\ pgroup {p} (subgroup_generated G P)
        ==> FINITE(group_carrier(FST(group_cohomology
                    (subgroup_generated G P) M act 2))) /\
            CARD(group_carrier(FST(group_cohomology
                    (subgroup_generated G P) M act 2))) <= CARD P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV)
    [SYM(MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th)]) THEN
  MATCH_MP_TAC GROUP_COHOMOLOGY_2_SOLVABLE_CARD_LE THEN
  EXISTS_TAC `r:A ring` THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; FINITE_SUBGROUP_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PGROUP_IMP_SOLVABLE_GROUP THEN
    EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED];
    X_GEN_TAC `S:K->bool` THEN
    REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT_GEN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`H:K->bool`; `N:K->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(H:K->bool) subgroup_of (G:K group) /\
    H SUBSET group_carrier(subgroup_generated G (P:K->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[
   MATCH_MP SUBGROUP_GENERATED_IDEMPOT_GEN (ASSUME
   `H SUBSET group_carrier(subgroup_generated G (P:K->bool))`)]) THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT_GEN] THEN
  SUBGOAL_THEN
   `(N:K->bool) SUBSET group_carrier(subgroup_generated G (H:K->bool))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
      check (fun th -> can (term_match []
        `(n:K->bool) normal_subgroup_of (g:K group)`) (concl th)))
    THEN DISCH_THEN(ACCEPT_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET);
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT_GEN]);;

let GROUP_COHOMOLOGY_RESTRICTION_SYLOW_EQ = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) S (P:num->K->bool) n x y.
        group_module r G M act /\ FINITE(group_carrier G) /\ ~(n = 0) /\
        S subgroup_of G /\
        (!p. prime p /\ p divides CARD S
             ==> P p subgroup_of G /\ P p SUBSET S /\
                 CARD(P p) = p EXP index p (CARD S)) /\
        x IN group_carrier(FST(group_cohomology
               (subgroup_generated G S) M act n)) /\
        y IN group_carrier(FST(group_cohomology
               (subgroup_generated G S) M act n)) /\
        (!p. prime p /\ p divides CARD S
             ==> group_cohomology_restriction (subgroup_generated G S) (P p)
                   M act n x =
                 group_cohomology_restriction (subgroup_generated G S) (P p)
                   M act n y)
        ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `C = FST(group_cohomology (subgroup_generated G (S:K->bool))
             (M:B group#(A->B->B)) (act:K->B->B) n)` THEN
  ABBREV_TAC `z = group_div C (x:((num->K)->B)->bool) y` THEN
  SUBGOAL_THEN `(z:((num->K)->B)->bool) IN group_carrier C` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h subgroup_of subgroup_generated G S /\
        group_cohomology_restriction (subgroup_generated G S) h
          (M:B group#(A->B->B)) (act:K->B->B) n x =
        group_cohomology_restriction (subgroup_generated G S) h M act n y
        ==> group_element_order C (z:((num->K)->B)->bool) divides
            CARD {left_coset (subgroup_generated G S) g h |g|
                  g IN group_carrier(subgroup_generated G (S:K->bool))}`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:K->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `h SUBSET group_carrier(subgroup_generated G (S:K->bool))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (S:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `h:K->bool`;
                   `n:num`]
      GROUP_COHOMOLOGY_RESTRICTION) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 SUBGROUP_GENERATED_IDEMPOT_GEN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_cohomology_restriction (subgroup_generated G S) h
        (M:B group#(A->B->B)) (act:K->B->B) n (z:((num->K)->B)->bool) =
      group_id(FST(group_cohomology (subgroup_generated G h) M act n))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL
       [`x:((num->K)->B)->bool`; `y:((num->K)->B)->bool`] o
       MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC GROUP_DIV_REFL THEN
      ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (S:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `h:K->bool`;
                   `n:num`]
      GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 SUBGROUP_GENERATED_IDEMPOT_GEN] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
      ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)`
      (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `z:((num->K)->B)->bool`))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (can (find_term ((=)
        `cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)`)) o concl)) THEN
    ASM_SIMP_TAC[group_homomorphism] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `z:((num->K)->B)->bool = group_id C` MP_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "z" THEN ASM_SMT_TAC[GROUP_DIV_EQ_ID]] THEN
  ASM_SIMP_TAC[GSYM GROUP_ELEMENT_ORDER_EQ_1] THEN
  SUBGOAL_THEN `FINITE(S:K->bool) /\ ~(CARD(S:K->bool) = 0)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET];
      ASM_SIMP_TAC[CARD_EQ_0] THEN ASM_SMT_TAC[SUBGROUP_OF_IMP_NONEMPTY]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order C (z:((num->K)->B)->bool) divides CARD(S:K->bool)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `{group_id(G:K group)}`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPEC `subgroup_generated G (S:K->bool)`
          TRIVIAL_SUBGROUP_OF) THEN
        REWRITE_TAC[SUBGROUP_GENERATED];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `trivial_group(FST(group_cohomology
          (subgroup_generated G {group_id G})
          (M:B group#(A->B->B)) (act:K->B->B) n))`
      MP_TAC THENL
       [MATCH_MP_TAC TRIVIAL_GROUP_COHOMOLOGY_TRIVIAL_GROUP THEN
        EXISTS_TAC `r:A ring` THEN
        ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
        MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN
        REWRITE_TAC[SUBSET_REFL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (S:K->bool)`;
                     `M:B group#(A->B->B)`; `act:K->B->B`;
                     `{group_id(G:K group)}`; `n:num`]
        GROUP_COHOMOLOGY_RESTRICTION) THEN
      SUBGOAL_THEN
       `{group_id(G:K group)} SUBSET
        group_carrier(subgroup_generated G (S:K->bool))`
      ASSUME_TAC THENL
       [REWRITE_TAC[SING_SUBSET] THEN
        MESON_TAC[SUBGROUP_GENERATED; GROUP_ID];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                   SUBGROUP_GENERATED_IDEMPOT_GEN] THEN
      DISCH_THEN(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[trivial_group] THEN
      DISCH_THEN(fun th -> DISCH_THEN(fun th' ->
        MP_TAC(SPEC `x:((num->K)->B)->bool` th) THEN
        MP_TAC(SPEC `y:((num->K)->B)->bool` th) THEN
        REWRITE_TAC[th'])) THEN
      ASM_REWRITE_TAC[IN_SING] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(NUMBER_RULE `(m:num) = n ==> d divides m ==> d divides n`) THEN
    MP_TAC(ISPECL [`subgroup_generated G (S:K->bool)`; `{group_id(G:K group)}`]
      LAGRANGE_THEOREM_LEFT) THEN
    ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CARD_SING; MULT_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `subgroup_generated G (S:K->bool)` TRIVIAL_SUBGROUP_OF) THEN
    REWRITE_TAC[SUBGROUP_GENERATED];
    ALL_TAC] THEN
  ASM_CASES_TAC `group_element_order C (z:((num->K)->B)->bool) = 1` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  SUBGOAL_THEN `q divides CARD(S:K->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `index`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `group_cohomology_restriction:K group->(K->bool)->
        B group#(A->B->B)->(K->B->B)->num->(((num->K)->B)->bool)->
        (((num->K)->B)->bool)`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(P:num->K->bool) q` o
    check (fun th -> is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:K->bool`)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (S:K->bool)`; `(P:num->K->bool) q`]
    LAGRANGE_THEOREM_LEFT) THEN
  ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED; SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `q * q EXP index q (CARD(S:K->bool)) divides CARD(S:K->bool)`
  MP_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!q d i e n:num. q divides d /\ d divides i /\ i * e = n
                      ==> q * e divides n`) THEN
    MAP_EVERY EXISTS_TAC
     [`group_element_order C (z:((num->K)->B)->bool)`;
      `CARD {left_coset (subgroup_generated G S) g ((P:num->K->bool) q) |g|
             g IN (S:K->bool)}`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN
  MP_TAC(SPECL [`CARD(S:K->bool)`; `q:num`; `SUC(index q (CARD(S:K->bool)))`]
    PRIMEPOW_DIVIDES_INDEX) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(SUC k <= k)`] THEN
  ASM_SMT_TAC[PRIME_1]);;

let GROUP_COHOMOLOGY_2_BOUND_SUBGROUPS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act /\ FINITE(group_carrier G) /\
        (!S. S subgroup_of G
             ==> trivial_group(FST(group_cohomology
                  (subgroup_generated G S) M act 1))) /\
        (!H N. H subgroup_of G /\
               N normal_subgroup_of subgroup_generated G H /\
               prime(CARD(group_carrier
                 (quotient_group (subgroup_generated G H) N)))
               ==> FINITE(group_carrier(FST(group_cohomology
                    (quotient_group (subgroup_generated G H) N)
                    (subgroup_generated (FST M)
                      (group_invariants (subgroup_generated G N) M act),
                     SND M)
                    (group_quotient_action act) 2))) /\
                   CARD(group_carrier(FST(group_cohomology
                    (quotient_group (subgroup_generated G H) N)
                    (subgroup_generated (FST M)
                      (group_invariants (subgroup_generated G N) M act),
                     SND M)
                    (group_quotient_action act) 2))) <=
                   CARD(group_carrier
                    (quotient_group (subgroup_generated G H) N)))
        ==> !S. S subgroup_of G
                ==> FINITE(group_carrier(FST(group_cohomology
                       (subgroup_generated G S) M act 2))) /\
                    CARD(group_carrier(FST(group_cohomology
                       (subgroup_generated G S) M act 2))) <= CARD S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `S:K->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(S:K->bool) /\ ~(CARD(S:K->bool) = 0)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET];
      ASM_SIMP_TAC[CARD_EQ_0] THEN ASM_MESON_TAC[SUBGROUP_OF_IMP_NONEMPTY]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?P:num->K->bool.
        !p. prime p /\ p divides CARD(S:K->bool)
            ==> P p subgroup_of G /\ P p SUBSET S /\
                CARD(P p) = p EXP index p (CARD S)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated G (S:K->bool)`; `p:num`;
                   `index p (CARD(S:K->bool))`] SYLOW_THEOREM) THEN
    ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 PRIMEPOW_DIVIDES_INDEX; LE_REFL] THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p /\ p divides CARD(S:K->bool)
        ==> FINITE(group_carrier(FST(group_cohomology
              (subgroup_generated G ((P:num->K->bool) p))
              (M:B group#(A->B->B)) (act:K->B->B) 2))) /\
            CARD(group_carrier(FST(group_cohomology
              (subgroup_generated G (P p)) M act 2))) <= CARD(P p)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `p:num` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `index`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC GROUP_COHOMOLOGY_2_BOUND_PGROUP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `p:num`] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FINITE_PGROUP; FINITE_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP; IN_SING] THEN
    ASM_MESON_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  ABBREV_TAC `k = {p | prime p /\ p divides CARD(S:K->bool)}` THEN
  SUBGOAL_THEN `FINITE(k:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN MATCH_MP_TAC FINITE_SPECIAL_DIVISORS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Y = cartesian_product k
         (\p. group_carrier(FST(group_cohomology
                (subgroup_generated G ((P:num->K->bool) p))
                (M:B group#(A->B->B)) (act:K->B->B) 2)))` THEN
  SUBGOAL_THEN
   `FINITE(Y:(num->((num->K)->B)->bool)->bool) /\ CARD Y <= CARD(S:K->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN
    MP_TAC(ISPECL
     [`k:num->bool`;
      `\p. group_carrier(FST(group_cohomology
             (subgroup_generated G ((P:num->K->bool) p))
             (M:B group#(A->B->B)) (act:K->B->B) 2))`]
      CARD_CARTESIAN_PRODUCT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "k" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS `nproduct k (\p. CARD((P:num->K->bool) p))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NPRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "k" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP_LE THEN
    MP_TAC(SPEC `CARD(S:K->bool)` PRIME_FACTORIZATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC NPRODUCT_EQ THEN
    EXPAND_TAC "k" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = \x:((num->K)->B)->bool.
          RESTRICTION k
           (\p. group_cohomology_restriction (subgroup_generated G S)
                  ((P:num->K->bool) p) (M:B group#(A->B->B)) (act:K->B->B)
                  2 x)` THEN
  ABBREV_TAC
   `C = FST(group_cohomology (subgroup_generated G (S:K->bool))
             (M:B group#(A->B->B)) (act:K->B->B) 2)` THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier C /\ y IN group_carrier C /\
          (f:(((num->K)->B)->bool)->num->((num->K)->B)->bool) x = f y
          ==> x = y`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:((num->K)->B)->bool`; `y:((num->K)->B)->bool`] THEN
    EXPAND_TAC "f" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    EXPAND_TAC "k" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `S:K->bool`; `P:num->K->bool`; `2`;
      `x:((num->K)->B)->bool`; `y:((num->K)->B)->bool`]
      GROUP_COHOMOLOGY_RESTRICTION_SYLOW_EQ) THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:(((num->K)->B)->bool)->num->((num->K)->B)->bool)
          (group_carrier C) SUBSET Y`
  ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN EXPAND_TAC "f" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CARTESIAN_PRODUCT;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
    EXPAND_TAC "k" THEN REWRITE_TAC[IN_ELIM_THM; RESTRICTION] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `p:num` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `index`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(P:num->K->bool) p SUBSET group_carrier(subgroup_generated G S)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (S:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
                   `(P:num->K->bool) p`; `2`]
      GROUP_COHOMOLOGY_RESTRICTION) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 SUBGROUP_GENERATED_IDEMPOT_GEN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((num->K)->B)->bool` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier C:(((num->K)->B)->bool)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`f:(((num->K)->B)->bool)->num->((num->K)->B)->bool`;
      `group_carrier C:(((num->K)->B)->bool)->bool`] FINITE_IMAGE_INJ_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS `CARD(Y:(num->((num->K)->B)->bool)->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`f:(((num->K)->B)->bool)->num->((num->K)->B)->bool`;
    `group_carrier C:(((num->K)->B)->bool)->bool`] CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Generators of H^2. A class of order |G| restricts to a generator of       *)
(* H^2(S, M) when |H^2(S, M)| <= |S| for all S                               *)
(* (GROUP_COHOMOLOGY_2_RESTRICTION_GENERATOR).                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_2_RESTRICTION_GENERATOR = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) u.
        group_module r G M act /\ FINITE(group_carrier G) /\
        u IN group_carrier(FST(group_cohomology G M act 2)) /\
        group_element_order (FST(group_cohomology G M act 2)) u =
        CARD(group_carrier G) /\
        (!S. S subgroup_of G
             ==> FINITE(group_carrier(FST(group_cohomology
                         (subgroup_generated G S) M act 2))) /\
                 CARD(group_carrier(FST(group_cohomology
                         (subgroup_generated G S) M act 2))) <= CARD S)
        ==> !S. S subgroup_of G
                ==> group_carrier(FST(group_cohomology
                       (subgroup_generated G S) M act 2)) HAS_SIZE CARD S /\
                    subgroup_generated
                     (FST(group_cohomology (subgroup_generated G S) M act 2))
                     {group_cohomology_restriction G S M act 2 u} =
                    FST(group_cohomology (subgroup_generated G S) M act 2)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `D = FST(group_cohomology (G:K group) (M:B group#(A->B->B))
                             (act:K->B->B) 2)` THEN
  STRIP_TAC THEN X_GEN_TAC `S:K->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `S:K->bool`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `C = FST(group_cohomology (subgroup_generated G (S:K->bool))
             (M:B group#(A->B->B)) (act:K->B->B) 2)` THEN
  ABBREV_TAC
   `y = group_cohomology_restriction G (S:K->bool) (M:B group#(A->B->B))
          (act:K->B->B) 2 (u:((num->K)->B)->bool)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(y:((num->K)->B)->bool) IN group_carrier C` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `S:K->bool`; `2`]
      GROUP_COHOMOLOGY_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
               CONJUNCT1) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `u:((num->K)->B)->bool` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `m = CARD {left_coset G g (S:K->
      bool) |g| g IN group_carrier G}` THEN
  SUBGOAL_THEN `m * CARD(S:K->bool) = CARD(group_carrier(G:K group))`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN MATCH_MP_TAC LAGRANGE_THEOREM_LEFT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(group_carrier(G:K group)) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(S:K->bool) = 0) /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `S:K->bool`; `2`]
    GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE] THEN ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `u:((num->K)->B)->bool`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_element_order D (group_pow D (u:((num->K)->B)->bool) m) =
    CARD(S:K->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_POW_GEN] THEN
    UNDISCH_TAC `m * CARD(S:K->bool) = CARD(group_carrier(G:K group))` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[NUMBER_RULE `gcd(m * s:num,m) = m`] THEN
    ASM_SIMP_TAC[DIV_MULT; MULT_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(S:K->bool) divides group_element_order C (y:((num->K)->B)->bool)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_element_order D (group_pow D (u:((num->K)->B)->bool) m) =
      CARD(S:K->bool)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `(cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)) y =
      group_pow D (u:((num->K)->B)->bool) m` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_ELEMENT_ORDER_HOMOMORPHIC_IMAGE THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (can (find_term ((=)
        `cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)`)) o concl)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order C (y:((num->K)->B)->bool) divides
    CARD(group_carrier C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(group_carrier C:(((num->K)->B)->bool)->bool) = 0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order C (y:((num->K)->B)->bool) = CARD(S:K->bool) /\
    CARD(group_carrier C) = CARD(S:K->bool)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `~(group_element_order C (y:((num->K)->B)->bool) = 0)`
    ASSUME_TAC THENL [ASM_SMT_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
    MP_TAC(SPECL [`CARD(S:K->bool)`;
                  `group_element_order C (y:((num->K)->B)->bool)`]
      DIVIDES_LE) THEN
    MP_TAC(SPECL [`group_element_order C (y:((num->K)->B)->bool)`;
                  `CARD(group_carrier C:(((num->K)->B)->bool)->bool)`]
      DIVIDES_LE) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  REWRITE_TAC[GROUPS_EQ; SUBGROUP_GENERATED] THEN
  REWRITE_TAC[GSYM SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
  ASM_SIMP_TAC[CARD_CYCLIC_SUBGROUP_ORDER; FINITE_SUBGROUP_GENERATED]);;
