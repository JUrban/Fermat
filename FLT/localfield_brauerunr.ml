(* ========================================================================= *)
(* Local fields, the class field theory local side: the Brauer group of a    *)
(* finite extension of Q_q is split by unramified extensions, and its        *)
(* p-torsion has exactly p elements for every prime p. The setting is that   *)
(* of FLT/localfield_euler.ml: k is a finite extension of Q_q through h, c   *)
(* is an algebraically closed algebraic Galois extension of k through j, G_K *)
(* = galois_group(k,c) j carries the Krull topology, and Br =                *)
(* H^2_cont(G_K,c^x) for the unit group of c with the action \f x. f x. For  *)
(* e in finite_galois_subfields(k,c) j the level L_e = subfield_generated c  *)
(* e has the open normal subgroup U_e = galois_group(L_e,c) I of G_K, and    *)
(* H^2(G_K/U_e,(c^x)^U_e) is isomorphic to H^2(Gal(L_e/k),L_e^x). The        *)
(* unramified levels are the cyclotomic levels L_N = k(mu_(q^N-1)),          *)
(* generated over j(k) by the roots of x^(q^N-1) = 1 in c.                   *)
(*                                                                           *)
(* Main results. Every class of Br is inflated from a level L_N with N > 0   *)
(* (PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED).                        *)
(* For every prime p the p-torsion of Br has exactly p elements              *)
(* (PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_TORSION), and so has                *)
(* H^2_cont(G_K,mu_p) (PADIC_KUMMER_ROOTS_COHOMOLOGY_2, by the Kummer        *)
(* sequence of FLT/kummer.ml). With the carry class of a uniformizer over    *)
(* the level of degree p, which is nonzero in the Brauer group, this gives   *)
(* the local invariant: the unique isomorphism from H^2_cont(G_K,mu_p) onto  *)
(* Z/p sending the Kummer preimage of that class to 1                        *)
(* (PADIC_LOCAL_INVARIANT, for mu_p itself).                                 *)
(*                                                                           *)
(* The splitting is proved by an equality of inflation images. A class comes *)
(* from a finite level L_e (GALOIS_GROUP_CONTINUOUS_COHOMOLOGY_LEVEL); take  *)
(* N with [L_N:k] = [L_e:k]. Then |H^2(Gal(L_e/k),L_e^x)| <= [L_e:k]         *)
(* (PADIC_GALOIS_LEVEL_COHOMOLOGY_2_CARD_LE, from the solvability of         *)
(* Gal(L_e/k)), H^2 of the level L_N is cyclic of order [L_N:k], and every   *)
(* element of j(k^x) is a norm from L_e L_N to L_e                           *)
(* (PADIC_ROOTS_OF_UNITY_COMPOSITUM_NORMS: the compositum is unramified over *)
(* L_e of degree dividing the ramification index of L_e/k, and integral      *)
(* units are norms). The generic GROUP_CONTINUOUS_INFLATION_2_CYCLIC_EQ then *)
(* makes the two inflation images equal. For the p-torsion, the image B_N of *)
(* the level L_N is a cyclic subgroup of Br of order [L_N:k], B_N is         *)
(* contained in B_N' when N divides N', and a subgroup of prime order p of a *)
(* finite cyclic group is its p-torsion (CYCLIC_SUBGROUP_PRIME_TORSION).     *)
(* ========================================================================= *)
(* Pruned for this repository: 41 of the 42 theorems of this file are kept.  *)

needs "FLT/localfield_euler.ml";;
needs "FLT/localfield_solvable.ml";;
needs "Library/pocklington_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas on orders, cyclic groups and norms.                        *)
(*                                                                           *)
(* Every class of H^2 of a finite cyclic group is the class of a carry       *)
(* cocycle (GROUP_COHOMOLOGY_2_CYCLIC_CARRY), the carry cocycle of m is a    *)
(* coboundary iff m is a norm (GROUP_CARRY_COCYCLE_COBOUNDARY_EQ), and the   *)
(* pullback of a carry cocycle along a homomorphism from a finite cyclic     *)
(* group H is a coboundary when the image of its invariant is an H-norm      *)
(* (GROUP_CARRY_COCYCLE_PULLBACK_COBOUNDARY); the first two are in           *)
(* Library/group_cohomology.ml, the third in FLT/contcohomology.ml.          *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_SUBGROUP_PRIME_TORSION = prove
 (`!G (a:A->bool) b p.
        prime p /\ b subgroup_of G /\ FINITE b /\
        cyclic_group(subgroup_generated G b) /\
        a subgroup_of G /\ a SUBSET b /\ CARD a = p
        ==> {y | y IN b /\ group_pow G y p = group_id G} = a`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `gb = subgroup_generated G (b:A->bool)` THEN
  SUBGOAL_THEN
   `group_carrier gb = (b:A->bool) /\ group_pow gb = group_pow G /\
    group_id gb = group_id G`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "gb" THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC `t = {y | y IN b /\ group_pow G y p = group_id (G:A group)}` THEN
  SUBGOAL_THEN `(t:A->bool) subgroup_of gb` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`gb:A group`; `p:num`] SUBGROUP_OF_LOWER_ORDER_ALT) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[CYCLIC_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A->bool) SUBSET t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subgroup_generated G (a:A->bool)`; `x:A`]
      GROUP_POW_GROUP_ORDER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2
                   SUBGROUP_GENERATED] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->bool) SUBSET b` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN SET_TAC[]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_LE THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`gb:A group`; `t:A->bool`] SUBGROUP_OF_CYCLIC_GROUP) THEN
  ASM_REWRITE_TAC[cyclic_group] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [SYM(MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th)]) o check (fun th ->
      concl th = `(t:A->bool) subgroup_of gb`)) THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
    [SYM th]) o check (fun th -> is_eq(concl th) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
       "subgroup_generated"
       with Failure _ -> false) &&
      can (find_term ((=) `y0:A`)) (lhs(concl th)))) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_CYCLIC_SUBGROUP_ORDER o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(subgroup_generated gb (t:A->bool))` THEN
    REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM_MESON_TAC[FINITE_SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC DIVIDES_LE_IMP THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[PRIME_IMP_NZ]] THEN
  W(MP_TAC o PART_MATCH (rand o rand) GROUP_POW_EQ_ID o snd) THEN
  ANTS_TAC THENL
    [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(y0:A) IN t` THEN EXPAND_TAC "t" THEN SIMP_TAC[IN_ELIM_THM]);;

let GROUP_MODULE_NORM_COMPATIBLE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) H (N:C group#(A->C->C))
    (act':L->C->C) (p:L->K) (f:B->C) x.
        group_module r G M act /\ group_module r H N act' /\
        FINITE(group_carrier H) /\ group_isomorphism(H,G) p /\
        group_homomorphism (FST M,FST N) f /\
        (!g y. g IN group_carrier H /\ y IN group_carrier(FST M)
               ==> f(act (p g) y) = act' g (f y)) /\
        x IN group_carrier(FST M)
        ==> f(group_module_norm G M act x) = group_module_norm H N act' (f x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
    MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP o
    check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
    MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP o
    check (fun th -> rand(concl th) = `act':L->C->C`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  SUBGOAL_THEN `FINITE(group_carrier(G:K group))` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (p:L->K) (group_carrier H) = group_carrier G` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_norm] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(N:C group#(A->C->C))`;
                 `f:B->C`; `group_carrier(G:K group)`; `\g. (act:K->B->B) g x`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
    [SYM th]) o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `IMAGE (p:L->K) (group_carrier H)`)) THEN
  MP_TAC(ISPECL [`FST(N:C group#(A->C->C))`; `p:L->K`;
                 `(f:B->C) o (\g. (act:K->B->B) g x)`;
                   `group_carrier(H:L group)`]
    GROUP_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM o
      check
        (fun th -> concl th = `group_isomorphism(H:L group,G:K group) p`))
        THEN
    SIMP_TAC[group_monomorphism];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[o_THM] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas on continuous cohomology.                                  *)
(* Restriction to an open subgroup U after inflation from G/W kills a class  *)
(* whose pullback to (U)/V is a coboundary                                   *)
(* (GROUP_CONTINUOUS_RESTRICTION_INFLATION_COBOUNDARY). For open normal U    *)
(* and W with trivial H^1_cont, G/W and U/(U INTER W) cyclic, |H^2(G/U)| <=  *)
(* |H^2(G/W)| and every G-invariant a norm from U/(U INTER W), the inflation *)
(* images from G/U and from G/W are equal                                    *)
(* (GROUP_CONTINUOUS_INFLATION_2_CYCLIC_EQ).                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_RESTRICTION_INFLATION_COBOUNDARY = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U V W n c.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U subgroup_of G /\ open_in top U /\
        V normal_subgroup_of G /\ open_in top V /\ V SUBSET U /\
        W normal_subgroup_of G /\ open_in top W /\ V SUBSET W /\
        c IN group_cocycles (quotient_group G W)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G W) M act),SND M)
               (group_quotient_action act) n /\
        group_compatible_cochain_map
          (quotient_group (subgroup_generated G U) V) n
          (\X. right_coset G W (@g. g IN X)) (\x:B. x) c IN
        group_coboundaries (quotient_group (subgroup_generated G U) V)
          (subgroup_generated (FST M)
            (group_invariants (subgroup_generated G V) M act),SND M)
          (group_quotient_action act) n
        ==> group_continuous_restriction G top U M act n
              (group_continuous_inflation G top W M act n
                (right_coset
                  (subgroup_generated
                    (FST(group_cochains (quotient_group G W)
                          (subgroup_generated (FST M)
                            (group_invariants (subgroup_generated G W) M act),
                           SND M) n))
                    (group_cocycles (quotient_group G W)
                      (subgroup_generated (FST M)
                        (group_invariants (subgroup_generated G W) M act),
                       SND M)
                      (group_quotient_action act) n))
                  (group_coboundaries (quotient_group G W)
                    (subgroup_generated (FST M)
                      (group_invariants (subgroup_generated G W) M act),
                     SND M)
                    (group_quotient_action act) n) c)) =
            group_id(FST(group_continuous_cohomology (subgroup_generated G U)
                           (subtopology top U) M act n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    check (fun th -> concl th = `(V:K->bool) normal_subgroup_of G`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
    check (fun th -> concl th = `(U:K->bool) subgroup_of G`)) THEN
  SUBGOAL_THEN
   `!s s':num->K->bool. (!i. i < n ==> s i = s' i)
                        ==> (c:(num->K->bool)->B) s = c s'`
  (LABEL_TAC "cext") THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `W:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
    FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP SUBGROUP_GROUP_COCYCLES) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `c:(num->K->bool)->B`) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `quotient_group G (W:K->bool)`;
      `(subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated (G:K group) (W:K->bool)) M
            (act:K->B->B)),SND M)`; `n:num`; `c:(num->K->bool)->B`]
      IN_GROUP_COCHAINS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `W:K->bool`; `n:num`]
                GROUP_CONTINUOUS_INFLATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:(num->K->bool)->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`; `n:num`]
                GROUP_CONTINUOUS_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `RESTRICTION (group_tuples G n)
      (\t. (c:(num->K->bool)->B) (right_coset G (W:K->bool) o t))` o
   CONJUNCT2) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_CONTINUOUS_INFLATION_COCYCLES THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(V:K->bool) normal_subgroup_of subgroup_generated G U`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open_in (subtopology top U) (V:K->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `V:K->bool = U INTER V` SUBST1_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[OPEN_IN_SUBTOPOLOGY_INTER_OPEN]];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = group_compatible_cochain_map
          (quotient_group (subgroup_generated G U) V) n
          (\X. right_coset G (W:K->bool) (@g. g IN X)) (\x:B. x)
          (c:(num->K->bool)->B)` THEN
  SUBGOAL_THEN
   `RESTRICTION (group_tuples (subgroup_generated G (U:K->bool)) n)
      (RESTRICTION (group_tuples G n)
        (\t. (c:(num->K->bool)->B) (right_coset G (W:K->bool) o t))) =
    RESTRICTION (group_tuples (subgroup_generated G U) n)
      (\t. (d:(num->K->bool)->B)
             (right_coset (subgroup_generated G U) (V:K->bool) o t))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:num->K) IN group_tuples G n` ASSUME_TAC THENL
     [UNDISCH_TAC `(t:num->K) IN group_tuples (subgroup_generated G U) n` THEN
      ASM_SIMP_TAC[IN_GROUP_TUPLES; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `right_coset (subgroup_generated G U) (V:K->bool) o (t:num->K) IN
      group_tuples (quotient_group (subgroup_generated G U) V) n`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_TUPLES_COMPOSE THEN
      EXISTS_TAC `subgroup_generated G (U:K->bool)` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
      ALL_TAC] THEN
    EXPAND_TAC "d" THEN REWRITE_TAC[group_compatible_cochain_map] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "cext" MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; RIGHT_COSET_SUBGROUP_GENERATED] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`G:K group`; `W:K->bool`; `V:K->bool`]
      QUOTIENT_GROUP_TRANSITION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `(t:num->K) IN group_tuples G n` THEN
    REWRITE_TAC[IN_GROUP_TUPLES] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module r (quotient_group (subgroup_generated G U) (V:K->bool))
      (subgroup_generated (FST(M:B group#(A->B->B)))
        (group_invariants (subgroup_generated (G:K group) (V:K->bool)) M
          (act:K->B->B)),SND M)
      (group_quotient_action (act:K->B->B))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (U:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `V:K->bool`]
       GROUP_MODULE_QUOTIENT_GROUP) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; SUBGROUP_GENERATED_IDEMPOT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(d:(num->K->bool)->B) IN group_cocycles
      (quotient_group (subgroup_generated G U) (V:K->bool))
      (subgroup_generated (FST(M:B group#(A->B->B)))
        (group_invariants (subgroup_generated (G:K group) (V:K->bool)) M
          (act:K->B->B)),SND M)
      (group_quotient_action (act:K->B->B)) n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
                   `quotient_group (subgroup_generated G U) (V:K->bool)`;
     `(subgroup_generated (FST(M:B group#(A->B->B)))
        (group_invariants (subgroup_generated (G:K group) (V:K->bool)) M
          (act:K->B->B)),SND M)`;
     `group_quotient_action (act:K->B->B)`; `n:num`]
     GROUP_COBOUNDARIES_SUBSET_COCYCLES) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (U:K->bool)`;
                 `subtopology top (U:K->bool)`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`; `n:num`]
                GROUP_CONTINUOUS_INFLATION) THEN
  ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP; DISCRETE_GROUP_MODULE_SUBGROUP;
               SUBGROUP_GENERATED_IDEMPOT] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
    (MP_TAC o SPEC `d:(num->K->bool)->B`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `quotient_group (subgroup_generated G U) (V:K->bool)`;
     `(subgroup_generated (FST(M:B group#(A->B->B)))
        (group_invariants (subgroup_generated (G:K group) (V:K->bool)) M
          (act:K->B->B)),SND M)`;
     `group_quotient_action (act:K->B->B)`; `n:num`]
     GROUP_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MP_TAC(SPEC `d:(num->K->bool)->B` (el 4 ths)) THEN
    ASSUME_TAC (el 3 ths)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    (try fst(dest_const(rator(lhs(concl th)))) = "group_id"
     with Failure _ -> false))) THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
  FIRST_ASSUM ACCEPT_TAC);;

let GROUP_CONTINUOUS_INFLATION_2_CYCLIC_EQ = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U W S t.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U normal_subgroup_of G /\ open_in top U /\
        W normal_subgroup_of G /\ open_in top W /\
        trivial_group(FST(group_continuous_cohomology (subgroup_generated G U)
                            (subtopology top U) M act 1)) /\
        trivial_group(FST(group_continuous_cohomology (subgroup_generated G W)
                            (subtopology top W) M act 1)) /\
        FINITE(group_carrier(FST(group_cohomology (quotient_group G U)
          (subgroup_generated (FST M)
            (group_invariants (subgroup_generated G U) M act),SND M)
          (group_quotient_action act) 2))) /\
        CARD(group_carrier(FST(group_cohomology (quotient_group G U)
          (subgroup_generated (FST M)
            (group_invariants (subgroup_generated G U) M act),SND M)
          (group_quotient_action act) 2))) <=
        CARD(group_carrier(FST(group_cohomology (quotient_group G W)
          (subgroup_generated (FST M)
            (group_invariants (subgroup_generated G W) M act),SND M)
          (group_quotient_action act) 2))) /\
        S IN group_carrier(quotient_group G W) /\
        subgroup_generated (quotient_group G W) {S} = quotient_group G W /\
        t IN group_carrier(quotient_group (subgroup_generated G U)
                (U INTER W)) /\
        subgroup_generated (quotient_group (subgroup_generated G U) (U INTER W))
          {t} =
        quotient_group (subgroup_generated G U) (U INTER W) /\
        (!m. m IN group_invariants G M act
             ==> m IN group_image
                   (subgroup_generated (FST M)
                     (group_invariants (subgroup_generated G (U INTER W))
                      M act),
                    subgroup_generated (FST M)
                     (group_invariants (subgroup_generated G (U INTER W))
                      M act))
                   (group_module_norm
                     (quotient_group (subgroup_generated G U) (U INTER W))
                     (subgroup_generated (FST M)
                       (group_invariants (subgroup_generated G (U INTER W)) M
                          act),
                      SND M)
                     (group_quotient_action act)))
        ==> IMAGE (group_continuous_inflation G top U M act 2)
             (group_carrier(FST(group_cohomology (quotient_group G U)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G U) M act),SND M)
               (group_quotient_action act) 2))) =
            IMAGE (group_continuous_inflation G top W M act 2)
             (group_carrier(FST(group_cohomology (quotient_group G W)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G W) M act),SND M)
               (group_quotient_action act) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    check (fun th -> concl th = `(U:K->bool) normal_subgroup_of G`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    check (fun th -> concl th = `(W:K->bool) normal_subgroup_of G`)) THEN
  SUBGOAL_THEN
   `(U INTER W:K->bool) normal_subgroup_of G /\ open_in top
     (U INTER W:K->bool) /\
    U INTER W SUBSET U /\ U INTER W SUBSET W`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_OF_INTER; OPEN_IN_INTER; INTER_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `M:B
               group#(A->B->B)`; `act:K->B->B`;
                 `U:K->bool`] GROUP_CONTINUOUS_INFLATION_RESTRICTION_2) THEN
  ASM_REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `M:B
               group#(A->B->B)`; `act:K->B->B`;
                 `W:K->bool`] GROUP_CONTINUOUS_INFLATION_RESTRICTION_2) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2
     (ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
     (LABEL_TAC "monoW"))
   (K ALL_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
               `act:K->B->B`; `W:K->bool`]
    GROUP_MODULE_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `FINITE(group_carrier (quotient_group (G:K group) (W:K->bool)))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GROUP_FINITE_QUOTIENT THEN
    EXISTS_TAC `top:K topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the group H' = quotient of U by U INTER W *)
  SUBGOAL_THEN `(U INTER W:K->bool) normal_subgroup_of subgroup_generated G U`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module r (quotient_group
           (subgroup_generated (G:K group) (U:K->bool))
           (U INTER (W:K->bool))) (subgroup_generated
           (FST(M:B group#(A->B->B))) (group_invariants (
                       subgroup_generated (G:K group)
                       ((U:K->bool) INTER (W:K->bool))) M (act:K->B->B))
             ,SND M) (group_quotient_action (act:K->B->B)) /\
    FINITE(group_carrier (quotient_group
                 (subgroup_generated (G:K group) (U:K->bool))
                 (U INTER (W:K->bool)))) /\
    group_homomorphism ((quotient_group
                  (subgroup_generated (G:K group) (U:K->bool))
                  (U INTER (W:K->bool))),(quotient_group (G:K group)
                  (W:K->bool)))
      (\X. right_coset G (W:K->bool) (@g. g IN X)) /\
    group_carrier (quotient_group
            (subgroup_generated (G:K group) (U:K->bool))
            (U INTER (W:K->bool))) SUBSET
      group_carrier(quotient_group G (U INTER W:K->bool))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (U:K->bool)`;
                     `M:B group#(A->B->B)`; `act:K->B->B`; `U INTER W:K->bool`]
        GROUP_MODULE_QUOTIENT_GROUP) THEN
      ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                   SUBGROUP_GENERATED_IDEMPOT];
      MATCH_MP_TAC PROFINITE_GROUP_FINITE_QUOTIENT THEN
      EXISTS_TAC `subtopology top (U:K->bool)` THEN
      ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP;
                   OPEN_IN_SUBTOPOLOGY_INTER_OPEN];
      MP_TAC(ISPECL [`G:K group`; `U:K->bool`; `U INTER W:K->bool`]
        QUOTIENT_GROUP_SUBGROUP_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      MP_TAC(ISPECL [`G:K group`; `W:K->bool`; `U INTER W:K->bool`]
        QUOTIENT_GROUP_TRANSITION) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`G:K group`; `U:K->bool`; `U INTER W:K->bool`]
        QUOTIENT_GROUP_SUBGROUP_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `W:K->bool`; `U INTER W:K->bool`]
    GROUP_QUOTIENT_TRANSITION_COMPATIBLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (group_continuous_inflation (G:K group)
          (top:K topology) (W:K->bool) (M:B group#(A->B->B)) (act:K->B->B)
          2) (group_carrier(FST(group_cohomology
                      (quotient_group (G:K group) (W:K->bool)) (
                            subgroup_generated (FST(M:B group#(A->B->B)))
                            (group_invariants
                             (subgroup_generated (G:K group) (W:K->bool))
                             M (act:K->B->B)),SND M)
                      (group_quotient_action (act:K->B->B)) 2))) SUBSET
                IMAGE (group_continuous_inflation (G:K group)
                       (top:K topology) (U:K->bool) (M:B group#(A->B->B))
                       (act:K->B->B) 2) (group_carrier(FST(
                                    group_cohomology (quotient_group
                                          (G:K group) (U:K->bool))
                                    (subgroup_generated
                                     (FST(M:B group#(A->B->B)))
                                     (group_invariants (subgroup_generated
                                          (G:K group) (U:K->bool)) M
                                      (act:K->B->B)),SND M)
                                    (group_quotient_action (act:K->B->B))
                                    2)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `z:((num->K->bool)->B)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(quotient_group (G:K group) (W:K->bool))`;
                 `(subgroup_generated (FST(M:B group#(A->B->B)))
                   (group_invariants
                    (subgroup_generated (G:K group) (W:K->bool)) M
                    (act:K->B->B)),SND M)`;
                 `(group_quotient_action (act:K->B->B))`; `S:K->bool`;
                   `z:((num->K->bool)->B)->bool`]
      GROUP_COHOMOLOGY_2_CYCLIC_CARRY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:B`
            (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN `(m:B) IN group_invariants (G:K group)
      (M:B group#(A->B->B)) (act:K->B->B)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                  `act:K->B->B`; `W:K->bool`]
        GROUP_INVARIANTS_QUOTIENT_GROUP_INVARIANTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(quotient_group (G:K group) (W:K->bool))`;
                 `(subgroup_generated (FST(M:B group#(A->B->B)))
                   (group_invariants
                    (subgroup_generated (G:K group) (W:K->bool)) M
                    (act:K->B->B)),SND M)`;
                 `(group_quotient_action (act:K->B->B))`; `S:K->bool`;
                 `m:B`]
      GROUP_CARRY_COCYCLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `IMAGE (group_continuous_inflation (G:K group)
            (top:K topology) (U:K->bool) (M:B group#(A->B->B))
            (act:K->B->B) 2) (group_carrier(FST(group_cohomology
                        (quotient_group (G:K group) (U:K->bool))
                        (subgroup_generated (FST(M:B group#(A->B->B)))
                         (group_invariants
                          (subgroup_generated (G:K group) (U:K->bool)) M
                          (act:K->B->B)),SND M)
                        (group_quotient_action (act:K->B->B)) 2))) =
                  group_image (FST(group_cohomology
                                (quotient_group (G:K group) (U:K->bool))
                                (subgroup_generated
                                 (FST(M:B group#(A->B->B))) (
                                       group_invariants (
                                          subgroup_generated (G:K group)
                                          (U:K->bool)) M (act:K->B->B))
                                   ,SND M)
                                (group_quotient_action (act:K->B->B)) 2)
                            ,FST(group_continuous_cohomology (G:K group)
                                (top:K topology) (M:B group#(A->B->B))
                                (act:K->B->B) 2)) (
                          group_continuous_inflation (G:K group)
                          (top:K topology) (U:K->bool)
                          (M:B group#(A->B->B)) (act:K->B->B) 2)`
    SUBST1_TAC THENL [REWRITE_TAC[group_image]; ALL_TAC] THEN
    ASM_REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism"
            && rand(concl th) = `(group_continuous_inflation (G:K group)
                    (top:K topology) (W:K->bool) (M:B group#(A->B->B))
                    (act:K->B->B) 2)`
        with Failure _ -> false)) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_CONTINUOUS_RESTRICTION_INFLATION_COBOUNDARY THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `U INTER W:K->bool`] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_CARRY_COCYCLE_PULLBACK_COBOUNDARY THEN
      MAP_EVERY EXISTS_TAC
        [`r:A ring`; `(group_quotient_action (act:K->B->B))`; `t:K->bool`]
        THEN
      ASM_SIMP_TAC[FST; SND] THEN
      X_GEN_TAC `X:K->bool` THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "group_quotient_action"
                                 with Failure _ -> false)) (concl th) &&
        can (find_term ((=) `@h:K. h IN g`)) (concl th))) THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(FST(group_cohomology
                      (quotient_group (G:K group) (W:K->bool)) (
                            subgroup_generated (FST(M:B group#(A->B->B)))
                            (group_invariants
                             (subgroup_generated (G:K group) (W:K->bool))
                             M (act:K->B->B)),SND M)
                      (group_quotient_action (act:K->B->B)) 2)))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(group_continuous_inflation (G:K group)
                     (top:K topology) (W:K->bool) (M:B group#(A->B->B))
                     (act:K->B->B) 2)`; `group_carrier(FST(
                            group_cohomology
                            (quotient_group (G:K group) (W:K->bool))
                            (subgroup_generated (FST(M:B group#(A->B->B)))
                             (group_invariants
                              (subgroup_generated (G:K group) (W:K->bool))
                              M (act:K->B->B)),SND M)
                            (group_quotient_action (act:K->B->B)) 2))`]
          FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "monoW" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (group_continuous_inflation (G:K group)
            (top:K topology) (U:K->bool) (M:B group#(A->B->B))
            (act:K->B->B) 2) (group_carrier(FST(group_cohomology
                        (quotient_group (G:K group) (U:K->bool))
                        (subgroup_generated (FST(M:B group#(A->B->B)))
                         (group_invariants
                          (subgroup_generated (G:K group) (U:K->bool)) M
                          (act:K->B->B)),SND M)
                        (group_quotient_action (act:K->B->B)) 2)))` THEN
    ASM_SIMP_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_LE THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD(group_carrier(FST(
                      group_cohomology
                      (quotient_group (G:K group) (U:K->bool)) (
                            subgroup_generated (FST(M:B group#(A->B->B)))
                            (group_invariants
                             (subgroup_generated (G:K group) (U:K->bool))
                             M (act:K->B->B)),SND M)
                      (group_quotient_action (act:K->B->B)) 2)))` THEN
  ASM_SIMP_TAC[CARD_IMAGE_LE] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD(group_carrier(FST(
                      group_cohomology
                      (quotient_group (G:K group) (W:K->bool)) (
                            subgroup_generated (FST(M:B group#(A->B->B)))
                            (group_invariants
                             (subgroup_generated (G:K group) (W:K->bool))
                             M (act:K->B->B)),SND M)
                      (group_quotient_action (act:K->B->B)) 2)))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN USE_THEN "monoW" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Galois levels, for any Galois extension c of k. The Krull topology and    *)
(* the Galois group of an intermediate field                                 *)
(* (KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP), and the fixing groups of          *)
(* generated subfields (IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION,        *)
(* GALOIS_GROUP_INTER_SUBFIELD_GENERATED_UNION).                             *)
(* At a level L_e: Hilbert 90 for U_e (GALOIS_GROUP_LEVEL_HILBERT_90),       *)
(* G_K/U_e is isomorphic to Gal(L_e/k)                                       *)
(* (GALOIS_GROUP_LEVEL_QUOTIENT_ISOMORPHIC), the cohomology of G_K/U_e with  *)
(* values in (c^x)^U_e is that of Gal(L_e/k) with values in L_e^x            *)
(* (GALOIS_GROUP_LEVEL_QUOTIENT_COHOMOLOGY_UNIT_GROUP), inflation to         *)
(* H^2_cont(G_K,c^x) is injective                                            *)
(* (GALOIS_GROUP_LEVEL_INFLATION_RESTRICTION_2), every continuous class      *)
(* comes from a level (GALOIS_GROUP_CONTINUOUS_COHOMOLOGY_LEVEL), and the    *)
(* norms of the quotients are the field norms                                *)
(* (GALOIS_GROUP_LEVEL_QUOTIENT_NORM, GALOIS_GROUP_LEVEL_INTER_NORM,         *)
(* GALOIS_GROUP_LEVEL_INTER_NORMS). Continuous restriction to Gal(c/e) is    *)
(* the continuous compatible map along the inclusion                         *)
(* (GALOIS_GROUP_CONTINUOUS_RESTRICTION_INTERMEDIATE), and for e a finite    *)
(* Galois level the quotient by Gal(c/e) is Gal(e/k), carrying               *)
(* H^i(Gal(e/k),e^x) isomorphically onto the cohomology of the quotient with *)
(* coefficients in the Gal(c/e)-invariants of c^x                            *)
(* (GALOIS_GROUP_LEVEL_COHOMOLOGY_UNIT_GROUP_MAP).                           *)
(* ------------------------------------------------------------------------- *)

let KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP = prove
 (`!(j:A->B) k c e.
        e subfield_of c /\ IMAGE j (ring_carrier k) SUBSET e
        ==> subgroup_generated (galois_group(k,c) j)
              (group_carrier(galois_group(subfield_generated c e,c) I)) =
            galois_group(subfield_generated c e,c) I /\
            subtopology (krull_topology(k,c) j)
              (group_carrier(galois_group(subfield_generated c e,c) I)) =
            krull_topology(subfield_generated c e,c) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(subfield_generated c e,c) I) SUBSET
    group_carrier(galois_group(k:A ring,c:B ring) j)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    MATCH_MP_TAC GALOIS_GROUP_INTERMEDIATE_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
     [GSYM SUBGROUP_GENERATED_GALOIS_GROUP] THEN
    ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT] THEN
    REWRITE_TAC[SUBGROUP_GENERATED_GALOIS_GROUP];
    REWRITE_TAC[krull_topology; pointwise_topology;
                SUBTOPOLOGY_SUBTOPOLOGY] THEN
    AP_TERM_TAC THEN ASM SET_TAC[]]);;

let GALOIS_GROUP_CONTINUOUS_RESTRICTION_INTERMEDIATE = prove
 (`!(h:A->B) k c e (M:C group#(D->C->C)) (act:(B->B)->C->C) n z.
     e subfield_of c /\ IMAGE h (ring_carrier k) SUBSET e
     ==> group_continuous_restriction (galois_group(k,c) h)
       (krull_topology(k,c) h)
           (group_carrier(galois_group(subfield_generated c e,c) I)) M act n z =
         group_continuous_compatible_cohomology_map
           (galois_group(subfield_generated c e,c) I)
           (krull_topology(subfield_generated c e,c) I) M act n
             (\x. x) (\x. x) z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[group_continuous_restriction] THEN
  FIRST_ASSUM(fun th ->
              REWRITE_TAC[MATCH_MP KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP th]));;

let IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION = prove
 (`!(j:A->B) k c t f.
        field_extension(k,c) j /\ IMAGE j (ring_carrier k) SUBSET t /\
        t SUBSET ring_carrier c
        ==> (f IN group_carrier(galois_group(subfield_generated c t,c) I) <=>
             f IN group_carrier(galois_group(k,c) j) /\
             !x. x IN t ==> f x = x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(c:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV o LAND_CONV o LAND_CONV)
    [GSYM SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  SUBGOAL_THEN
   `(t:B->bool) SUBSET ring_carrier(subfield_generated c t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `f:B->B`; `k:A ring`; `c:B ring`;
                 `ring_carrier(subfield_generated (c:B ring) t)`]
    IN_GALOIS_GROUP_INTERMEDIATE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN ASM SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `(f:B->B) IN
    group_carrier(galois_group(k:A ring,c:B ring) j)` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL [ASM SET_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated c (t:B->bool)) SUBSET fixed_field c {f}`
  MP_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_FIXED_FIELD; IN_SING] THEN ASM SET_TAC[];
      MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
      ASM_REWRITE_TAC[IN_SING] THEN X_GEN_TAC `g:B->B` THEN
      DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `(f:B->B) IN
        group_carrier(galois_group(k:A ring,c:B ring) j)` THEN
      SIMP_TAC[IN_GALOIS_GROUP; ring_automorphism; ring_endomorphism;
               RING_ISOMORPHISM_IMP_HOMOMORPHISM]];
    REWRITE_TAC[SUBSET; IN_FIXED_FIELD; IN_SING] THEN MESON_TAC[]]);;

let GALOIS_GROUP_INTER_SUBFIELD_GENERATED_UNION = prove
 (`!(j:A->B) k c e s.
        field_extension(k,c) j /\ e subfield_of c /\
        IMAGE j (ring_carrier k) SUBSET e /\ s SUBSET ring_carrier c
        ==> group_carrier(galois_group(subfield_generated c e,c) I) INTER
            group_carrier(galois_group
              (subfield_generated c (IMAGE j (ring_carrier k) UNION s),c) I) =
            group_carrier(galois_group(subfield_generated c (e UNION s),c) I)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
  REWRITE_TAC[EXTENSION; IN_INTER] THEN X_GEN_TAC `f:B->B` THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`; `f:B->B`]
    IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`;
                 `IMAGE (j:A->B) (ring_carrier k) UNION s`; `f:B->B`]
    IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`;
                 `(e:B->bool) UNION s`; `f:B->B`]
    IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
  ASM SET_TAC[]);;

let GALOIS_GROUP_LEVEL_HILBERT_90 = prove
 (`!(j:A->B) k c e.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j
        ==> galois_extension(subfield_generated c e,c) I /\
            trivial_group(FST(group_continuous_cohomology
              (subgroup_generated (galois_group(k,c) j)
                (group_carrier(galois_group(subfield_generated c e,c) I)))
              (subtopology (krull_topology(k,c) j)
                (group_carrier(galois_group(subfield_generated c e,c) I)))
              (unit_group c,\n x. group_zpow (unit_group c) x n)
              (\f x. f x) 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
      `(e:B->bool) IN finite_galois_subfields(k:A ring,c:B ring) j`)) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
    KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_EXTENSION_INTERMEDIATE THEN
    MAP_EVERY EXISTS_TAC [`j:A->B`; `k:A ring`] THEN
    REWRITE_TAC[I_O_ID] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `finite_extension(k:A ring,subfield_generated (c:B ring) e) j` THEN
      SIMP_TAC[finite_extension];
      REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]];
    REWRITE_TAC[GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_UNIT_GROUP]]);;

let GALOIS_GROUP_LEVEL_QUOTIENT_ISOMORPHIC = prove
 (`!(j:A->B) k c e.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j
        ==> quotient_group (galois_group(k,c) j)
              (group_carrier(galois_group(subfield_generated c e,c) I))
            isomorphic_group galois_group(k,subfield_generated c e) j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_kernel"
     with Failure _ -> false))) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_EPIMORPHISM] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "group_epimorphism" with Failure _ -> false)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP FIRST_GROUP_ISOMORPHISM_THEOREM)
    SUBST1_TAC) THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER]);;

let GALOIS_GROUP_LEVEL_QUOTIENT_COHOMOLOGY_UNIT_GROUP = prove
 (`!(j:A->B) k c e i.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j
        ==> FST(group_cohomology
                 (quotient_group (galois_group(k,c) j)
                   (group_carrier(galois_group(subfield_generated c e,c) I)))
                 (subgroup_generated (unit_group c)
                   (group_invariants
                     (subgroup_generated (galois_group(k,c) j)
                       (group_carrier(galois_group(subfield_generated c e,c)
                                      I)))
                     (unit_group c,\n x. group_zpow (unit_group c) x n)
                     (\f x. f x)),
                  \n x. group_zpow (unit_group c) x n)
                 (group_quotient_action (\f x. f x)) i)
            isomorphic_group
            FST(group_cohomology (galois_group(k,subfield_generated c e) j)
                 (unit_group(subfield_generated c e),
                  \n x. group_zpow (unit_group(subfield_generated c e)) x n)
                 (\f x. f x) i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
      `(e:B->bool) IN finite_galois_subfields(k:A ring,c:B ring) j`)) THEN
  ABBREV_TAC `gg = galois_group(k:A ring,c:B ring) (j:A->B)` THEN
  ABBREV_TAC `N = group_carrier(galois_group(subfield_generated (c:B ring)
                                             e,c) I)` THEN
  ABBREV_TAC `ff = subfield_generated (c:B ring) e` THEN
  ABBREV_TAC `rs = \f:B->B. \x:B. if x IN e then f x else x` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    check (fun th -> concl th = `(N:(B->B)->bool) normal_subgroup_of gg`)) THEN
  SUBGOAL_THEN
   `!x y:B->B. x IN group_carrier gg /\ y IN group_carrier gg
               ==> ((rs:(B->B)->B->B) x = rs y <=> group_div gg x y IN N)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
      check (fun th -> concl th =
        `group_epimorphism(gg,galois_group(k:A ring,ff:B ring) (j:A->B))
           (rs:(B->B)->B->B)`)) THEN
    SUBGOAL_THEN
     `(rs:(B->B)->B->B) x IN
      group_carrier(galois_group(k:A ring,ff) (j:A->B)) /\
      rs y IN group_carrier(galois_group(k,ff) j) /\
      group_div gg (x:B->B) y IN group_carrier gg /\
      rs(group_div gg x y) =
      group_div (galois_group(k,ff) j) (rs x) (rs y)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_DIV] THEN
      FIRST_ASSUM((fun th ->
                    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th] THEN
                    MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I
                      [group_homomorphism] th))) o
        check (fun th -> is_comb(concl th) &&
                         can (find_term ((=) `rs:(B->B)->B->B`)) (concl th) &&
                         fst(dest_const(fst(strip_comb(concl th)))) =
                         "group_homomorphism")) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`galois_group(k:A ring,ff:B ring) (j:A->B)`;
                   `(rs:(B->B)->B->B) x`; `(rs:(B->B)->B->B) y`]
      GROUP_DIV_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rator(lhs(concl th)) = `rs:(B->B)->B->B`)) THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> is_eq(concl th) && rhs(concl th) = `N:(B->B)->bool` &&
        is_comb(lhs(concl th)) && is_comb(rator(lhs(concl th))) &&
        can (find_term ((=) `rs:(B->B)->B->B`)) (lhs(concl th)))) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`gg:(B->B)group`; `galois_group(k:A ring,ff:B ring) (j:A->B)`;
                 `N:(B->B)->bool`; `rs:(B->B)->B->B`]
    QUOTIENT_GROUP_UNIVERSAL_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_EPIMORPHISM_IMP_HOMOMORPHISM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`gg:(B->B)group`; `N:(B->B)->bool`; `x:B->B`; `y:B->B`]
      RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `q:((B->B)->bool)->B->B` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `group_isomorphism
     (quotient_group gg N,galois_group(k:A ring,ff:B ring) (j:A->B))
     (q:((B->B)->bool)->B->B)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN CONJ_TAC THENL
     [REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `IMAGE (rs:(B->B)->B->B) (group_carrier gg)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(SET_RULE
         `(!x:B->B. x IN s ==> (f:(B->B)->B->B) x = g x)
          ==> IMAGE f s = IMAGE g s`) THEN
        X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `q:((B->B)->bool)->B->B`)) (concl th))) THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC
         `group_epimorphism(gg,galois_group(k:A ring,ff:B ring) (j:A->B))
            (rs:(B->B)->B->B)` THEN
        SIMP_TAC[group_epimorphism]];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN
      X_GEN_TAC `y:B->B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`gg:(B->B)group`; `N:(B->B)->bool`; `x:B->B`; `y:B->B`]
        RIGHT_COSET_EQ) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[group_isomorphism; group_isomorphisms] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(B->B)->(B->B)->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `field(c:B ring) /\ field(ff:B ring) /\ ring_carrier ff = e /\
    ring_0 ff:B = ring_0 c /\ galois_extension(ff,c:B ring) I`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `field_extension(k:A ring,c:B ring) j` ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `field(c:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ q /\ r /\ (p /\ q /\ r ==> s)
                       ==> p /\ q /\ r /\ s`) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "ff" THEN ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
      EXPAND_TAC "ff" THEN ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      EXPAND_TAC "ff" THEN REWRITE_TAC[SUBFIELD_GENERATED];
      STRIP_TAC THEN MATCH_MP_TAC GALOIS_EXTENSION_INTERMEDIATE THEN
      MAP_EVERY EXISTS_TAC [`j:A->B`; `k:A ring`] THEN
      REWRITE_TAC[I_O_ID] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `finite_extension(k:A ring,ff:B ring) j` THEN
        SIMP_TAC[finite_extension];
        EXPAND_TAC "ff" THEN
        ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `iv = group_invariants (subgroup_generated gg N)
          (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x:B. f x)` THEN
  SUBGOAL_THEN `(iv:B->bool) = {x | ring_unit ff x}` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `ff:B ring`; `c:B ring`]
      GROUP_INVARIANTS_GALOIS_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "iv" THEN REWRITE_TAC[group_invariants] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FIELD_UNIT; EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_DELETE;
                 I_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module integer_ring gg
     (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x:B. f x) /\
    group_module integer_ring (galois_group(k:A ring,ff) (j:A->B))
     (unit_group ff,\n x. group_zpow (unit_group ff) x n) (\f x:B. f x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "gg" THEN REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(iv:B->bool) subgroup_of unit_group c` ASSUME_TAC THENL
   [EXPAND_TAC "iv" THEN
    MATCH_MP_TAC(ISPECL [`integer_ring`; `unit_group(c:B ring)`;
                          `\n x. group_zpow (unit_group c) (x:B) n`]
      SUBMODULE_IMP_SUBGROUP) THEN
    MP_TAC(ISPECL [`integer_ring`; `subgroup_generated gg (N:(B->B)->bool)`;
                   `(unit_group c,\n x. group_zpow (unit_group c) x n):
                    B group#(int->B->B)`;
                   `\f x. (f:B->B) x`] SUBMODULE_GROUP_INVARIANTS) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `quotient_group gg (N:(B->B)->bool)`;
    `galois_group(k:A ring,ff:B ring) (j:A->B)`;
    `(subgroup_generated (unit_group c) iv,\n x. group_zpow (unit_group c) x n):
     B group#(int->B->B)`;
    `group_quotient_action (\f x. (f:B->B) x)`;
    `(unit_group ff,\n x. group_zpow (unit_group ff) x n):B group#(int->B->B)`;
    `\f x. (f:B->B) x`;
    `p:(B->B)->(B->B)->bool`; `q:((B->B)->bool)->B->B`;
    `\x:B. x`; `\x:B. x`; `i:num`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `gg:(B->B)group`;
                     `(unit_group c,\n x. group_zpow (unit_group c) x n):
                      B group#(int->B->B)`;
                     `\f x. (f:B->B) x`; `N:(B->B)->bool`]
        GROUP_MODULE_QUOTIENT_GROUP) THEN
      ASM_REWRITE_TAC[FST; SND];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_carrier(subgroup_generated (unit_group c)
                     {x | ring_unit (ff:B ring) x}) = {x | ring_unit ff x} /\
      group_mul(subgroup_generated (unit_group c) {x | ring_unit ff x}) =
      ring_mul c /\
      group_mul(unit_group ff) = ring_mul c /\
      (!x:B n. ring_unit ff x
               ==> group_zpow (unit_group ff) x n =
                   group_zpow (unit_group c) x n)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && lhs(concl th) = `iv:B->bool`)) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBGROUP_GENERATED; UNIT_GROUP];
        EXPAND_TAC "ff" THEN REWRITE_TAC[UNIT_GROUP; SUBFIELD_GENERATED];
        REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`ff:B ring`; `c:B ring`; `I:B->B`]
          GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
        ANTS_TAC THENL
         [EXPAND_TAC "ff" THEN
          ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension;
                        RING_MONOMORPHISM_IMP_HOMOMORPHISM];
          ALL_TAC] THEN
        DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
        DISCH_THEN(MP_TAC o SPECL [`x:B`; `n:int`]) THEN
        ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; I_THM] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; FST; SND] THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE] THEN
    MAP_EVERY X_GEN_TAC [`t:B->B`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?f:B->B. f IN group_carrier gg /\
               (p:(B->B)->(B->B)->bool) t = right_coset gg N f`
    (X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THENL
     [SUBGOAL_THEN
       `(p:(B->B)->(B->B)->bool) t IN group_carrier(quotient_group gg N)`
      MP_TAC THENL
       [FIRST_ASSUM((fun th -> MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I
           [group_homomorphism] th))) o check (fun th ->
           is_comb(concl th) &&
           can (find_term ((=) `p:(B->B)->(B->B)->bool`)) (concl th) &&
           fst(dest_const(fst(strip_comb(concl th)))) =
           "group_homomorphism")) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(rs:(B->B)->B->B) f = t` ASSUME_TAC THENL
     [FIRST_ASSUM((fun th -> SUBST1_TAC(SYM(MATCH_MP th
        (ASSUME `(f:B->B) IN group_carrier gg`)))) o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `q:((B->B)->bool)->B->B`)) (concl th) &&
          can (find_term (fun t -> is_const t &&
                                   fst(dest_const t) = "right_coset"))
              (concl th))) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `(p:(B->B)->(B->B)->bool) t`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`integer_ring`; `gg:(B->B)group`;
                   `(unit_group c,\n x. group_zpow (unit_group c) x n):
                    B group#(int->B->B)`;
                   `\f x. (f:B->B) x`; `N:(B->B)->bool`; `f:B->B`; `x:B`]
      GROUP_QUOTIENT_ACTION) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `t:B->B`)) THEN
    EXPAND_TAC "rs" THEN
    SUBGOAL_THEN `(x:B) IN e` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `ring_unit (ff:B ring) x` THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
    SMT_TAC[GROUP_ISOMORPHISM_IMP_ISOMORPHIC]]);;

let GALOIS_GROUP_LEVEL_COHOMOLOGY_UNIT_GROUP_MAP = prove
 (`!(j:A->B) k c e i.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j
        ==> ?q. group_isomorphism
                 (quotient_group (galois_group(k,c) j)
                   (group_carrier(galois_group(subfield_generated c e,c) I)),
                  galois_group(k,subfield_generated c e) j) q /\
                (!f. f IN group_carrier(galois_group(k,c) j)
                     ==> q(right_coset (galois_group(k,c) j)
                            (group_carrier
                              (galois_group(subfield_generated c e,c) I)) f) =
                         (\x. if x IN e then f x else x)) /\
                module_isomorphism integer_ring
                 (group_cohomology (galois_group(k,subfield_generated c e) j)
                   (unit_group(subfield_generated c e),
                    \n x. group_zpow (unit_group(subfield_generated c e)) x n)
                   (\f x. f x) i,
                  group_cohomology
                   (quotient_group (galois_group(k,c) j)
                     (group_carrier(galois_group(subfield_generated c e,c) I)))
                   (subgroup_generated (unit_group c)
                     (group_invariants
                       (subgroup_generated (galois_group(k,c) j)
                         (group_carrier
                           (galois_group(subfield_generated c e,c) I)))
                       (unit_group c,\n x. group_zpow (unit_group c) x n)
                       (\f x. f x)),
                    \n x. group_zpow (unit_group c) x n)
                   (group_quotient_action (\f x. f x)) i)
                 (group_compatible_cohomology_map
                   (quotient_group (galois_group(k,c) j)
                     (group_carrier(galois_group(subfield_generated c e,c) I)))
                   (subgroup_generated (unit_group c)
                     (group_invariants
                       (subgroup_generated (galois_group(k,c) j)
                         (group_carrier
                           (galois_group(subfield_generated c e,c) I)))
                       (unit_group c,\n x. group_zpow (unit_group c) x n)
                       (\f x. f x)),
                    \n x. group_zpow (unit_group c) x n)
                   (group_quotient_action (\f x. f x)) i q (\x. x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
      `(e:B->bool) IN finite_galois_subfields(k:A ring,c:B ring) j`)) THEN
  ABBREV_TAC `gg = galois_group(k:A ring,c:B ring) (j:A->B)` THEN
  ABBREV_TAC `N = group_carrier(galois_group(subfield_generated (c:B ring)
                                             e,c) I)` THEN
  ABBREV_TAC `ff = subfield_generated (c:B ring) e` THEN
  ABBREV_TAC `rs = \f:B->B. \x:B. if x IN e then f x else x` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    check (fun th -> concl th = `(N:(B->B)->bool) normal_subgroup_of gg`)) THEN
  SUBGOAL_THEN
   `!x y:B->B. x IN group_carrier gg /\ y IN group_carrier gg
               ==> ((rs:(B->B)->B->B) x = rs y <=> group_div gg x y IN N)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
      check (fun th -> concl th =
        `group_epimorphism(gg,galois_group(k:A ring,ff:B ring) (j:A->B))
           (rs:(B->B)->B->B)`)) THEN
    SUBGOAL_THEN
     `(rs:(B->B)->B->B) x IN
      group_carrier(galois_group(k:A ring,ff) (j:A->B)) /\
      rs y IN group_carrier(galois_group(k,ff) j) /\
      group_div gg (x:B->B) y IN group_carrier gg /\
      rs(group_div gg x y) =
      group_div (galois_group(k,ff) j) (rs x) (rs y)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_DIV] THEN
      FIRST_ASSUM((fun th ->
                    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th] THEN
                    MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I
                      [group_homomorphism] th))) o
        check (fun th -> is_comb(concl th) &&
                         can (find_term ((=) `rs:(B->B)->B->B`)) (concl th) &&
                         fst(dest_const(fst(strip_comb(concl th)))) =
                         "group_homomorphism")) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`galois_group(k:A ring,ff:B ring) (j:A->B)`;
                   `(rs:(B->B)->B->B) x`; `(rs:(B->B)->B->B) y`]
      GROUP_DIV_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rator(lhs(concl th)) = `rs:(B->B)->B->B`)) THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> is_eq(concl th) && rhs(concl th) = `N:(B->B)->bool` &&
        is_comb(lhs(concl th)) && is_comb(rator(lhs(concl th))) &&
        can (find_term ((=) `rs:(B->B)->B->B`)) (lhs(concl th)))) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`gg:(B->B)group`; `galois_group(k:A ring,ff:B ring) (j:A->B)`;
                 `N:(B->B)->bool`; `rs:(B->B)->B->B`]
    QUOTIENT_GROUP_UNIVERSAL_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_EPIMORPHISM_IMP_HOMOMORPHISM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`gg:(B->B)group`; `N:(B->B)->bool`; `x:B->B`; `y:B->B`]
      RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `q:((B->B)->bool)->B->B` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `group_isomorphism
     (quotient_group gg N,galois_group(k:A ring,ff:B ring) (j:A->B))
     (q:((B->B)->bool)->B->B)`
  (fun th -> ASSUME_TAC th THEN MP_TAC th) THENL
   [ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN CONJ_TAC THENL
     [REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `IMAGE (rs:(B->B)->B->B) (group_carrier gg)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(SET_RULE
         `(!x:B->B. x IN s ==> (f:(B->B)->B->B) x = g x)
          ==> IMAGE f s = IMAGE g s`) THEN
        X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `q:((B->B)->bool)->B->B`)) (concl th))) THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC
         `group_epimorphism(gg,galois_group(k:A ring,ff:B ring) (j:A->B))
            (rs:(B->B)->B->B)` THEN
        SIMP_TAC[group_epimorphism]];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN
      X_GEN_TAC `y:B->B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`gg:(B->B)group`; `N:(B->B)->bool`; `x:B->B`; `y:B->B`]
        RIGHT_COSET_EQ) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[group_isomorphism; group_isomorphisms] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(B->B)->(B->B)->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `field(c:B ring) /\ field(ff:B ring) /\ ring_carrier ff = e /\
    ring_0 ff:B = ring_0 c /\ galois_extension(ff,c:B ring) I`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `field_extension(k:A ring,c:B ring) j` ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `field(c:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ q /\ r /\ (p /\ q /\ r ==> s)
                       ==> p /\ q /\ r /\ s`) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "ff" THEN ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
      EXPAND_TAC "ff" THEN ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      EXPAND_TAC "ff" THEN REWRITE_TAC[SUBFIELD_GENERATED];
      STRIP_TAC THEN MATCH_MP_TAC GALOIS_EXTENSION_INTERMEDIATE THEN
      MAP_EVERY EXISTS_TAC [`j:A->B`; `k:A ring`] THEN
      REWRITE_TAC[I_O_ID] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `finite_extension(k:A ring,ff:B ring) j` THEN
        SIMP_TAC[finite_extension];
        EXPAND_TAC "ff" THEN
        ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `iv = group_invariants (subgroup_generated gg N)
          (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x:B. f x)` THEN
  SUBGOAL_THEN `(iv:B->bool) = {x | ring_unit ff x}` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `ff:B ring`; `c:B ring`]
      GROUP_INVARIANTS_GALOIS_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "iv" THEN REWRITE_TAC[group_invariants] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FIELD_UNIT; EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_DELETE;
                 I_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module integer_ring gg
     (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x:B. f x) /\
    group_module integer_ring (galois_group(k:A ring,ff) (j:A->B))
     (unit_group ff,\n x. group_zpow (unit_group ff) x n) (\f x:B. f x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "gg" THEN REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(iv:B->bool) subgroup_of unit_group c` ASSUME_TAC THENL
   [EXPAND_TAC "iv" THEN
    MATCH_MP_TAC(ISPECL [`integer_ring`; `unit_group(c:B ring)`;
                          `\n x. group_zpow (unit_group c) (x:B) n`]
      SUBMODULE_IMP_SUBGROUP) THEN
    MP_TAC(ISPECL [`integer_ring`; `subgroup_generated gg (N:(B->B)->bool)`;
                   `(unit_group c,\n x. group_zpow (unit_group c) x n):
                    B group#(int->B->B)`;
                   `\f x. (f:B->B) x`] SUBMODULE_GROUP_INVARIANTS) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `quotient_group gg (N:(B->B)->bool)`;
    `galois_group(k:A ring,ff:B ring) (j:A->B)`;
    `(subgroup_generated (unit_group c) iv,\n x. group_zpow (unit_group c) x n):
     B group#(int->B->B)`;
    `group_quotient_action (\f x. (f:B->B) x)`;
    `(unit_group ff,\n x. group_zpow (unit_group ff) x n):B group#(int->B->B)`;
    `\f x. (f:B->B) x`;
    `p:(B->B)->(B->B)->bool`; `q:((B->B)->bool)->B->B`;
    `\x:B. x`; `\x:B. x`; `i:num`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `gg:(B->B)group`;
                     `(unit_group c,\n x. group_zpow (unit_group c) x n):
                      B group#(int->B->B)`;
                     `\f x. (f:B->B) x`; `N:(B->B)->bool`]
        GROUP_MODULE_QUOTIENT_GROUP) THEN
      ASM_REWRITE_TAC[FST; SND];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_carrier(subgroup_generated (unit_group c)
                     {x | ring_unit (ff:B ring) x}) = {x | ring_unit ff x} /\
      group_mul(subgroup_generated (unit_group c) {x | ring_unit ff x}) =
      ring_mul c /\
      group_mul(unit_group ff) = ring_mul c /\
      (!x:B n. ring_unit ff x
               ==> group_zpow (unit_group ff) x n =
                   group_zpow (unit_group c) x n)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && lhs(concl th) = `iv:B->bool`)) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBGROUP_GENERATED; UNIT_GROUP];
        EXPAND_TAC "ff" THEN REWRITE_TAC[UNIT_GROUP; SUBFIELD_GENERATED];
        REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`ff:B ring`; `c:B ring`; `I:B->B`]
          GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
        ANTS_TAC THENL
         [EXPAND_TAC "ff" THEN
          ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension;
                        RING_MONOMORPHISM_IMP_HOMOMORPHISM];
          ALL_TAC] THEN
        DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
        DISCH_THEN(MP_TAC o SPECL [`x:B`; `n:int`]) THEN
        ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; I_THM] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; FST; SND] THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE] THEN
    MAP_EVERY X_GEN_TAC [`t:B->B`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?f:B->B. f IN group_carrier gg /\
               (p:(B->B)->(B->B)->bool) t = right_coset gg N f`
    (X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THENL
     [SUBGOAL_THEN
       `(p:(B->B)->(B->B)->bool) t IN group_carrier(quotient_group gg N)`
      MP_TAC THENL
       [FIRST_ASSUM((fun th -> MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I
           [group_homomorphism] th))) o check (fun th ->
           is_comb(concl th) &&
           can (find_term ((=) `p:(B->B)->(B->B)->bool`)) (concl th) &&
           fst(dest_const(fst(strip_comb(concl th)))) =
           "group_homomorphism")) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(rs:(B->B)->B->B) f = t` ASSUME_TAC THENL
     [FIRST_ASSUM((fun th -> SUBST1_TAC(SYM(MATCH_MP th
        (ASSUME `(f:B->B) IN group_carrier gg`)))) o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `q:((B->B)->bool)->B->B`)) (concl th) &&
          can (find_term (fun t -> is_const t &&
                                   fst(dest_const t) = "right_coset"))
              (concl th))) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `(p:(B->B)->(B->B)->bool) t`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`integer_ring`; `gg:(B->B)group`;
                   `(unit_group c,\n x. group_zpow (unit_group c) x n):
                    B group#(int->B->B)`;
                   `\f x. (f:B->B) x`; `N:(B->B)->bool`; `f:B->B`; `x:B`]
      GROUP_QUOTIENT_ACTION) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `t:B->B`)) THEN
    EXPAND_TAC "rs" THEN
    SUBGOAL_THEN `(x:B) IN e` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `ring_unit (ff:B ring) x` THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> EXISTS_TAC `q:((B->B)->bool)->B->B` THEN
      ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `p:(B->B)->(B->B)->bool` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      EXPAND_TAC "rs" THEN REWRITE_TAC[]]]);;

let GALOIS_GROUP_LEVEL_INFLATION_RESTRICTION_2 = prove
 (`!(j:A->B) k c e.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j
        ==> module_monomorphism integer_ring
             (group_cohomology
               (quotient_group (galois_group(k,c) j)
                 (group_carrier(galois_group(subfield_generated c e,c) I)))
               (subgroup_generated (unit_group c)
                 (group_invariants
                   (subgroup_generated (galois_group(k,c) j)
                     (group_carrier(galois_group(subfield_generated c e,c) I)))
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x)),
                \n x. group_zpow (unit_group c) x n)
               (group_quotient_action (\f x. f x)) 2,
              group_continuous_cohomology (galois_group(k,c) j)
               (krull_topology(k,c) j)
               (unit_group c,\n x. group_zpow (unit_group c) x n)
               (\f x. f x) 2)
             (group_continuous_inflation (galois_group(k,c) j)
               (krull_topology(k,c) j)
               (group_carrier(galois_group(subfield_generated c e,c) I))
               (unit_group c,\n x. group_zpow (unit_group c) x n)
               (\f x. f x) 2) /\
            module_exactness integer_ring
             (group_cohomology
               (quotient_group (galois_group(k,c) j)
                 (group_carrier(galois_group(subfield_generated c e,c) I)))
               (subgroup_generated (unit_group c)
                 (group_invariants
                   (subgroup_generated (galois_group(k,c) j)
                     (group_carrier(galois_group(subfield_generated c e,c) I)))
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x)),
                \n x. group_zpow (unit_group c) x n)
               (group_quotient_action (\f x. f x)) 2,
              group_continuous_cohomology (galois_group(k,c) j)
               (krull_topology(k,c) j)
               (unit_group c,\n x. group_zpow (unit_group c) x n)
               (\f x. f x) 2,
              group_continuous_cohomology
               (subgroup_generated (galois_group(k,c) j)
                 (group_carrier(galois_group(subfield_generated c e,c) I)))
               (subtopology (krull_topology(k,c) j)
                 (group_carrier(galois_group(subfield_generated c e,c) I)))
               (unit_group c,\n x. group_zpow (unit_group c) x n)
               (\f x. f x) 2)
             (group_continuous_inflation (galois_group(k,c) j)
               (krull_topology(k,c) j)
               (group_carrier(galois_group(subfield_generated c e,c) I))
               (unit_group c,\n x. group_zpow (unit_group c) x n)
               (\f x. f x) 2,
              group_continuous_restriction (galois_group(k,c) j)
               (krull_topology(k,c) j)
               (group_carrier(galois_group(subfield_generated c e,c) I))
               (unit_group c,\n x. group_zpow (unit_group c) x n)
               (\f x. f x) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:A ring,c:B ring) j`;
    `krull_topology(k:A ring,c:B ring) j`;
    `(unit_group c,\n x. group_zpow (unit_group c) x n):B group#(int->B->B)`;
    `\f x. (f:B->B) x`;
    `group_carrier(galois_group(subfield_generated (c:B ring) e,c) I)`]
    GROUP_CONTINUOUS_INFLATION_RESTRICTION_2) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION;
               DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP;
               GALOIS_GROUP_LEVEL_HILBERT_90] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_SIMP_TAC[]);;

let GALOIS_GROUP_CONTINUOUS_COHOMOLOGY_LEVEL = prove
 (`!r (j:A->B) k c (M:C group#(D->C->C)) (act:(B->B)->C->C) n y.
        galois_extension(k,c) j /\
        discrete_group_module r (galois_group(k,c) j) (krull_topology(k,c) j)
          M act /\
        y IN group_carrier(FST(group_continuous_cohomology
                 (galois_group(k,c) j) (krull_topology(k,c) j) M act n))
        ==> ?e x. e IN finite_galois_subfields(k,c) j /\
                  x IN group_carrier(FST(group_cohomology
                         (quotient_group (galois_group(k,c) j)
                           (group_carrier
                             (galois_group(subfield_generated c e,c) I)))
                         (subgroup_generated (FST M)
                           (group_invariants
                             (subgroup_generated (galois_group(k,c) j)
                               (group_carrier
                                 (galois_group(subfield_generated c e,c) I)))
                             M act),SND M)
                         (group_quotient_action act) n)) /\
                  group_continuous_inflation (galois_group(k,c) j)
                    (krull_topology(k,c) j)
                    (group_carrier(galois_group(subfield_generated c e,c) I))
                    M act n x = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(k:A ring,c:B ring) j)
                    (krull_topology(k,c) j)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:D ring`; `galois_group(k:A ring,c:B ring) j`;
                 `krull_topology(k:A ring,c:B ring) j`;
                 `M:C group#(D->C->C)`; `act:(B->B)->C->C`; `n:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "trans")
    (MP_TAC o SPEC `y:((num->B->B)->C)->bool` o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:(B->B)->bool`
    (X_CHOOSE_THEN `x0:((num->(B->B)->bool)->C)->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `U:(B->B)->bool`]
    OPEN_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
  ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `s:B->bool`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(
           galois_group(subfield_generated (c:B ring) (e:B->bool),c) I)
     SUBSET
    (U:(B->B)->bool)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
        `(e:B->bool) IN finite_galois_subfields(k:A ring,c:B ring) j`)) THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:B->B` THEN
    MP_TAC(ISPECL [`j:A->B`; `f:B->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
      IN_GALOIS_GROUP_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      try lhand(concl th) <> `U:(B->B)->bool` &&
          rand(concl th) = `U:(B->B)->bool` &&
          fst(dest_const(rator(rator(concl th)))) = "SUBSET"
      with Failure _ -> false)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `e:B->bool`)) (concl th) &&
      can (find_term ((=) `f:B->B`)) (concl th))) THEN
    UNDISCH_TAC `(s:B->bool) SUBSET e` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`e:B->bool`;
    `group_inflation_transition (galois_group(k:A ring,c:B ring) j)
       (U:(B->B)->bool)
       (group_carrier(
              galois_group(subfield_generated (c:B ring) (e:B->bool),c) I))
       (M:C group#(D->C->C)) (act:(B->B)->C->C) n x0`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:D ring`; `galois_group(k:A ring,c:B ring) j`;
                   `M:C group#(D->C->C)`; `act:(B->B)->C->C`;
                   `U:(B->B)->bool`;
                   `group_carrier(galois_group(subfield_generated
                                 (c:B ring) (e:B->bool),c) I)`;
                   `n:num`] GROUP_INFLATION_TRANSITION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [discrete_group_module]);
      DISCH_THEN(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1)] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    USE_THEN "trans" (MP_TAC o SPECL
     [`U:(B->B)->bool`;
      `group_carrier(
              galois_group(subfield_generated (c:B ring) (e:B->bool),c) I)
          `;
      `x0:((num->(B->B)->bool)->C)->bool`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]);;

let GALOIS_GROUP_LEVEL_QUOTIENT_NORM = prove
 (`!(j:A->B) k c e y.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j /\
        y IN e /\ ~(y = ring_0 c)
        ==> group_module_norm
              (quotient_group (galois_group(k,c) j)
                (group_carrier(galois_group(subfield_generated c e,c) I)))
              (subgroup_generated (unit_group c)
                (group_invariants
                  (subgroup_generated (galois_group(k,c) j)
                    (group_carrier(galois_group(subfield_generated c e,c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                  (\f x. f x)),
               \n x. group_zpow (unit_group c) x n)
              (group_quotient_action (\f x. f x)) y =
            group_module_norm (galois_group(k,subfield_generated c e) j)
              (unit_group(subfield_generated c e),
               \n x. group_zpow (unit_group(subfield_generated c e)) x n)
              (\f x. f x) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
      `(e:B->bool) IN finite_galois_subfields(k:A ring,c:B ring) j`)) THEN
  ABBREV_TAC `gg = galois_group(k:A ring,c:B ring) j` THEN
  ABBREV_TAC `N = group_carrier(galois_group(subfield_generated (c:B ring)
                                             e,c) I)` THEN
  ABBREV_TAC `ff = subfield_generated (c:B ring) e` THEN
  ABBREV_TAC `rs = \f:B->B. \x:B. if x IN e then f x else x` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    check (fun th -> concl th = `(N:(B->B)->bool) normal_subgroup_of gg`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th =
      `group_epimorphism(gg,galois_group(k:A ring,ff:B ring) (j:A->B))
         (rs:(B->B)->B->B)`)) THEN
  MP_TAC(ISPECL [`gg:(B->B)group`; `galois_group(k:A ring,ff:B ring) (j:A->B)`;
                 `rs:(B->B)->B->B`]
                   FIRST_GROUP_ISOMORPHISM_THEOREM_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_image (gg,galois_group(k:A ring,ff:B ring) (j:A->B))
                (rs:(B->B)->B->B) =
    group_carrier(galois_group(k,ff) j)`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `group_epimorphism(gg,galois_group(k:A ring,ff:B ring) (j:A->B))
        (rs:(B->B)->B->B)` THEN
    SIMP_TAC[GROUP_EPIMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((B->B)->bool)->B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field(c:B ring) /\ field(ff:B ring) /\ ring_carrier ff = e /\
    ring_0 ff:B = ring_0 c /\ galois_extension(ff,c:B ring) I`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `field_extension(k:A ring,c:B ring) j` ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `field(c:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ q /\ r /\ (p /\ q /\ r ==> s)
                       ==> p /\ q /\ r /\ s`) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "ff" THEN ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
      EXPAND_TAC "ff" THEN ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      EXPAND_TAC "ff" THEN REWRITE_TAC[SUBFIELD_GENERATED];
      STRIP_TAC THEN MATCH_MP_TAC GALOIS_EXTENSION_INTERMEDIATE THEN
      MAP_EVERY EXISTS_TAC [`j:A->B`; `k:A ring`] THEN
      REWRITE_TAC[I_O_ID] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `finite_extension(k:A ring,ff:B ring) j` THEN
        SIMP_TAC[finite_extension];
        EXPAND_TAC "ff" THEN
        ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `iv = group_invariants (subgroup_generated gg N)
          (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x:B. f x)` THEN
  SUBGOAL_THEN `(iv:B->bool) = {x | ring_unit ff x}` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `ff:B ring`; `c:B ring`]
      GROUP_INVARIANTS_GALOIS_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "iv" THEN REWRITE_TAC[group_invariants] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FIELD_UNIT; EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_DELETE;
                 I_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module integer_ring gg
     (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x:B. f x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "gg" THEN REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(iv:B->bool) subgroup_of unit_group c` ASSUME_TAC THENL
   [EXPAND_TAC "iv" THEN
    MATCH_MP_TAC(ISPECL [`integer_ring`; `unit_group(c:B ring)`;
                          `\n x. group_zpow (unit_group c) (x:B) n`]
      SUBMODULE_IMP_SUBGROUP) THEN
    MP_TAC(ISPECL [`integer_ring`; `subgroup_generated gg (N:(B->B)->bool)`;
                   `(unit_group c,\n x. group_zpow (unit_group c) x n):
                    B group#(int->B->B)`;
                   `\f x. (f:B->B) x`] SUBMODULE_GROUP_INVARIANTS) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k:A ring,ff:B ring) (j:A->B)`;
    `(unit_group ff,\n x. group_zpow (unit_group ff) x n):B group#(int->B->B)`;
    `\f x. (f:B->B) x`; `quotient_group gg (N:(B->B)->bool)`;
    `(subgroup_generated (unit_group c) iv,\n x. group_zpow (unit_group c) x n):
     B group#(int->B->B)`;
    `group_quotient_action (\f x. (f:B->B) x)`;
    `q:((B->B)->bool)->B->B`; `\x:B. x`; `y:B`]
   GROUP_MODULE_NORM_COMPATIBLE) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `gg:(B->B)group`;
                     `(unit_group c,\n x. group_zpow (unit_group c) x n):
                      B group#(int->B->B)`;
                     `\f x. (f:B->B) x`; `N:(B->B)->bool`]
        GROUP_MODULE_QUOTIENT_GROUP) THEN
      ASM_REWRITE_TAC[FST; SND];
      MP_TAC(ISPECL [`quotient_group gg (N:(B->B)->bool)`;
                     `galois_group(k:A ring,ff:B ring) (j:A->B)`]
        ISOMORPHIC_GROUP_FINITENESS) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[isomorphic_group] THEN ASM_SMT_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; CONJUNCT2 SUBGROUP_GENERATED] THEN
      EXPAND_TAC "ff" THEN REWRITE_TAC[SUBFIELD_GENERATED];
      ASM_SIMP_TAC[QUOTIENT_GROUP; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                   FORALL_IN_GSPEC] THEN
      X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`integer_ring`; `gg:(B->B)group`;
                     `(unit_group c,\n x. group_zpow (unit_group c) x n):
                      B group#(int->B->B)`;
                     `\f x. (f:B->B) x`; `N:(B->B)->bool`; `f:B->B`; `x:B`]
        GROUP_QUOTIENT_ACTION) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
      EXPAND_TAC "rs" THEN
      SUBGOAL_THEN `(x:B) IN e` (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `ring_unit (ff:B ring) x` THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

let GALOIS_GROUP_LEVEL_INTER_NORM = prove
 (`!(j:A->B) k c e s y.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j /\
        s SUBSET ring_carrier c /\
        ring_carrier(subfield_generated (c:B ring)
                ((e:B->bool) UNION (s:B->bool))) IN
            finite_galois_subfields(
                (subfield_generated (c:B ring) (e:B->bool)),c) I /\
        y IN ring_carrier(subfield_generated (c:B ring)
                ((e:B->bool) UNION (s:B->bool))) /\ ~(y = ring_0 c)
        ==> y IN group_carrier(subgroup_generated (unit_group c)
                (group_invariants (subgroup_generated
                       (galois_group(k:A ring,c:B ring) (j:A->B))
                       (group_carrier(galois_group(subfield_generated
                                    (c:B ring) (e:B->bool),c) I) INTER
                        group_carrier(galois_group(subfield_generated
                                    (c:B ring) (IMAGE (j:A->B)
                                          (ring_carrier (k:A ring)) UNION
                                          (s:B->bool)),c) I))) (unit_group
                       (c:B ring),\n x. group_zpow (unit_group c) x n)
                 (\f x. (f:B->B) x))) /\
            group_module_norm (quotient_group (subgroup_generated
                          (galois_group(k:A ring,c:B ring) (j:A->B))
                          (group_carrier(galois_group(subfield_generated
                                       (c:B ring) (e:B->bool),c) I)))
                    (group_carrier(galois_group(subfield_generated
                                 (c:B ring) (e:B->bool),c) I) INTER
                     group_carrier(galois_group(subfield_generated
                                 (c:B ring) (IMAGE (j:A->B)
                                       (ring_carrier (k:A ring)) UNION
                                       (s:B->bool)),c) I))) ((
                          subgroup_generated (unit_group c) (
                                group_invariants (subgroup_generated
                                      (galois_group(k:A ring,c:B ring)
                                       (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)
                                          INTER group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (IMAGE (j:A->B)
                                          (ring_carrier (k:A ring)) UNION
                                          (s:B->bool)),c) I))) (unit_group
                                      (c:B ring),\n x. group_zpow
                                      (unit_group c) x n)
                                (\f x. (f:B->B) x))),\n x. group_zpow
                    (unit_group (c:B ring)) x n)
              (group_quotient_action (\f x. (f:B->B) x)) y =
            group_module_norm (galois_group((subfield_generated (c:B ring)
                                (e:B->bool)),(subfield_generated
                                (c:B ring) ((e:B->bool) UNION (s:B->bool))))
                    I)
              (unit_group(subfield_generated (c:B ring)
                     ((e:B->bool) UNION (s:B->bool))),\n x. group_zpow
               (unit_group(subfield_generated (c:B ring)
                      ((e:B->bool) UNION (s:B->bool)))) x n)
              (\f x. f x) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
      `(e:B->bool) IN finite_galois_subfields(k:A ring,c:B ring) j`)) THEN
  SUBGOAL_THEN `field_extension(k:A ring,c:B ring) j /\ field(c:B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET o check (fun th ->
    concl th = `(e:B->bool) subfield_of c`)) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`; `s:B->bool`]
    GALOIS_GROUP_INTER_SUBFIELD_GENERATED_UNION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
    KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (c:B ring) (e:B->bool)) = e /\
     ring_carrier(subfield_generated (c:B ring)
           ((e:B->bool) UNION (s:B->bool))) subfield_of c /\
    e SUBSET ring_carrier(subfield_generated (c:B ring)
            ((e:B->bool) UNION (s:B->bool))) /\ subfield_generated c
      (ring_carrier(subfield_generated (c:B ring)
             ((e:B->bool) UNION (s:B->bool)))) =
      (subfield_generated (c:B ring) ((e:B->bool) UNION (s:B->bool)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
          SUBFIELD_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `(e:B->bool) UNION s` THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier c` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:B) IN ring_carrier(subfield_generated (c:B ring)
          ((e:B->bool) UNION (s:B->bool)))` THEN
    MP_TAC(ISPECL [`c:B ring`; `ring_carrier(subfield_generated (c:B ring)
                       ((e:B->bool) UNION (s:B->bool)))`]
           SUBFIELD_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(group_carrier(galois_group((subfield_generated (c:B ring)
                            ((e:B->bool) UNION (s:B->bool))),c) I))
    subgroup_of (galois_group(k:A ring,c:B ring) (j:A->B))` ASSUME_TAC
    THENL
   [MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `ring_carrier(
                      subfield_generated (c:B ring)
                      ((e:B->bool) UNION (s:B->bool)))`]
      GALOIS_GROUP_INTERMEDIATE_SUBGROUP) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(group_carrier(galois_group((subfield_generated (c:B ring)
                            ((e:B->bool) UNION (s:B->bool))),c) I))
    subgroup_of
    galois_group((subfield_generated (c:B ring) (e:B->bool)),c) I`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`;
                `(subfield_generated (c:B ring) (e:B->bool))`; `c:B ring`;
                `ring_carrier(subfield_generated (c:B ring)
                      ((e:B->bool) UNION (s:B->bool)))`]
      GALOIS_GROUP_INTERMEDIATE_SUBGROUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IMAGE_I]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_invariants (subgroup_generated
           (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                       galois_group((subfield_generated (c:B ring)
                                   ((e:B->bool) UNION (s:B->bool))),c) I)))
      (unit_group (c:B ring),\n x. group_zpow (unit_group c) x n)
        (\f x. (f:B->B) x) =
    group_invariants (subgroup_generated (galois_group(
                        (subfield_generated (c:B ring) (e:B->bool)),c) I)
            (group_carrier(galois_group((subfield_generated (c:B ring)
                               ((e:B->bool) UNION (s:B->bool))),c) I)))
      (unit_group (c:B ring),\n x. group_zpow (unit_group c) x n)
        (\f x. (f:B->B) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_invariants] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
    GALOIS_GROUP_LEVEL_HILBERT_90) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:B->B`; `(subfield_generated (c:B ring) (e:B->bool))`;
               `c:B ring`; `ring_carrier(subfield_generated (c:B ring)
                     ((e:B->bool) UNION (s:B->bool)))`; `y:B`]
    GALOIS_GROUP_LEVEL_QUOTIENT_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBGROUP_GENERATED_SUBSET_CARRIER) THEN
  REWRITE_TAC[IN_INTER; group_invariants; IN_ELIM_THM; UNIT_GROUP; FST] THEN
  ASM_SIMP_TAC[FIELD_UNIT; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN ASM_SIMP_TAC[]);;

let GALOIS_GROUP_LEVEL_INTER_NORMS = prove
 (`!(j:A->B) k c e s.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j /\
        s SUBSET ring_carrier c /\
        ring_carrier(subfield_generated (c:B ring)
                ((e:B->bool) UNION (s:B->bool))) IN
            finite_galois_subfields(
                (subfield_generated (c:B ring) (e:B->bool)),c) I /\
        (!m. m IN group_invariants
         (galois_group(k:A ring,c:B ring) (j:A->B))
         (unit_group (c:B ring),\n x. group_zpow (unit_group c) x n)
         (\f x. (f:B->B) x)
             ==> ?y. y IN ring_carrier(subfield_generated (c:B ring)
                     ((e:B->bool) UNION (s:B->bool))) /\ ~(y = ring_0 c)
               /\
                     group_module_norm (galois_group((subfield_generated
                                         (c:B ring) (e:B->bool)),(
                                         subfield_generated (c:B ring)
                                         ((e:B->bool) UNION (s:B->bool))))
                             I)
                       (unit_group(subfield_generated (c:B ring)
                              ((e:B->bool) UNION (s:B->bool))),\n x.
                        group_zpow (unit_group(subfield_generated
                                    (c:B ring)
                                    ((e:B->bool) UNION (s:B->bool)))) x n)
                       (\f x. f x) y = m)
        ==> !m. m IN group_invariants
          (galois_group(k:A ring,c:B ring) (j:A->B))
          (unit_group (c:B ring),\n x. group_zpow (unit_group c) x n)
          (\f x. (f:B->B) x)
                ==> m IN group_image ((subgroup_generated (unit_group c)
                              (group_invariants (subgroup_generated
                                     (galois_group(k:A ring,c:B ring)
                                      (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)
                                          INTER group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (IMAGE (j:A->B)
                                          (ring_carrier (k:A ring)) UNION
                                          (s:B->bool)),c) I))) (unit_group
                                     (c:B ring),\n x. group_zpow
                                     (unit_group c) x n)
                               (\f x. (f:B->B) x))),(subgroup_generated
                              (unit_group c) (group_invariants (
                                          subgroup_generated (
                                          galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)
                                          INTER group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (IMAGE (j:A->B)
                                          (ring_carrier (k:A ring)) UNION
                                          (s:B->bool)),c) I))) (unit_group
                                          (c:B ring),\n x. group_zpow
                                          (unit_group c) x n)
                                    (\f x. (f:B->B) x))))
                          (group_module_norm (quotient_group (
                                       subgroup_generated (
                                          galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                 (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I) INTER
                                  group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (IMAGE (j:A->B)
                                          (ring_carrier (k:A ring)) UNION
                                          (s:B->bool)),c) I))) (
                                 (subgroup_generated (unit_group c)
                                  (group_invariants (subgroup_generated
                                         (galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)
                                          INTER group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (IMAGE (j:A->B)
                                          (ring_carrier (k:A ring)) UNION
                                          (s:B->bool)),c) I))) (unit_group
                                         (c:B ring),\n x. group_zpow
                                         (unit_group c) x n)
                                   (\f x. (f:B->B) x))),\n x. group_zpow
                                 (unit_group (c:B ring)) x n)
                           (group_quotient_action (\f x. (f:B->B) x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`; `s:B->bool`;
                 `y:B`] GALOIS_GROUP_LEVEL_INTER_NORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[group_image; IN_IMAGE] THEN EXISTS_TAC `y:B` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The p-adic levels. For L finite Galois over k, |H^2(Gal(L/k),L^x)| <=     *)
(* [L:k] (PADIC_GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_LE, by                  *)
(* GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_SOLVABLE of                          *)
(* FLT/localfield_brauer.ml and                                              *)
(* PADIC_FINITE_EXTENSION_GALOIS_GROUP_SOLVABLE of                           *)
(* FLT/localfield_solvable.ml), and so at every level                        *)
(* (PADIC_GALOIS_LEVEL_COHOMOLOGY_2_CARD_LE). The level k(mu_n), for n       *)
(* nonzero and prime to q, is a finite Galois level with G_K/U cyclic and    *)
(* H^2 of order [k(mu_n):k] (PADIC_ROOTS_OF_UNITY_LEVEL). For the levels     *)
(* L_N: inflation is a monomorphism from a cyclic group of order [L_N:k]     *)
(* (PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER), the images B_N increase with N under *)
(* divisibility (PADIC_ROOTS_OF_UNITY_LEVEL_NEST), and B_N is a finite       *)
(* cyclic subgroup of Br of order [L_N:k]                                    *)
(* (PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER_IMAGE).                                *)
(* ------------------------------------------------------------------------- *)

let PADIC_GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_LE = prove
 (`!q (k:B ring) (l:C ring) h j.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        finite_extension(k,l) j /\ galois_extension(k,l) j
        ==> FINITE(group_carrier(FST(group_cohomology (galois_group(k,l) j)
                     (unit_group l,\n x. group_zpow (unit_group l) x n)
                     (\f x. f x) 2))) /\
            CARD(group_carrier(FST(group_cohomology (galois_group(k,l) j)
                     (unit_group l,\n x. group_zpow (unit_group l) x n)
                     (\f x. f x) 2))) <=
            CARD(group_carrier(galois_group(k,l) j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `l:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
    `subring_generated (k:B ring)
       {x | integral_element (padic_integer_ring q,k)
             (h o padic_integer_inclusion q) x}`]
    PADIC_FINITE_GALOIS_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B->bool` (X_CHOOSE_THEN `g:(B#B->bool)->C`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    can (find_term (fun t -> try fst(dest_const t) = "fraction_ring"
                             with Failure _ -> false)) (lhs(concl th)) &&
    can (find_term (fun t -> try fst(dest_const t) = "galois_group"
                             with Failure _ -> false)) (lhs(concl th)))) THEN
  MATCH_MP_TAC GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_SOLVABLE THEN
  EXISTS_TAC `m:B->bool` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    can (find_term (fun t -> try fst(dest_const t) = "fraction_ring"
                             with Failure _ -> false)) (lhs(concl th)) &&
    can (find_term (fun t -> try fst(dest_const t) = "galois_group"
                             with Failure _ -> false)) (lhs(concl th)))) THEN
  MATCH_MP_TAC PADIC_FINITE_EXTENSION_GALOIS_GROUP_SOLVABLE THEN
  MAP_EVERY EXISTS_TAC
    [`q:num`; `h:((num->int->bool)#(num->int->bool)->bool)->B`] THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION]);;

let PADIC_GALOIS_LEVEL_COHOMOLOGY_2_CARD_LE = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) e.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j
        ==> FINITE(group_carrier(FST(group_cohomology (quotient_group
                                  (galois_group(k,c) j) (group_carrier(
                                          galois_group(subfield_generated
                                          c e,c) I))) (subgroup_generated
                                  (unit_group c) (group_invariants
                                        (subgroup_generated
                                         (galois_group(k,c) j) (
                                          group_carrier(galois_group(
                                          subfield_generated c e,c) I)))
                                        (unit_group c,\n x. group_zpow
                                         (unit_group c) x n) (\f x. f x)),
                                  \n x. group_zpow (unit_group c) x n)
                            (group_quotient_action (\f x. f x)) 2))) /\
            CARD(group_carrier(FST(group_cohomology (quotient_group
                                   (galois_group(k,c) j) (group_carrier(
                                          galois_group(subfield_generated
                                          c e,c) I))) (subgroup_generated
                                   (unit_group c) (group_invariants
                                         (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          subfield_generated c e,c) I)))
                                         (unit_group c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                     , \n x. group_zpow (unit_group c) x n)
                             (group_quotient_action (\f x. f x)) 2))) <=
            extension_degree(k,subfield_generated c e) j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`; `2`]
    GALOIS_GROUP_LEVEL_QUOTIENT_COHOMOLOGY_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
      `(e:C->bool) IN finite_galois_subfields(k:B ring,c:C ring) j`)) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `subfield_generated (c:C ring) e`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`]
    PADIC_GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `subfield_generated (c:C ring) e`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(fun th ->
          REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_FINITENESS th]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(FST(group_cohomology (quotient_group
                           (galois_group(k:B ring,c:C ring) (j:B->C))
                           (group_carrier(galois_group(subfield_generated
                                        (c:C ring) (e:C->bool),c) I)))
                     (subgroup_generated (unit_group c) (group_invariants
                            (subgroup_generated
                             (galois_group(k:B ring,c:C ring) (j:B->C))
                             (group_carrier(galois_group(
                                          subfield_generated (c:C ring)
                                          (e:C->bool),c) I))) (unit_group
                                  c,\n x. group_zpow (unit_group c) x n)
                            (\f x. f x)), \n x. group_zpow (unit_group c)
                      x n) (group_quotient_action (\f x. f x)) 2))) =
    CARD(group_carrier(FST(group_cohomology
        (galois_group(k:B ring,subfield_generated (c:C ring) e) j)
        (unit_group(subfield_generated c e),
         \n x. group_zpow (unit_group(subfield_generated c e)) x n)
        (\f x. f x) 2)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_GROUP_ORDER THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let PADIC_ROOTS_OF_UNITY_LEVEL = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) n.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\ ~(q divides n) /\ ~(n = 0)
        ==> ring_carrier(subfield_generated c (IMAGE j (ring_carrier k)
                      UNION {x | x IN ring_carrier c /\ ring_pow c x n =
                            ring_1 c})) IN finite_galois_subfields(k,c) j
          /\
            subfield_generated c (ring_carrier(subfield_generated c
                          (IMAGE j (ring_carrier k) UNION {x | x IN
                                 ring_carrier c /\ ring_pow c x n = ring_1
                                 c}))) = (subfield_generated c (IMAGE j
                          (ring_carrier k) UNION {x | x IN ring_carrier c
                                /\ ring_pow c x n = ring_1 c})) /\
            group_carrier(FST(group_cohomology (quotient_group
                                (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x n = ring_1 c}))
                                            ,c) I))) (subgroup_generated
                                (unit_group c) (group_invariants
                                      (subgroup_generated
                                       (galois_group(k,c) j) (
                                            group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                          I))) (unit_group c,\n x.
                                          group_zpow (unit_group c) x n)
                                      (\f x. f x)), \n x. group_zpow
                                (unit_group c) x n)
                          (group_quotient_action (\f x. f x)) 2)) HAS_SIZE
              extension_degree(k,(subfield_generated c (IMAGE j
                                (ring_carrier k) UNION {x | x IN
                                      ring_carrier c /\ ring_pow c x n =
                                      ring_1 c}))) j /\
            cyclic_group(quotient_group (galois_group(k,c) j)
                          (group_carrier(galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x n = ring_1 c}))
                                         ,c) I)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(k:B ring,c:C ring) j /\ ring_char(k:B ring) = 0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    MP_TAC(SPEC `q:num` PADIC_NUMBER_FIELD_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
    UNDISCH_TAC
     `finite_extension(padic_number_field q,k:B ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
    SIMP_TAC[finite_extension; field_extension];
    ALL_TAC] THEN
  ABBREV_TAC `kn = (subfield_generated (c:C ring) (IMAGE (j:B->C)
                (ring_carrier (k:B ring)) UNION
                {x | x IN ring_carrier c /\ ring_pow c x n = ring_1 c}))`
    THEN
  SUBGOAL_THEN
   `ring_carrier(kn:C ring) IN finite_galois_subfields(k:B ring,c) j /\
    subfield_generated c (ring_carrier kn) = kn`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kn" THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC ROOTS_OF_UNITY_FINITE_GALOIS_SUBFIELDS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(kn:C ring)`;
                 `2`] GALOIS_GROUP_LEVEL_QUOTIENT_COHOMOLOGY_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `n:num`; `kn:C ring`]
    PADIC_ROOTS_OF_UNITY_GROUP_COHOMOLOGY_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(
          (fun th -> REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_HAS_ORDER th])
          o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "isomorphic_group" with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(kn:C ring)`]
    GALOIS_GROUP_LEVEL_QUOTIENT_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_CYCLICITY th]) THEN
  SUBGOAL_THEN
   `?M. maximal_ideal
         (subring_generated k
           {x | integral_element (padic_integer_ring q,k:B ring)
                 ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                  padic_integer_inclusion q) x}) M`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`q:num`; `k:B ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->B`]
      PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `M:B->bool`; `n:num`]
    PADIC_ROOTS_OF_UNITY_FROBENIUS_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[cyclic_group] THEN MESON_TAC[]);;

let PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) N.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\ 0 < N
        ==> ring_carrier(subfield_generated c (IMAGE j (ring_carrier k)
                      UNION {x | x IN ring_carrier c /\ ring_pow c x
                            (q EXP N - 1) = ring_1 c})) IN
          finite_galois_subfields(k,c) j /\
            cyclic_group(FST(group_cohomology (quotient_group
                                (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                subgroup_generated (unit_group c)
                                (group_invariants (subgroup_generated
                                       (galois_group(k,c) j) (
                                            group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                       c,\n x. group_zpow (unit_group c) x
                                       n) (\f x. f x)), \n x. group_zpow
                                (unit_group c) x n)
                          (group_quotient_action (\f x. f x)) 2)) /\
            group_carrier(FST(group_cohomology (quotient_group
                                (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                subgroup_generated (unit_group c)
                                (group_invariants (subgroup_generated
                                       (galois_group(k,c) j) (
                                            group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                       c,\n x. group_zpow (unit_group c) x
                                       n) (\f x. f x)), \n x. group_zpow
                                (unit_group c) x n)
                          (group_quotient_action (\f x. f x)) 2)) HAS_SIZE
              extension_degree(k,(subfield_generated c (IMAGE j
                                (ring_carrier k) UNION {x | x IN
                                      ring_carrier c /\ ring_pow c x
                                      (q EXP N - 1) = ring_1 c}))) j /\
            group_monomorphism
             (FST(group_cohomology (quotient_group (galois_group(k,c) j)
                        (group_carrier(galois_group((subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                        subgroup_generated (unit_group c) (
                              group_invariants (subgroup_generated
                                    (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                    c,\n x. group_zpow (unit_group c) x n)
                              (\f x. f x)), \n x. group_zpow
                        (unit_group c) x n)
                  (group_quotient_action (\f x. f x)) 2),
              FST(group_continuous_cohomology (galois_group(k,c) j)
                  (krull_topology(k,c) j)
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                  (\f x. f x) 2))
             (group_continuous_inflation (galois_group(k,c) j)
              (krull_topology(k,c) j) (group_carrier(galois_group(
                                (subfield_generated c (IMAGE j
                                       (ring_carrier k) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I))
              (unit_group c,\n x. group_zpow (unit_group c) x n)
              (\f x. f x) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `N:num`] PRIME_NOT_DIVIDES_EXP_SUB_1) THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < N ==> ~(N = 0)`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `q EXP N - 1`] PADIC_ROOTS_OF_UNITY_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `kn = (subfield_generated (c:C ring) (IMAGE (j:B->C)
                (ring_carrier (k:B ring)) UNION {x | x IN ring_carrier c
                      /\ ring_pow c x (q EXP N - 1) = ring_1 c}))` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(kn:C ring)`;
                 `2`] GALOIS_GROUP_LEVEL_QUOTIENT_COHOMOLOGY_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `q EXP N - 1`; `kn:C ring`]
    PADIC_ROOTS_OF_UNITY_GROUP_COHOMOLOGY_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
          REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_CYCLICITY th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(kn:C ring)`]
    GALOIS_GROUP_LEVEL_INFLATION_RESTRICTION_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN; group_monomorphism] THEN
  REWRITE_TAC[FST] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
    ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN ASM_REWRITE_TAC[]);;

let PADIC_ROOTS_OF_UNITY_LEVEL_NEST = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) N N2.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\ 0 < N /\ 0 < N2 /\ N divides N2
        ==> IMAGE (group_continuous_inflation (galois_group(k,c) j)
                (krull_topology(k,c) j) (group_carrier(galois_group(
                                  (subfield_generated c (IMAGE j
                                         (ring_carrier k) UNION
                                         {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))
                (unit_group c,\n x. group_zpow (unit_group c) x n)
                (\f x. f x) 2) (group_carrier(FST(group_cohomology
                            (quotient_group (galois_group(k,c) j)
                             (group_carrier(galois_group((
                                          subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                  subgroup_generated (unit_group c)
                                  (group_invariants (subgroup_generated
                                         (galois_group(k,c) j) (
                                          group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                         c,\n x. group_zpow (unit_group c)
                                         x n) (\f x. f x)), \n x.
                                  group_zpow (unit_group c) x n)
                            (group_quotient_action (\f x. f x)) 2)))
          SUBSET
            IMAGE (group_continuous_inflation (galois_group(k,c) j)
                   (krull_topology(k,c) j) (group_carrier(galois_group(
                                     (subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N2 - 1) =
                                          ring_1 c})),c) I))
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x) 2) (group_carrier(FST(group_cohomology
                                (quotient_group (galois_group(k,c) j)
                                 (group_carrier(galois_group((
                                          subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N2 - 1) =
                                          ring_1 c})),c) I))) (
                                      subgroup_generated (unit_group c)
                                      (group_invariants (
                                          subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N2 - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                        , \n x. group_zpow (unit_group c)
                                      x n)
                                (group_quotient_action (\f x. f x)) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension(k:B ring,c:C ring) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[algebraic_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `N:num`] PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `N2:num`] PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(
                     subfield_generated (c:C ring) (IMAGE (j:B->C)
                           (ring_carrier (k:B ring)) UNION {x | x IN
                                 ring_carrier c /\ ring_pow c x
                                 (q EXP N - 1) = ring_1 c}))`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(
                     subfield_generated (c:C ring) (IMAGE (j:B->C)
                           (ring_carrier (k:B ring)) UNION {x | x IN
                                 ring_carrier c /\ ring_pow c x
                                 (q EXP N2 - 1) = ring_1 c}))`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(group_carrier(galois_group((subfield_generated (c:C ring)
                            (IMAGE (j:B->C) (ring_carrier (k:B ring))
                             UNION {x | x IN ring_carrier c /\ ring_pow c
                                   x (q EXP N2 - 1) = ring_1 c})),c) I))
    SUBSET (group_carrier(galois_group((subfield_generated (c:C ring)
                            (IMAGE (j:B->C) (ring_carrier (k:B ring))
                             UNION {x | x IN ring_carrier c /\ ring_pow c
                                   x (q EXP N - 1) = ring_1 c})),c) I))`
    ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:C->C` THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`;
      `IMAGE (j:B->C) (ring_carrier k) UNION
       {x | x IN ring_carrier c /\ ring_pow c x (q EXP N - 1) = ring_1 c}`;
      `f:C->C`] IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION) THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`;
      `IMAGE (j:B->C) (ring_carrier k) UNION
       {x | x IN ring_carrier c /\ ring_pow c x (q EXP N2 - 1) = ring_1 c}`;
      `f:C->C`] IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION) THEN
    SUBGOAL_THEN `IMAGE (j:B->C) (ring_carrier k) SUBSET ring_carrier c`
    ASSUME_TAC THENL
     [UNDISCH_TAC `field_extension(k:B ring,c:C ring) j` THEN
      SIMP_TAC[field_extension; ring_monomorphism; ring_homomorphism];
      ALL_TAC] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`q:num`; `N:num`; `N2:num`] DIVIDES_EXP_SUB_1) THEN
    ASM_REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `z:((num->(C->C)->bool)->C)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring)
               (j:B->C)`; `krull_topology(k:B ring,c:C ring) (j:B->C)`;
               `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)
                 `; `(\f x. (f:C->C) x)`; `(group_carrier(galois_group(
                                 (subfield_generated (c:C ring)
                                  (IMAGE (j:B->C)
                                   (ring_carrier (k:B ring)) UNION
                                   {x | x IN ring_carrier c /\ ring_pow c
                                    x (q EXP N - 1) = ring_1 c})),c) I))`;
               `(group_carrier(galois_group((subfield_generated (c:C ring)
                                   (IMAGE (j:B->C)
                                    (ring_carrier (k:B ring)) UNION
                                    {x | x IN ring_carrier c /\ ring_pow c
                                     x (q EXP N2 - 1) = ring_1 c})),c) I))
                 `;
                 `2`; `z:((num->(C->C)->bool)->C)->bool`]
    GROUP_CONTINUOUS_INFLATION_TRANSITION) THEN
  REWRITE_TAC[FST; SND] THEN
  ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION;
               DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring)
               (j:B->C)`; `(unit_group (c:C ring),\n x. group_zpow
                     (unit_group c) x n)`; `(\f x. (f:C->C) x)`;
               `(group_carrier(galois_group((subfield_generated (c:C ring)
                                   (IMAGE (j:B->C)
                                    (ring_carrier (k:B ring)) UNION
                                    {x | x IN ring_carrier c /\ ring_pow c
                                     x (q EXP N - 1) = ring_1 c})),c) I))
                 `; `(group_carrier(galois_group((subfield_generated
                                       (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N2 - 1) =
                                          ring_1 c})),c) I))`; `2`]
    GROUP_INFLATION_TRANSITION) THEN
  REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    CONJUNCT1) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; FST] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

let PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER_IMAGE = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) N.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\ 0 < N
        ==> IMAGE (group_continuous_inflation (galois_group(k,c) j)
                (krull_topology(k,c) j) (group_carrier(galois_group(
                                  (subfield_generated c (IMAGE j
                                         (ring_carrier k) UNION
                                         {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))
                (unit_group c,\n x. group_zpow (unit_group c) x n)
                (\f x. f x) 2) (group_carrier(FST(group_cohomology
                            (quotient_group (galois_group(k,c) j)
                             (group_carrier(galois_group((
                                          subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                  subgroup_generated (unit_group c)
                                  (group_invariants (subgroup_generated
                                         (galois_group(k,c) j) (
                                          group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                         c,\n x. group_zpow (unit_group c)
                                         x n) (\f x. f x)), \n x.
                                  group_zpow (unit_group c) x n)
                            (group_quotient_action (\f x. f x)) 2)))
          subgroup_of
              FST(group_continuous_cohomology (galois_group(k,c) j)
                  (krull_topology(k,c) j)
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                  (\f x. f x) 2) /\
            FINITE(IMAGE (group_continuous_inflation (galois_group(k,c) j)
                         (krull_topology(k,c) j) (group_carrier(
                                     galois_group((subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)) (unit_group
                               c,\n x. group_zpow (unit_group c) x n)
                         (\f x. f x) 2) (group_carrier(FST(
                                     group_cohomology (quotient_group
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                          subgroup_generated
                                          (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                            , \n x. group_zpow
                                          (unit_group c) x n)
                                     (group_quotient_action (\f x. f x)) 2))))
              /\
            CARD(IMAGE (group_continuous_inflation (galois_group(k,c) j)
                       (krull_topology(k,c) j) (group_carrier(galois_group(
                                         (subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))
                       (unit_group c,\n x. group_zpow (unit_group c) x n)
                       (\f x. f x) 2) (group_carrier(FST(group_cohomology
                                   (quotient_group (galois_group(k,c) j)
                                    (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                         subgroup_generated (unit_group c)
                                         (group_invariants (
                                          subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                           , \n x. group_zpow
                                         (unit_group c) x n)
                                   (group_quotient_action (\f x. f x)) 2))))
              =
            extension_degree(k,(subfield_generated c (IMAGE j
                                (ring_carrier k) UNION {x | x IN
                                      ring_carrier c /\ ring_pow c x
                                      (q EXP N - 1) = ring_1 c}))) j /\
            cyclic_group(subgroup_generated
              (FST(group_continuous_cohomology (galois_group(k,c) j)
                   (krull_topology(k,c) j)
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x) 2))
              (IMAGE (group_continuous_inflation (galois_group(k,c) j)
                     (krull_topology(k,c) j) (group_carrier(galois_group(
                                       (subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))
                     (unit_group c,\n x. group_zpow (unit_group c) x n)
                     (\f x. f x) 2) (group_carrier(FST(group_cohomology
                                 (quotient_group (galois_group(k,c) j)
                                  (group_carrier(galois_group((
                                          subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                       subgroup_generated (unit_group c)
                                       (group_invariants (
                                          subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                         , \n x. group_zpow (unit_group c)
                                       x n)
                                 (group_quotient_action (\f x. f x)) 2))))
                  )`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `N:num`] PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  REWRITE_TAC[group_monomorphism] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ r /\ (p ==> s) ==> p /\ q /\ r /\ s`) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`FST(group_cohomology (quotient_group
                            (galois_group(k:B ring,c:C ring) (j:B->C))
                            (group_carrier(galois_group((
                                          subfield_generated (c:C ring)
                                          (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                            subgroup_generated (unit_group c) (
                                  group_invariants (subgroup_generated
                                        (galois_group(k:B ring,c:C ring)
                                         (j:B->C)) (group_carrier(
                                          galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                        (c:C ring),\n x. group_zpow
                                        (unit_group c) x n)
                                  (\f x. (f:C->C) x)), \n x. group_zpow
                            (unit_group c) x n)
                      (group_quotient_action (\f x. (f:C->C) x)) 2)`;
                    `FST(group_continuous_cohomology
                         (galois_group(k:B ring,c:C ring) (j:B->C))
                         (krull_topology(k:B ring,c:C ring) (j:B->C))
                         (unit_group (c:C ring),\n x. group_zpow
                          (unit_group c) x n) (\f x. (f:C->C) x) 2)`;
                    `(group_continuous_inflation
                      (galois_group(k:B ring,c:C ring) (j:B->C))
                      (krull_topology(k:B ring,c:C ring) (j:B->C))
                      (group_carrier(galois_group((subfield_generated
                                         (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)) (unit_group
                            (c:C ring),\n x. group_zpow (unit_group c) x n)
                      (\f x. (f:C->C) x) 2)`] SUBGROUP_GROUP_IMAGE) THEN
    REWRITE_TAC[group_image] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`FST(group_cohomology (quotient_group
                             (galois_group(k:B ring,c:C ring) (j:B->C))
                             (group_carrier(galois_group((
                                          subfield_generated (c:C ring)
                                          (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                             subgroup_generated (unit_group c) (
                                   group_invariants (subgroup_generated
                                         (galois_group(k:B ring,c:C ring)
                                          (j:B->C)) (group_carrier(
                                          galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                         (c:C ring),\n x. group_zpow
                                         (unit_group c) x n)
                                   (\f x. (f:C->C) x)), \n x. group_zpow
                             (unit_group c) x n)
                       (group_quotient_action (\f x. (f:C->C) x)) 2)`;
      `subgroup_generated
        (FST(group_continuous_cohomology
             (galois_group(k:B ring,c:C ring) (j:B->C))
             (krull_topology(k:B ring,c:C ring) (j:B->C))
             (unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)
             (\f x. (f:C->C) x) 2))
        (IMAGE (group_continuous_inflation
               (galois_group(k:B ring,c:C ring) (j:B->C))
               (krull_topology(k:B ring,c:C ring) (j:B->C)) (group_carrier(
                           galois_group((subfield_generated (c:C ring)
                                       (IMAGE (j:B->C)
                                        (ring_carrier (k:B ring)) UNION
                                        {x | x IN ring_carrier c /\
                                         ring_pow c x (q EXP N - 1) =
                                         ring_1 c})),c) I))
               (unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)
               (\f x. (f:C->C) x) 2) (group_carrier(FST(group_cohomology
                           (quotient_group
                            (galois_group(k:B ring,c:C ring) (j:B->C))
                            (group_carrier(galois_group((
                                          subfield_generated (c:C ring)
                                          (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                 subgroup_generated (unit_group c)
                                 (group_invariants (subgroup_generated
                                        (galois_group(k:B ring,c:C ring)
                                         (j:B->C)) (group_carrier(
                                          galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                        (c:C ring),\n x. group_zpow
                                        (unit_group c) x n)
                                  (\f x. (f:C->C) x)), \n x. group_zpow
                                 (unit_group c) x n)
                           (group_quotient_action (\f x. (f:C->C) x)) 2))))
            `;
      `(group_continuous_inflation
        (galois_group(k:B ring,c:C ring) (j:B->C))
        (krull_topology(k:B ring,c:C ring) (j:B->C)) (group_carrier(
                    galois_group((subfield_generated (c:C ring)
                                (IMAGE (j:B->C) (ring_carrier (k:B ring))
                                 UNION {x | x IN ring_carrier c /\
                                       ring_pow c x (q EXP N - 1) = ring_1
                                       c})),c) I))
        (unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)
        (\f x. (f:C->C) x) 2)`] CYCLIC_GROUP_EPIMORPHIC_IMAGE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[group_epimorphism] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Splitting by unramified levels. If [L_e:k] <= [k(mu_n):k] and every       *)
(* G_K-invariant of c^x is a norm from the compositum, the inflation images  *)
(* of the two levels are equal (PADIC_GALOIS_INFLATION_2_UNRAMIFIED_EQ), so  *)
(* every class of Br comes from some L_N once these norms are available      *)
(* (PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED_SPLIT, with field norms  *)
(* PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED_FROM_NORMS). The norms:   *)
(* when [k(mu_n):k] divides [L_e:k], [L_e(mu_n):L_e] divides the             *)
(* ramification index of L_e over k                                          *)
(* (PADIC_ROOTS_OF_UNITY_COMPOSITUM_DEGREE), integral units of a p-adic      *)
(* field are norms from k(mu_n) (PADIC_ROOTS_OF_UNITY_UNITS_NORMS, from the  *)
(* unramified unit cohomology of FLT/localfield_unitcoh.ml), and so every    *)
(* element of j(k^x) is a norm from L_e(mu_n) to L_e                         *)
(* (PADIC_ROOTS_OF_UNITY_COMPOSITUM_NORMS). Hence                            *)
(* PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED.                          *)
(* ------------------------------------------------------------------------- *)

let PADIC_GALOIS_INFLATION_2_UNRAMIFIED_EQ = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) e n.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\
        e IN finite_galois_subfields(k,c) j /\ ~(q divides n) /\ ~(n = 0) /\
        extension_degree(k,subfield_generated c e) j <=
        extension_degree(k,(subfield_generated c (IMAGE j (ring_carrier k)
                            UNION {x | x IN ring_carrier c /\ ring_pow c x
                                  n = ring_1 c}))) j /\
        (!m. m IN group_invariants (galois_group(k,c) j)
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)
             ==> m IN group_image ((subgroup_generated (unit_group c)
                           (group_invariants (subgroup_generated
                                  (galois_group(k,c) j) (group_carrier(
                                          galois_group(subfield_generated
                                          c e,c) I) INTER group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x n = ring_1 c}))
                                            ,c) I))) (unit_group c,\n x.
                                  group_zpow (unit_group c) x n)
                            (\f x. f x))),(subgroup_generated
                           (unit_group c) (group_invariants (
                                       subgroup_generated
                                       (galois_group(k,c) j) (
                                            group_carrier(galois_group(
                                          subfield_generated c e,c) I)
                                          INTER group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                          I))) (unit_group c,\n x.
                                       group_zpow (unit_group c) x n)
                                 (\f x. f x))))
                       (group_module_norm (quotient_group (
                                    subgroup_generated
                                    (galois_group(k,c) j) (group_carrier(
                                          galois_group(subfield_generated
                                          c e,c) I))) (group_carrier(
                                          galois_group(subfield_generated
                                          c e,c) I) INTER group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x n = ring_1 c}))
                                            ,c) I))) ((subgroup_generated
                                    (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          subfield_generated c e,c) I)
                                          INTER group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                          I))) (unit_group c,\n x.
                                          group_zpow (unit_group c) x n)
                                          (\f x. f x))),\n x. group_zpow
                              (unit_group c) x n)
                        (group_quotient_action (\f x. f x))))
        ==> IMAGE (group_continuous_inflation (galois_group(k,c) j)
                (krull_topology(k,c) j)
                (group_carrier(galois_group(subfield_generated c e,c) I))
                (unit_group c,\n x. group_zpow (unit_group c) x n)
                (\f x. f x) 2) (group_carrier(FST(group_cohomology
                            (quotient_group (galois_group(k,c) j)
                             (group_carrier(
                                    galois_group(subfield_generated c e,c)
                                    I))) (subgroup_generated
                                  (unit_group c) (group_invariants
                                        (subgroup_generated
                                         (galois_group(k,c) j) (
                                          group_carrier(galois_group(
                                          subfield_generated c e,c) I)))
                                        (unit_group c,\n x. group_zpow
                                         (unit_group c) x n) (\f x. f x)),
                                  \n x. group_zpow (unit_group c) x n)
                            (group_quotient_action (\f x. f x)) 2))) =
            IMAGE (group_continuous_inflation (galois_group(k,c) j)
                   (krull_topology(k,c) j) (group_carrier(galois_group(
                                     (subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                               I))
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x) 2) (group_carrier(FST(group_cohomology
                                (quotient_group (galois_group(k,c) j)
                                 (group_carrier(galois_group((
                                          subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                        I))) (subgroup_generated
                                      (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                          I))) (unit_group c,\n x.
                                          group_zpow (unit_group c) x n)
                                          (\f x. f x)), \n x. group_zpow
                                      (unit_group c) x n)
                                (group_quotient_action (\f x. f x)) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `n:num`] PADIC_ROOTS_OF_UNITY_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `kn = (subfield_generated (c:C ring) (IMAGE (j:B->C)
                (ring_carrier (k:B ring)) UNION
                {x | x IN ring_carrier c /\ ring_pow c x n = ring_1 c}))`
    THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `e:C->bool`] PADIC_GALOIS_LEVEL_COHOMOLOGY_2_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(kn:C ring)`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
    GALOIS_GROUP_LEVEL_HILBERT_90) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(kn:C ring)`]
    GALOIS_GROUP_LEVEL_HILBERT_90) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`galois_group(k:B ring,c:C ring) (j:B->C)`;
                 `group_carrier(galois_group(subfield_generated (c:C ring)
                           (e:C->bool),c) I)`;
               `group_carrier(galois_group(kn:C ring,c) I)`]
    CYCLIC_QUOTIENT_SUBGROUP_INTER) THEN
  ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
  REWRITE_TAC[cyclic_group] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(C->C)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cyclic_group] o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "cyclic_group"
    with Failure _ -> false)) THEN
  DISCH_THEN(X_CHOOSE_THEN `S:(C->C)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring)
               (j:B->C)`; `krull_topology(k:B ring,c:C ring) (j:B->C)`;
               `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)
                 `; `(\f x. (f:C->C) x)`; `group_carrier(galois_group(
                           subfield_generated (c:C ring) (e:C->bool),c) I)
                 `;
                 `group_carrier(galois_group(kn:C ring,c) I)`]
    GROUP_CONTINUOUS_INFLATION_2_CYCLIC_EQ) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`S:(C->C)->bool`; `t:(C->C)->bool`] THEN
  ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION;
               DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HAS_SIZE] o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "HAS_SIZE"
    with Failure _ -> false)) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_ARITH_TAC);;

let PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED_SPLIT = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C).
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\
        (!e n. e IN finite_galois_subfields(k,c) j /\ ~(q divides n) /\
               ~(n = 0) /\
               extension_degree(k,(subfield_generated c (IMAGE j
                                   (ring_carrier k) UNION {x | x IN
                                         ring_carrier c /\ ring_pow c x n
                                         = ring_1 c}))) j divides
               extension_degree(k,subfield_generated c e) j
               ==> !m. m IN group_invariants (galois_group(k,c) j)
                 (unit_group c,\n x. group_zpow (unit_group c) x n)
                 (\f x. f x)
                       ==> m IN group_image ((subgroup_generated
                                     (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          subfield_generated c e,c) I)
                                          INTER group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                          I))) (unit_group c,\n x.
                                          group_zpow (unit_group c) x n)
                                          (\f x. f x))),(
                                     subgroup_generated (unit_group c)
                                     (group_invariants (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          subfield_generated c e,c) I)
                                          INTER group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                          I))) (unit_group c,\n x.
                                          group_zpow (unit_group c) x n)
                                      (\f x. f x))))
                                 (group_module_norm (quotient_group
                                        (subgroup_generated
                                         (galois_group(k,c) j) (
                                          group_carrier(galois_group(
                                          subfield_generated c e,c) I)))
                                        (group_carrier(galois_group(
                                          subfield_generated c e,c) I)
                                         INTER group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                          I))) ((subgroup_generated
                                          (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          subfield_generated c e,c) I)
                                          INTER group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                          I))) (unit_group c,\n x.
                                          group_zpow (unit_group c) x n)
                                          (\f x. f x))),\n x. group_zpow
                                        (unit_group c) x n)
                                  (group_quotient_action (\f x. f x))))
        ==> !y. y IN group_carrier(FST(group_continuous_cohomology
                       (galois_group(k,c) j) (krull_topology(k,c) j)
                         (unit_group c,\n x. group_zpow (unit_group c) x n)
                         (\f x. f x) 2))
                ==> ?N. 0 < N /\
                        y IN IMAGE (group_continuous_inflation
                                (galois_group(k,c) j)
                                (krull_topology(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)) (unit_group
                                      c,\n x. group_zpow (unit_group c) x
                                      n) (\f x. f x) 2) (group_carrier(
                                      FST(group_cohomology (quotient_group
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                          subgroup_generated
                                          (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                            , \n x. group_zpow
                                          (unit_group c) x n) (
                                          group_quotient_action
                                          (\f x. f x)) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `y:((num->C->C)->C)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `j:B->C`; `k:B ring`; `c:C ring`;
                 `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x
                   n)`; `(\f x. (f:C->C) x)`; `2`;
                   `y:((num->C->C)->C)->bool`]
    GALOIS_GROUP_CONTINUOUS_COHOMOLOGY_LEVEL) THEN
  ASM_REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP; FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:C->bool`
    (X_CHOOSE_THEN `x:((num->(C->C)->bool)->C)->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `?M. maximal_ideal
         (subring_generated k
           {x | integral_element (padic_integer_ring q,k:B ring)
                 ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                  padic_integer_inclusion q) x}) M`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`q:num`; `k:B ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->B`]
      PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 <
    extension_degree(k:B ring,subfield_generated (c:C ring) (e:C->bool))
    (j:B->C)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
        `(e:C->bool) IN finite_galois_subfields(k:B ring,c:C ring) j`)) THEN
    REWRITE_TAC[LT_NZ] THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `subfield_generated (c:C ring) e`]
      EXTENSION_DEGREE_EQ_0) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[finite_extension]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `M:B->bool`; `extension_degree(k:B
                         ring,subfield_generated (c:C ring) (e:C->bool))
                   (j:B->C)`]
    PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`q:num`; `N:num`] PRIME_NOT_DIVIDES_EXP_SUB_1) THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < N ==> ~(N = 0)`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `e:C->bool`; `q EXP N - 1`]
    PADIC_GALOIS_INFLATION_2_UNRAMIFIED_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LE_REFL] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "group_module_norm"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `y:((num->C->C)->C)->bool`)) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]);;

let PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED_FROM_NORMS = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C).
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\
        (!e n. e IN finite_galois_subfields(k,c) j /\ ~(q divides n) /\
               ~(n = 0) /\
               extension_degree(k,(subfield_generated c (IMAGE j
                                   (ring_carrier k) UNION {x | x IN
                                         ring_carrier c /\ ring_pow c x n
                                         = ring_1 c}))) j divides
               extension_degree(k,subfield_generated c e) j
               ==> !m. m IN group_invariants (galois_group(k,c) j)
                 (unit_group c,\n x. group_zpow (unit_group c) x n)
                 (\f x. f x)
                       ==> ?y. y IN ring_carrier(subfield_generated c
                               (e UNION {x | x IN ring_carrier c /\
                                      ring_pow c x n = ring_1 c})) /\
                         ~(y = ring_0 c) /\
                               group_module_norm
                                 (galois_group(subfield_generated c
                                        e,(subfield_generated c
                                          (e UNION {x | x IN ring_carrier
                                          c /\ ring_pow c x n = ring_1 c})))
                                  I)
                                 (unit_group(subfield_generated c
                                        (e UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x n = ring_1 c})),
                                  \i x. group_zpow (unit_group(
                                          subfield_generated c (e UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c}))) x
                                    i)
                                 (\f x. f x) y = m)
        ==> !y. y IN group_carrier(FST(group_continuous_cohomology
                       (galois_group(k,c) j) (krull_topology(k,c) j)
                         (unit_group c,\n x. group_zpow (unit_group c) x n)
                         (\f x. f x) 2))
                ==> ?N. 0 < N /\
                        y IN IMAGE (group_continuous_inflation
                                (galois_group(k,c) j)
                                (krull_topology(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)) (unit_group
                                      c,\n x. group_zpow (unit_group c) x
                                      n) (\f x. f x) 2) (group_carrier(
                                      FST(group_cohomology (quotient_group
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                          subgroup_generated
                                          (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                            , \n x. group_zpow
                                          (unit_group c) x n) (
                                          group_quotient_action
                                          (\f x. f x)) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED_SPLIT THEN
  EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`e:C->bool`; `n:num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC GALOIS_GROUP_LEVEL_INTER_NORMS THEN
  ASM_REWRITE_TAC[SUBSET_RESTRICT] THEN CONJ_TAC THENL
   [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
      `(e:C->bool) IN finite_galois_subfields(k:B ring,c:C ring) j`)) THEN
  SUBGOAL_THEN `field(c:C ring) /\ ring_char(c:C ring) = 0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_char(k:B ring)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `j:B->C` THEN
      ASM_SMT_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension];
      MP_TAC(SPEC `q:num` PADIC_NUMBER_FIELD_CHAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
      UNDISCH_TAC
       `finite_extension(padic_number_field q,k:B ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
      SIMP_TAC[finite_extension; field_extension]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated (c:C ring) e`; `c:C ring`;
                 `n:num`] ROOTS_OF_UNITY_FINITE_GALOIS_SUBFIELDS) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; RING_CHAR_SUBFIELD_GENERATED;
               IMAGE_I; CARRIER_SUBFIELD_GENERATED_SUBFIELD]);;

let PADIC_ROOTS_OF_UNITY_COMPOSITUM_DEGREE = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) e n.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        e IN finite_galois_subfields(k,c) j /\ ~(q divides n) /\
        extension_degree(k,(subfield_generated c (IMAGE j (ring_carrier k)
                            UNION {x | x IN ring_carrier c /\ ring_pow c x
                                  n = ring_1 c}))) j divides
        extension_degree(k,subfield_generated c e) j
        ==> ?M1 M2 ee ff.
              maximal_ideal (subring_generated k {x | integral_element
                            (padic_integer_ring q,k)
                            (h o padic_integer_inclusion q) x}) M1 /\
                maximal_ideal (subring_generated (subfield_generated c e)
                      {x | integral_element
                       (padic_integer_ring q,subfield_generated c e)
                       ((j o h) o padic_integer_inclusion q) x}) M2 /\
              (!x. integral_element (padic_integer_ring q,k)
                     (h o padic_integer_inclusion q) x
                   ==> integral_element
                        (padic_integer_ring q,subfield_generated c e)
                        ((j o h) o padic_integer_inclusion q) (j x)) /\
              0 < ee /\ 0 < ff /\
              ideal_generated (subring_generated (subfield_generated c e)
                      {x | integral_element
                       (padic_integer_ring q,subfield_generated c e)
                       ((j o h) o padic_integer_inclusion q) x})
                (IMAGE j M1) = ideal_pow (subring_generated
                      (subfield_generated c e) {x | integral_element
                            (padic_integer_ring q,subfield_generated c e)
                            ((j o h) o padic_integer_inclusion q) x}) M2
                ee /\
              CARD(ring_carrier(quotient_ring (subring_generated
                               (subfield_generated c e) {x |
                                     integral_element (padic_integer_ring
                                          q,subfield_generated c e)
                                     ((j o h) o padic_integer_inclusion q)
                                     x}) M2)) =
              CARD(ring_carrier(quotient_ring (subring_generated k
                               {x | integral_element
                                (padic_integer_ring q,k)
                                (h o padic_integer_inclusion q) x}) M1))
                EXP ff /\
              extension_degree(k,subfield_generated c e) j = ee * ff /\
              extension_degree(subfield_generated c e,(subfield_generated
                            c (e UNION {x | x IN ring_carrier c /\
                                     ring_pow c x n = ring_1 c}))) I
                divides ee`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
      `(e:C->bool) IN finite_galois_subfields(k:B ring,c:C ring) j`)) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `subfield_generated (c:C ring) e`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`]
    PADIC_FINITE_EXTENSION_RELATIVE_RAMIFICATION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:B->bool` (X_CHOOSE_THEN `M2:C->bool`
    (X_CHOOSE_THEN `ee:num` (X_CHOOSE_THEN `ff:num` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`M1:B->bool`; `M2:C->bool`; `ee:num`; `ff:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `M1:B->bool`; `n:num`]
                   PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field_extension(k:B ring,c:C ring) j /\ field(c:C ring) /\
    ring_carrier(subfield_generated (c:C ring) e) = e /\
    field_extension(subfield_generated c e,c) I`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (p /\ q ==> r /\ s)
                       ==> p /\ q /\ r /\ s`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension];
      SIMP_TAC[field_extension];
      STRIP_TAC THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                   FIELD_EXTENSION_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `subfield_generated (c:C ring) e`; `c:C ring`;
                 `(j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)`;
                 `I:C->C`; `M2:C->bool`; `n:num`]
    PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN
      EXISTS_TAC `k:B ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`j:B->C`; `I:C->C`; `k:B ring`;
                     `subfield_generated (c:C ring) e`; `c:C ring`]
        ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
          `finite_extension(k:B ring,subfield_generated (c:C ring) e) j`
          THEN
        SIMP_TAC[finite_extension];
        ASM_REWRITE_TAC[I_O_ID] THEN SIMP_TAC[]]];
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ORDER_EXP_DIVIDES_COFACTOR THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(rhs(concl th))))) = "order"
     with Failure _ -> false) &&
    can (find_term ((=) `M1:B->bool`)) (rhs(concl th)))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `ee * ff:num`)) THEN
  ASM_REWRITE_TAC[]);;

let PADIC_ROOTS_OF_UNITY_UNITS_NORMS = prove
 (`!q (k:B ring) (l:C ring) h (j:B->C) n u.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,l) j /\ algebraically_closed_field l /\
        ~(q divides n) /\
        ring_unit k u /\
        integral_element (padic_integer_ring q,k)
          (h o padic_integer_inclusion q) u /\
        integral_element (padic_integer_ring q,k)
          (h o padic_integer_inclusion q) (ring_inv k u)
        ==> ?w. w IN ring_carrier(subfield_generated l (IMAGE j
                      (ring_carrier k) UNION {x | x IN ring_carrier l /\
                            ring_pow l x n = ring_1 l})) /\
          ~(w = ring_0 l) /\
                group_module_norm (galois_group(k,(subfield_generated l
                                    (IMAGE j (ring_carrier k) UNION
                                     {x | x IN ring_carrier l /\ ring_pow
                                      l x n = ring_1 l}))) j)
                  (unit_group(subfield_generated l (IMAGE j
                               (ring_carrier k) UNION {x | x IN
                                     ring_carrier l /\ ring_pow l x n =
                                     ring_1 l})),\i x. group_zpow
                   (unit_group(subfield_generated l (IMAGE j
                                (ring_carrier k) UNION {x | x IN
                                      ring_carrier l /\ ring_pow l x n =
                                      ring_1 l}))) x i)
                  (\f x. f x) w = j u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(k:B ring,l:C ring) j /\ field(l:C ring) /\
    ring_char(k:B ring) = 0 /\ ~(n = 0) /\ (u:B) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[algebraic_extension];
      ASM_SMT_TAC[algebraic_extension; field_extension];
      MP_TAC(SPEC `q:num` PADIC_NUMBER_FIELD_CHAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
      UNDISCH_TAC `finite_extension(padic_number_field q,k:B ring)
        (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
      SIMP_TAC[finite_extension; field_extension];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(q divides 0)` THEN REWRITE_TAC[DIVIDES_0];
      ASM_MESON_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `n:num`]
    ROOTS_OF_UNITY_FINITE_GALOIS_SUBFIELDS) THEN
  ASM_REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS;
                  SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN
  ABBREV_TAC `kn = (subfield_generated (l:C ring) (IMAGE (j:B->C)
                (ring_carrier (k:B ring)) UNION
                {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l}))`
    THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `kn:C ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `(subring_generated (k:B ring) {x | integral_element
                         (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                               padic_integer_inclusion q) x})`]
                   PADIC_FINITE_GALOIS_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B->bool` (X_CHOOSE_THEN `g:(B#B->bool)->C`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `l:C ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `m:B->bool`; `n:num`]
                   PADIC_ROOTS_OF_UNITY_FROBENIUS_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:C->C` (X_CHOOSE_THEN `a:num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `l:C ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `n:num`] PADIC_ROOTS_OF_UNITY_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:B->bool` (X_CHOOSE_THEN `M2:C->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `M1:B->bool = m` SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                           (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                 padic_integer_inclusion q) x})`;
                `m:B->bool`] LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                           (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                 padic_integer_inclusion q) x})`;
                 `M1:B->bool`] LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    SUBGOAL_THEN `local_ring(subring_generated (k:B ring) {x |
                  integral_element (padic_integer_ring q,k) (
                        (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                        padic_integer_inclusion q) x})`
      (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[DVR]; ASM_REWRITE_TAC[]] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t:B. t IN ring_carrier(subring_generated (k:B ring)
          {x | integral_element (padic_integer_ring q,k) (
                 (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                 padic_integer_inclusion q) x}) /\ ideal_generated
    (subring_generated (k:B ring) {x | integral_element
           (padic_integer_ring q,k) (
                 (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                 padic_integer_inclusion q) x}) {t} = m`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(GEN_REWRITE_RULE I [DVR] (ASSUME `DVR(subring_generated
                      (k:B ring) {x | integral_element
                            (padic_integer_ring q,k) ((h:((num->int->bool)
                                            #(num->int->bool)->bool)->B) o
                                  padic_integer_inclusion q) x})`)) THEN
    REWRITE_TAC[PID; principal_ideal] THEN
    ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | integral_element ((subring_generated (k:B ring) {x |
                       integral_element (padic_integer_ring q,k)
                       ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                        padic_integer_inclusion q) x}),kn) (
           (g:(B#B->bool)->C) o (ring_fractionate (subring_generated
                       (k:B ring) {x | integral_element
                             (padic_integer_ring q,k) ((h:((num->int->bool)
                                            #(num->int->bool)->bool)->B) o
                                   padic_integer_inclusion q) x})
                 {a | ring_regular (subring_generated (k:B ring)
                        {x | integral_element (padic_integer_ring q,k)
                         ((h:((num->int->bool)#(num->int->bool)->bool)->B)
                          o padic_integer_inclusion q) x}) a})) x} =
    {x | integral_element (padic_integer_ring q,kn)
          (((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
           padic_integer_inclusion q) x}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:B ring,kn:C ring) j` ASSUME_TAC THENL
   [UNDISCH_TAC `finite_extension(k:B ring,kn:C ring) j` THEN
    SIMP_TAC[finite_extension; field_extension;
             RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring q,padic_number_field q)
     (padic_integer_inclusion q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(padic_number_field q,k:B ring)
    (h:((num->int->bool)#(num->int->bool)->bool)->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `finite_extension(padic_number_field q,k:B ring)
    (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
    SIMP_TAC[finite_extension; field_extension;
             RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated (k:B ring) {x | integral_element
                 (padic_integer_ring q,k) (
                       (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                       padic_integer_inclusion q) x}) =
     {x | integral_element (padic_integer_ring q,k)
                              ((h:((num->int->bool)#(num->int->bool)->bool)
                                  ->B) o padic_integer_inclusion q) x} /\
    ring_carrier(subring_generated (kn:C ring) {x | integral_element
                  (padic_integer_ring q,kn) (((j:B->C) o (h:((
                                          num->int->bool)#(num->int->bool)
                                            ->bool)->B)) o
                        padic_integer_inclusion q) x}) =
      {x | integral_element (padic_integer_ring q,kn)
                              (((j:B->C) o (h:((num->int->bool)#(
                                          num->int->bool)->bool)->B)) o
                               padic_integer_inclusion q) x}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_number_field q` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `k:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ideal_generated (subring_generated (kn:C ring) {x |
                integral_element (padic_integer_ring q,kn) (((j:B->C) o
                            (h:((num->int->bool)#(num->int->bool)->bool)
                               ->B)) o padic_integer_inclusion q) x})
    {(j:B->C) t} = M2` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                           (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                 padic_integer_inclusion q) x})`;
                `(subring_generated (kn:C ring) {x | integral_element
                        (padic_integer_ring q,kn) (((j:B->C) o (
                                          h:((num->int->bool)#(
                                          num->int->bool)->bool)->B)) o
                              padic_integer_inclusion q) x})`; `j:B->C`;
                `{t:B}`]
      IDEAL_GENERATED_IMAGE_IDEAL_GENERATED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SING_SUBSET] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[]];
      ASM_REWRITE_TAC[IMAGE_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                         (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                               padic_integer_inclusion q) x})`; `kn:C
               ring`; `g:(B#B->bool)->C`; `m:B->bool`; `t:B`;
                 `{x | integral_element ((subring_generated (k:B ring)
                               {x | integral_element
                                (padic_integer_ring q,k) ((h:((
                                          num->int->bool)#(num->int->bool)
                                            ->bool)->B) o
                                      padic_integer_inclusion q) x}),kn)
                   ((g:(B#B->bool)->C) o (ring_fractionate (
                                subring_generated (k:B ring) {x |
                                      integral_element
                                      (padic_integer_ring q,k) (
                                          (h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                          padic_integer_inclusion q) x})
                          {a | ring_regular (subring_generated (k:B ring)
                                 {x | integral_element
                                  (padic_integer_ring q,k) ((h:(
                                          (num->int->bool)#(num->int->bool)
                                            ->bool)->B) o
                                        padic_integer_inclusion q) x}) a}))
                   x}`;
                 `subring_generated kn
                   {x | integral_element ((subring_generated (k:B ring)
                                {x | integral_element
                                 (padic_integer_ring q,k) ((h:(
                                          (num->int->bool)#(num->int->bool)
                                            ->bool)->B) o
                                       padic_integer_inclusion q) x}),kn)
                    ((g:(B#B->bool)->C) o (ring_fractionate (
                                 subring_generated (k:B ring) {x |
                                       integral_element
                                       (padic_integer_ring q,k)
                                       ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                        padic_integer_inclusion q) x})
                           {a | ring_regular (subring_generated (k:B ring)
                                  {x | integral_element
                                   (padic_integer_ring q,k) ((h:(
                                          (num->int->bool)#(num->int->bool)
                                            ->bool)->B) o
                                         padic_integer_inclusion q) x}) a}))
                    x}`;
                 `M2:C->bool`] COMPLETE_DVR_UNRAMIFIED_INERTIA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(t:B) IN ring_carrier(subring_generated (k:B ring)
             {x | integral_element (padic_integer_ring q,k) (
                    (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                    padic_integer_inclusion q) x})`)]) o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `g:(B#B->bool)->C`))
          (concl th) &&
        can (find_term ((=) `j:B->C`)) (concl th) &&
          is_imp(snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                         (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                               padic_integer_inclusion q) x})`; `kn:C
               ring`; `g:(B#B->bool)->C`; `m:B->bool`;
                 `s:C->C`; `M2:C->bool`]
    GROUP_TATE_COHOMOLOGY_INTEGRAL_UNITS_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GROUP_ZPOW_SUBGROUP_GENERATED] THEN
  ABBREV_TAC
   `ius = {v | ring_unit kn v /\
               integral_element (padic_integer_ring q,kn)
                (((j:B->C) o
                  (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
                 padic_integer_inclusion q) v /\
               integral_element (padic_integer_ring q,kn)
                ((j o h) o padic_integer_inclusion q) (ring_inv kn v)}` THEN
  MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                         (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                               padic_integer_inclusion q) x})`; `kn:C
               ring`; `g:(B#B->bool)->C`]
    GROUP_SUBMODULE_INTEGRAL_UNITS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[finite_extension]; ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,kn:C ring) j`;
                 `(unit_group kn,\n x. group_zpow (unit_group kn) x n):
                  C group#(int->C->C)`;
                 `\f x. (f:C->C) x`; `ius:C->bool`]
    GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; FST; SND] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,kn:C ring) j`;
                 `(subgroup_generated (unit_group kn) ius,
                   \n x. group_zpow (unit_group kn) x n):C group#(int->C->C)`;
                 `\f x. (f:C->C) x`] TRIVIAL_GROUP_TATE_COHOMOLOGY_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SUBSET; FST] THEN DISCH_THEN(MP_TAC o SPEC `(j:B->C) u`) THEN
  SUBGOAL_THEN `(ius:C->bool) subgroup_of unit_group kn` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP o check
          (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "group_submodule"
      with Failure _ -> false)) THEN
    REWRITE_TAC[FST];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) u IN ius` ASSUME_TAC THENL
   [EXPAND_TAC "ius" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `k:B ring` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:B ring`; `kn:C ring`; `j:B->C`]
             RING_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `ring_unit (k:B ring) u`))]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[group_invariants; IN_ELIM_THM; FST] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_image; IN_IMAGE] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:C` THEN
  SUBGOAL_THEN `ring_unit (kn:C ring) w` ASSUME_TAC THENL
   [UNDISCH_TAC `(w:C) IN ius` THEN EXPAND_TAC "ius" THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_unit (kn:C ring) w` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_0 kn:C = ring_0 l` (SUBST1_TAC o SYM) THENL
     [EXPAND_TAC "kn" THEN REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
    REWRITE_TAC[RING_UNIT_0] THEN
    MATCH_MP_TAC FIELD_IMP_NONTRIVIAL_RING THEN EXPAND_TAC "kn" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_module_norm; FST] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUBGROUP_GENERATED THEN
  ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `f:C->C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_submodule] o check
            (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "group_submodule"
      with Failure _ -> false)) THEN
    DISCH_THEN(MP_TAC o SPECL [`f:C->C`; `w:C`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[]]);;

let PADIC_ROOTS_OF_UNITY_COMPOSITUM_NORMS = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) e n.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\
        e IN finite_galois_subfields(k,c) j /\ ~(q divides n) /\
        ~(n = 0) /\
        extension_degree(k,(subfield_generated c (IMAGE j (ring_carrier k)
                            UNION {x | x IN ring_carrier c /\ ring_pow c x
                                  n = ring_1 c}))) j divides
        extension_degree(k,subfield_generated c e) j
        ==> !m. m IN group_invariants (galois_group(k,c) j)
          (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)
                ==> ?y. y IN ring_carrier(subfield_generated c (e UNION
                              {x | x IN ring_carrier c /\ ring_pow c x n =
                               ring_1 c})) /\ ~(y = ring_0 c) /\
                        group_module_norm
                          (galois_group(subfield_generated c e,(
                                       subfield_generated c (e UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c}))) I)
                          (unit_group(subfield_generated c (e UNION
                                       {x | x IN ring_carrier c /\
                                        ring_pow c x n = ring_1 c})),
                           \i x. group_zpow (unit_group(subfield_generated
                                         c (e UNION {x | x IN ring_carrier
                                          c /\ ring_pow c x n = ring_1 c})))
                             x i)
                          (\f x. f x) y = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:C` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
      `(e:C->bool) IN finite_galois_subfields(k:B ring,c:C ring) j`)) THEN
  SUBGOAL_THEN
   `field_extension(k:B ring,c:C ring) j /\ field(c:C ring) /\
    field(subfield_generated (c:C ring) (e:C->bool)) /\
      ring_carrier(subfield_generated (c:C ring) (e:C->bool)) = e /\
      field_extension((subfield_generated (c:C ring) (e:C->bool)),c) I /\
    ring_homomorphism(k:B ring,(subfield_generated (c:C ring) (e:C->bool))) j /\
    finite_extension(padic_number_field
            q,(subfield_generated (c:C ring) (e:C->bool)))
      ((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) /\
    algebraic_extension((subfield_generated (c:C ring) (e:C->bool)),c) I`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension];
      SIMP_TAC[field_extension];
      STRIP_TAC THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
              CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                   FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `finite_extension(k:B
              ring,(subfield_generated (c:C ring) (e:C->bool))) j` THEN
        SIMP_TAC[finite_extension; field_extension;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN
        EXISTS_TAC `k:B ring` THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`j:B->C`; `I:C->C`; `k:B ring`;
                     `(subfield_generated (c:C ring) (e:C->bool))`; `c:C
                     ring`]
          ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
          UNDISCH_TAC `finite_extension(k:B
                  ring,(subfield_generated (c:C ring) (e:C->bool))) j`
            THEN
          SIMP_TAC[finite_extension];
          ASM_REWRITE_TAC[I_O_ID] THEN SIMP_TAC[]]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`]
    GROUP_INVARIANTS_GALOIS_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    UNDISCH_TAC `(m:C) IN group_invariants
      (galois_group(k:B ring,c:C ring) (j:B->C))
      (unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)
      (\f x. (f:C->C) x)` THEN
    REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B`
          (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `e:C->bool`; `n:num`]
                   PADIC_ROOTS_OF_UNITY_COMPOSITUM_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:B->bool` (X_CHOOSE_THEN `M2:C->bool`
    (X_CHOOSE_THEN `ee:num` (X_CHOOSE_THEN `ff:num` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->B`]
    PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `(subfield_generated (c:C ring) (e:C->bool))`;
               `(j:B->C) o
               (h:((num->int->bool)#(num->int->bool)->bool)->B)`]
    PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring q,padic_number_field q)
     (padic_integer_inclusion q) /\
    ring_homomorphism(padic_number_field q,k:B ring)
      (h:((num->int->bool)#(num->int->bool)->bool)->B) /\
    ring_monomorphism(k:B ring,(subfield_generated (c:C ring) (e:C->bool))) j`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                  RING_MONOMORPHISM_FRACTIONATE];
      UNDISCH_TAC `finite_extension(padic_number_field q,k:B ring)
        (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
      SIMP_TAC[finite_extension; field_extension;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      UNDISCH_TAC `finite_extension(k:B
              ring,(subfield_generated (c:C ring) (e:C->bool))) j` THEN
      SIMP_TAC[finite_extension; field_extension]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated (k:B ring) {x | integral_element
                 (padic_integer_ring q,k) (
                       (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                       padic_integer_inclusion q) x}) =
     {x | integral_element (padic_integer_ring q,k)
                              ((h:((num->int->bool)#(num->int->bool)->bool)
                                  ->B) o padic_integer_inclusion q) x} /\
    ring_carrier(subring_generated
            (subfield_generated (c:C ring) (e:C->bool)) {x |
                  integral_element
                  (padic_integer_ring q,subfield_generated c e)
                  (((j:B->C) o
                    (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
                   padic_integer_inclusion q) x}) = ({x | integral_element
                  (padic_integer_ring q,subfield_generated (c:C ring)
                   (e:C->bool)) (((j:B->C) o (h:((num->int->bool)#(
                                          num->int->bool)->bool)->B)) o
                        padic_integer_inclusion q) x})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_number_field q` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `k:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism((subring_generated (k:B ring)
                {x | integral_element (padic_integer_ring q,k) (
                       (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                       padic_integer_inclusion q) x}),(subring_generated
                (subfield_generated (c:C ring) (e:C->bool)) {x |
                      integral_element
                      (padic_integer_ring q,subfield_generated c e)
                      (((j:B->C) o
                        (h:((num->int->bool)#(num->int->bool)->bool)->B))
                       o padic_integer_inclusion q) x})) (j:B->C)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(M2:C->bool = {ring_0(subring_generated
                      (subfield_generated (c:C ring) (e:C->bool))
                      {x | integral_element
                       (padic_integer_ring q,subfield_generated c e)
                       (((j:B->C) o
                         (h:((num->int->bool)#(num->int->bool)->bool)->B))
                        o padic_integer_inclusion q) x})})` ASSUME_TAC
    THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `maximal_ideal (subring_generated
            (subfield_generated (c:C ring) (e:C->bool)) {x |
                  integral_element
                  (padic_integer_ring q,subfield_generated c e)
                  (((j:B->C) o
                    (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
                   padic_integer_inclusion q) x}) M2` THEN
      ASM_REWRITE_TAC[MAXIMAL_IDEAL_0] THEN
    ASM_SMT_TAC[DVR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                         (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                               padic_integer_inclusion q) x})`;
               `(subring_generated
                 (subfield_generated (c:C ring) (e:C->bool)) {x |
                       integral_element
                       (padic_integer_ring q,subfield_generated c e)
                       (((j:B->C) o
                         (h:((num->int->bool)#(num->int->bool)->bool)->B))
                        o padic_integer_inclusion q) x})`; `j:B->C`;
               `M1:B->bool`; `M2:C->bool`; `ee:num`]
    RAMIFICATION_INDEX_FROM_IDEAL_POW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 LE_1; ARITH_RULE `0 < e ==> ~(e = 0)`];
    STRIP_TAC] THEN
  SUBGOAL_THEN `~(M1:B->bool = {ring_0(subring_generated (k:B ring)
                      {x | integral_element (padic_integer_ring q,k)
                       ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                        padic_integer_inclusion q) x})})` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `maximal_ideal (subring_generated (k:B ring) {x |
                  integral_element (padic_integer_ring q,k) (
                        (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                        padic_integer_inclusion q) x}) M1` THEN
      ASM_REWRITE_TAC[MAXIMAL_IDEAL_0] THEN
    ASM_SMT_TAC[DVR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                         (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                               padic_integer_inclusion q) x})`;
               `(subring_generated
                 (subfield_generated (c:C ring) (e:C->bool)) {x |
                       integral_element
                       (padic_integer_ring q,subfield_generated c e)
                       (((j:B->C) o
                         (h:((num->int->bool)#(num->int->bool)->bool)->B))
                        o padic_integer_inclusion q) x})`; `k:B ring`;
               `(subfield_generated (c:C ring) (e:C->bool))`; `j:B->C`;
               `I:B->B`; `I:C->C`;
                 `j:B->C`; `M2:C->bool`; `x:B`]
    DEDEKIND_VALUATION_RAMIFICATION_INDEX) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL; I_THM] THEN
    REWRITE_TAC[I_DEF; RING_MONOMORPHISM_INCLUSION];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `({x | integral_element (padic_integer_ring
                      q,subfield_generated (c:C ring) (e:C->bool))
                (((j:B->C) o
                  (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
                 padic_integer_inclusion q) x}) subring_of
    (subfield_generated (c:C ring) (e:C->bool))` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_number_field q` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `k:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(subfield_generated (c:C ring) (e:C->bool))`;
               `(subfield_generated (c:C ring) (e:C->bool))`; `I:C->C`;
               `({x | integral_element (padic_integer_ring
                        q,subfield_generated (c:C ring) (e:C->bool))
                  (((j:B->C) o
                    (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
                   padic_integer_inclusion q) x})`; `M2:C->bool`]
    GALOIS_DVR_VALUATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x':C) IN
      ring_carrier(subfield_generated (c:C ring) (e:C->bool))`
      (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `vl = dedekind_valuation ((subring_generated
                (subfield_generated (c:C ring) (e:C->bool)) {x |
                      integral_element
                      (padic_integer_ring q,subfield_generated c e)
                      (((j:B->C) o
                        (h:((num->int->bool)#(num->int->bool)->bool)->B))
                       o padic_integer_inclusion q) x}),(
                subfield_generated (c:C ring) (e:C->bool))) I M2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vmul") (CONJUNCTS_THEN2
    (LABEL_TAC "v0") (CONJUNCTS_THEN2 (X_CHOOSE_THEN `p:C` STRIP_ASSUME_TAC)
    (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (unit_group(subfield_generated (c:C ring) (e:C->bool)),integer_group)
     (vl:C->int)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; INTEGER_GROUP; SUBSET;
                IN_UNIV; IN_ELIM_THM; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN USE_THEN "vmul" MATCH_MP_TAC THEN
    ASM_SMT_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC `d = extension_degree((subfield_generated (c:C ring)
                (e:C->bool)),(subfield_generated (c:C ring) ((e:C->bool)
                      UNION {x | x IN ring_carrier c /\ ring_pow c x n =
                            ring_1 c}))) I` THEN
  UNDISCH_TAC `(d:num) divides ee` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `(p:C) IN
     group_carrier(unit_group(subfield_generated (c:C ring) (e:C->bool)))
     /\
    (j:B->C) x IN group_carrier(
            unit_group(subfield_generated (c:C ring) (e:C->bool)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN
    REWRITE_TAC[SUBFIELD_GENERATED] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET; SUBFIELD_GENERATED];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `ring_monomorphism(k:B
            ring,(subfield_generated (c:C ring) (e:C->bool))) j` THEN
    REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    DISCH_TAC THEN UNDISCH_TAC `~(x = ring_0(k:B ring))` THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_0] THEN
    MP_TAC(ISPECL [`k:B ring`;
                 `(subfield_generated (c:C ring) (e:C->bool))`; `j:B->C`]
           RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `vk = dedekind_valuation ((subring_generated (k:B ring)
                {x | integral_element (padic_integer_ring q,k) (
                       (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                       padic_integer_inclusion q) x}),k) I M1 (x:B)` THEN
  ABBREV_TAC `z = group_zpow
    (unit_group(subfield_generated (c:C ring) (e:C->bool))) (p:C)
    (&t * vk)` THEN
  ABBREV_TAC `w0 = group_div
    (unit_group(subfield_generated (c:C ring) (e:C->bool))) ((j:B->C) x)
                     (group_pow (unit_group(subfield_generated (c:C ring)
                                  (e:C->bool))) (z:C) d)` THEN
  SUBGOAL_THEN
   `(z:C) IN
     group_carrier(unit_group(subfield_generated (c:C ring) (e:C->bool)))
     /\
    (w0:C) IN
      group_carrier(unit_group(subfield_generated (c:C ring) (e:C->bool)))
      /\ (vl:C->int) w0 = &0`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "z" THEN ASM_SIMP_TAC[GROUP_ZPOW];
      DISCH_TAC THEN EXPAND_TAC "w0" THEN ASM_SIMP_TAC[GROUP_DIV; GROUP_POW];
      STRIP_TAC THEN EXPAND_TAC "w0" THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th;
                     MATCH_MP GROUP_HOMOMORPHISM_POW th; GROUP_POW]) THEN
      EXPAND_TAC "z" THEN
      FIRST_ASSUM(fun th ->
              ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW th]) THEN
      ASM_REWRITE_TAC[GROUP_ZPOW_INTEGER_GROUP; GROUP_POW_INTEGER_GROUP;
                      group_div; INTEGER_GROUP; GSYM INT_OF_NUM_MUL] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w0:C) IN
    ring_carrier(subfield_generated (c:C ring) (e:C->bool)) /\
    ~(w0 = ring_0(subfield_generated (c:C ring) (e:C->bool)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(w0:C) IN
    group_carrier(unit_group(subfield_generated (c:C ring) (e:C->bool)))`
    THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT];
    ALL_TAC] THEN
  USE_THEN "v0" (MP_TAC o SPEC `w0:C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `(subfield_generated (c:C ring) (e:C->bool))`;
               `c:C ring`; `(j:B->C) o
               (h:((num->int->bool)#(num->int->bool)->bool)->B)`;
               `I:C->C`;
                 `n:num`; `w0:C`] PADIC_ROOTS_OF_UNITY_UNITS_NORMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(w0:C) IN ({x | integral_element (padic_integer_ring
                        q,subfield_generated (c:C ring) (e:C->bool))
                  (((j:B->C) o
                    (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
                   padic_integer_inclusion q) x})` THEN UNDISCH_TAC
      `ring_inv (subfield_generated (c:C ring) (e:C->bool)) (w0:C) IN
      ({x | integral_element
        (padic_integer_ring q,subfield_generated (c:C ring) (e:C->bool))
        (((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
         padic_integer_inclusion q) x})` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ASM_REWRITE_TAC[IMAGE_I; I_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:C` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `fl = (subfield_generated (c:C ring) ((e:C->bool) UNION
                {x | x IN ring_carrier c /\ ring_pow c x n = ring_1 c}))`
    THEN
  SUBGOAL_THEN `ring_char(subfield_generated (c:C ring) (e:C->bool)) = 0`
    ASSUME_TAC THENL
   [REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED] THEN
    TRANS_TAC EQ_TRANS `ring_char(k:B ring)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `j:B->C` THEN
      ASM_SMT_TAC[field_extension];
      MP_TAC(SPEC `q:num` PADIC_NUMBER_FIELD_CHAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
      UNDISCH_TAC `finite_extension(padic_number_field q,k:B ring)
        (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
      SIMP_TAC[finite_extension; field_extension]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `(subfield_generated (c:C ring) (e:C->bool))`;
               `c:C ring`; `n:num`]
      ROOTS_OF_UNITY_FINITE_GALOIS_SUBFIELDS) THEN
  ASM_REWRITE_TAC[IMAGE_I; IN_FINITE_GALOIS_SUBFIELDS;
                  SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(fl:C ring) /\
    ring_carrier fl SUBSET ring_carrier c /\
    ring_mul fl = ring_mul c /\ ring_0 fl:C = ring_0 c /\
    ring_pow fl = ring_pow (c:C ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "fl" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; CONJUNCT2 SUBFIELD_GENERATED;
                 RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
                 RING_POW_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(group_carrier(galois_group(
                      (subfield_generated (c:C ring) (e:C->bool)),fl) I))
    = d` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:C->C`;
                `(subfield_generated (c:C ring) (e:C->bool))`; `fl:C ring`]
          GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:C) IN
    ring_carrier(subfield_generated (c:C ring) (e:C->bool)) /\
    ~(z = ring_0 c)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(z:C) IN group_carrier(
            unit_group(subfield_generated (c:C ring) (e:C->bool)))` THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN
      REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN SIMP_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN `(z:C) IN e /\ (z:C) IN ring_carrier fl` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [UNDISCH_TAC `(z:C) IN
      ring_carrier(subfield_generated (c:C ring) (e:C->bool))` THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `e SUBSET ring_carrier (fl:C ring)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:C) IN group_carrier(unit_group fl) /\
    (w:C) IN group_carrier(unit_group fl) /\
    (z:C) IN group_invariants
      (galois_group((subfield_generated (c:C ring) (e:C->bool)),fl) I)
               (unit_group fl,\i x. group_zpow (unit_group fl) x i)
               (\f x. f x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[group_invariants; IN_ELIM_THM; FST] THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN
    REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN ASM_SIMP_TAC[] THEN
    GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(
                     (subfield_generated (c:C ring) (e:C->bool)),fl) I`;
                 `(unit_group fl,\i x. group_zpow (unit_group fl) x i):
                  C group#(int->C->C)`; `\f x. (f:C->C) x`; `z:C`]
    GROUP_MODULE_NORM_INVARIANT) THEN
  ASM_REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; FST] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(
                     (subfield_generated (c:C ring) (e:C->bool)),fl) I`;
                 `(unit_group fl,\i x. group_zpow (unit_group fl) x i):
                  C group#(int->C->C)`; `\f x. (f:C->C) x`]
    GROUP_MODULE_NORM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    CONJUNCT1) THEN
  REWRITE_TAC[FST] THEN DISCH_TAC THEN
  EXISTS_TAC `group_mul (unit_group fl) (w:C) z` THEN
  SUBGOAL_THEN `group_mul (unit_group fl) (w:C) z IN
    group_carrier(unit_group fl)`
  MP_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [CONJUNCT1 UNIT_GROUP] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
      "group_homomorphism" && can (find_term (fun t -> try fst(dest_const t) =
      "group_module_norm" with Failure _ -> false)) (concl th)
      with Failure _ -> false)) THEN
  DISCH_THEN(MP_TAC o SPECL [`w:C`; `z:C`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `e SUBSET ring_carrier (c:C ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) x IN e` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (j:B->C) (ring_carrier k) SUBSET e` THEN
    UNDISCH_TAC `(x:B) IN ring_carrier k` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:C) IN ring_carrier c /\ (j:B->C) x IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ring_carrier fl SUBSET ring_carrier (c:C ring)` THEN
      UNDISCH_TAC `(z:C) IN ring_carrier fl` THEN SET_TAC[];
      UNDISCH_TAC `e SUBSET ring_carrier (c:C ring)` THEN
      UNDISCH_TAC `(j:B->C) x IN e` THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c (z:C) d IN
     ring_carrier(subfield_generated (c:C ring) (e:C->bool)) /\
     ~(ring_pow c (z:C) d = ring_0 c) /\
    ring_unit c (ring_pow c (z:C) d)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV)
        [GSYM(ISPECL [`c:C ring`; `e:C->bool`] RING_POW_SUBFIELD_GENERATED)]
          THEN
      MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:C ring`; `z:C`; `d:num`] FIELD_POW_EQ_0) THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_SIMP_TAC[FIELD_UNIT; RING_POW]];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `w0:C` &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_div"
     with Failure _ -> false))) THEN
  REWRITE_TAC[group_div; UNIT_GROUP; UNIT_GROUP_POW] THEN
  REWRITE_TAC[ASSUME `ring_mul fl = ring_mul (c:C ring)`;
              ASSUME `ring_pow fl = ring_pow (c:C ring)`;
              CONJUNCT2 SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED] THEN
  SIMP_TAC[RING_INV_SUBFIELD_GENERATED; ASSUME
          `field(subfield_generated (c:C ring) (e:C->bool))`;
           ASSUME `ring_pow c (z:C) d IN
             ring_carrier(subfield_generated (c:C ring) (e:C->bool))`;
           ASSUME `~(ring_pow c (z:C) d = ring_0 c)`] THEN
  SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_POW; RING_MUL_LINV;
           RING_MUL_RID; ASSUME `(j:B->C) x IN ring_carrier c`;
           ASSUME `ring_unit c (ring_pow c (z:C) d)`;
           ASSUME `(z:C) IN ring_carrier c`]);;

let PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C).
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j
        ==> !y. y IN group_carrier(FST(group_continuous_cohomology
                       (galois_group(k,c) j) (krull_topology(k,c) j)
                         (unit_group c,\n x. group_zpow (unit_group c) x n)
                         (\f x. f x) 2))
                ==> ?N. 0 < N /\
                        y IN IMAGE (group_continuous_inflation
                                (galois_group(k,c) j)
                                (krull_topology(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)) (unit_group
                                      c,\n x. group_zpow (unit_group c) x
                                      n) (\f x. f x) 2) (group_carrier(
                                      FST(group_cohomology (quotient_group
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                          subgroup_generated
                                          (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                            , \n x. group_zpow
                                          (unit_group c) x n) (
                                          group_quotient_action
                                          (\f x. f x)) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`]
    PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED_FROM_NORMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`e:C->bool`; `n:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `e:C->bool`; `n:num`]
    PADIC_ROOTS_OF_UNITY_COMPOSITUM_NORMS) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The p-torsion of the Brauer group. Take N0 with [L_N0:k] = p              *)
(* (PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE_EXISTS of                          *)
(* FLT/localfield_cyclo.ml). A class x with x^p = 1 lies in some B_N1, and   *)
(* B_N0 and B_N1 lie in the finite cyclic B_N2 for N2 = N0 N1, so x is in    *)
(* B_N0; conversely B_N0 has order p                                         *)
(* (PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_TORSION). By                        *)
(* GROUP_CONTINUOUS_COHOMOLOGY_2_GALOIS_KUMMER_ALGEBRAICALLY_CLOSED of       *)
(* FLT/kummer.ml, H^2_cont(G_K,mu_p) is isomorphic to that p-torsion         *)
(* (PADIC_KUMMER_ROOTS_COHOMOLOGY_2).                                        *)
(* ------------------------------------------------------------------------- *)

let PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_TORSION = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\ prime p
        ==> {x | x IN group_carrier(FST(group_continuous_cohomology
                         (galois_group(k,c) j) (krull_topology(k,c) j)
                         (unit_group c,\n x. group_zpow (unit_group c) x n)
                         (\f x. f x) 2)) /\ group_pow (FST(
                         group_continuous_cohomology (galois_group(k,c) j)
                         (krull_topology(k,c) j) (unit_group c,\n x.
                               group_zpow (unit_group c) x n) (\f x. f x)
                         2)) x p = group_id(FST(
                         group_continuous_cohomology (galois_group(k,c) j)
                         (krull_topology(k,c) j) (unit_group c,\n x.
                               group_zpow (unit_group c) x n) (\f x. f x)
                         2))}
            HAS_SIZE p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?M. maximal_ideal
         (subring_generated k
           {x | integral_element (padic_integer_ring q,k:B ring)
                 ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                  padic_integer_inclusion q) x}) M`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`q:num`; `k:B ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->B`]
      PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `M:B->bool`; `p:num`]
    PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE_EXISTS) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; LE_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `N0:num`] PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `bn = IMAGE (group_continuous_inflation
          (galois_group(k:B ring,c:C ring) (j:B->C))
          (krull_topology(k:B ring,c:C ring) (j:B->C)) (group_carrier(
                      galois_group((subfield_generated (c:C ring)
                                  (IMAGE (j:B->C)
                                   (ring_carrier (k:B ring)) UNION
                                   {x | x IN ring_carrier c /\ ring_pow c
                                    x (q EXP N0 - 1) = ring_1 c})),c) I))
          (unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)
          (\f x. (f:C->C) x) 2) (group_carrier(FST(group_cohomology
                      (quotient_group
                       (galois_group(k:B ring,c:C ring) (j:B->C))
                       (group_carrier(galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N0 - 1) =
                                          ring_1 c})),c) I))) (
                            subgroup_generated (unit_group c) (
                                  group_invariants (subgroup_generated
                                        (galois_group(k:B ring,c:C ring)
                                         (j:B->C)) (group_carrier(
                                          galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N0 - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                        (c:C ring),\n x. group_zpow
                                        (unit_group c) x n)
                                  (\f x. (f:C->C) x)), \n x. group_zpow
                            (unit_group c) x n)
                      (group_quotient_action (\f x. (f:C->C) x)) 2)))`
    THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(FST(group_continuous_cohomology
                 (galois_group(k:B ring,c:C ring) (j:B->C))
                 (krull_topology(k:B ring,c:C ring) (j:B->C)) (unit_group
                       (c:C ring),\n x. group_zpow (unit_group c) x n)
                 (\f x. (f:C->C) x) 2)) /\ group_pow (FST(
                 group_continuous_cohomology
                 (galois_group(k:B ring,c:C ring) (j:B->C))
                 (krull_topology(k:B ring,c:C ring) (j:B->C)) (unit_group
                       (c:C ring),\n x. group_zpow (unit_group c) x n)
                 (\f x. (f:C->C) x) 2)) x p = group_id(FST(
                 group_continuous_cohomology
                 (galois_group(k:B ring,c:C ring) (j:B->C))
                 (krull_topology(k:B ring,c:C ring) (j:B->C)) (unit_group
                       (c:C ring),\n x. group_zpow (unit_group c) x n)
                 (\f x. (f:C->C) x) 2))} = bn`
  SUBST1_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[HAS_SIZE]] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`(FST(group_continuous_cohomology
                         (galois_group(k:B ring,c:C ring) (j:B->C))
                         (krull_topology(k:B ring,c:C ring) (j:B->C))
                         (unit_group (c:C ring),\n x. group_zpow
                          (unit_group c) x n) (\f x. (f:C->C) x) 2))`;
                 `bn:(((num->C->C)->C)->bool)->bool`;
                   `bn:(((num->C->C)->C)->bool)->bool`; `p:num`]
      CYCLIC_SUBGROUP_PRIME_TORSION) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SMT_TAC[]] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:((num->C->C)->C)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`]
    PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((num->C->C)->C)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?N2:num. 0 < N2 /\ (N0:num) divides N2 /\ (N1:num) divides N2`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `(N0:num) * N1` THEN
    REWRITE_TAC[NUMBER_RULE `(a:num) divides a * b /\ (b:num) divides a *
            b`] THEN
    REWRITE_TAC[LT_MULT] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `N2:num`] PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `N0:num`; `N2:num`] PADIC_ROOTS_OF_UNITY_LEVEL_NEST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `N1:num`; `N2:num`] PADIC_ROOTS_OF_UNITY_LEVEL_NEST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(FST(group_continuous_cohomology
                       (galois_group(k:B ring,c:C ring) (j:B->C))
                       (krull_topology(k:B ring,c:C ring) (j:B->C))
                       (unit_group (c:C ring),\n x. group_zpow
                        (unit_group c) x n) (\f x. (f:C->C) x) 2))`;
               `bn:(((num->C->C)->C)->bool)->bool`;
                 `IMAGE (group_continuous_inflation
                         (galois_group(k:B ring,c:C ring) (j:B->C))
                         (krull_topology(k:B ring,c:C ring) (j:B->C))
                         (group_carrier(galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N2 - 1) =
                                          ring_1 c})),c) I)) (unit_group
                               (c:C ring),\n x. group_zpow (unit_group c)
                               x n) (\f x. (f:C->C) x) 2) (group_carrier(
                               FST(group_cohomology (quotient_group
                                         (galois_group(k:B ring,c:C ring)
                                          (j:B->C)) (group_carrier(
                                          galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N2 - 1) =
                                          ring_1 c})),c) I))) (
                                         subgroup_generated (unit_group c)
                                         (group_invariants (
                                          subgroup_generated (
                                          galois_group(k:B ring,c:C ring)
                                          (j:B->C)) (group_carrier(
                                          galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N2 - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          (c:C ring),\n x. group_zpow
                                          (unit_group c) x n)
                                          (\f x. (f:C->C) x)), \n x.
                                         group_zpow (unit_group c) x n)
                                   (group_quotient_action
                                    (\f x. (f:C->C) x)) 2)))`; `p:num`]
    CYCLIC_SUBGROUP_PRIME_TORSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in
    is_comb c && is_comb(rator c) &&
    (try fst(dest_const(rator(rator c))) = "SUBSET" with Failure _ -> false) &&
    free_in `N1:num` (lhand c))) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

let PADIC_KUMMER_ROOTS_COHOMOLOGY_2 = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) p.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\ prime p
        ==> group_carrier(FST(group_continuous_cohomology
              (galois_group(k,c) j) (krull_topology(k,c) j)
              (kummer_roots
                (unit_group c,\n x. group_zpow (unit_group c) x n) p)
              (\f x. f x) 2)) HAS_SIZE p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `p:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_2_GALOIS_KUMMER_ALGEBRAICALLY_CLOSED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP HAS_SIZE_IMAGE_INJ_EQ o CONJUNCT2) ASSUME_TAC) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  CONV_TAC(LAND_CONV(RATOR_CONV(RAND_CONV ETA_CONV))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_TORSION THEN
  MAP_EVERY EXISTS_TAC
   [`q:num`; `h:((num->int->bool)#(num->int->bool)->bool)->B`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The local invariant. For a level L_N of degree d > 1 over k and a         *)
(* uniformizer t of k (maximal_ideal O_k (ideal_generated O_k {t})), j t is  *)
(* not a norm from L_N: otherwise every element u t^(v x) of k^x would be    *)
(* one (integral units are norms, PADIC_ROOTS_OF_UNITY_UNITS_NORMS), against *)
(* |Tate H^0| = d > 1 (GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP,            *)
(* TRIVIAL_GROUP_TATE_COHOMOLOGY_0)                                          *)
(* (PADIC_ROOTS_OF_UNITY_UNIFORMIZER_NOT_NORM). Hence for s generating       *)
(* G_K/U_LN the carry cocycle of j t is not a coboundary                     *)
(* (PADIC_ROOTS_OF_UNITY_LEVEL_CARRY_NONTRIVIAL;                             *)
(* GROUP_CARRY_COCYCLE_COBOUNDARY_EQ and GALOIS_GROUP_LEVEL_QUOTIENT_NORM),  *)
(* and its class lies in the H^2 of the level with a nonzero inflation to Br *)
(* (PADIC_ROOTS_OF_UNITY_LEVEL_CARRY_BRAUER). When [L_N:k] = p is prime,     *)
(* that inflation is p-torsion, the Kummer image of a unique nonzero c0 in   *)
(* H^2_cont(G_K,mu_p), and c0 generates this group of order p. The inverse   *)
(* of a |-> c0^a from Z/p is the invariant: the unique homomorphism to Z/p   *)
(* sending c0 to 1, and an isomorphism (PADIC_LOCAL_INVARIANT). For a cyclic *)
(* Galois extension l/k with k finite over Q_q, the Tate group               *)
(* H^0(Gal(l/k),l^x) has [l:k] elements                                      *)
(* (PADIC_GALOIS_TATE_COHOMOLOGY_0_CYCLIC, from                              *)
(* GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP of FLT/localfield_unitcoh.ml),  *)
(* so if [l:k] > 1 some w in k^x is not a norm from l^x                      *)
(* (PADIC_GALOIS_NOT_NORM_EXISTS). In general, for a finite Galois level e   *)
(* of c/k with Gal(c/k)/Gal(c/e) cyclic, generated by s, and w in k^x not a  *)
(* norm from e, the carry cocycle of (s, j w) is not a coboundary            *)
(* (GALOIS_GROUP_LEVEL_CARRY_NONTRIVIAL, by                                  *)
(* GROUP_CARRY_COCYCLE_COBOUNDARY_EQ), so when k is finite over Q_q and      *)
(* [e:k] > 1 some w in k^x has an inflated carry cochain that is not a       *)
(* continuous coboundary of G_k on c^x (PADIC_GALOIS_LEVEL_CARRY_INFLATION,  *)
(* by GALOIS_GROUP_LEVEL_INFLATION_RESTRICTION_2). If alpha^[e:k] = a and    *)
(* i(g) is the index of the coset of g as a power of s, the coboundary of g  *)
(* |-> alpha^i(g) is (t0 alpha/alpha)^i(t1) times the inflated carry cochain *)
(* of (s,a) (GALOIS_GROUP_LEVEL_CARRY_KUMMER_COBOUNDARY, through the field   *)
(* identity FIELD_CARRY_POW_IDENTITY).                                       *)
(* ------------------------------------------------------------------------- *)

let PADIC_ROOTS_OF_UNITY_UNIFORMIZER_NOT_NORM = prove
 (`!q (k:B ring) (l:C ring) h (j:B->C) n t.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,l) j /\ algebraically_closed_field l /\
        ~(q divides n) /\ ~(extension_degree(k,(subfield_generated l
                            (IMAGE j (ring_carrier k) UNION {x | x IN
                                   ring_carrier l /\ ring_pow l x n =
                                   ring_1 l}))) j = 1) /\
        t IN ring_carrier(subring_generated k {x | integral_element
                      (padic_integer_ring q,k)
                      (h o padic_integer_inclusion q) x}) /\ maximal_ideal
          (subring_generated k {x | integral_element
                 (padic_integer_ring q,k) (h o padic_integer_inclusion q)
                 x}) (ideal_generated (subring_generated k {x |
                            integral_element (padic_integer_ring q,k)
                            (h o padic_integer_inclusion q) x}) {t})
        ==> !w. w IN ring_carrier(subfield_generated l (IMAGE j
                      (ring_carrier k) UNION {x | x IN ring_carrier l /\
                            ring_pow l x n = ring_1 l})) /\
          ~(w = ring_0 l)
                ==> ~(group_module_norm (galois_group(k,(
                                        subfield_generated l (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier l /\
                                          ring_pow l x n = ring_1 l}))) j)
                        (unit_group(subfield_generated l (IMAGE j
                                     (ring_carrier k) UNION {x | x IN
                                          ring_carrier l /\ ring_pow l x n
                                          = ring_1 l})),\i x. group_zpow
                         (unit_group(subfield_generated l (IMAGE j
                                      (ring_carrier k) UNION {x | x IN
                                          ring_carrier l /\ ring_pow l x n
                                          = ring_1 l}))) x i)
                        (\f x. f x) w = j t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(k:B ring,l:C ring) j /\ field(l:C ring) /\
    ring_char(k:B ring) = 0 /\ ~(n = 0) /\ (t:B) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension];
      ASM_SMT_TAC[algebraic_extension; field_extension];
      MP_TAC(SPEC `q:num` PADIC_NUMBER_FIELD_CHAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
      UNDISCH_TAC `finite_extension(padic_number_field q,k:B ring)
        (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
      SIMP_TAC[finite_extension; field_extension];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(q divides 0)` THEN REWRITE_TAC[DIVIDES_0];
      UNDISCH_TAC `(t:B) IN ring_carrier(subring_generated (k:B ring)
              {x | integral_element (padic_integer_ring q,k) (
                     (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                     padic_integer_inclusion q) x})` THEN
      MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `n:num`]
    ROOTS_OF_UNITY_FINITE_GALOIS_SUBFIELDS) THEN
  ASM_REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS;
                  SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN
  ABBREV_TAC `kn = (subfield_generated (l:C ring) (IMAGE (j:B->C)
                (ring_carrier (k:B ring)) UNION
                {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l}))`
    THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `kn:C ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `(subring_generated (k:B ring) {x | integral_element
                         (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                               padic_integer_inclusion q) x})`]
                   PADIC_FINITE_GALOIS_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B->bool` (X_CHOOSE_THEN `g:(B#B->bool)->C`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `l:C ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `m:B->bool`; `n:num`]
                   PADIC_ROOTS_OF_UNITY_FROBENIUS_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:C->C` (X_CHOOSE_THEN `a:num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `l:C ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `n:num`] PADIC_ROOTS_OF_UNITY_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:B->bool` (X_CHOOSE_THEN `M2:C->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `M1:B->bool = m` SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                           (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                 padic_integer_inclusion q) x})`;
                `m:B->bool`] LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                           (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                 padic_integer_inclusion q) x})`;
                 `M1:B->bool`] LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    SUBGOAL_THEN `local_ring(subring_generated (k:B ring) {x |
                  integral_element (padic_integer_ring q,k) (
                        (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                        padic_integer_inclusion q) x})`
      (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[DVR]; ASM_REWRITE_TAC[]] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ideal_generated (subring_generated (k:B ring) {x |
                integral_element (padic_integer_ring q,k) (
                      (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                      padic_integer_inclusion q) x}) {t:B} = m` ASSUME_TAC
    THENL
   [MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                           (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                 padic_integer_inclusion q) x})`;
                `m:B->bool`] LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                           (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                 padic_integer_inclusion q) x})`;
                 `ideal_generated (subring_generated (k:B ring)
                       {x | integral_element (padic_integer_ring q,k)
                        ((h:((num->int->bool)#(num->int->bool)->bool)->B)
                         o padic_integer_inclusion q) x}) {t:B}`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    SUBGOAL_THEN `local_ring(subring_generated (k:B ring) {x |
                  integral_element (padic_integer_ring q,k) (
                        (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                        padic_integer_inclusion q) x})`
      (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[DVR]; ASM_REWRITE_TAC[]] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | integral_element ((subring_generated (k:B ring) {x |
                       integral_element (padic_integer_ring q,k)
                       ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                        padic_integer_inclusion q) x}),kn) (
           (g:(B#B->bool)->C) o (ring_fractionate (subring_generated
                       (k:B ring) {x | integral_element
                             (padic_integer_ring q,k) ((h:((num->int->bool)
                                            #(num->int->bool)->bool)->B) o
                                   padic_integer_inclusion q) x})
                 {a | ring_regular (subring_generated (k:B ring)
                        {x | integral_element (padic_integer_ring q,k)
                         ((h:((num->int->bool)#(num->int->bool)->bool)->B)
                          o padic_integer_inclusion q) x}) a})) x} =
    {x | integral_element (padic_integer_ring q,kn)
          (((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
           padic_integer_inclusion q) x}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:B ring,kn:C ring) j` ASSUME_TAC THENL
   [UNDISCH_TAC `finite_extension(k:B ring,kn:C ring) j` THEN
    SIMP_TAC[finite_extension; field_extension;
             RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring q,padic_number_field q)
     (padic_integer_inclusion q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(padic_number_field q,k:B ring)
    (h:((num->int->bool)#(num->int->bool)->bool)->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `finite_extension(padic_number_field q,k:B ring)
    (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
    SIMP_TAC[finite_extension; field_extension;
             RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated (k:B ring) {x | integral_element
                 (padic_integer_ring q,k) (
                       (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                       padic_integer_inclusion q) x}) =
     {x | integral_element (padic_integer_ring q,k)
                              ((h:((num->int->bool)#(num->int->bool)->bool)
                                  ->B) o padic_integer_inclusion q) x} /\
    ring_carrier(subring_generated (kn:C ring) {x | integral_element
                  (padic_integer_ring q,kn) (((j:B->C) o (h:((
                                          num->int->bool)#(num->int->bool)
                                            ->bool)->B)) o
                        padic_integer_inclusion q) x}) =
      {x | integral_element (padic_integer_ring q,kn)
                              (((j:B->C) o (h:((num->int->bool)#(
                                          num->int->bool)->bool)->B)) o
                               padic_integer_inclusion q) x}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_number_field q` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `k:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ideal_generated (subring_generated (kn:C ring) {x |
                integral_element (padic_integer_ring q,kn) (((j:B->C) o
                            (h:((num->int->bool)#(num->int->bool)->bool)
                               ->B)) o padic_integer_inclusion q) x})
    {(j:B->C) t} = M2` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                           (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                 padic_integer_inclusion q) x})`;
                `(subring_generated (kn:C ring) {x | integral_element
                        (padic_integer_ring q,kn) (((j:B->C) o (
                                          h:((num->int->bool)#(
                                          num->int->bool)->bool)->B)) o
                              padic_integer_inclusion q) x})`; `j:B->C`;
                `{t:B}`]
      IDEAL_GENERATED_IMAGE_IDEAL_GENERATED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SING_SUBSET] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[]];
      ASM_REWRITE_TAC[IMAGE_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(group_invariants (galois_group(k:B ring,kn:C ring) j)
        (unit_group kn,\i x. group_zpow (unit_group kn) x i) (\f x. f x)
      SUBSET
      group_image (unit_group kn,unit_group kn)
        (group_module_norm (galois_group(k,kn) j)
          (unit_group kn,\i x. group_zpow (unit_group kn) x i) (\f x. f x)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,kn:C ring) j`;
                   `(unit_group kn,\i x. group_zpow
                     (unit_group (kn:C ring)) x i)`;
                   `\f x. (f:C->C) x`] TRIVIAL_GROUP_TATE_COHOMOLOGY_0) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[FST] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[TRIVIAL_GROUP_HAS_SIZE_1] THEN
    MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                           (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                 padic_integer_inclusion q) x})`; `kn:C
                 ring`; `g:(B#B->bool)->C`; `m:B->bool`;
                   `s:C->C`] GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `kn:C ring`]
           GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[HAS_SIZE] THEN
    UNDISCH_TAC `~(extension_degree(k:B ring,kn:C ring) j = 1)` THEN
    MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:C` THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "group_module_norm"
                             with Failure _ -> false)) (concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "SUBSET"
                             with Failure _ -> false)) (concl th))) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `kn:C ring`]
    GROUP_INVARIANTS_GALOIS_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DELETE] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,kn:C ring) j`;
                 `(unit_group kn,\i x. group_zpow (unit_group (kn:C ring))
                   x i)`;
                 `\f x. (f:C->C) x`] GROUP_MODULE_NORM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    MATCH_MP_TAC FINITE_GALOIS_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
             CONJUNCT1) THEN
  REWRITE_TAC[FST] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SUBGROUP_GROUP_IMAGE) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->B`]
    PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(kn:C ring) /\ ring_0 kn = ring_0(l:C ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kn" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:C) IN group_carrier(unit_group kn)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:B->C) t IN
    group_image (unit_group kn,unit_group kn)
     (group_module_norm (galois_group(k:B ring,kn) j)
       (unit_group kn,\i x. group_zpow (unit_group kn) x i)
       (\f x. (f:C->C) x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_image; IN_IMAGE] THEN EXISTS_TAC `w:C` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | integral_element (padic_integer_ring q,k:B ring)
          ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
           padic_integer_inclusion q) x} subring_of k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_number_field q` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `k:B ring`; `I:B->B`;
    `{x | integral_element (padic_integer_ring q,k:B ring)
           ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
            padic_integer_inclusion q) x}`; `m:B->bool`]
    GALOIS_DVR_VALUATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x':B) IN ring_carrier k` (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `vk = dedekind_valuation ((subring_generated (k:B ring)
                {x | integral_element (padic_integer_ring q,k) (
                       (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                       padic_integer_inclusion q) x}),k) I (m:B->bool)`
    THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vmul") (CONJUNCTS_THEN2
    (LABEL_TAC "v0") (K ALL_TAC))) THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension(k:B ring,l:C ring) j` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) IN {x | integral_element (padic_integer_ring q,k:B ring)
                   ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                    padic_integer_inclusion q) x}`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(t:B) IN ring_carrier(subring_generated (k:B ring)
          {x | integral_element (padic_integer_ring q,k) (
                 (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                 padic_integer_inclusion q) x})` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`;
    `{x | integral_element (padic_integer_ring q,k:B ring)
           ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
            padic_integer_inclusion q) x}`; `t:B`]
    DVR_SUBRING_UNIFORMIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "tdiv") (LABEL_TAC "tunit")))) THEN
  SUBGOAL_THEN
   `dedekind_domain(subring_generated (k:B ring) {x | integral_element
                 (padic_integer_ring q,k) (
                       (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                       padic_integer_inclusion q) x}) /\ ring_monomorphism(
           (subring_generated (k:B ring) {x | integral_element
                  (padic_integer_ring q,k) (
                        (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                        padic_integer_inclusion q) x}),k) (I:B->B) /\
    prime_ideal (subring_generated (k:B ring) {x | integral_element
                  (padic_integer_ring q,k) (
                        (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                        padic_integer_inclusion q) x}) (m:B->bool) /\
      (t:B) IN m /\
    ring_1(subring_generated (k:B ring) {x | integral_element
                 (padic_integer_ring q,k) (
                       (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                       padic_integer_inclusion q) x}) = ring_1(k:B ring)
      /\ ring_0(subring_generated (k:B ring) {x | integral_element
                  (padic_integer_ring q,k) (
                        (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                        padic_integer_inclusion q) x}) = ring_0(k:B ring)
      /\
    ~(ring_1(k:B ring) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[DVR_IMP_DEDEKIND];
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_of_fractions] o
        check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                             "field_of_fractions" && rand(concl th) = `I:B->B`
                         with Failure _ -> false)) THEN
      SIMP_TAC[];
      ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `m:B->bool` &&
        can (find_term ((=) `{t:B}`)) (lhand(concl th)))) THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      REWRITE_TAC[IN_SING; SING_SUBSET] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBRING_GENERATED];
      REWRITE_TAC[SUBRING_GENERATED];
      REWRITE_TAC[GSYM TRIVIAL_RING_10] THEN
      MATCH_MP_TAC FIELD_IMP_NONTRIVIAL_RING THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(vk:B->int) t = &1` ASSUME_TAC THENL
   [EXPAND_TAC "vk" THEN
    MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                           (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                 padic_integer_inclusion q) x})`; `k:B
                 ring`; `I:B->B`; `m:B->bool`; `t:B`; `t:B`;
                   `ring_1(subring_generated (k:B ring) {x |
                                 integral_element (padic_integer_ring q,k)
                                 ((h:((num->int->bool)#(num->int->bool)
                                        ->bool)->B) o
                                  padic_integer_inclusion q) x})`]
                     DEDEKIND_VALUATION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_1; I_THM; RING_MUL_LID] THEN
      DISCH_TAC THEN UNDISCH_TAC `(t:B) IN m` THEN ASM_REWRITE_TAC[IN_SING];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                           (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                 padic_integer_inclusion q) x})`;
                 `ring_1(subring_generated (k:B ring) {x |
                             integral_element (padic_integer_ring q,k)
                             ((h:((num->int->bool)#(num->int->bool)->bool)
                                 ->B) o padic_integer_inclusion q) x})`]
           IDEAL_GENERATED_SING_EQ_CARRIER) THEN
    REWRITE_TAC[RING_1; RING_UNIT_1] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `m:B->bool` &&
      can (find_term ((=) `{t:B}`)) (lhand(concl th)))) THEN
    MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                           (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                 padic_integer_inclusion q) x})`;
                 `m:B->bool`; `m:B->bool`] IDEAL_VALUATION_PRIME) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN UNDISCH_TAC `(t:B) IN m` THEN ASM_REWRITE_TAC[IN_SING];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`(subring_generated (k:B ring) {x | integral_element
                           (padic_integer_ring q,k) ((h:((num->int->bool)#(
                                          num->int->bool)->bool)->B) o
                                 padic_integer_inclusion q) x})`;
                 `m:B->bool`] IDEAL_VALUATION_CARRIER) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [maximal_ideal] o check (fun th ->
        try fst(dest_const(rator(rator(concl th)))) = "maximal_ideal" &&
            rand(concl th) = `m:B->bool` with Failure _ -> false)) THEN
      SIMP_TAC[proper_ideal; PSUBSET];
      DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) IN group_carrier(unit_group k) /\
    (x:B) IN group_carrier(unit_group k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group(k:B ring),integer_group) (vk:B->int)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; INTEGER_GROUP; SUBSET;
                IN_UNIV; IN_ELIM_THM; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN USE_THEN "vmul" MATCH_MP_TAC THEN
    ASM_SMT_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC `z = group_zpow (unit_group k) (t:B) ((vk:B->int) x)` THEN
  ABBREV_TAC `u = group_div (unit_group k) (x:B) z` THEN
  SUBGOAL_THEN
   `(z:B) IN group_carrier(unit_group k) /\
    (u:B) IN group_carrier(unit_group k) /\
    (vk:B->int) u = &0 /\ x = group_mul (unit_group k) u z`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (p /\ q ==> r /\ s)
                       ==> p /\ q /\ r /\ s`) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "z" THEN ASM_SIMP_TAC[GROUP_ZPOW];
      DISCH_TAC THEN EXPAND_TAC "u" THEN ASM_SIMP_TAC[GROUP_DIV];
      STRIP_TAC THEN CONJ_TAC THENL
       [EXPAND_TAC "u" THEN
        FIRST_ASSUM(fun th ->
                ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
        EXPAND_TAC "z" THEN
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW th]) THEN
        ASM_REWRITE_TAC[GROUP_ZPOW_INTEGER_GROUP; group_div; INTEGER_GROUP] THEN
        INT_ARITH_TAC;
        EXPAND_TAC "u" THEN
        SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                 GROUP_MUL_RID; GROUP_INV;
                 ASSUME `(x:B) IN group_carrier(unit_group k)`;
                 ASSUME `(z:B) IN group_carrier(unit_group k)`]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `l:C ring`;
               `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `n:num`; `u:B`] PADIC_ROOTS_OF_UNITY_UNITS_NORMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "v0" (MP_TAC o SPEC `u:B`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(u:B) IN group_carrier(unit_group k)` THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(j:B->C) u IN
    group_image (unit_group kn,unit_group kn)
     (group_module_norm (galois_group(k:B ring,kn) j)
       (unit_group kn,\i x. group_zpow (unit_group kn) x i)
       (\f x. (f:C->C) x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_image; IN_IMAGE] THEN EXISTS_TAC `w1:C` THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    concl th = `x:B = group_mul (unit_group k) u z`)) THEN
  MP_TAC(ISPECL [`k:B ring`; `kn:C ring`; `j:B->C`]
    GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun jh ->
    SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL jh;
             ASSUME `(u:B) IN group_carrier(unit_group k)`;
             ASSUME `(z:B) IN group_carrier(unit_group k)`] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "z" THEN
    SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW jh;
             ASSUME `(t:B) IN group_carrier(unit_group k)`]) THEN
  MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN ASM_REWRITE_TAC[]);;

let PADIC_ROOTS_OF_UNITY_LEVEL_CARRY_NONTRIVIAL = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) N t s.
     prime q /\ finite_extension(padic_number_field q,k) h /\
     algebraic_extension(k,c) j /\ algebraically_closed_field c /\
     galois_extension(k,c) j /\ 0 < N /\ ~(extension_degree(k,(
                         subfield_generated c (IMAGE j (ring_carrier k)
                               UNION {x | x IN ring_carrier c /\ ring_pow
                                     c x (q EXP N - 1) = ring_1 c}))) j =
             1) /\
     t IN ring_carrier(subring_generated k {x | integral_element
                   (padic_integer_ring q,k)
                   (h o padic_integer_inclusion q) x}) /\ maximal_ideal
       (subring_generated k {x | integral_element (padic_integer_ring q,k)
              (h o padic_integer_inclusion q) x}) (ideal_generated
             (subring_generated k {x | integral_element
                    (padic_integer_ring q,k)
                    (h o padic_integer_inclusion q) x}) {t}) /\
     s IN group_carrier(quotient_group (galois_group(k,c) j) (
                     group_carrier(galois_group((subfield_generated c
                                     (IMAGE j (ring_carrier k) UNION
                                      {x | x IN ring_carrier c /\ ring_pow
                                       c x (q EXP N - 1) = ring_1 c})),c)
                         I))) /\ subgroup_generated (quotient_group
             (galois_group(k,c) j) (group_carrier(galois_group(
                               (subfield_generated c (IMAGE j
                                      (ring_carrier k) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I)))
       {s} = (quotient_group (galois_group(k,c) j) (group_carrier(
                         galois_group((subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))
     ==> ~(group_carry_cocycle (quotient_group (galois_group(k,c) j)
                 (group_carrier(galois_group((subfield_generated c
                                    (IMAGE j (ring_carrier k) UNION
                                     {x | x IN ring_carrier c /\ ring_pow
                                      c x (q EXP N - 1) = ring_1 c})),c) I)))
           (subgroup_generated (unit_group c) (group_invariants
                  (subgroup_generated (galois_group(k,c) j) (group_carrier(
                               galois_group((subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                  (\f x. f x)), \n x. group_zpow (unit_group c) x n) s
           (j t) IN
           group_coboundaries (quotient_group (galois_group(k,c) j)
                   (group_carrier(galois_group((subfield_generated c
                                      (IMAGE j (ring_carrier k) UNION
                                       {x | x IN ring_carrier c /\
                                        ring_pow c x (q EXP N - 1) =
                                        ring_1 c})),c) I))) (
                   subgroup_generated (unit_group c) (group_invariants
                         (subgroup_generated (galois_group(k,c) j)
                          (group_carrier(galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                               c,\n x. group_zpow (unit_group c) x n)
                         (\f x. f x)), \n x. group_zpow (unit_group c) x n)
             (group_quotient_action (\f x. f x)) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `N:num`] PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension(k:B ring,c:C ring) j /\ field(c:C ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring)
               (j:B->C)`; `(unit_group (c:C ring),\n x. group_zpow
                     (unit_group c) x n)`; `(\f x. (f:C->C) x)`;
               `(group_carrier(galois_group((subfield_generated (c:C ring)
                                   (IMAGE (j:B->C)
                                    (ring_carrier (k:B ring)) UNION
                                    {x | x IN ring_carrier c /\ ring_pow c
                                     x (q EXP N - 1) = ring_1 c})),c) I))`]
    GROUP_MODULE_QUOTIENT_GROUP) THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring)
               (j:B->C)`; `(unit_group (c:C ring),\n x. group_zpow
                     (unit_group c) x n)`; `(\f x. (f:C->C) x)`;
               `(group_carrier(galois_group((subfield_generated (c:C ring)
                                   (IMAGE (j:B->C)
                                    (ring_carrier (k:B ring)) UNION
                                    {x | x IN ring_carrier c /\ ring_pow c
                                     x (q EXP N - 1) = ring_1 c})),c) I))`]
    GROUP_INVARIANTS_QUOTIENT_GROUP_INVARIANTS) THEN
  SUBGOAL_THEN `(group_carrier(galois_group((subfield_generated (c:C ring)
                            (IMAGE (j:B->C) (ring_carrier (k:B ring))
                             UNION {x | x IN ring_carrier c /\ ring_pow c
                                   x (q EXP N - 1) = ring_1 c})),c) I))
    normal_subgroup_of (galois_group(k:B ring,c:C ring) (j:B->C))`
    (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(
                      subfield_generated (c:C ring) (IMAGE (j:B->C)
                            (ring_carrier (k:B ring)) UNION {x | x IN
                                  ring_carrier c /\ ring_pow c x
                                  (q EXP N - 1) = ring_1 c}))`]
      GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; FST; SND] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `field(k:B ring) /\ (t:B) IN ring_carrier k /\ ~(t = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
     [UNDISCH_TAC `field_extension(k:B ring,c:C ring) j` THEN
      SIMP_TAC[field_extension];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(padic_integer_ring q,k:B ring)
        ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
         padic_integer_inclusion q)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `padic_number_field q` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
        REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                    RING_MONOMORPHISM_FRACTIONATE];
        UNDISCH_TAC `finite_extension(padic_number_field q,k:B ring)
                       (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
        SIMP_TAC[finite_extension; field_extension;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_CLOSURE_SUBRING) THEN
    MP_TAC(ISPECL [`q:num`; `k:B ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->B`]
      PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`;
      `{x | integral_element (padic_integer_ring q,k:B ring)
             ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
              padic_integer_inclusion q) x}`; `t:B`]
      DVR_SUBRING_UNIFORMIZER) THEN
    SUBGOAL_THEN
     `(t:B) IN {x | integral_element (padic_integer_ring q,k:B ring)
             ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
              padic_integer_inclusion q) x}`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(t:B) IN ring_carrier(subring_generated (k:B ring)
            {x | integral_element (padic_integer_ring q,k) (
                   (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                   padic_integer_inclusion q) x})` THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> try fst(dest_const t) = "group_carry_cocycle"
                             with Failure _ -> false)) (concl th))) THEN
  MP_TAC(ISPECL [`integer_ring`; `(quotient_group
                     (galois_group(k:B ring,c:C ring) (j:B->C))
                     (group_carrier(galois_group((subfield_generated
                                        (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))`;
               `(subgroup_generated (unit_group c) (group_invariants
                       (subgroup_generated
                        (galois_group(k:B ring,c:C ring) (j:B->C))
                        (group_carrier(galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                             (c:C ring),\n x. group_zpow (unit_group c) x
                             n) (\f x. (f:C->C) x)), \n x. group_zpow
                 (unit_group c) x n)`;
               `(group_quotient_action (\f x. (f:C->C) x))`;
               `s:(C->C)->bool`;
                 `(j:B->C) t`] GROUP_CARRY_COCYCLE_COBOUNDARY_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(
                        subfield_generated (c:C ring) (IMAGE (j:B->C)
                              (ring_carrier (k:B ring)) UNION {x | x IN
                                    ring_carrier c /\ ring_pow c x
                                    (q EXP N - 1) = ring_1 c}))`]
        GALOIS_GROUP_LEVEL_QUOTIENT_ISOMORPHIC) THEN
      ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
      DISCH_THEN(fun th ->
              REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_FINITENESS th]) THEN
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS] o
        check (fun th -> try fst(dest_const(rator(rator(concl th)))) = "IN" &&
                             can (find_term (fun t -> try fst(dest_const t) =
                               "finite_galois_subfields" with Failure _ ->
                                 false))
                               (concl th) with Failure _ -> false)) THEN
      SIMP_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
      MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`]
        GROUP_INVARIANTS_GALOIS_UNIT_GROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN EXISTS_TAC `t:B` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(group_carrier(galois_group((subfield_generated (c:C ring)
                            (IMAGE (j:B->C) (ring_carrier (k:B ring))
                             UNION {x | x IN ring_carrier c /\ ring_pow c
                                   x (q EXP N - 1) = ring_1 c})),c) I))
    subgroup_of (galois_group(k:B ring,c:C ring) (j:B->C))` ASSUME_TAC
    THENL
   [MATCH_MP_TAC NORMAL_SUBGROUP_IMP_SUBGROUP THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(
                       subfield_generated (c:C ring) (IMAGE (j:B->C)
                             (ring_carrier (k:B ring)) UNION {x | x IN
                                   ring_carrier c /\ ring_pow c x
                                   (q EXP N - 1) = ring_1 c}))`]
      GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FST; group_image; IN_IMAGE] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (unit_group c)
      (group_invariants (subgroup_generated
             (galois_group(k:B ring,c:C ring) (j:B->C)) (group_carrier(
                         galois_group((subfield_generated (c:C ring)
                                     (IMAGE (j:B->C)
                                      (ring_carrier (k:B ring)) UNION
                                      {x | x IN ring_carrier c /\ ring_pow
                                       c x (q EXP N - 1) = ring_1 c})),c)
                         I)))
       (unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)
       (\f x. (f:C->C) x))) =
    group_invariants (subgroup_generated
            (galois_group(k:B ring,c:C ring) (j:B->C)) (group_carrier(
                        galois_group((subfield_generated (c:C ring)
                                    (IMAGE (j:B->C)
                                     (ring_carrier (k:B ring)) UNION
                                     {x | x IN ring_carrier c /\ ring_pow
                                      c x (q EXP N - 1) = ring_1 c})),c) I)))
      (unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)
      (\f x. (f:C->C) x)`
  (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MP_TAC(ISPECL [`integer_ring`; `subgroup_generated
                 (galois_group(k:B ring,c:C ring) (j:B->C)) (group_carrier(
                             galois_group((subfield_generated (c:C ring)
                                         (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))`;
                   `(unit_group (c:C ring),\n x. group_zpow (unit_group c)
                     x n)`; `(\f x. (f:C->C) x)`]
                     SUBMODULE_GROUP_INVARIANTS) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN
      REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP];
      DISCH_THEN(ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP)];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:C` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[group_invariants; IN_ELIM_THM;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `finite_extension(k:B ring,(subfield_generated (c:C ring) (IMAGE
                       (j:B->C) (ring_carrier (k:B ring)) UNION
                       {x | x IN ring_carrier c /\ ring_pow c x
                        (q EXP N - 1) = ring_1 c}))) (j:B->C) /\
     galois_extension((subfield_generated (c:C ring) (IMAGE (j:B->C)
                       (ring_carrier (k:B ring)) UNION {x | x IN
                             ring_carrier c /\ ring_pow c x (q EXP N - 1)
                             = ring_1 c})),c:C ring) I`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS] o
      check (fun th -> can (find_term (fun t -> try fst(dest_const t) =
               "finite_galois_subfields" with Failure _ -> false)) (concl th) &&
               (try fst(dest_const(rator(rator(concl th)))) = "IN"
                with Failure _ -> false))) THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`j:B->C`; `I:C->C`; `k:B ring`; `(subfield_generated
                       (c:C ring) (IMAGE (j:B->C)
                             (ring_carrier (k:B ring)) UNION {x | x IN
                                   ring_carrier c /\ ring_pow c x
                                   (q EXP N - 1) = ring_1 c}))`; `c:C
                 ring`]
      GALOIS_EXTENSION_INTERMEDIATE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `finite_extension(k:B ring,(subfield_generated (c:C ring)
                  (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION
                   {x | x IN ring_carrier c /\ ring_pow c x (q EXP N - 1)
                    = ring_1 c}))) (j:B->C)` THEN
    SIMP_TAC[finite_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:C) IN ring_carrier(subfield_generated (c:C ring)
          (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION {x | x IN
                 ring_carrier c /\ ring_pow c x (q EXP N - 1) = ring_1 c}))
    /\ ~(y = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:C->C`; `(subfield_generated (c:C ring) (IMAGE
                            (j:B->C) (ring_carrier (k:B ring)) UNION
                            {x | x IN ring_carrier c /\ ring_pow c x
                             (q EXP N - 1) = ring_1 c}))`; `c:C ring`]
      GROUP_INVARIANTS_GALOIS_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; group_invariants; IN_ELIM_THM; IN_IMAGE; IN_DELETE;
                I_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `y:C`) THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y':C` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(y':C = ring_0(subfield_generated (c:C ring) (IMAGE
                        (j:B->C) (ring_carrier (k:B ring)) UNION
                        {x | x IN ring_carrier c /\ ring_pow c x
                         (q EXP N - 1) = ring_1 c})))` THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(
                     subfield_generated (c:C ring) (IMAGE (j:B->C)
                           (ring_carrier (k:B ring)) UNION {x | x IN
                                 ring_carrier c /\ ring_pow c x
                                 (q EXP N - 1) = ring_1 c}))`;
                 `y:C`] GALOIS_GROUP_LEVEL_QUOTIENT_NORM) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[th] o
    check (fun th' -> is_eq(concl th') &&
                      lhs(concl th') = `(j:B->C) t`))) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `q EXP N - 1`; `t:B`]
    PADIC_ROOTS_OF_UNITY_UNIFORMIZER_NOT_NORM) THEN
  UNDISCH_THEN
   `!g. g IN group_carrier
              (galois_group
                (subfield_generated (c:C ring)
                  (IMAGE (j:B->C) (ring_carrier (k:B ring)) UNION
                   {x | x IN ring_carrier c /\
                        ring_pow c x (q EXP N - 1) = ring_1 c}),c) I)
        ==> g (y:C) = y`
   (fun th ->
     ASM_SIMP_TAC[PRIME_NOT_DIVIDES_EXP_SUB_1; LE_1;
                  ARITH_RULE `0 < N ==> ~(N = 0)`] THEN
     ASSUME_TAC th) THEN
  DISCH_THEN(MP_TAC o SPEC `y:C`) THEN ASM_REWRITE_TAC[]);;

let PADIC_GALOIS_TATE_COHOMOLOGY_0_CYCLIC = prove
 (`!q (k:B ring) (l:C ring) h (j:B->C) s.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        finite_extension(k,l) j /\ galois_extension(k,l) j /\
        s IN group_carrier(galois_group(k,l) j) /\
        subgroup_generated (galois_group(k,l) j) {s} = galois_group(k,l) j
        ==> group_carrier
             (FST(group_tate_cohomology_0 (galois_group(k,l) j)
                   (unit_group l,\n x. group_zpow (unit_group l) x n)
                   (\f x. f x)))
            HAS_SIZE CARD(group_carrier(galois_group(k,l) j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `l:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `subring_generated (k:B ring)
                   {x | integral_element (padic_integer_ring q,k)
                         ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                          padic_integer_inclusion q) x}`]
    PADIC_FINITE_GALOIS_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B->bool` (X_CHOOSE_THEN `g:(B#B->bool)->C`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "galois_group"
     with Failure _ -> false))) THEN
  MATCH_MP_TAC GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP THEN
  MAP_EVERY EXISTS_TAC [`m:B->bool`; `s:C->C`] THEN ASM_REWRITE_TAC[]);;

let PADIC_GALOIS_NOT_NORM_EXISTS = prove
 (`!q (k:B ring) (l:C ring) h (j:B->C) s.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        finite_extension(k,l) j /\ galois_extension(k,l) j /\
        s IN group_carrier(galois_group(k,l) j) /\
        subgroup_generated (galois_group(k,l) j) {s} = galois_group(k,l) j /\
        ~(CARD(group_carrier(galois_group(k,l) j)) = 1)
        ==> ?w. w IN ring_carrier k /\ ~(w = ring_0 k) /\
                !y. y IN ring_carrier l /\ ~(y = ring_0 l)
                    ==> ~(group_module_norm (galois_group(k,l) j)
                            (unit_group l,\n x. group_zpow (unit_group l) x n)
                            (\f x. f x) y = j w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `l:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `s:C->C`] PADIC_GALOIS_TATE_COHOMOLOGY_0_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,l:C ring) j`;
                 `(unit_group l,\n x. group_zpow (unit_group (l:C ring)) x n)`;
                 `\f x. (f:C->C) x`] TRIVIAL_GROUP_TATE_COHOMOLOGY_0) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    MATCH_MP_TAC FINITE_GALOIS_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[TRIVIAL_GROUP_HAS_SIZE_1] THEN
  MATCH_MP_TAC(TAUT `~a /\ (~b ==> c) ==> (a <=> b) ==> c`) THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(CARD(group_carrier(galois_group(k:B ring,l:C ring) j)) = 1)` THEN
    REWRITE_TAC[] THEN ASM_SMT_TAC[HAS_SIZE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`]
    GROUP_INVARIANTS_GALOIS_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DELETE; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:C` THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "group_image"
                             with Failure _ -> false)) (concl th))) THEN
  REWRITE_TAC[group_image; IN_IMAGE] THEN
  EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `field(l:C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_UNIT_GROUP; IN_DIFF; IN_SING]);;

let GALOIS_GROUP_LEVEL_CARRY_NONTRIVIAL = prove
 (`!(j:B->C) k c e s w.
     galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j /\
     s IN group_carrier
            (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
               (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                           c) I))) /\
     subgroup_generated
       (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
          (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       {s} =
     quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
       (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)) /\
     w IN ring_carrier k /\ ~(w = ring_0 k) /\
     (!y. y IN e /\ ~(y = ring_0 c)
          ==> ~(group_module_norm (galois_group(k,subfield_generated c e) j)
                  (unit_group(subfield_generated c e),
                   \n x. group_zpow (unit_group(subfield_generated c e)) x n)
                  (\f x. f x) y = j w))
     ==> ~(group_carry_cocycle
             (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
                (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                            c) I)))
             (subgroup_generated (unit_group (c:C ring))
                (group_invariants
                  (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
                    (group_carrier(galois_group(subfield_generated c
                                                  (e:C->bool),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                  (\f x. (f:C->C) x)),
              \n x. group_zpow (unit_group c) x n) s (j w) IN
           group_coboundaries
             (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
                (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                            c) I)))
             (subgroup_generated (unit_group (c:C ring))
                (group_invariants
                  (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
                    (group_carrier(galois_group(subfield_generated c
                                                  (e:C->bool),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                  (\f x. (f:C->C) x)),
              \n x. group_zpow (unit_group c) x n)
             (group_quotient_action (\f x. f x)) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th ->
      try fst(dest_const(rator(rator(concl th)))) = "IN" &&
          can (find_term (fun t -> try fst(dest_const t) =
            "finite_galois_subfields" with Failure _ -> false)) (concl th)
      with Failure _ -> false)) THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension(k:B ring,c:C ring) j /\ field(c:C ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                 `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)`;
                 `\f x. (f:C->C) x`;
                 `group_carrier(galois_group(subfield_generated c (e:C->bool),
                                             c:C ring) I)`]
    GROUP_MODULE_QUOTIENT_GROUP) THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                 `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)`;
                 `\f x. (f:C->C) x`;
                 `group_carrier(galois_group(subfield_generated c (e:C->bool),
                                             c:C ring) I)`]
    GROUP_INVARIANTS_QUOTIENT_GROUP_INVARIANTS) THEN
  ASM_REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; FST; SND] THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> try fst(dest_const t) = "group_carry_cocycle"
                             with Failure _ -> false)) (concl th))) THEN
  MP_TAC(ISPECL [`integer_ring`;
                 `quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I))`;
     `(subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n)`;
                 `group_quotient_action (\f x. (f:C->C) x)`;
                 `s:(C->C)->bool`; `(j:B->C) w`]
    GROUP_CARRY_COCYCLE_COBOUNDARY_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
        GALOIS_GROUP_LEVEL_QUOTIENT_ISOMORPHIC) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_FINITENESS th]) THEN
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`]
        GROUP_INVARIANTS_GALOIS_UNIT_GROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN EXISTS_TAC `w:B` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FST; group_image; IN_IMAGE] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (unit_group c)
      (group_invariants (subgroup_generated
         (galois_group(k:B ring,c:C ring) (j:B->C))
         (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)
       (\f x. (f:C->C) x))) =
    group_invariants (subgroup_generated
         (galois_group(k:B ring,c:C ring) (j:B->C))
         (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)
       (\f x. (f:C->C) x)`
  (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MP_TAC(ISPECL [`integer_ring`;
                   `subgroup_generated
                    (galois_group(k:B ring,c:C ring) (j:B->C))
                     (group_carrier(galois_group(subfield_generated c
                       (e:C->bool),c) I))`;
                   `(unit_group (c:C ring),\n x. group_zpow (unit_group c)
                     x n)`; `(\f x. (f:C->C) x)`]
                     SUBMODULE_GROUP_INVARIANTS) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN
      REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP];
      DISCH_THEN(ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP)];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:C` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(subfield_generated c (e:C->bool),c:C ring) I)
    subgroup_of galois_group(k:B ring,c) (j:B->C)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  ASM_SIMP_TAC[group_invariants; IN_ELIM_THM;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `galois_extension(subfield_generated c (e:C->bool),c:C ring) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `I:C->C`; `k:B ring`;
                   `subfield_generated c (e:C->bool)`; `c:C ring`]
      GALOIS_EXTENSION_INTERMEDIATE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `finite_extension(k:B ring,subfield_generated c (e:C->bool))
                   (j:B->C)` THEN
    SIMP_TAC[finite_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:C) IN e /\ ~(y = ring_0 c)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:C->C`; `subfield_generated c (e:C->bool)`; `c:C ring`]
      GROUP_INVARIANTS_GALOIS_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; group_invariants; IN_ELIM_THM; IN_IMAGE; IN_DELETE;
                I_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `y:C`) THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y':C` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(y':C) IN
                   ring_carrier(subfield_generated c (e:C->bool))` THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      UNDISCH_TAC `~(y':C = ring_0(subfield_generated c (e:C->bool)))` THEN
      REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`; `y:C`]
    GALOIS_GROUP_LEVEL_QUOTIENT_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[th] o
    check (fun th' -> is_eq(concl th') &&
                      lhs(concl th') = `(j:B->C) w`))) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:C` o check (fun th ->
    try fst(dest_var(fst(dest_forall(concl th)))) = "y" &&
        is_neg(snd(dest_imp(snd(dest_forall(concl th)))))
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[]);;

let PADIC_GALOIS_LEVEL_CARRY_INFLATION = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) e s.
     prime q /\ finite_extension(padic_number_field q,k) h /\
     galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j /\
     s IN group_carrier
            (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
               (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                           c) I))) /\
     subgroup_generated
       (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
          (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       {s} =
     quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
       (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)) /\
     ~(CARD(group_carrier
              (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
                 (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                             c) I)))) = 1)
     ==> ?w. w IN ring_carrier k /\ ~(w = ring_0 k) /\
             ~(RESTRICTION (group_tuples (galois_group(k,c) j) 2)
                 (\t. group_carry_cocycle
                        (quotient_group
                           (galois_group(k:B ring,c:C ring) (j:B->C))
                           (group_carrier(galois_group(subfield_generated c
                                                         (e:C->bool),c) I)))
                        (subgroup_generated (unit_group (c:C ring))
                           (group_invariants
                             (subgroup_generated
                                (galois_group(k:B ring,c) (j:B->C))
                                (group_carrier(galois_group
                                   (subfield_generated c (e:C->bool),c) I)))
                             (unit_group c,\n x. group_zpow (unit_group c) x n)
                             (\f x. (f:C->C) x)),
                         \n x. group_zpow (unit_group c) x n) s (j w)
                        (right_coset (galois_group(k,c) j)
                          (group_carrier(galois_group(subfield_generated c e,
                                                      c) I)) o t)) IN
               group_continuous_coboundaries (galois_group(k,c) j)
                 (krull_topology(k,c) j)
                 (unit_group c,\n x. group_zpow (unit_group c) x n)
                 (\f x. f x) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th ->
      try fst(dest_const(rator(rator(concl th)))) = "IN" &&
          can (find_term (fun t -> try fst(dest_const t) =
            "finite_galois_subfields" with Failure _ -> false)) (concl th)
      with Failure _ -> false)) THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
    GALOIS_GROUP_LEVEL_QUOTIENT_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k:B ring,subfield_generated c
       (e:C->bool)) (j:B->C)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(quotient_group
                                     (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I))))`
       ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS o check
     (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                    "isomorphic_group" with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cyclic_group(galois_group(k:B ring,subfield_generated c
      (e:C->bool)) (j:B->C))`
  MP_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
      ISOMORPHIC_GROUP_CYCLICITY (check
     (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                    "isomorphic_group" with Failure _ -> false) th))]) THEN
    REWRITE_TAC[cyclic_group] THEN EXISTS_TAC `s:(C->C)->bool` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[cyclic_group] THEN
    DISCH_THEN(X_CHOOSE_THEN `s':C->C` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `~(CARD(group_carrier(galois_group(k:B ring,subfield_generated c
        (e:C->bool)) (j:B->C))) = 1)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `~(CARD(group_carrier(quotient_group
                                      (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c)
                    I)))) = 1)` THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ o check
     (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                    "isomorphic_group" with Failure _ -> false)) THEN
    ASM_SIMP_TAC[CARD_EQ_CARD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `subfield_generated c (e:C->bool)`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `s':C->C`] PADIC_GALOIS_NOT_NORM_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`;
                 `s:(C->C)->bool`; `w:B`]
    GALOIS_GROUP_LEVEL_CARRY_NONTRIVIAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 CONJUNCT2 SUBFIELD_GENERATED];
    DISCH_TAC] THEN
  SUBGOAL_THEN `field_extension(k:B ring,c:C ring) j /\ field(c:C ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                 `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)`;
                 `\f x. (f:C->C) x`;
                 `group_carrier(galois_group(subfield_generated c (e:C->bool),
                                             c:C ring) I)`]
    GROUP_MODULE_QUOTIENT_GROUP) THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                 `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)`;
                 `\f x. (f:C->C) x`;
                 `group_carrier(galois_group(subfield_generated c (e:C->bool),
                                             c:C ring) I)`]
    GROUP_INVARIANTS_QUOTIENT_GROUP_INVARIANTS) THEN
  ASM_REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; FST; SND] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`;
                 `quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I))`;
     `(subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n)`;
                 `group_quotient_action (\f x. (f:C->C) x)`;
                 `s:(C->C)->bool`; `(j:B->C) w`] GROUP_CARRY_COCYCLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`]
      GROUP_INVARIANTS_GALOIS_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN EXISTS_TAC `w:B` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(right_coset
     (subgroup_generated
      (FST(group_cochains
           (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n) 2))
        (group_cocycles (quotient_group
                         (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n)
           (group_quotient_action (\f x. (f:C->C) x)) 2))
     (group_coboundaries
      (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n)
        (group_quotient_action (\f x. (f:C->C) x)) 2)
     (group_carry_cocycle
      (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n) s ((j:B->C) w))) IN
    group_carrier(FST(group_cohomology
                      (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n)
      (group_quotient_action (\f x. (f:C->C) x)) 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`;
                   `quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I))`;
     `(subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n)`;
                   `group_quotient_action (\f x. (f:C->C) x)`; `2`]
      CARRIER_GROUP_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `group_carry_cocycle
                (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n) s ((j:B->C) w)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((right_coset
     (subgroup_generated
      (FST(group_cochains
           (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n) 2))
        (group_cocycles (quotient_group
                         (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n)
           (group_quotient_action (\f x. (f:C->C) x)) 2))
     (group_coboundaries
      (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n)
        (group_quotient_action (\f x. (f:C->C) x)) 2)
     (group_carry_cocycle
      (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n) s ((j:B->C) w))) =
      group_id(FST(group_cohomology
                   (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n)
        (group_quotient_action (\f x. (f:C->C) x)) 2)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`;
                   `quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I))`;
     `(subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n)`;
                   `group_quotient_action (\f x. (f:C->C) x)`; `2`;
                   `group_carry_cocycle
                    (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n) s ((j:B->C) w)`]
      GROUP_COHOMOLOGY_CLASS_EQ_ID) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_continuous_inflation (galois_group(k:B ring,c:C ring) (j:B->C))
      (krull_topology(k,c) j)
      (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I))
      (unit_group c,\n x. group_zpow (unit_group c) x n)
      (\f x. (f:C->C) x) 2 (right_coset
     (subgroup_generated
      (FST(group_cochains
           (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n) 2))
        (group_cocycles (quotient_group
                         (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n)
           (group_quotient_action (\f x. (f:C->C) x)) 2))
     (group_coboundaries
      (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n)
        (group_quotient_action (\f x. (f:C->C) x)) 2)
     (group_carry_cocycle
      (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n) s ((j:B->C) w))) =
    group_id(FST(group_continuous_cohomology (galois_group(k,c) j)
      (krull_topology(k,c) j)
      (unit_group c,\n x. group_zpow (unit_group c) x n)
      (\f x. (f:C->C) x) 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                   `krull_topology(k:B ring,c:C ring) (j:B->C)`;
                   `(unit_group (c:C ring),\n x. group_zpow
                     (unit_group c) x n)`;
                   `\f x. (f:C->C) x`;
                   `group_carrier(galois_group(subfield_generated c
                      (e:C->bool),c:C ring) I)`; `2`]
      GROUP_CONTINUOUS_INFLATION) THEN
    ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION;
                 DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP; FST; SND] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP (CONJUNCT2 th)
      (ASSUME `group_carry_cocycle
               (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n) s ((j:B->C) w) IN
               group_cocycles (quotient_group
                               (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n)
                 (group_quotient_action (\f x. (f:C->C) x)) 2`)]) THEN
    MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                   `krull_topology(k:B ring,c:C ring) (j:B->C)`;
                   `(unit_group (c:C ring),\n x. group_zpow
                     (unit_group c) x n)`;
                   `\f x. (f:C->C) x`; `2`;
                   `(RESTRICTION (group_tuples
                                  (galois_group(k:B ring,c:C ring) (j:B->C)) 2)
                 (\t. group_carry_cocycle
                  (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n) s (j w)
                        (right_coset (galois_group(k,c) j)
                          (group_carrier(galois_group(subfield_generated c
                             (e:C->bool),c) I)) o t)))`]
      GROUP_CONTINUOUS_COHOMOLOGY_CLASS_EQ_ID) THEN
    MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                   `krull_topology(k:B ring,c:C ring) (j:B->C)`;
                   `(unit_group (c:C ring),\n x. group_zpow
                     (unit_group c) x n)`;
                   `\f x. (f:C->C) x`; `2`]
      GROUP_CONTINUOUS_COBOUNDARIES_SUBSET_COCYCLES) THEN
    ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION;
                 DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(fun th ->
      FIRST_ASSUM(fun th' -> ASSUME_TAC(MATCH_MP th th'))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
    GALOIS_GROUP_LEVEL_INFLATION_RESTRICTION_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_KERNEL_GEN] THEN
  DISCH_THEN(MP_TAC o SPEC `(right_coset
     (subgroup_generated
      (FST(group_cochains
           (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n) 2))
        (group_cocycles (quotient_group
                         (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n)
           (group_quotient_action (\f x. (f:C->C) x)) 2))
     (group_coboundaries
      (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n)
        (group_quotient_action (\f x. (f:C->C) x)) 2)
     (group_carry_cocycle
      (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       (subgroup_generated (unit_group (c:C ring))
       (group_invariants
         (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
           (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:C->C) x)),
      \n x. group_zpow (unit_group c) x n) s ((j:B->C) w)))` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

let FIELD_CARRY_POW_IDENTITY = prove
 (`!(r:A ring) x y n i j.
        field r /\ x IN ring_carrier r /\ ~(x = ring_0 r) /\
        y IN ring_carrier r /\ i < n /\ j < n
        ==> ring_mul r (ring_pow r y j)
              (ring_mul r (ring_inv r (ring_pow r x ((i + j) MOD n)))
                 (ring_pow r x i)) =
            ring_mul r (ring_pow r (ring_mul r y (ring_inv r x)) j)
              (if n <= i + j then ring_pow r x n else ring_1 r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit r (x:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV_POW; RING_MUL_POW; RING_INV] THEN
  ABBREV_TAC `xv = ring_inv r (x:A)` THEN
  SUBGOAL_THEN `(xv:A) IN ring_carrier r /\ ring_mul r xv x = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "xv" THEN ASM_SIMP_TAC[RING_INV; RING_MUL_LINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ring_mul (r:A ring) (ring_pow r (xv:A) m) (ring_pow r x m) = ring_1 r`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GSYM RING_MUL_POW] THEN
    ASM_REWRITE_TAC[RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m z. z IN ring_carrier r
          ==> ring_mul r (ring_mul r z (ring_pow r xv m)) (ring_pow r x m) =
              (z:A)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW; RING_MUL] THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `(i + j) MOD n = (i + j) - n` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow r (x:A) i =
      ring_mul r (ring_pow r x ((i + j) - n)) (ring_pow r x (n - j)) /\
      ring_pow r (x:A) n =
      ring_mul r (ring_pow r x j) (ring_pow r x (n - j))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN CONJ_TAC THEN AP_TERM_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; RING_1; RING_MUL_ASSOC; RING_MUL_LID];
    SUBGOAL_THEN `(i + j) MOD n = i + j` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow r xv (i + j) = ring_mul r (ring_pow r xv j)
      (ring_pow r (xv:A) i)`
    SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_SIMP_TAC[RING_POW_ADD]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_MUL; RING_1; RING_MUL_RID]]);;

let GALOIS_GROUP_LEVEL_CARRY_KUMMER_COBOUNDARY = prove
 (`!(j:B->C) k c e s a alpha.
     galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j /\
     s IN group_carrier
            (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
               (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                           c) I))) /\
     subgroup_generated
       (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
          (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       {s} =
     quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
       (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)) /\
     alpha IN ring_carrier c /\ ~(alpha = ring_0 c) /\
     ring_pow c alpha
       (CARD(group_carrier
               (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
                  (group_carrier(galois_group(subfield_generated c
                                                (e:C->bool),c) I))))) = a
     ==> group_coboundary (galois_group(k,c) j)
           (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x) 1
           (RESTRICTION (group_tuples (galois_group(k,c) j) 1)
              (\t. ring_pow c alpha
                     (group_cyclic_index
                        (quotient_group
                           (galois_group(k:B ring,c:C ring) (j:B->C))
                           (group_carrier(galois_group(subfield_generated c
                                                         (e:C->bool),c) I)))
                        s
                        (right_coset (galois_group(k,c) j)
                           (group_carrier(galois_group(subfield_generated c
                                            (e:C->bool),c:C ring) I))
                           (t 0))))) =
         RESTRICTION (group_tuples (galois_group(k,c) j) 2)
           (\t. ring_mul c
                  (ring_pow c (ring_mul c (t 0 alpha) (ring_inv c alpha))
                     (group_cyclic_index
                        (quotient_group
                           (galois_group(k:B ring,c:C ring) (j:B->C))
                           (group_carrier(galois_group(subfield_generated c
                                                         (e:C->bool),c) I)))
                        s
                        (right_coset (galois_group(k,c) j)
                           (group_carrier(galois_group(subfield_generated c
                                            (e:C->bool),c:C ring) I))
                           (t 1))))
                  (group_carry_cocycle
                     (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
                        (group_carrier(galois_group(subfield_generated c
                                                      (e:C->bool),c) I)))
                     (subgroup_generated (unit_group (c:C ring))
                        (group_invariants
                          (subgroup_generated
                             (galois_group(k:B ring,c) (j:B->C))
                             (group_carrier(galois_group(subfield_generated c
                                                           (e:C->bool),c) I)))
                          (unit_group c,\n x. group_zpow (unit_group c) x n)
                          (\f x. (f:C->C) x)),
                      \n x. group_zpow (unit_group c) x n) s a
                     (right_coset (galois_group(k,c) j)
                        (group_carrier(galois_group(subfield_generated c
                                         (e:C->bool),c:C ring) I)) o t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
    GALOIS_GROUP_LEVEL_QUOTIENT_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(quotient_group
                                     (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I))))`
       ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS o check
     (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                    "isomorphic_group" with Failure _ -> false)) THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS] o
      check (fun th -> try fst(dest_const(rator(rator(concl th)))) = "IN" &&
        can (find_term (fun t -> try fst(dest_const t) =
          "finite_galois_subfields" with Failure _ -> false)) (concl th)
        with Failure _ -> false)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I))`;
     `s:(C->C)->bool`] GROUP_CYCLIC_INDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  ABBREV_TAC `nn =
              CARD(group_carrier(quotient_group
                                 (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I))))` THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k:B ring,c:C ring) (j:B->C))
        ==> right_coset (galois_group(k,c) j)
          (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                      c:C ring) I)) g IN
            group_carrier(quotient_group
                          (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `t:num->C->C` THEN
  ASM_CASES_TAC
   `(t:num->C->C) IN group_tuples (galois_group(k:B ring,c:C ring) (j:B->C)) 2`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[RESTRICTION; group_coboundary; ARITH_RULE `SUC 1 = 2`]] THEN
  SUBGOAL_THEN
   `(t:num->C->C) 0 IN group_carrier(galois_group(k:B ring,c:C ring) j) /\
    t 1 IN group_carrier(galois_group(k,c) (j:B->C))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(t:num->C->C) IN group_tuples (galois_group(k:B ring,c:C ring)
                   (j:B->C)) 2` THEN
    REWRITE_TAC[IN_GROUP_TUPLES] THEN MESON_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                 `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)`;
                 `\f x. (f:C->C) x`;
                 `RESTRICTION (group_tuples (galois_group(k:B ring,c:C ring)
                     (j:B->C)) 1)
                    (\t. ring_pow c (alpha:C)
                       (group_cyclic_index
                        (quotient_group (galois_group(k:B ring,
                                                      c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I))) s
                         (right_coset (galois_group(k,c) j)
                          (group_carrier(galois_group(subfield_generated c
                                                      (e:C->bool),c:C ring)
                                         I)) (t 0))))`;
                 `t:num->C->C`] GROUP_COBOUNDARY_1_APPLY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
                   `(unit_group (c:C ring),\n x. group_zpow
                     (unit_group c) x n)`;
                   `1`] GROUP_COCHAINS) THEN
    REWRITE_TAC[REWRITE_RULE[group_module] GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [X_GEN_TAC `u:num->C->C` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; FST; UNIT_GROUP; IN_ELIM_THM] THEN
      MATCH_MP_TAC RING_UNIT_POW THEN ASM_SIMP_TAC[FIELD_UNIT];
      MAP_EVERY X_GEN_TAC [`u:num->C->C`; `v:num->C->C`] THEN
      DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ARITH_RULE `0 < 1`] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`galois_group(k:B ring,c:C ring) (j:B->C)`; `1`;
                     `u:num->C->C`; `v:num->C->C`] GROUP_TUPLES_AGREE) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k:B ring,c:C ring) (j:B->C))
        ==> (\i:num. g) IN group_tuples (galois_group(k,c) j) 1`
  ASSUME_TAC THENL [SIMP_TAC[IN_GROUP_TUPLES]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; UNIT_GROUP] THEN
  SUBGOAL_THEN
   `(right_coset (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                 c:C ring) I)) o t)
    IN group_tuples (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I))) 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GROUP_TUPLES; o_THM] THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "right_coset"
                               with Failure _ -> false)) (concl th))) THEN
    UNDISCH_TAC `(t:num->C->C) IN group_tuples (galois_group(k:B ring,c:C ring)
                   (j:B->C)) 2` THEN
    REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_carry_cocycle; RESTRICTION; o_THM] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; UNIT_GROUP] THEN
  SUBGOAL_THEN
   `right_coset (galois_group(k:B ring,c:C ring) (j:B->C))
    (group_carrier(galois_group(subfield_generated c (e:C->bool),c:C ring) I))
      (group_mul (galois_group(k,c) j) (t 0) (t 1)) =
    group_mul (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
     (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
      (right_coset (galois_group(k,c) j)
       (group_carrier(galois_group(subfield_generated c (e:C->bool),c:C ring)
                      I)) ((t:num->C->C) 0))
      (right_coset (galois_group(k,c) j)
       (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                   c:C ring) I)) (t 1))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC QUOTIENT_GROUP_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `ring_homomorphism(c,c) ((t:num->C->C) 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `a:C`)) THEN
  MATCH_MP_TAC FIELD_CARRY_POW_IDENTITY THEN ASM_SIMP_TAC[] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let PADIC_ROOTS_OF_UNITY_LEVEL_CARRY_BRAUER = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) N t s.
     prime q /\ finite_extension(padic_number_field q,k) h /\
     algebraic_extension(k,c) j /\ algebraically_closed_field c /\
     galois_extension(k,c) j /\ 0 < N /\ ~(extension_degree(k,(
                         subfield_generated c (IMAGE j (ring_carrier k)
                               UNION {x | x IN ring_carrier c /\ ring_pow
                                     c x (q EXP N - 1) = ring_1 c}))) j =
             1) /\
     t IN ring_carrier(subring_generated k {x | integral_element
                   (padic_integer_ring q,k)
                   (h o padic_integer_inclusion q) x}) /\ maximal_ideal
       (subring_generated k {x | integral_element (padic_integer_ring q,k)
              (h o padic_integer_inclusion q) x}) (ideal_generated
             (subring_generated k {x | integral_element
                    (padic_integer_ring q,k)
                    (h o padic_integer_inclusion q) x}) {t}) /\
     s IN group_carrier(quotient_group (galois_group(k,c) j) (
                     group_carrier(galois_group((subfield_generated c
                                     (IMAGE j (ring_carrier k) UNION
                                      {x | x IN ring_carrier c /\ ring_pow
                                       c x (q EXP N - 1) = ring_1 c})),c)
                         I))) /\ subgroup_generated (quotient_group
             (galois_group(k,c) j) (group_carrier(galois_group(
                               (subfield_generated c (IMAGE j
                                      (ring_carrier k) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I)))
       {s} = (quotient_group (galois_group(k,c) j) (group_carrier(
                         galois_group((subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))
     ==> right_coset
           (subgroup_generated (FST(group_cochains (quotient_group
                              (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                              subgroup_generated (unit_group c)
                              (group_invariants (subgroup_generated
                                     (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                     c,\n x. group_zpow (unit_group c) x n)
                               (\f x. f x)), \n x. group_zpow
                              (unit_group c) x n) 2))
              (group_cocycles (quotient_group (galois_group(k,c) j)
                     (group_carrier(galois_group((subfield_generated c
                                        (IMAGE j (ring_carrier k) UNION
                                         {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                     subgroup_generated (unit_group c) (group_invariants
                           (subgroup_generated (galois_group(k,c) j)
                            (group_carrier(galois_group((
                                          subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                 c,\n x. group_zpow (unit_group c) x n)
                           (\f x. f x)), \n x. group_zpow (unit_group c) x
                     n) (group_quotient_action (\f x. f x)) 2))
           (group_coboundaries (quotient_group (galois_group(k,c) j)
                  (group_carrier(galois_group((subfield_generated c
                                     (IMAGE j (ring_carrier k) UNION
                                      {x | x IN ring_carrier c /\ ring_pow
                                       c x (q EXP N - 1) = ring_1 c})),c)
                         I))) (subgroup_generated (unit_group c)
                  (group_invariants (subgroup_generated
                         (galois_group(k,c) j) (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x)), \n x. group_zpow (unit_group c) x n)
            (group_quotient_action (\f x. f x)) 2)
           (group_carry_cocycle (quotient_group (galois_group(k,c) j)
                  (group_carrier(galois_group((subfield_generated c
                                     (IMAGE j (ring_carrier k) UNION
                                      {x | x IN ring_carrier c /\ ring_pow
                                       c x (q EXP N - 1) = ring_1 c})),c)
                         I))) (subgroup_generated (unit_group c)
                  (group_invariants (subgroup_generated
                         (galois_group(k,c) j) (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x)), \n x. group_zpow (unit_group c) x n) s
            (j t)) IN
         group_carrier(FST(group_cohomology (quotient_group
                             (galois_group(k,c) j) (group_carrier(
                                         galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                             subgroup_generated (unit_group c) (
                                   group_invariants (subgroup_generated
                                         (galois_group(k,c) j) (
                                          group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                         c,\n x. group_zpow (unit_group c)
                                         x n) (\f x. f x)), \n x.
                             group_zpow (unit_group c) x n)
                       (group_quotient_action (\f x. f x)) 2)) /\
         ~((group_continuous_inflation (galois_group(k,c) j)
            (krull_topology(k,c) j) (group_carrier(galois_group(
                              (subfield_generated c (IMAGE j
                                     (ring_carrier k) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I))
            (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)
            2) (right_coset
           (subgroup_generated (FST(group_cochains (quotient_group
                              (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                              subgroup_generated (unit_group c)
                              (group_invariants (subgroup_generated
                                     (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                     c,\n x. group_zpow (unit_group c) x n)
                               (\f x. f x)), \n x. group_zpow
                              (unit_group c) x n) 2))
              (group_cocycles (quotient_group (galois_group(k,c) j)
                     (group_carrier(galois_group((subfield_generated c
                                        (IMAGE j (ring_carrier k) UNION
                                         {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                     subgroup_generated (unit_group c) (group_invariants
                           (subgroup_generated (galois_group(k,c) j)
                            (group_carrier(galois_group((
                                          subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                 c,\n x. group_zpow (unit_group c) x n)
                           (\f x. f x)), \n x. group_zpow (unit_group c) x
                     n) (group_quotient_action (\f x. f x)) 2))
           (group_coboundaries (quotient_group (galois_group(k,c) j)
                  (group_carrier(galois_group((subfield_generated c
                                     (IMAGE j (ring_carrier k) UNION
                                      {x | x IN ring_carrier c /\ ring_pow
                                       c x (q EXP N - 1) = ring_1 c})),c)
                         I))) (subgroup_generated (unit_group c)
                  (group_invariants (subgroup_generated
                         (galois_group(k,c) j) (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x)), \n x. group_zpow (unit_group c) x n)
            (group_quotient_action (\f x. f x)) 2)
           (group_carry_cocycle (quotient_group (galois_group(k,c) j)
                  (group_carrier(galois_group((subfield_generated c
                                     (IMAGE j (ring_carrier k) UNION
                                      {x | x IN ring_carrier c /\ ring_pow
                                       c x (q EXP N - 1) = ring_1 c})),c)
                         I))) (subgroup_generated (unit_group c)
                  (group_invariants (subgroup_generated
                         (galois_group(k,c) j) (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x)), \n x. group_zpow (unit_group c) x n) s
            (j t))) = group_id(FST(group_continuous_cohomology
                         (galois_group(k,c) j) (krull_topology(k,c) j)
                         (unit_group c,\n x. group_zpow (unit_group c) x n)
                         (\f x. f x) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `N:num`] PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension(k:B ring,c:C ring) j /\ field(c:C ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring)
               (j:B->C)`; `(unit_group (c:C ring),\n x. group_zpow
                     (unit_group c) x n)`; `(\f x. (f:C->C) x)`;
               `(group_carrier(galois_group((subfield_generated (c:C ring)
                                   (IMAGE (j:B->C)
                                    (ring_carrier (k:B ring)) UNION
                                    {x | x IN ring_carrier c /\ ring_pow c
                                     x (q EXP N - 1) = ring_1 c})),c) I))`]
    GROUP_MODULE_QUOTIENT_GROUP) THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,c:C ring)
               (j:B->C)`; `(unit_group (c:C ring),\n x. group_zpow
                     (unit_group c) x n)`; `(\f x. (f:C->C) x)`;
               `(group_carrier(galois_group((subfield_generated (c:C ring)
                                   (IMAGE (j:B->C)
                                    (ring_carrier (k:B ring)) UNION
                                    {x | x IN ring_carrier c /\ ring_pow c
                                     x (q EXP N - 1) = ring_1 c})),c) I))`]
    GROUP_INVARIANTS_QUOTIENT_GROUP_INVARIANTS) THEN
  SUBGOAL_THEN `(group_carrier(galois_group((subfield_generated (c:C ring)
                            (IMAGE (j:B->C) (ring_carrier (k:B ring))
                             UNION {x | x IN ring_carrier c /\ ring_pow c
                                   x (q EXP N - 1) = ring_1 c})),c) I))
    normal_subgroup_of (galois_group(k:B ring,c:C ring) (j:B->C))`
    (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(
                      subfield_generated (c:C ring) (IMAGE (j:B->C)
                            (ring_carrier (k:B ring)) UNION {x | x IN
                                  ring_carrier c /\ ring_pow c x
                                  (q EXP N - 1) = ring_1 c}))`]
      GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; FST; SND] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `field(k:B ring) /\ (t:B) IN ring_carrier k /\ ~(t = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
     [UNDISCH_TAC `field_extension(k:B ring,c:C ring) j` THEN
      SIMP_TAC[field_extension];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(padic_integer_ring q,k:B ring)
        ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
         padic_integer_inclusion q)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `padic_number_field q` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
        REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                    RING_MONOMORPHISM_FRACTIONATE];
        UNDISCH_TAC `finite_extension(padic_number_field q,k:B ring)
                       (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
        SIMP_TAC[finite_extension; field_extension;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_CLOSURE_SUBRING) THEN
    MP_TAC(ISPECL [`q:num`; `k:B ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->B`]
      PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`;
      `{x | integral_element (padic_integer_ring q,k:B ring)
             ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
              padic_integer_inclusion q) x}`; `t:B`]
      DVR_SUBRING_UNIFORMIZER) THEN
    SUBGOAL_THEN
     `(t:B) IN {x | integral_element (padic_integer_ring q,k:B ring)
             ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
              padic_integer_inclusion q) x}`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(t:B) IN ring_carrier(subring_generated (k:B ring)
            {x | integral_element (padic_integer_ring q,k) (
                   (h:((num->int->bool)#(num->int->bool)->bool)->B) o
                   padic_integer_inclusion q) x})` THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(quotient_group
                 (galois_group(k:B ring,c:C ring) (j:B->C)) (group_carrier(
                             galois_group((subfield_generated (c:C ring)
                                         (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))) /\
    (j:B->C) t IN group_invariants (quotient_group
            (galois_group(k:B ring,c:C ring) (j:B->C)) (group_carrier(
                        galois_group((subfield_generated (c:C ring)
                                    (IMAGE (j:B->C)
                                     (ring_carrier (k:B ring)) UNION
                                     {x | x IN ring_carrier c /\ ring_pow
                                      c x (q EXP N - 1) = ring_1 c})),c) I)))
      (subgroup_generated (unit_group c) (group_invariants (
                   subgroup_generated
                   (galois_group(k:B ring,c:C ring) (j:B->C)) (
                         group_carrier(galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))
             (unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)
             (\f x. (f:C->C) x)), \n x. group_zpow (unit_group c) x n)
      (group_quotient_action (\f x. (f:C->C) x))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(
                        subfield_generated (c:C ring) (IMAGE (j:B->C)
                              (ring_carrier (k:B ring)) UNION {x | x IN
                                    ring_carrier c /\ ring_pow c x
                                    (q EXP N - 1) = ring_1 c}))`]
        GALOIS_GROUP_LEVEL_QUOTIENT_ISOMORPHIC) THEN
      ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
      DISCH_THEN(fun th ->
              REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_FINITENESS th]) THEN
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS] o
        check (fun th -> try fst(dest_const(rator(rator(concl th)))) = "IN" &&
                             can (find_term (fun t -> try fst(dest_const t) =
                               "finite_galois_subfields" with Failure _ ->
                                 false))
                               (concl th) with Failure _ -> false)) THEN
      SIMP_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
      MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`]
        GROUP_INVARIANTS_GALOIS_UNIT_GROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN EXISTS_TAC `t:B` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `(quotient_group
                     (galois_group(k:B ring,c:C ring) (j:B->C))
                     (group_carrier(galois_group((subfield_generated
                                        (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))`;
               `(subgroup_generated (unit_group c) (group_invariants
                       (subgroup_generated
                        (galois_group(k:B ring,c:C ring) (j:B->C))
                        (group_carrier(galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                             (c:C ring),\n x. group_zpow (unit_group c) x
                             n) (\f x. (f:C->C) x)), \n x. group_zpow
                 (unit_group c) x n)`;
               `(group_quotient_action (\f x. (f:C->C) x))`;
               `s:(C->C)->bool`;
                 `(j:B->C) t`] GROUP_CARRY_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
                 `N:num`; `t:B`; `s:(C->C)->bool`]
    PADIC_ROOTS_OF_UNITY_LEVEL_CARRY_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(right_coset (subgroup_generated (FST(group_cochains
                            (quotient_group
                             (galois_group(k:B ring,c:C ring) (j:B->C))
                             (group_carrier(galois_group((
                                          subfield_generated (c:C ring)
                                          (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                  subgroup_generated (unit_group c)
                                  (group_invariants (subgroup_generated
                                         (galois_group(k:B ring,c:C ring)
                                          (j:B->C)) (group_carrier(
                                          galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                         (c:C ring),\n x. group_zpow
                                         (unit_group c) x n)
                                   (\f x. (f:C->C) x)), \n x. group_zpow
                                  (unit_group c) x n) 2)) (group_cocycles
                      (quotient_group
                       (galois_group(k:B ring,c:C ring) (j:B->C))
                       (group_carrier(galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                            subgroup_generated (unit_group c) (
                                  group_invariants (subgroup_generated
                                        (galois_group(k:B ring,c:C ring)
                                         (j:B->C)) (group_carrier(
                                          galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                        (c:C ring),\n x. group_zpow
                                        (unit_group c) x n)
                                  (\f x. (f:C->C) x)), \n x. group_zpow
                            (unit_group c) x n)
                      (group_quotient_action (\f x. (f:C->C) x)) 2))
          (group_coboundaries (quotient_group
                 (galois_group(k:B ring,c:C ring) (j:B->C)) (group_carrier(
                             galois_group((subfield_generated (c:C ring)
                                         (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                 subgroup_generated (unit_group c) (group_invariants
                       (subgroup_generated
                        (galois_group(k:B ring,c:C ring) (j:B->C))
                        (group_carrier(galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                             (c:C ring),\n x. group_zpow (unit_group c) x
                             n) (\f x. (f:C->C) x)), \n x. group_zpow
                 (unit_group c) x n)
           (group_quotient_action (\f x. (f:C->C) x)) 2) (
                group_carry_cocycle (quotient_group
                      (galois_group(k:B ring,c:C ring) (j:B->C))
                      (group_carrier(galois_group((subfield_generated
                                         (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                      subgroup_generated (unit_group c) (group_invariants
                            (subgroup_generated
                             (galois_group(k:B ring,c:C ring) (j:B->C))
                             (group_carrier(galois_group((
                                          subfield_generated (c:C ring)
                                          (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                  (c:C ring),\n x. group_zpow
                                  (unit_group c) x n) (\f x. (f:C->C) x)),
                      \n x. group_zpow (unit_group c) x n)
                (s:(C->C)->bool) ((j:B->C) t))) IN group_carrier(
          FST(group_cohomology (quotient_group
                    (galois_group(k:B ring,c:C ring) (j:B->C)) (
                          group_carrier(galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                    subgroup_generated (unit_group c) (group_invariants
                          (subgroup_generated
                           (galois_group(k:B ring,c:C ring) (j:B->C))
                           (group_carrier(galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                (c:C ring),\n x. group_zpow (unit_group c)
                                x n) (\f x. (f:C->C) x)), \n x. group_zpow
                    (unit_group c) x n)
              (group_quotient_action (\f x. (f:C->C) x)) 2))` ASSUME_TAC
    THENL
   [MP_TAC(ISPECL [`integer_ring`; `(quotient_group
                      (galois_group(k:B ring,c:C ring) (j:B->C))
                      (group_carrier(galois_group((subfield_generated
                                         (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))`;
                `(subgroup_generated (unit_group c) (group_invariants
                        (subgroup_generated
                         (galois_group(k:B ring,c:C ring) (j:B->C))
                         (group_carrier(galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                              (c:C ring),\n x. group_zpow (unit_group c) x
                              n) (\f x. (f:C->C) x)), \n x. group_zpow
                  (unit_group c) x n)`;
                `(group_quotient_action (\f x. (f:C->C) x))`; `2`]
      CARRIER_GROUP_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `group_carry_cocycle (quotient_group
            (galois_group(k:B ring,c:C ring) (j:B->C)) (group_carrier(
                        galois_group((subfield_generated (c:C ring)
                                    (IMAGE (j:B->C)
                                     (ring_carrier (k:B ring)) UNION
                                     {x | x IN ring_carrier c /\ ring_pow
                                      c x (q EXP N - 1) = ring_1 c})),c) I)))
      (subgroup_generated (unit_group c) (group_invariants (
                   subgroup_generated
                   (galois_group(k:B ring,c:C ring) (j:B->C)) (
                         group_carrier(galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))
             (unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)
             (\f x. (f:C->C) x)), \n x. group_zpow (unit_group c) x n)
      (s:(C->C)->bool) ((j:B->C) t)` THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_monomorphism] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                         "group_monomorphism" with Failure _ -> false)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID)
    (MP_TAC o SPECL [`(right_coset (subgroup_generated (FST(group_cochains
                                   (quotient_group (
                                          galois_group(k:B ring,c:C ring)
                                          (j:B->C)) (group_carrier(
                                          galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                         subgroup_generated (unit_group c)
                                         (group_invariants (
                                          subgroup_generated (
                                          galois_group(k:B ring,c:C ring)
                                          (j:B->C)) (group_carrier(
                                          galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          (c:C ring),\n x. group_zpow
                                          (unit_group c) x n)
                                          (\f x. (f:C->C) x)), \n x.
                                         group_zpow (unit_group c) x n) 2))
                       (group_cocycles (quotient_group
                              (galois_group(k:B ring,c:C ring) (j:B->C))
                              (group_carrier(galois_group((
                                          subfield_generated (c:C ring)
                                          (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                              subgroup_generated (unit_group c)
                              (group_invariants (subgroup_generated
                                     (galois_group(k:B ring,c:C ring)
                                      (j:B->C)) (group_carrier(
                                          galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                     (c:C ring),\n x. group_zpow
                                     (unit_group c) x n)
                               (\f x. (f:C->C) x)), \n x. group_zpow
                              (unit_group c) x n)
                        (group_quotient_action (\f x. (f:C->C) x)) 2))
                 (group_coboundaries (quotient_group
                        (galois_group(k:B ring,c:C ring) (j:B->C))
                        (group_carrier(galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                        subgroup_generated (unit_group c) (
                              group_invariants (subgroup_generated
                                    (galois_group(k:B ring,c:C ring)
                                     (j:B->C)) (group_carrier(galois_group(
                                          (subfield_generated (c:C ring)
                                          (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                    (c:C ring),\n x. group_zpow
                                    (unit_group c) x n) (\f x. (f:C->C) x))
                          , \n x. group_zpow (unit_group c) x n)
                  (group_quotient_action (\f x. (f:C->C) x)) 2)
                 (group_carry_cocycle (quotient_group
                        (galois_group(k:B ring,c:C ring) (j:B->C))
                        (group_carrier(galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                        subgroup_generated (unit_group c) (
                              group_invariants (subgroup_generated
                                    (galois_group(k:B ring,c:C ring)
                                     (j:B->C)) (group_carrier(galois_group(
                                          (subfield_generated (c:C ring)
                                          (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                    (c:C ring),\n x. group_zpow
                                    (unit_group c) x n) (\f x. (f:C->C) x))
                          , \n x. group_zpow (unit_group c) x n)
                  (s:(C->C)->bool) ((j:B->C) t)))`; `group_id(FST(
                       group_cohomology (quotient_group
                             (galois_group(k:B ring,c:C ring) (j:B->C))
                             (group_carrier(galois_group((
                                          subfield_generated (c:C ring)
                                          (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                             subgroup_generated (unit_group c) (
                                   group_invariants (subgroup_generated
                                         (galois_group(k:B ring,c:C ring)
                                          (j:B->C)) (group_carrier(
                                          galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                         (c:C ring),\n x. group_zpow
                                         (unit_group c) x n)
                                   (\f x. (f:C->C) x)), \n x. group_zpow
                             (unit_group c) x n)
                       (group_quotient_action (\f x. (f:C->C) x)) 2))`]))
      THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  MP_TAC(ISPECL [`integer_ring`; `(quotient_group
                     (galois_group(k:B ring,c:C ring) (j:B->C))
                     (group_carrier(galois_group((subfield_generated
                                        (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))`;
               `(subgroup_generated (unit_group c) (group_invariants
                       (subgroup_generated
                        (galois_group(k:B ring,c:C ring) (j:B->C))
                        (group_carrier(galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                             (c:C ring),\n x. group_zpow (unit_group c) x
                             n) (\f x. (f:C->C) x)), \n x. group_zpow
                 (unit_group c) x n)`;
               `(group_quotient_action (\f x. (f:C->C) x))`; `2`]
    GROUP_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    REWRITE_TAC[el 3 ths] THEN
    MP_TAC(SPEC `group_carry_cocycle (quotient_group
                 (galois_group(k:B ring,c:C ring) (j:B->C)) (group_carrier(
                             galois_group((subfield_generated (c:C ring)
                                         (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                 subgroup_generated (unit_group c) (group_invariants
                       (subgroup_generated
                        (galois_group(k:B ring,c:C ring) (j:B->C))
                        (group_carrier(galois_group((subfield_generated
                                          (c:C ring) (IMAGE (j:B->C)
                                          (ring_carrier (k:B ring)) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                             (c:C ring),\n x. group_zpow (unit_group c) x
                             n) (\f x. (f:C->C) x)), \n x. group_zpow
                 (unit_group c) x n) (s:(C->C)->bool) ((j:B->C) t)`
             (el 4 ths))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;
