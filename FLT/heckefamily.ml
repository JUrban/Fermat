(* ========================================================================= *)
(* Hecke families. Over a homomorphism iota from Gam to G, a family is a     *)
(* finite index set K with maps delta : K -> G, act : K -> Gam -> K and eta  *)
(* : K -> Gam -> Gam satisfying the transport law delta k * iota g =         *)
(* iota(eta k g) * delta(act k g), and its operator is T f g = sum over k of *)
(* f(eta k g). Composites are families, and T of a composite is the iterated *)
(* T; two distinct families with equally many cosets, each coset of the      *)
(* first inside one of the second, have the same T on homomorphisms; hence a *)
(* commutation criterion. The file needs Library/grouptheory.ml.             *)
(*                                                                           *)
(*   hecke_family, hecke_family_distinct and hecke_family_t: the families.   *)
(*                                                                           *)
(*   HECKE_FAMILY_COMP and HECKE_FAMILY_T_COMP: composites.                  *)
(*                                                                           *)
(*   HECKE_FAMILY_DISTINCT_ACT and HECKE_FAMILY_SAME_COSETS_TRANSPORT:       *)
(*   distinct families.                                                      *)
(*                                                                           *)
(*   HECKE_FAMILY_T_EQ_OF_SAME_COSETS and HECKE_FAMILY_T_COMM: the           *)
(*   comparison and the commutation criterion.                               *)
(* ========================================================================= *)

needs "Library/grouptheory.ml";;

(* ------------------------------------------------------------------------- *)
(* The families. hecke_family (Gam,G,iota) K delta act eta: iota is a        *)
(* homomorphism, K is finite, delta k lies in G, act k g in K and eta k g in *)
(* Gam, and delta k * iota g = iota(eta k g) * delta(act k g).               *)
(* hecke_family_distinct: delta k = iota g * delta k' forces k = k'.         *)
(* hecke_family_t V K eta f g: the sum over k in K of f(eta k g). For        *)
(* distinct families the permutation property of act follows from finiteness *)
(* (HECKE_FAMILY_DISTINCT_ACT).                                              *)
(* ------------------------------------------------------------------------- *)

let hecke_family = new_definition
 `hecke_family (Gam:A group,G:B group,iota:A->B) (K:C->bool) (delta:C->B)
               (act:C->A->C) (eta:C->A->A) <=>
        group_homomorphism (Gam,G) iota /\ FINITE K /\
        (!k. k IN K ==> delta k IN group_carrier G) /\
        (!k g. k IN K /\ g IN group_carrier Gam
               ==> act k g IN K /\ eta k g IN group_carrier Gam) /\
        (!k g. k IN K /\ g IN group_carrier Gam
               ==> group_mul G (delta k) (iota g) =
                   group_mul G (iota(eta k g)) (delta(act k g)))`;;

let hecke_family_distinct = new_definition
 `hecke_family_distinct (Gam:A group,G:B group,iota:A->B) (K:C->bool)
                        (delta:C->B) <=>
        !k k' g. k IN K /\ k' IN K /\ g IN group_carrier Gam /\
                 delta k = group_mul G (iota g) (delta k')
                 ==> k = k'`;;

let hecke_family_t = new_definition
 `hecke_family_t (V:D group) (K:C->bool) (eta:C->A->A) (f:A->D) g =
        group_sum V K (\k. f(eta k g))`;;

(* ------------------------------------------------------------------------- *)
(* Composites. On K CROSS K', delta (k,k') = delta' k' * delta k, act (k,k') *)
(* g = (act k g, act' k' (eta k g)) and eta (k,k') g = eta' k' (eta k g)     *)
(* give a family (HECKE_FAMILY_COMP, by associativity), and for f mapping    *)
(* Gam into an abelian group V its T is T(T' f) (HECKE_FAMILY_T_COMP,        *)
(* ABELIAN_GROUP_SUM_SUM_PRODUCT).                                           *)
(* ------------------------------------------------------------------------- *)

let HECKE_FAMILY_COMP = prove
 (`!(Gam:A group) (G:B group) iota (K:C->bool) delta act eta
    (K':E->bool) delta' act' eta'.
        hecke_family (Gam,G,iota) K delta act eta /\
        hecke_family (Gam,G,iota) K' delta' act' eta'
        ==> hecke_family (Gam,G,iota) (K CROSS K')
             (\p. group_mul G (delta' (SND p)) (delta (FST p)))
             (\p g. (act (FST p) g,act' (SND p) (eta (FST p) g)))
             (\p g. eta' (SND p) (eta (FST p) g))`,
  REWRITE_TAC[hecke_family; FORALL_PAIR_THM; IN_CROSS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[FINITE_CROSS; GROUP_MUL] THEN
  MAP_EVERY X_GEN_TAC [`k:C`; `k':E`; `g:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier Gam ==> (iota:A->B) x IN group_carrier G`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:C->A->C) k g IN K /\ (eta:C->A->A) k g IN group_carrier Gam`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(act':E->A->E) k' (eta k g) IN K' /\
    (eta':E->A->A) k' ((eta:C->A->A) k g) IN group_carrier Gam`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL]);;

let HECKE_FAMILY_T_COMP = prove
 (`!(Gam:A group) (G:B group) iota (V:D group) (K:C->bool) delta act eta
    (K':E->bool) delta' act' eta' f g.
        hecke_family (Gam,G,iota) K delta act eta /\
        hecke_family (Gam,G,iota) K' delta' act' eta' /\
        abelian_group V /\
        (!x. x IN group_carrier Gam ==> f x IN group_carrier V) /\
        g IN group_carrier Gam
        ==> hecke_family_t V K eta (hecke_family_t V K' eta' f) g =
            hecke_family_t V (K CROSS K')
              (\p g. eta' (SND p) (eta (FST p) g)) f g`,
  REWRITE_TAC[hecke_family; hecke_family_t] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:D group`; `K:C->bool`; `\k:C. (K':E->bool)`;
                 `\(k:C) (k':E).
                    (f:A->D) ((eta':E->A->A) k' ((eta:C->A->A) k g))`]
    ABELIAN_GROUP_SUM_SUM_PRODUCT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM CROSS] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM]);;

(* ------------------------------------------------------------------------- *)
(* Distinct families. GROUP_MUL_EQ_TRANSPORT: x a = b c and y a = d c give x *)
(* = (b d^-1) y. For a distinct family, k |-> act k g is injective, since    *)
(* delta k1 and delta k2 then differ by iota(eta k1 g (eta k2 g)^-1), so it  *)
(* permutes the finite K (HECKE_FAMILY_DISTINCT_ACT).                        *)
(* HECKE_FAMILY_SAME_COSETS_TRANSPORT: if delta2 j = iota e * delta k and    *)
(* delta2 j' = iota e' * delta(act k g) with D2 distinct and iota injective, *)
(* then act2 j g = j' and eta2 j g = e (eta k g) e'^-1, comparing the two    *)
(* transport laws.                                                           *)
(* ------------------------------------------------------------------------- *)

let GROUP_MUL_EQ_TRANSPORT = prove
 (`!(G:B group) x y a b c d.
        x IN group_carrier G /\ y IN group_carrier G /\
        a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G /\ d IN group_carrier G /\
        group_mul G x a = group_mul G b c /\ group_mul G y a = group_mul G d c
        ==> x = group_mul G (group_mul G b (group_inv G d)) y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `G:B group` GROUP_MUL_RCANCEL_IMP) THEN
  EXISTS_TAC `a:B` THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                                GROUP_MUL_LID]);;

let HECKE_FAMILY_DISTINCT_ACT = prove
 (`!(Gam:A group) (G:B group) iota (K:C->bool) delta act eta g.
        hecke_family (Gam,G,iota) K delta act eta /\
        hecke_family_distinct (Gam,G,iota) K delta /\
        g IN group_carrier Gam
        ==> (!k1 k2. k1 IN K /\ k2 IN K /\ act k1 g = act k2 g ==> k1 = k2) /\
            IMAGE (\k. act k g) K = K`,
  REWRITE_TAC[hecke_family; hecke_family_distinct] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier Gam ==> (iota:A->B) x IN group_carrier G`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`k1:C`; `k2:C`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      type_of(lhs(snd(dest_imp(snd(strip_forall(concl th)))))) = `:C`)) THEN
    EXISTS_TAC
     `group_mul Gam ((eta:C->A->A) k1 g) (group_inv Gam (eta k2 g))` THEN
    SUBGOAL_THEN
     `(eta:C->A->A) k1 g IN group_carrier Gam /\
      (eta:C->A->A) k2 g IN group_carrier Gam /\
      (act:C->A->C) k1 g IN K`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    FIRST_ASSUM((fun th ->
      REWRITE_TAC[MATCH_MP (CONJUNCT2(REWRITE_RULE[GROUP_HOMOMORPHISM] th))
       (CONJ (ASSUME `(eta:C->A->A) k1 g IN group_carrier Gam`)
             (MATCH_MP GROUP_INV
               (ASSUME `(eta:C->A->A) k2 g IN group_carrier Gam`)))]) o
      check (fun th -> concl th =
        `group_homomorphism (Gam:A group,G:B group) iota`)) THEN
    FIRST_ASSUM((fun th ->
      REWRITE_TAC[MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_INV th)
       (ASSUME `(eta:C->A->A) k2 g IN group_carrier Gam`)]) o
      check (fun th -> concl th =
        `group_homomorphism (Gam:A group,G:B group) iota`)) THEN
    MATCH_MP_TAC GROUP_MUL_EQ_TRANSPORT THEN
    MAP_EVERY EXISTS_TAC
     [`(iota:A->B) g`; `(delta:C->B) ((act:C->A->C) k1 g)`] THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN BETA_TAC THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let HECKE_FAMILY_SAME_COSETS_TRANSPORT = prove
 (`!(Gam:A group) (G:B group) iota (K:C->bool) delta act eta
    (K2:E->bool) delta2 act2 eta2 k g j j' e e'.
        group_monomorphism (Gam,G) iota /\
        hecke_family (Gam,G,iota) K delta act eta /\
        hecke_family (Gam,G,iota) K2 delta2 act2 eta2 /\
        hecke_family_distinct (Gam,G,iota) K2 delta2 /\
        k IN K /\ g IN group_carrier Gam /\
        j IN K2 /\ e IN group_carrier Gam /\
        delta2 j = group_mul G (iota e) (delta k) /\
        j' IN K2 /\ e' IN group_carrier Gam /\
        delta2 j' = group_mul G (iota e') (delta(act k g))
        ==> act2 j g = j' /\
            eta2 j g = group_mul Gam (group_mul Gam e (eta k g))
                                     (group_inv Gam e')`,
  REWRITE_TAC[hecke_family; hecke_family_distinct; group_monomorphism] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier Gam ==> (iota:A->B) x IN group_carrier G`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:C->A->C) k g IN K /\ (eta:C->A->A) k g IN group_carrier Gam /\
    (act2:E->A->E) j g IN K2 /\ (eta2:E->A->A) j g IN group_carrier Gam`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `x = group_mul Gam (group_mul Gam (e:A) ((eta:C->A->A) k g))
                      (group_inv Gam e')` THEN
  SUBGOAL_THEN `(x:A) IN group_carrier Gam` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:A->B) e IN group_carrier G /\ (iota:A->B) e' IN group_carrier G /\
    (iota:A->B) ((eta:C->A->A) k g) IN group_carrier G /\
    (iota:A->B) ((eta2:E->A->A) j g) IN group_carrier G /\
    (iota:A->B) x IN group_carrier G /\ (iota:A->B) g IN group_carrier G /\
    (delta2:E->B) j' IN group_carrier G /\
    (delta2:E->B) ((act2:E->A->E) j g) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G ((delta2:E->B) j) ((iota:A->B) g) =
    group_mul G (iota x) (delta2 j')`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "x" THEN
    SUBGOAL_THEN
     `(delta:C->B) k IN group_carrier G /\
      (delta:C->B) ((act:C->A->C) k g) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP (CONJUNCT2(REWRITE_RULE[GROUP_HOMOMORPHISM] th))
       (CONJ (MATCH_MP GROUP_MUL (CONJ (ASSUME `(e:A) IN group_carrier Gam`)
               (ASSUME `(eta:C->A->A) k g IN group_carrier Gam`)))
             (MATCH_MP GROUP_INV (ASSUME `(e':A) IN group_carrier Gam`)))] THEN
      REWRITE_TAC[MATCH_MP (CONJUNCT2(REWRITE_RULE[GROUP_HOMOMORPHISM] th))
       (CONJ (ASSUME `(e:A) IN group_carrier Gam`)
             (ASSUME `(eta:C->A->A) k g IN group_carrier Gam`))] THEN
      REWRITE_TAC[MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_INV th)
       (ASSUME `(e':A) IN group_carrier Gam`)]) THEN
    TRANS_TAC EQ_TRANS
     `group_mul G ((iota:A->B) e)
        (group_mul G ((delta:C->B) k) ((iota:A->B) g))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC]; ALL_TAC] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(k:C) IN K`) (ASSUME `(g:A) IN group_carrier Gam`))]) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `act:C->A->C`)) (concl th) &&
        is_eq(snd(dest_imp(snd(strip_forall(concl th))))))) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `(delta2:E->B) j`)) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `(delta2:E->B) j'`)) THEN
  SUBGOAL_THEN
   `group_mul G ((iota:A->B) ((eta2:E->A->A) j g))
     ((delta2:E->B) ((act2:E->A->E) j g)) =
    group_mul G (iota x) (delta2 j')`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) = `group_mul G ((delta2:E->B) j) ((iota:A->B) g)`)) THEN
    CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `act2:E->A->E`)) (concl th) &&
        is_eq(snd(dest_imp(snd(strip_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      type_of(lhs(snd(dest_imp(snd(strip_forall(concl th)))))) = `:E`)) THEN
    EXISTS_TAC `group_mul Gam (group_inv Gam ((eta2:E->A->A) j g)) x` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP (CONJUNCT2(REWRITE_RULE[GROUP_HOMOMORPHISM] th))
       (CONJ (MATCH_MP GROUP_INV
               (ASSUME `(eta2:E->A->A) j g IN group_carrier Gam`))
             (ASSUME `(x:A) IN group_carrier Gam`))] THEN
      REWRITE_TAC[MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_INV th)
       (ASSUME `(eta2:E->A->A) j g IN group_carrier Gam`)]) THEN
    MATCH_MP_TAC(ISPEC `G:B group` GROUP_MUL_LCANCEL_IMP) THEN
    EXISTS_TAC `(iota:A->B) ((eta2:E->A->A) j g)` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID];
    DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      type_of(lhs(snd(dest_imp(snd(strip_forall(concl th)))))) = `:A`)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPEC `G:B group` GROUP_MUL_RCANCEL_IMP) THEN
    EXISTS_TAC `(delta2:E->B) j'` THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM((fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> concl th = `(act2:E->A->E) j g = j'`)) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The comparison and the commutation criterion.                             *)
(* ABELIAN_GROUP_SUM_TELESCOPE_PERMUTE: if c k = a k + b k - a(s k) for a    *)
(* permutation s of the finite K, then the sums of c and b agree.            *)
(* HECKE_FAMILY_T_EQ_OF_SAME_COSETS: D and D2 distinct, iota injective, CARD *)
(* K2 = CARD K, and each delta k equal to some delta2 k2 up to a left factor *)
(* iota e; Skolemizing gives bij and eps, bij is injective (D distinct) and  *)
(* so onto K2, and by the transport lemma the terms of T2 f g reindexed by   *)
(* bij telescope over the permutation k |-> act k g of K.                    *)
(* HECKE_FAMILY_T_COMM: for families D and D' whose two composites are       *)
(* distinct, and each coset of D' delta' k' delta k inside one of the form   *)
(* delta j delta' j', T and T' commute on homomorphisms (HECKE_FAMILY_T_COMP *)
(* twice and the comparison).                                                *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_SUM_TELESCOPE_PERMUTE = prove
 (`!(V:D group) (K:C->bool) a b c s.
        abelian_group V /\ FINITE K /\
        (!k. k IN K ==> a k IN group_carrier V /\ b k IN group_carrier V) /\
        (!k. k IN K ==> s k IN K) /\
        (!k1 k2. k1 IN K /\ k2 IN K /\ s k1 = s k2 ==> k1 = k2) /\
        (!k. k IN K ==> c k = group_mul V (group_mul V (a k) (b k))
                                          (group_inv V (a(s k))))
        ==> group_sum V K c = group_sum V K b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (s:C->C) K = K` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum V K (\k. (a:C->D) ((s:C->C) k)) = group_sum V K a`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC
      (RAND_CONV o LAND_CONV o ONCE_DEPTH_CONV) [SYM th]) o
      check (fun th -> concl th = `IMAGE (s:C->C) K = K`)) THEN
    MP_TAC(ISPECL [`V:D group`; `s:C->C`; `a:C->D`; `K:C->bool`]
      GROUP_SUM_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum V K (\k. group_mul V (group_mul V ((a:C->D) k) (b k))
                                   (group_inv V (a((s:C->C) k))))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_MUL o
    lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_MUL; GROUP_INV] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_MUL o
    lhand o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_INV o
    rand o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul V (group_sum V K (a:C->D)) (group_sum V K (b:C->D)) =
    group_mul V (group_sum V K b) (group_sum V K a)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[abelian_group; GROUP_SUM]; ALL_TAC] THEN
  SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_SUM; GROUP_INV; GROUP_MUL_RINV;
           GROUP_MUL_RID]);;

let GROUP_MUL_EQ_LSOLVE = prove
 (`!(G:B group) x y b d.
        x IN group_carrier G /\ y IN group_carrier G /\
        b IN group_carrier G /\ d IN group_carrier G /\
        group_mul G b x = group_mul G d y
        ==> x = group_mul G (group_mul G (group_inv G b) d) y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `G:B group` GROUP_MUL_LCANCEL_IMP) THEN
  EXISTS_TAC `b:B` THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
               GROUP_MUL_LID]);;

let HECKE_FAMILY_T_EQ_OF_SAME_COSETS = prove
 (`!(Gam:A group) (G:B group) iota (V:D group) (K:C->bool) delta act eta
    (K2:E->bool) delta2 act2 eta2 f g.
        group_monomorphism (Gam,G) iota /\
        hecke_family (Gam,G,iota) K delta act eta /\
        hecke_family_distinct (Gam,G,iota) K delta /\
        hecke_family (Gam,G,iota) K2 delta2 act2 eta2 /\
        hecke_family_distinct (Gam,G,iota) K2 delta2 /\
        CARD K2 = CARD K /\
        (!k. k IN K
             ==> ?k2 e. k2 IN K2 /\ e IN group_carrier Gam /\
                        delta2 k2 = group_mul G (iota e) (delta k)) /\
        abelian_group V /\ group_homomorphism (Gam,V) f /\
        g IN group_carrier Gam
        ==> hecke_family_t V K2 eta2 f g = hecke_family_t V K eta f g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_forall(concl th) && can (find_term is_exists) (concl th))) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`bij:C->E`; `eps:C->A`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Gam:A group`; `G:B group`; `iota:A->B`; `K:C->bool`;
                 `delta:C->B`; `act:C->A->C`; `eta:C->A->A`; `g:A`]
    HECKE_FAMILY_DISTINCT_ACT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(K:C->bool) /\ FINITE(K2:E->bool) /\
    (!x:A. x IN group_carrier Gam ==> (iota:A->B) x IN group_carrier G) /\
    (!k. k IN K ==> (delta:C->B) k IN group_carrier G) /\
    (!k. k IN K ==> (act:C->A->C) k g IN K /\
                    (eta:C->A->A) k g IN group_carrier Gam) /\
    (!x:A. x IN group_carrier Gam ==> (f:A->D) x IN group_carrier V)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[hecke_family; group_monomorphism;
      GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k1 k2. k1 IN K /\ k2 IN K /\ (bij:C->E) k1 = bij k2 ==> k1 = k2`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`k1:C`; `k2:C`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[hecke_family_distinct] o
      check (fun th -> concl th =
        `hecke_family_distinct (Gam:A group,G:B group,iota:A->B) (K:C->bool)
           delta`)) THEN
    EXISTS_TAC `group_mul Gam (group_inv Gam ((eps:C->A) k1)) (eps k2)` THEN
    SUBGOAL_THEN
     `(eps:C->A) k1 IN group_carrier Gam /\
      (eps:C->A) k2 IN group_carrier Gam /\
      (delta2:E->B) ((bij:C->E) k1) = group_mul G (iota(eps k1)) (delta k1) /\
      (delta2:E->B) ((bij:C->E) k2) = group_mul G (iota(eps k2)) (delta k2)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    FIRST_ASSUM((fun th ->
      REWRITE_TAC[MATCH_MP (CONJUNCT2(REWRITE_RULE[GROUP_HOMOMORPHISM]
                   (CONJUNCT1(REWRITE_RULE[group_monomorphism] th))))
       (CONJ (MATCH_MP GROUP_INV
               (ASSUME `(eps:C->A) k1 IN group_carrier Gam`))
             (ASSUME `(eps:C->A) k2 IN group_carrier Gam`))] THEN
      REWRITE_TAC[MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_INV
        (CONJUNCT1(REWRITE_RULE[group_monomorphism] th)))
       (ASSUME `(eps:C->A) k1 IN group_carrier Gam`)]) o
      check (fun th -> concl th =
        `group_monomorphism (Gam:A group,G:B group) iota`)) THEN
    MATCH_MP_TAC GROUP_MUL_EQ_LSOLVE THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(delta2:E->B) ((bij:C->E) k1)`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(delta2:E->B) ((bij:C->E) k2)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (bij:C->E) K = K2` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS `CARD(K:C->bool)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_family_t] THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
    [SYM th]) o check (fun th -> concl th = `IMAGE (bij:C->E) K = K2`)) THEN
  MP_TAC(ISPECL [`V:D group`; `bij:C->E`;
                 `\k. (f:A->D) ((eta2:E->A->A) k g)`; `K:C->bool`]
    GROUP_SUM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
  MATCH_MP_TAC ABELIAN_GROUP_SUM_TELESCOPE_PERMUTE THEN
  MAP_EVERY EXISTS_TAC
   [`\k. (f:A->D) ((eps:C->A) k)`; `\k. (act:C->A->C) k g`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `k:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(eps:C->A) k IN group_carrier Gam /\
    (eps:C->A) ((act:C->A->C) k g) IN group_carrier Gam`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Gam:A group`; `G:B group`; `iota:A->B`; `K:C->bool`;
                 `delta:C->B`; `act:C->A->C`; `eta:C->A->A`; `K2:E->bool`;
                 `delta2:E->B`; `act2:E->A->E`; `eta2:E->A->A`; `k:C`; `g:A`;
                 `(bij:C->E) k`; `(bij:C->E) ((act:C->A->C) k g)`;
                 `(eps:C->A) k`; `(eps:C->A) ((act:C->A->C) k g)`]
    HECKE_FAMILY_SAME_COSETS_TRANSPORT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  FIRST_ASSUM((fun th -> ASM_SIMP_TAC[GROUP_MUL; GROUP_INV;
    CONJUNCT2(REWRITE_RULE[GROUP_HOMOMORPHISM] th);
    MATCH_MP GROUP_HOMOMORPHISM_INV th]) o
    check (fun th -> concl th =
      `group_homomorphism (Gam:A group,V:D group) f`)));;

let HECKE_FAMILY_T_COMM = prove
 (`!(Gam:A group) (G:B group) iota (V:D group) (K:C->bool) delta act eta
    (K':E->bool) delta' act' eta' f g.
        group_monomorphism (Gam,G) iota /\
        hecke_family (Gam,G,iota) K delta act eta /\
        hecke_family (Gam,G,iota) K' delta' act' eta' /\
        (!k1 k1' k2 k2' e.
            k1 IN K /\ k1' IN K' /\ k2 IN K /\ k2' IN K' /\
            e IN group_carrier Gam /\
            group_mul G (delta' k1') (delta k1) =
            group_mul G (iota e) (group_mul G (delta' k2') (delta k2))
            ==> k1 = k2 /\ k1' = k2') /\
        (!k1 k1' k2 k2' e.
            k1 IN K /\ k1' IN K' /\ k2 IN K /\ k2' IN K' /\
            e IN group_carrier Gam /\
            group_mul G (delta k1) (delta' k1') =
            group_mul G (iota e) (group_mul G (delta k2) (delta' k2'))
            ==> k1 = k2 /\ k1' = k2') /\
        (!k k'. k IN K /\ k' IN K'
                ==> ?j j' e. j IN K /\ j' IN K' /\ e IN group_carrier Gam /\
                             group_mul G (delta j) (delta' j') =
                             group_mul G (iota e)
                              (group_mul G (delta' k') (delta k))) /\
        abelian_group V /\ group_homomorphism (Gam,V) f /\
        g IN group_carrier Gam
        ==> hecke_family_t V K eta (hecke_family_t V K' eta' f) g =
            hecke_family_t V K' eta' (hecke_family_t V K eta f) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:A. x IN group_carrier Gam ==> (f:A->D) x IN group_carrier V) /\
    FINITE(K:C->bool) /\ FINITE(K':E->bool)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[hecke_family; GROUP_HOMOMORPHISM; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Gam:A group`; `G:B group`; `iota:A->B`; `V:D group`;
                 `K:C->bool`; `delta:C->B`; `act:C->A->C`; `eta:C->A->A`;
                 `K':E->bool`; `delta':E->B`; `act':E->A->E`;
                 `eta':E->A->A`; `f:A->D`; `g:A`] HECKE_FAMILY_T_COMP) THEN
  MP_TAC(ISPECL [`Gam:A group`; `G:B group`; `iota:A->B`; `V:D group`;
                 `K':E->bool`; `delta':E->B`; `act':E->A->E`;
                 `eta':E->A->A`; `K:C->bool`; `delta:C->B`; `act:C->A->C`;
                 `eta:C->A->A`; `f:A->D`; `g:A`] HECKE_FAMILY_T_COMP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`Gam:A group`; `G:B group`; `iota:A->B`; `V:D group`;
    `(K:C->bool) CROSS (K':E->bool)`;
    `\p:C#E. group_mul G ((delta':E->B) (SND p)) ((delta:C->B) (FST p))`;
    `\(p:C#E) (g:A). ((act:C->A->C) (FST p) g,
                      (act':E->A->E) (SND p) ((eta:C->A->A) (FST p) g))`;
    `\(p:C#E) (g:A). (eta':E->A->A) (SND p) ((eta:C->A->A) (FST p) g)`;
    `(K':E->bool) CROSS (K:C->bool)`;
    `\p:E#C. group_mul G ((delta:C->B) (SND p)) ((delta':E->B) (FST p))`;
    `\(p:E#C) (g:A). ((act':E->A->E) (FST p) g,
                      (act:C->A->C) (SND p) ((eta':E->A->A) (FST p) g))`;
    `\(p:E#C) (g:A). (eta:C->A->A) (SND p) ((eta':E->A->A) (FST p) g)`;
    `f:A->D`; `g:A`] HECKE_FAMILY_T_EQ_OF_SAME_COSETS) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_THEN
   `!k1 k1' k2 k2' e.
       k1 IN K /\ k1' IN K' /\ k2 IN K /\ k2' IN K' /\
       e IN group_carrier Gam /\
       group_mul G ((delta':E->B) k1') ((delta:C->B) k1) =
       group_mul G ((iota:A->B) e) (group_mul G (delta' k2') (delta k2))
       ==> k1 = k2 /\ k1' = k2'` (fun th1 ->
  UNDISCH_THEN
   `!k1 k1' k2 k2' e.
       k1 IN K /\ k1' IN K' /\ k2 IN K /\ k2' IN K' /\
       e IN group_carrier Gam /\
       group_mul G ((delta:C->B) k1) ((delta':E->B) k1') =
       group_mul G ((iota:A->B) e) (group_mul G (delta k2) (delta' k2'))
       ==> k1 = k2 /\ k1' = k2'` (fun th2 ->
    ASM_SIMP_TAC[HECKE_FAMILY_COMP; CARD_CROSS] THEN
    ASSUME_TAC th1 THEN ASSUME_TAC th2)) THEN
  REWRITE_TAC[hecke_family_distinct; FORALL_PAIR_THM; IN_CROSS; PAIR_EQ;
              EXISTS_PAIR_THM] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[];
    ARITH_TAC;
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[]]);;
