(* ========================================================================= *)
(* The boundary congruence of T_l: for l prime, l not dividing N and l = 1   *)
(* mod N, T_l f - (l + 1) f is parabolic on Gamma_H(N), and the same on      *)
(* Gamma_0(N) when l = 1 mod t for every t with t^2 dividing N. The transfer *)
(* is evaluated over the orbits of a parabolic u on the cosets: the coset of *)
(* the upper group is split off (COHCARRIER_HECKE_T_SPLIT_UPPER) and the     *)
(* other l cosets are either all fixed by u or one orbit of length l         *)
(* (LEFT_COSET_POW_ORBIT, GROUP_TRANSFER_ELEMENT_POW_SUM). The file needs    *)
(* FLT/cohparanorm.ml and FLT/cohcarrier_base.ml.                            *)
(*                                                                           *)
(*   GROUP_TRANSFER_ELEMENT_POW_SUM, ABELIAN_GROUP_SUM_INJECTIVE_NUMSEG      *)
(*   and LEFT_COSET_POW_ORBIT: orbits.                                       *)
(*                                                                           *)
(*   COHCARRIER_HECKE_COSET_REP and COHCARRIER_HECKE_T_SPLIT_UPPER: the      *)
(*   cosets of the upper group.                                              *)
(*                                                                           *)
(*   COHCARRIER_HECKE_PARABOLIC_TERM_FIXED and                               *)
(*   COHCARRIER_HECKE_PARABOLIC_TERM_MOVED: the terms.                       *)
(*                                                                           *)
(*   COHCARRIER_HECKE_T_SIGN_UNIP, COHCARRIER_HECKE_T_NEG_ONE and            *)
(*   COHCARRIER_HECKE_T_APPLY_PARABOLIC: T_l on parabolic elements.          *)
(*                                                                           *)
(*   COHCARRIER_HECKE_T_SUB_SMUL_MEM_PARABOLIC_HOMS_GAMMA_H and              *)
(*   COHCARRIER_HECKE_T_SUB_SMUL_MEM_PARABOLIC_HOMS_TOP: the main            *)
(*   statements.                                                             *)
(* ========================================================================= *)

needs "FLT/cohparanorm.ml";;
needs "FLT/cohcarrier_base.ml";;

(* ------------------------------------------------------------------------- *)
(* Orbits. GROUP_TRANSFER_ELEMENT_POW_SUM: for a subgroup h of G, g in G, a  *)
(* coset X and f multiplicative on h, the sum over i < k of f of the         *)
(* transfer element of g at g^i X is f of the transfer element of g^k at X   *)
(* (from GROUP_TRANSFER_ELEMENT_MUL, as in                                   *)
(* GROUP_TRANSFER_SUM_EQ_ID_OF_POWERS).                                      *)
(* ABELIAN_GROUP_SUM_INJECTIVE_NUMSEG: a finite sum over a set of n elements *)
(* is the sum over i < n along an injective enumeration.                     *)
(* LEFT_COSET_POW_ORBIT: for u in h and a coset X other than h no power u^d  *)
(* with 0 < d < n fixes, the cosets u^i X avoid h and are distinct for i <   *)
(* n. ABELIAN_GROUP_HOMOMORPHISM_CONJ: a homomorphism to an abelian group is *)
(* constant on conjugacy classes.                                            *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSFER_ELEMENT_POW_SUM = prove
 (`!G (h:K->bool) (V:B group) f g X k.
        h subgroup_of G /\ abelian_group V /\ g IN group_carrier G /\
        X IN {left_coset G x h |x| x IN group_carrier G} /\
        (!x. x IN h ==> f x IN group_carrier V) /\
        (!x y. x IN h /\ y IN h
               ==> f(group_mul G x y) = group_mul V (f x) (f y))
        ==> group_sum V {i | i < k}
              (\i. f(group_transfer_element G g
                       (left_coset G (group_pow G g i) X))) =
            f(group_transfer_element G (group_pow G g k) X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `cs = {left_coset G x h |x| x IN group_carrier (G:K group)}` THEN
  SUBGOAL_THEN
   `!X. X IN cs ==> (X:K->bool) SUBSET group_carrier G`
  ASSUME_TAC THENL
   [EXPAND_TAC "cs" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LEFT_COSET THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g' Y. g' IN group_carrier G /\ Y IN cs
           ==> left_coset G g' Y IN cs /\
               group_transfer_element G g' Y IN (h:K->bool)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g':K`; `Y:K->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g':K`; `Y:K->bool`]
      GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `f(group_id G:K) = group_id (V:B group)` ASSUME_TAC THENL
   [SUBGOAL_THEN `group_id G IN (h:K->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_LID_UNIQUE THEN EXISTS_TAC `(f:K->B)(group_id G)` THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`group_id G:K`; `group_id G:K`] o
      check (fun th -> is_forall(concl th) &&
        is_forall(snd(dest_forall(concl th))) &&
        can (find_term ((=) `group_mul (V:B group)`)) (concl th))) THEN
    REWRITE_TAC[ASSUME `group_id G IN (h:K->bool)`] THEN
    REWRITE_TAC[MATCH_MP GROUP_MUL_LID (ISPEC `G:K group` GROUP_ID)] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[NUMSEG_CLAUSES_LT; GROUP_SUM_CLAUSES_EXISTS; group_pow] THEN
    SUBGOAL_THEN
     `group_transfer_element G (group_id G) X = group_id (G:K group)`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[group_transfer_element] THEN
    SUBGOAL_THEN `(@y. y IN X) IN group_carrier (G:K group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GROUP_TRANSFER_ELEMENT]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; LEFT_COSET_ID; GROUP_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (g:K) k IN group_carrier G /\
    left_coset G (group_pow G g k) X IN cs /\
    group_transfer_element G g (left_coset G (group_pow G g k) X) IN
    (h:K->bool) /\
    group_transfer_element G (group_pow G g k) X IN h`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `p /\ (p ==> q /\ (q ==> r) /\ s) ==> p /\ q /\ r /\ s`) THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  REWRITE_TAC[NUMSEG_CLAUSES_LT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{i:num | i < k}` THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; LT_REFL] THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_sum")) (lhs(concl th)))) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`;
                 `group_pow G (g:K) k`; `X:K->bool`]
    GROUP_TRANSFER_ELEMENT_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[group_pow] THEN
  CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) && is_forall(snd(dest_forall(concl th))) &&
    can (find_term ((=) `group_mul (V:B group)`)) (concl th))) THEN
  ASM_REWRITE_TAC[]);;

let ABELIAN_GROUP_SUM_INJECTIVE_NUMSEG = prove
 (`!(V:B group) (S:C->bool) q w n.
        abelian_group V /\ FINITE S /\ CARD S = n /\
        (!i. i < n ==> q i IN S) /\
        (!i j. i < n /\ j < n /\ q i = q j ==> i = j)
        ==> group_sum V S w = group_sum V {i | i < n} (\i. w(q i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num->C`; `{i:num | i < n}`] CARD_IMAGE_INJ) THEN
  MP_TAC(ISPECL [`V:B group`; `q:num->C`; `w:C->B`; `{i:num | i < n}`]
    GROUP_SUM_IMAGE) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; CARD_NUMSEG_LT] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `IMAGE (q:num->C) {i | i < n} = S` SUBST1_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`q:num->C`; `{i:num | i < n}`] CARD_IMAGE_INJ) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; CARD_NUMSEG_LT] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

let LEFT_COSET_POW_ORBIT = prove
 (`!G (h:K->bool) u X n.
        h subgroup_of G /\ u IN h /\
        X IN {left_coset G x h |x| x IN group_carrier G} /\ ~(X = h) /\
        (!d. 0 < d /\ d < n ==> ~(left_coset G (group_pow G u d) X = X))
        ==> (!i. left_coset G (group_pow G u i) X IN
                 {left_coset G x h |x| x IN group_carrier G} DELETE h) /\
            (!i j. i < n /\ j < n /\
                   left_coset G (group_pow G u i) X =
                   left_coset G (group_pow G u j) X ==> i = j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `(u:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `X IN {left_coset G x h |x| x IN group_carrier (G:K group)}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:K` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~((x:K) IN h)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LEFT_COSET_EQ_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. left_coset G (group_pow G u i) (left_coset G x h) =
        left_coset G (group_mul G (group_pow G u i) x) (h:K->bool)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC LEFT_COSET_LEFT_COSET THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN ASM_REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `group_mul G (group_pow G u i) (x:K)` THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_POW];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ_SUBGROUP; GROUP_MUL; GROUP_POW] THEN
    DISCH_TAC THEN UNDISCH_TAC `~((x:K) IN h)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(x:K) = group_mul G (group_inv G (group_pow G u i))
                         (group_mul G (group_pow G u i) x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_LID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; IN_SUBGROUP_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC WLOG_LE THEN CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  REWRITE_TAC[LE_EXISTS] THEN DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
  STRIP_TAC THEN ASM_CASES_TAC `d = 0` THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:num` o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `left_coset G (group_pow G u d) (left_coset G x h) =
    left_coset G (group_inv G (group_pow G u i))
     (left_coset G (group_pow G (u:K) (i + d)) (left_coset G x h))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`group_inv G (group_pow G u i):K`;
                   `group_mul G (group_pow G u (i + d)) x:K`; `h:K->bool`]
      LEFT_COSET_LEFT_COSET) THEN
    ANTS_TAC THENL
      [ASM_SIMP_TAC[GROUP_POW; GROUP_INV; GROUP_MUL];
       DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV;
                 GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`group_inv G (group_pow G u i):K`;
                 `group_mul G (group_pow G u i) x:K`; `h:K->bool`]
    LEFT_COSET_LEFT_COSET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW; GROUP_INV; GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV; GROUP_MUL_LINV;
               GROUP_MUL_LID]);;

let ABELIAN_GROUP_HOMOMORPHISM_CONJ = prove
 (`!G V (f:A->B) g x.
        group_homomorphism(G,V) f /\ abelian_group V /\
        g IN group_carrier G /\ x IN group_carrier G
        ==> f(group_mul G g (group_mul G x (group_inv G g))) = f x /\
            f(group_mul G (group_inv G g) (group_mul G x g)) = f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[GROUP_HOMOMORPHISM]
   (ASSUME `group_homomorphism(G,V) (f:A->B)`)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV
   (ASSUME `group_homomorphism(G,V) (f:A->B)`)) THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  SUBGOAL_THEN `(f:A->B) g IN group_carrier V /\ f x IN group_carrier V`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul V ((f:A->B) x) (group_inv V (f g)) =
    group_mul V (group_inv V (f g)) (f x) /\
    group_mul V ((f:A->B) x) (f g) = group_mul V (f g) (f x)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_TAC `abelian_group(V:B group)` THEN
    REWRITE_TAC[abelian_group] THEN ASM_SIMP_TAC[GROUP_INV];
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LINV;
                 GROUP_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The cosets of the upper group K = Gamma_H(M) n Gamma^0(l) in Gamma_H(M).  *)
(* COHCARRIER_GAMMA_H_CLOSED and COHCARRIER_H1_HOMOMORPHISM_FACTS: closure   *)
(* of Gamma_H(M) and the homomorphism facts for f in H1.                     *)
(* COHCARRIER_HECKE_COSET_REP: for a coset X with representative r (the      *)
(* choice @y. y IN X of group_transfer_element), X = K exactly when r is in  *)
(* K, g X = X exactly when r^-1 g r is in K, and then the transfer element   *)
(* of g at X is r^-1 g r. COHCARRIER_HECKE_T_SPLIT_UPPER: for g in K, T_l f  *)
(* g is f(cohcarrier_conj_upper l g) plus the sum over the l other cosets    *)
(* (the index is l + 1, COHCARRIER_INDEX_GAMMA_H_UPPER_PRIME).               *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_GAMMA_H_CLOSED = prove
 (`!M (H:int->bool).
        H subgroup_of unit_group(integer_mod_ring M)
        ==> cohcarrier_gamma_h M H SUBSET
            group_carrier(special_linear_group integer_ring) /\
            (!x y. x IN cohcarrier_gamma_h M H /\ y IN cohcarrier_gamma_h M H
                   ==> group_mul (special_linear_group integer_ring) x y IN
                       cohcarrier_gamma_h M H) /\
            (!x. x IN cohcarrier_gamma_h M H
                 ==> group_inv (special_linear_group integer_ring) x IN
                     cohcarrier_gamma_h M H) /\
            (!x n. x IN cohcarrier_gamma_h M H
                   ==> group_pow (special_linear_group integer_ring) x n IN
                       cohcarrier_gamma_h M H)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP COHCARRIER_GAMMA_H_SUBGROUP) THEN
  REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2`; `n:num`] THEN DISCH_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN ASM_SIMP_TAC[group_pow]);;

let COHCARRIER_H1_HOMOMORPHISM_FACTS = prove
 (`!r M (H:int->bool) (V:B group) (e:R->B->B) f.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> abelian_group V /\
            (!x. x IN cohcarrier_gamma_h M H ==> f x IN group_carrier V) /\
            (!x y. x IN cohcarrier_gamma_h M H /\ y IN cohcarrier_gamma_h M H
                   ==> f(group_mul (special_linear_group integer_ring) x y) =
                       group_mul V (f x) (f y)) /\
            (!x n. x IN cohcarrier_gamma_h M H
                   ==> f(group_pow (special_linear_group integer_ring) x n) =
                       group_pow V (f x) n) /\
            (!g x. g IN cohcarrier_gamma_h M H /\ x IN cohcarrier_gamma_h M H
                   ==> f(group_mul (special_linear_group integer_ring) g
                          (group_mul (special_linear_group integer_ring) x
                            (group_inv (special_linear_group integer_ring)
                               g))) = f x /\
                       f(group_mul (special_linear_group integer_ring)
                          (group_inv (special_linear_group integer_ring) g)
                          (group_mul (special_linear_group integer_ring)
                             x g)) = f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> UNDISCH_TAC
   `f IN group_carrier(FST(cohcarrier_h1 M H (V:B group,e:R->B->B)))` THEN
   REWRITE_TAC[th; IN_ELIM_THM; FST]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(V:B group)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:R ring`; `V:B group`; `e:R->B->B`]
      MODULE_IMP_ABELIAN_GROUP) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`; `V:B group`; `f:int^2^2->B`]
   ABELIAN_GROUP_HOMOMORPHISM_CONJ) THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW th) THEN
    MP_TAC(REWRITE_RULE[GROUP_HOMOMORPHISM] th)) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; GROUP_POW_SUBGROUP_GENERATED;
               SUBSET; FORALL_IN_IMAGE]);;

let COHCARRIER_HECKE_COSET_REP = prove
 (`!M (H:int->bool) l g X.
        H subgroup_of unit_group(integer_mod_ring M) /\
        g IN cohcarrier_gamma_h M H /\
        X IN {left_coset (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h M H)) x
                (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) |x|
              x IN cohcarrier_gamma_h M H}
        ==> (@y. y IN X) IN cohcarrier_gamma_h M H /\
            (X = cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l <=>
             (@y. y IN X) IN
             cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) /\
            (left_coset (subgroup_generated
                           (special_linear_group integer_ring)
                           (cohcarrier_gamma_h M H)) g X = X <=>
             group_mul (special_linear_group integer_ring)
              (group_inv (special_linear_group integer_ring) (@y. y IN X))
              (group_mul (special_linear_group integer_ring) g
                 (@y. y IN X)) IN
             cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) /\
            (left_coset (subgroup_generated
                           (special_linear_group integer_ring)
                           (cohcarrier_gamma_h M H)) g X = X
             ==> group_transfer_element
                   (subgroup_generated (special_linear_group integer_ring)
                      (cohcarrier_gamma_h M H)) g X =
                 group_mul (special_linear_group integer_ring)
                  (group_inv (special_linear_group integer_ring)
                     (@y. y IN X))
                  (group_mul (special_linear_group integer_ring) g
                     (@y. y IN X)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h M (H:int->bool))) =
    cohcarrier_gamma_h M H /\
    group_mul(subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H)) =
    group_mul (special_linear_group integer_ring) /\
    group_inv(subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H)) =
    group_inv (special_linear_group integer_ring) /\
    group_id(subgroup_generated (special_linear_group integer_ring)
               (cohcarrier_gamma_h M H)) =
    group_id (special_linear_group integer_ring) /\
    (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) subgroup_of
    subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M H)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP;
                 COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC `G = subgroup_generated (special_linear_group integer_ring)
                    (cohcarrier_gamma_h M (H:int->bool))` THEN
  ABBREV_TAC
    `K = cohcarrier_gamma_h M (H:int->bool) INTER
         cohcarrier_gamma0_upper l` THEN
  SUBGOAL_THEN `(K:int^2^2->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `X IN {left_coset G x K | x | x IN cohcarrier_gamma_h M (H:int->bool)}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:(int^2^2)group`; `K:int^2^2->bool`; `x:int^2^2`]
    LEFT_COSET_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `X:int^2^2->bool`)) THEN
  ABBREV_TAC `y = @y. y IN left_coset G x (K:int^2^2->bool)` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `left_coset G (y:int^2^2) K`)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(g:int^2^2) IN group_carrier G /\ y IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `left_coset G g (left_coset G y K) =
    left_coset G (group_mul G g y) (K:int^2^2->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LEFT_COSET_LEFT_COSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:(int^2^2)group`; `K:int^2^2->bool`;
                   `group_id G:int^2^2`; `y:int^2^2`] LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_ID; LEFT_COSET_ID] THEN
    SUBGOAL_THEN
     `(y:int^2^2) IN group_carrier (special_linear_group integer_ring)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MESON_TAC[];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:(int^2^2)group`; `K:int^2^2->bool`;
                   `y:int^2^2`; `group_mul G g y:int^2^2`] LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MESON_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[group_transfer_element; th]) THEN
    ASM_REWRITE_TAC[]]);;

let COHCARRIER_HECKE_T_SPLIT_UPPER = prove
 (`!r M (H:int->bool) l (V:B group) (e:R->B->B) f g.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e))) /\
        prime l /\ ~(l divides M) /\
        g IN cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l
        ==> FINITE
             ({left_coset (subgroup_generated
                             (special_linear_group integer_ring)
                             (cohcarrier_gamma_h M H)) x
                 (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) |x|
               x IN cohcarrier_gamma_h M H} DELETE
              (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l)) /\
            CARD
             ({left_coset (subgroup_generated
                             (special_linear_group integer_ring)
                             (cohcarrier_gamma_h M H)) x
                 (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) |x|
               x IN cohcarrier_gamma_h M H} DELETE
              (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l)) = l /\
            cohcarrier_hecke_t M H l (V,e) f g =
            group_mul V (f(cohcarrier_conj_upper l g))
             (group_sum V
               ({left_coset (subgroup_generated
                               (special_linear_group integer_ring)
                               (cohcarrier_gamma_h M H)) x
                   (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) |x|
                 x IN cohcarrier_gamma_h M H} DELETE
                (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l))
               (\X. f(cohcarrier_conj_upper l
                       (group_transfer_element
                         (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h M H)) g X))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_H1_HOMOMORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `H:int->bool`; `l:num`]
    COHCARRIER_HECKE_T_COSETS) THEN
  MP_TAC(ISPECL [`M:num`; `H:int->bool`; `l:num`]
    COHCARRIER_INDEX_GAMMA_H_UPPER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_INTER]) THEN
  ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY] THEN
  ABBREV_TAC
   `cs = {left_coset (subgroup_generated
                        (special_linear_group integer_ring)
                        (cohcarrier_gamma_h M H)) x
            (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) |x|
          x IN cohcarrier_gamma_h M (H:int->bool)}` THEN
  DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) IN
    (cs:(int^2^2->bool)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "cs" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `group_id(special_linear_group integer_ring):int^2^2` THEN
    MP_TAC(ISPECL [`M:num`; `H:int->bool`; `l:num`]
      COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[subgroup_of];
      MP_TAC(ISPECL
       [`subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma_h M (H:int->bool))`;
        `cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l`]
       LEFT_COSET_ID) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE; ADD_SUB] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
   [SYM(MATCH_MP INSERT_DELETE th)]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `cs:(int^2^2->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_DELETE] THEN
  MP_TAC(ISPECL [`M:num`; `H:int->bool`; `l:num`; `g:int^2^2`;
                 `cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l`]
    COHCARRIER_HECKE_COSET_REP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `k = @y. y IN cohcarrier_gamma_h M (H:int->bool) INTER
                 cohcarrier_gamma0_upper l` THEN
  REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring)
     (group_inv (special_linear_group integer_ring) k)
     (group_mul (special_linear_group integer_ring) g k) IN
    cohcarrier_gamma_h M (H:int->bool) /\
    group_mul (special_linear_group integer_ring)
     (group_inv (special_linear_group integer_ring) k)
     (group_mul (special_linear_group integer_ring) g k) IN
    cohcarrier_gamma0_upper l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(SPEC `l:num` COHCARRIER_GAMMA0_UPPER_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(f:int^2^2->B)
     (cohcarrier_conj_upper l
       (group_mul (special_linear_group integer_ring)
         (group_inv (special_linear_group integer_ring) k)
         (group_mul (special_linear_group integer_ring) g k))) =
    f(cohcarrier_conj_upper l g)`
  SUBST1_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_IN_GAMMA_H]] THEN
  SUBGOAL_THEN
   `group_inv (special_linear_group integer_ring) (k:int^2^2) IN
    cohcarrier_gamma0_upper l /\
    group_mul (special_linear_group integer_ring) g k IN
    cohcarrier_gamma0_upper l /\
    cohcarrier_conj_upper l
     (group_inv (special_linear_group integer_ring) k) =
    group_inv (special_linear_group integer_ring)
     (cohcarrier_conj_upper l k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `l:num` COHCARRIER_GAMMA0_UPPER_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`M:num`; `H:int->bool`; `l:num`]
      COHCARRIER_CONJ_UPPER_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
     DISCH_THEN(MP_TAC o SPEC `k:int^2^2` o
       MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; COHCARRIER_GAMMA_H_SUBGROUP;
             COHCARRIER_GAMMA0_UPPER_SUBGROUP; SUBGROUP_OF_INTER;
             ASSUME `H subgroup_of unit_group(integer_mod_ring M)`;
             CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_REWRITE_TAC[IN_INTER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_MUL] THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_IN_GAMMA_H]);;

(* ------------------------------------------------------------------------- *)
(* The terms. Let u = s (cohcarrier_unip_mat p q h) be in Gamma_H(M) with s  *)
(* = +-1, p, q coprime and l dividing p, and suppose the conjugations of     *)
(* columns of FLT/cohparanorm.ml are available in Gamma_H(M): (P, Q) to      *)
(* (l P, Q) when l P and Q are coprime, and (P, Q) to (P, l Q) when P and l  *)
(* Q are coprime. COHCARRIER_HECKE_PARABOLIC_TERM_FIXED: u is in Gamma^0(l)  *)
(* and, when s^l = s, f(cohcarrier_conj_upper l u) = l f(u), since           *)
(* cohcarrier_conj_upper l u = s (cohcarrier_unip_mat (p / l) q (h l)) is    *)
(* conjugate in Gamma_H(M) to s (cohcarrier_unip_mat p q (h l)) = u^l.       *)
(* COHCARRIER_HECKE_PARABOLIC_TERM_MOVED: for y in Gamma_H(M) with l not     *)
(* dividing y$1$2 and l dividing h n, y^-1 u^n y is in Gamma^0(l) and        *)
(* f(cohcarrier_conj_upper l (y^-1 u^n y)) = f(s^n (cohcarrier_unip_mat p q  *)
(* (h n / l))), conjugating twice: by the matrix taking (P, l Q) to (P, Q)   *)
(* for the column (P, Q) = y^-1 (p, q), and by y.                            *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKE_PARABOLIC_TERM_FIXED = prove
 (`!r M (H:int->bool) l (V:B group) (e:R->B->B) f s p q h.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e))) /\ ~(l = 0) /\
        (!P Q. coprime(&l * P,Q)
               ==> ?g. g IN cohcarrier_gamma_h M H /\
                       g$1$1 * P + g$1$2 * Q = &l * P /\
                       g$2$1 * P + g$2$2 * Q = Q) /\
        (s = &1 \/ s = -- &1) /\ s pow l = s /\ coprime(p,q) /\
        &l divides p /\
        group_mul (special_linear_group integer_ring)
         (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h) IN
        cohcarrier_gamma_h M H
        ==> group_mul (special_linear_group integer_ring)
             (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h) IN
            cohcarrier_gamma0_upper l /\
            f(cohcarrier_conj_upper l
               (group_mul (special_linear_group integer_ring)
                 (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h))) =
            group_pow V (f(group_mul (special_linear_group integer_ring)
                 (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h))) l`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_H1_HOMOMORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p = &l * p div &l` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC[INT_MUL_DIV_EQ]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p div &l`; `q:int`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "int_coprime"))
        (concl th))) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(g:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring)
     (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h) IN
    cohcarrier_gamma0_upper l`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_SIGN_UNIP_MAT_GAMMA0_UPPER] THEN
    UNDISCH_TAC `(&l:int) divides p` THEN CONV_TAC INTEGER_RULE;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `cohcarrier_conj_upper l
     (group_mul (special_linear_group integer_ring)
       (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h)) IN
    cohcarrier_gamma_h M (H:int->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(f:int^2^2->B)
     (group_mul (special_linear_group integer_ring) g
       (group_mul (special_linear_group integer_ring)
         (cohcarrier_conj_upper l
           (group_mul (special_linear_group integer_ring)
             (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h)))
         (group_inv (special_linear_group integer_ring) g)))` THEN
  CONJ_TAC THENL [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow V ((f:int^2^2->B)
      (group_mul (special_linear_group integer_ring)
        (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h))) l =
    f(group_pow (special_linear_group integer_ring)
       (group_mul (special_linear_group integer_ring)
         (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h)) l)`
  SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_SIGN_UNIP_MAT_LEFT;
                COHCARRIER_SIGN_UNIP_MAT_CONJ;
                COHCARRIER_SIGN_UNIP_MAT_POW] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
    concl th = `p = &l * p div &l`)) THEN
  REFL_TAC);;

let COHCARRIER_HECKE_PARABOLIC_TERM_MOVED = prove
 (`!r M (H:int->bool) l (V:B group) (e:R->B->B) f s p q h y n.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e))) /\ prime l /\
        (!P Q. coprime(P,&l * Q)
               ==> ?g. g IN cohcarrier_gamma_h M H /\
                       g$1$1 * P + g$1$2 * Q = P /\
                       g$2$1 * P + g$2$2 * Q = &l * Q) /\
        (s = &1 \/ s = -- &1) /\ coprime(p,q) /\ &l divides p /\
        group_mul (special_linear_group integer_ring)
         (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h) IN
        cohcarrier_gamma_h M H /\
        y IN cohcarrier_gamma_h M H /\ ~(&l divides y$1$2) /\
        &l divides (h * &n)
        ==> group_mul (special_linear_group integer_ring)
             (group_inv (special_linear_group integer_ring) y)
             (group_mul (special_linear_group integer_ring)
               (group_pow (special_linear_group integer_ring)
                 (group_mul (special_linear_group integer_ring)
                   (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h)) n)
               y) IN
            cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l /\
            group_mul (special_linear_group integer_ring)
             (ring_mat2 (s pow n) (&0) (&0) (s pow n))
             (cohcarrier_unip_mat p q ((h * &n) div &l)) IN
            cohcarrier_gamma_h M H /\
            f(cohcarrier_conj_upper l
               (group_mul (special_linear_group integer_ring)
                 (group_inv (special_linear_group integer_ring) y)
                 (group_mul (special_linear_group integer_ring)
                   (group_pow (special_linear_group integer_ring)
                     (group_mul (special_linear_group integer_ring)
                       (ring_mat2 s (&0) (&0) s)
                       (cohcarrier_unip_mat p q h)) n)
                   y))) =
            f(group_mul (special_linear_group integer_ring)
               (ring_mat2 (s pow n) (&0) (&0) (s pow n))
               (cohcarrier_unip_mat p q ((h * &n) div &l)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_H1_HOMOMORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(y:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring)
     (group_inv (special_linear_group integer_ring) y)
     (group_mul (special_linear_group integer_ring)
       (group_pow (special_linear_group integer_ring)
         (group_mul (special_linear_group integer_ring)
           (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h)) n)
       y) IN cohcarrier_gamma_h M (H:int->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num`; `s:int`; `p:int`; `q:int`; `h:int`; `y:int^2^2`;
                 `n:num`] COHCARRIER_SIGN_UNIP_MAT_POW_CONJ_UPPER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `P = (y:int^2^2)$2$2 * p - y$1$2 * q` THEN
  ABBREV_TAC `Q = (y:int^2^2)$1$1 * q - y$2$1 * p` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term ((=) `group_inv (special_linear_group integer_ring)
                           (y:int^2^2)`)) (lhs(concl th)))) THEN
  ASM_REWRITE_TAC[IN_INTER] THEN
  SUBGOAL_THEN
   `(y:int^2^2)$1$1 * P + y$1$2 * Q = p /\ y$2$1 * P + y$2$2 * Q = q`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `y:int^2^2` SL2_INTEGER_DET) THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["P"; "Q"] THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_SIGN_UNIP_MAT_EXP] THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring)
     (ring_mat2 (s pow n) (&0) (&0) (s pow n))
     (cohcarrier_unip_mat P (&l * Q) ((h * &n) div &l)) IN
    cohcarrier_gamma_h M (H:int->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM COHCARRIER_CONJ_UPPER_SIGN_UNIP_MAT_EXP] THEN
    MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(P:int,&l * Q)` ASSUME_TAC THENL
   [SUBGOAL_THEN `coprime(P:int,&l)` MP_TAC THENL
     [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
      ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME];
      UNDISCH_TAC `coprime(P:int,Q)` THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`P:int`; `Q:int`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
                              fst(dest_const t) = "int_coprime"))
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(g:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring)
     (ring_mat2 (s pow n) (&0) (&0) (s pow n))
     (cohcarrier_unip_mat P Q ((h * &n) div &l)) =
    group_mul (special_linear_group integer_ring)
     (group_inv (special_linear_group integer_ring) g)
     (group_mul (special_linear_group integer_ring)
       (group_mul (special_linear_group integer_ring)
         (ring_mat2 (s pow n) (&0) (&0) (s pow n))
         (cohcarrier_unip_mat P (&l * Q) ((h * &n) div &l))) g)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_SIGN_UNIP_MAT_INV_CONJ_GEN] THEN
    AP_TERM_TAC THEN REWRITE_TAC[cohcarrier_unip_mat; RING_MAT2_EQ] THEN
    SUBGOAL_THEN
     `(g:int^2^2)$2$2 * P - g$1$2 * (&l * Q) = P /\
      g$1$1 * (&l * Q) - g$2$1 * P = Q`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [MP_TAC(ISPEC `g:int^2^2` SL2_INTEGER_DET) THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`(g:int^2^2)$1$1 * P + g$1$2 * Q = P`;
        `(g:int^2^2)$2$1 * P + g$2$2 * Q = &l * Q`] THEN
      CONV_TAC INT_RING;
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring)
     (ring_mat2 (s pow n) (&0) (&0) (s pow n))
     (cohcarrier_unip_mat p q ((h * &n) div &l)) =
    group_mul (special_linear_group integer_ring) y
     (group_mul (special_linear_group integer_ring)
       (group_mul (special_linear_group integer_ring)
         (ring_mat2 (s pow n) (&0) (&0) (s pow n))
         (cohcarrier_unip_mat P Q ((h * &n) div &l)))
       (group_inv (special_linear_group integer_ring) y))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_SIGN_UNIP_MAT_CONJ]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term ((=) `group_inv (special_linear_group integer_ring)
                           (g:int^2^2)`)) (rhs(concl th)))) THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring)
     (group_inv (special_linear_group integer_ring) g)
     (group_mul (special_linear_group integer_ring)
       (group_mul (special_linear_group integer_ring)
         (ring_mat2 (s pow n) (&0) (&0) (s pow n))
         (cohcarrier_unip_mat P (&l * Q) ((h * &n) div &l))) g) IN
    cohcarrier_gamma_h M (H:int->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* T_l on parabolic elements.                                                *)
(* COHCARRIER_HECKE_T_SIGN_UNIP_DIVIDES: with l dividing p, T_l f u = (l +   *)
(* 1) f(u): if l divides h every coset is fixed and each of the l other      *)
(* cosets contributes f(s (cohcarrier_unip_mat p q (h / l))), an l-th root   *)
(* of f(u); otherwise the l other cosets are one orbit of length l,          *)
(* contributing f(cohcarrier_conj_upper l (y^-1 u^l y)) = f(u).              *)
(* COHCARRIER_HECKE_T_SIGN_UNIP: in general, after conjugating u by a matrix *)
(* of COHCARRIER_EXISTS_GAMMA1_COL_DIVIDES. COHCARRIER_HECKE_T_NEG_ONE: -1,  *)
(* when in Gamma_H(M), is fixed and is its own transfer element at every     *)
(* coset. COHCARRIER_HECKE_T_APPLY_PARABOLIC: for g in Gamma_H(M) with trace *)
(* squared 4, T_l f g = (l + 1) f(g), by the normal form of                  *)
(* FLT/cohparanorm.ml; for e = -1 either -1 is in Gamma_H(M) and g =         *)
(* (-1) cohcarrier_unip_mat, or l is odd and s = -1 has s^l = s.             *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKE_T_SIGN_UNIP_DIVIDES = prove
 (`!r M (H:int->bool) l (V:B group) (e:R->B->B) f s p q h.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e))) /\
        prime l /\ ~(l divides M) /\
        (!P Q. coprime(&l * P,Q)
               ==> ?g. g IN cohcarrier_gamma_h M H /\
                       g$1$1 * P + g$1$2 * Q = &l * P /\
                       g$2$1 * P + g$2$2 * Q = Q) /\
        (!P Q. coprime(P,&l * Q)
               ==> ?g. g IN cohcarrier_gamma_h M H /\
                       g$1$1 * P + g$1$2 * Q = P /\
                       g$2$1 * P + g$2$2 * Q = &l * Q) /\
        (s = &1 \/ s = -- &1) /\ s pow l = s /\ coprime(p,q) /\
        &l divides p /\
        group_mul (special_linear_group integer_ring)
         (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h) IN
        cohcarrier_gamma_h M H
        ==> cohcarrier_hecke_t M H l (V,e) f
             (group_mul (special_linear_group integer_ring)
               (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h)) =
            group_pow V (f(group_mul (special_linear_group integer_ring)
               (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h)))
             (l + 1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_H1_HOMOMORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime 0` THEN
    REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`; `s:int`; `p:int`; `q:int`;
                 `h:int`] COHCARRIER_HECKE_PARABOLIC_TERM_FIXED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`;
                 `group_mul (special_linear_group integer_ring)
                   (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h)`]
    COHCARRIER_HECKE_T_SPLIT_UPPER) THEN
  ASM_REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u = group_mul (special_linear_group integer_ring)
                   (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h)` THEN
  ABBREV_TAC
   `cs = {left_coset (subgroup_generated
                        (special_linear_group integer_ring)
                        (cohcarrier_gamma_h M H)) x
            (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) |x|
          x IN cohcarrier_gamma_h M (H:int->bool)}` THEN
  SUBGOAL_THEN
   `group_sum V (cs DELETE
                 (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l))
     (\X. (f:int^2^2->B)
           (cohcarrier_conj_upper l
             (group_transfer_element
               (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h M H)) u X))) = f u`
  SUBST1_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN
     `(u:int^2^2) IN group_carrier(special_linear_group integer_ring)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `cohcarrier_gamma_h M (H:int->bool) SUBSET
                    group_carrier(special_linear_group integer_ring)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1]] THEN
  SUBGOAL_THEN
   `?X0. X0 IN cs DELETE
               (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `CARD(cs DELETE
           (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l)) = l` THEN
    ASM_REWRITE_TAC[CARD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X g. X IN cs DELETE
               (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) /\
          g IN cohcarrier_gamma_h M H
          ==> (@y. y IN X) IN cohcarrier_gamma_h M (H:int->bool) /\
              ~(&l divides (@y. y IN X)$1$2) /\
              (group_mul (special_linear_group integer_ring)
                (group_inv (special_linear_group integer_ring) (@y. y IN X))
                (group_mul (special_linear_group integer_ring) g
                   (@y. y IN X)) IN
               cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l
               ==> left_coset (subgroup_generated
                                (special_linear_group integer_ring)
                                (cohcarrier_gamma_h M H)) g X = X /\
                   group_transfer_element
                    (subgroup_generated (special_linear_group integer_ring)
                       (cohcarrier_gamma_h M H)) g X =
                   group_mul (special_linear_group integer_ring)
                    (group_inv (special_linear_group integer_ring)
                       (@y. y IN X))
                    (group_mul (special_linear_group integer_ring) g
                       (@y. y IN X))) /\
              (left_coset (subgroup_generated
                            (special_linear_group integer_ring)
                            (cohcarrier_gamma_h M H)) g X = X
               ==> group_mul (special_linear_group integer_ring)
                    (group_inv (special_linear_group integer_ring)
                       (@y. y IN X))
                    (group_mul (special_linear_group integer_ring) g
                       (@y. y IN X)) IN
                   cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X:int^2^2->bool`; `g:int^2^2`] THEN
    REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`M:num`; `H:int->bool`; `l:num`; `g:int^2^2`;
                   `X:int^2^2->bool`] COHCARRIER_HECKE_COSET_REP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `~((@y. y IN X) IN
          cohcarrier_gamma_h M (H:int->bool) INTER
          cohcarrier_gamma0_upper l)` THEN
      ASM_REWRITE_TAC[IN_INTER; cohcarrier_gamma0_upper; IN_ELIM_THM] THEN
      MATCH_MP_TAC(TAUT `p ==> ~(p /\ q) ==> ~q`) THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `cohcarrier_gamma_h M (H:int->bool) SUBSET
                    group_carrier(special_linear_group integer_ring)`)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`X0:int^2^2->bool`; `u:int^2^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `y0 = @y. y IN (X0:int^2^2->bool)` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(&l:int) divides h` THENL
   [MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`; `V:B group`;
                   `e:R->B->B`; `f:int^2^2->B`; `s:int`; `p:int`; `q:int`;
                   `h:int`; `y0:int^2^2`; `1`]
      COHCARRIER_HECKE_PARABOLIC_TERM_MOVED) THEN
    ASM_REWRITE_TAC[INT_POW_1; INT_MUL_RID] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum V (cs DELETE
                   (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l))
       (\X. (f:int^2^2->B)
             (group_mul (special_linear_group integer_ring)
               (ring_mat2 s (&0) (&0) s)
               (cohcarrier_unip_mat p q (h div &l))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:int^2^2->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`X:int^2^2->bool`; `u:int^2^2`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `left_coset (subgroup_generated
                                (special_linear_group integer_ring)
                                (cohcarrier_gamma_h M (H:int->bool)))`))
              (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `y = @y. y IN (X:int^2^2->bool)` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`;
                     `V:B group`; `e:R->B->B`; `f:int^2^2->B`; `s:int`;
                     `p:int`; `q:int`; `h:int`; `y:int^2^2`; `1`]
        COHCARRIER_HECKE_PARABOLIC_TERM_MOVED) THEN
      ASM_REWRITE_TAC[INT_POW_1; INT_MUL_RID] THEN
      SUBGOAL_THEN
       `group_pow (special_linear_group integer_ring) (u:int^2^2) 1 = u`
      SUBST1_TAC THENL
       [MATCH_MP_TAC GROUP_POW_1 THEN
        FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          concl th = `cohcarrier_gamma_h M (H:int->bool) SUBSET
                      group_carrier(special_linear_group integer_ring)`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        is_conj(rand(concl th)))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum V (cs DELETE
                   (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l))
       (\X. (f:int^2^2->B)
             (group_mul (special_linear_group integer_ring)
               (ring_mat2 s (&0) (&0) s)
               (cohcarrier_unip_mat p q (h div &l)))) =
      group_pow V (f(group_mul (special_linear_group integer_ring)
               (ring_mat2 s (&0) (&0) s)
               (cohcarrier_unip_mat p q (h div &l)))) l`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`V:B group`;
                     `cs DELETE
                      (cohcarrier_gamma_h M (H:int->bool) INTER
                       cohcarrier_gamma0_upper l)`;
                     `(f:int^2^2->B)
                       (group_mul (special_linear_group integer_ring)
                         (ring_mat2 s (&0) (&0) s)
                         (cohcarrier_unip_mat p q (h div &l)))`]
        GROUP_SUM_CONST) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow V ((f:int^2^2->B)
        (group_mul (special_linear_group integer_ring)
          (ring_mat2 s (&0) (&0) s)
          (cohcarrier_unip_mat p q (h div &l)))) l =
      f(group_pow (special_linear_group integer_ring)
         (group_mul (special_linear_group integer_ring)
           (ring_mat2 s (&0) (&0) s)
           (cohcarrier_unip_mat p q (h div &l))) l)`
    SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    AP_TERM_TAC THEN EXPAND_TAC "u" THEN
    REWRITE_TAC[COHCARRIER_SIGN_UNIP_MAT_POW; ASSUME `(s:int) pow l = s`] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[INT_MUL_DIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) subgroup_of
    subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h M (H:int->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`;
    `cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l`;
    `u:int^2^2`; `X0:int^2^2->bool`; `l:num`] LEFT_COSET_POW_ORBIT) THEN
  ASM_REWRITE_TAC[IN_INTER; GROUP_POW_SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `X0 IN cs DELETE
              (cohcarrier_gamma_h M (H:int->bool) INTER
               cohcarrier_gamma0_upper l)` THEN
      REWRITE_TAC[IN_DELETE];
      ALL_TAC] THEN
    X_GEN_TAC `d:num` THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(y0:int^2^2) IN group_carrier(special_linear_group integer_ring)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `cohcarrier_gamma_h M (H:int->bool) SUBSET
                    group_carrier(special_linear_group integer_ring)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) y0)
       (group_mul (special_linear_group integer_ring)
         (group_pow (special_linear_group integer_ring) u d) y0) IN
      cohcarrier_gamma0_upper l`
    MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL
       [`X0:int^2^2->bool`;
        `group_pow (special_linear_group integer_ring) (u:int^2^2) d`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `left_coset (subgroup_generated
                                (special_linear_group integer_ring)
                                (cohcarrier_gamma_h M (H:int->bool)))`))
              (concl th))) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[IN_INTER] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:num`; `s:int`; `p:int`; `q:int`; `h:int`;
                   `y0:int^2^2`; `d:num`]
      COHCARRIER_SIGN_UNIP_MAT_POW_CONJ_UPPER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE[ASSUME
     `group_mul (special_linear_group integer_ring)
       (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h) = u`]
     (CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))]) THEN
    SUBGOAL_THEN `int_prime(&l)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_PRIME]; ALL_TAC] THEN
    ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ; GSYM num_divides] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`V:B group`;
    `cs DELETE
     (cohcarrier_gamma_h M (H:int->bool) INTER cohcarrier_gamma0_upper l)`;
    `\i. left_coset (subgroup_generated (special_linear_group integer_ring)
                       (cohcarrier_gamma_h M (H:int->bool)))
           (group_pow (special_linear_group integer_ring) u i) X0`;
    `\X. (f:int^2^2->B)
          (cohcarrier_conj_upper l
            (group_transfer_element
              (subgroup_generated (special_linear_group integer_ring)
                 (cohcarrier_gamma_h M H)) u X))`;
    `l:num`] ABELIAN_GROUP_SUM_INJECTIVE_NUMSEG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h M (H:int->bool))`;
    `cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l`;
    `V:B group`; `\t. (f:int^2^2->B)(cohcarrier_conj_upper l t)`;
    `u:int^2^2`; `X0:int^2^2->bool`; `l:num`]
   GROUP_TRANSFER_ELEMENT_POW_SUM) THEN
  REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                  COHCARRIER_GAMMA_H_SUBGROUP;
                  CONJUNCT2 SUBGROUP_GENERATED] THEN
    REWRITE_TAC[IN_INTER] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `X0 IN cs DELETE
              (cohcarrier_gamma_h M (H:int->bool) INTER
               cohcarrier_gamma0_upper l)` THEN
      SIMP_TAC[IN_DELETE];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_MUL] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      CONJ_TAC THEN MATCH_MP_TAC COHCARRIER_CONJ_UPPER_IN_GAMMA_H THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`; `s:int`; `p:int`; `q:int`;
                 `h:int`; `y0:int^2^2`; `l:num`]
    COHCARRIER_HECKE_PARABOLIC_TERM_MOVED) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `~(&l:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL]);;

let COHCARRIER_HECKE_T_SIGN_UNIP = prove
 (`!r M (H:int->bool) l (V:B group) (e:R->B->B) f s p q h.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e))) /\
        prime l /\ ~(l divides M) /\
        (!P Q. coprime(&l * P,Q)
               ==> ?g. g IN cohcarrier_gamma_h M H /\
                       g$1$1 * P + g$1$2 * Q = &l * P /\
                       g$2$1 * P + g$2$2 * Q = Q) /\
        (!P Q. coprime(P,&l * Q)
               ==> ?g. g IN cohcarrier_gamma_h M H /\
                       g$1$1 * P + g$1$2 * Q = P /\
                       g$2$1 * P + g$2$2 * Q = &l * Q) /\
        (s = &1 \/ s = -- &1) /\ s pow l = s /\ coprime(p,q) /\
        group_mul (special_linear_group integer_ring)
         (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h) IN
        cohcarrier_gamma_h M H
        ==> cohcarrier_hecke_t M H l (V,e) f
             (group_mul (special_linear_group integer_ring)
               (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h)) =
            group_pow V (f(group_mul (special_linear_group integer_ring)
               (ring_mat2 s (&0) (&0) s) (cohcarrier_unip_mat p q h)))
             (l + 1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime 0` THEN
    REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `l:num`; `p:int`; `q:int`]
    COHCARRIER_EXISTS_GAMMA1_COL_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
    (X_CHOOSE_THEN `c:int` (X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `ring_mat2 a b c d IN cohcarrier_gamma_h M (H:int->bool) /\
    ring_mat2 a b c d IN group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_OF_CONG_ONE;
                 IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_H1_HOMOMORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`] COHCARRIER_HECKE_T_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`;
                 `cohcarrier_hecke_t M H l (V:B group,e:R->B->B) f:int^2^2->B`]
    COHCARRIER_H1_HOMOMORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`; `s:int`;
                 `a * p + b * q:int`; `c * p + d * q:int`; `h:int`]
    COHCARRIER_HECKE_T_SIGN_UNIP_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_mat2 a b c d:int^2^2`; `s:int`; `p:int`; `q:int`;
                 `h:int`] COHCARRIER_SIGN_UNIP_MAT_CONJ) THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`coprime(p:int,q)`; `a * d - b * c:int = &1`] THEN
      CONV_TAC INTEGER_RULE;
      MP_TAC(ISPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_CLOSED) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let COHCARRIER_HECKE_T_NEG_ONE = prove
 (`!r M (H:int->bool) l (V:B group) (e:R->B->B) f.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e))) /\
        prime l /\ ~(l divides M) /\
        ring_mat2 (-- &1) (&0) (&0) (-- &1) IN cohcarrier_gamma_h M H
        ==> cohcarrier_hecke_t M H l (V,e) f
             (ring_mat2 (-- &1) (&0) (&0) (-- &1)) =
            group_pow V (f(ring_mat2 (-- &1) (&0) (&0) (-- &1))) (l + 1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_H1_HOMOMORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime 0` THEN
    REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `H:int->bool`; `l:num`]
    COHCARRIER_HECKE_T_COSETS) THEN
  MP_TAC(ISPECL [`M:num`; `H:int->bool`; `l:num`]
    COHCARRIER_INDEX_GAMMA_H_UPPER_PRIME) THEN
  ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY] THEN
  ABBREV_TAC
   `cs = {left_coset (subgroup_generated
                        (special_linear_group integer_ring)
                        (cohcarrier_gamma_h M H)) x
            (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) |x|
          x IN cohcarrier_gamma_h M (H:int->bool)}` THEN
  DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `cohcarrier_conj_upper l (ring_mat2 (-- &1) (&0) (&0) (-- &1)) =
    ring_mat2 (-- &1) (&0) (&0) (-- &1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[COHCARRIER_CONJ_UPPER_MAT2; INT_DIV_ZERO; INT_MUL_LZERO];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum V (cs:(int^2^2->bool)->bool)
     (\X. (f:int^2^2->B)(ring_mat2 (-- &1) (&0) (&0) (-- &1)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:int^2^2->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`M:num`; `H:int->bool`; `l:num`;
                   `ring_mat2 (-- &1) (&0) (&0) (-- &1):int^2^2`;
                   `X:int^2^2->bool`] COHCARRIER_HECKE_COSET_REP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) (@y. y IN X))
       (group_mul (special_linear_group integer_ring)
         (ring_mat2 (-- &1) (&0) (&0) (-- &1)) (@y. y IN X)) =
      ring_mat2 (-- &1) (&0) (&0) (-- &1)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SL2_NEG_ONE_CONJ THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `cohcarrier_gamma_h M (H:int->bool) SUBSET
                    group_carrier(special_linear_group integer_ring)`)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 (-- &1) (&0) (&0) (-- &1) IN cohcarrier_gamma0_upper l`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_COHCARRIER_GAMMA0_UPPER_MAT2; INT_DIVIDES_0] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
     `group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) (@y. y IN X))
       (group_mul (special_linear_group integer_ring)
         (ring_mat2 (-- &1) (&0) (&0) (-- &1)) (@y. y IN X)) =
      ring_mat2 (-- &1) (&0) (&0) (-- &1)`]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_INTER]) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:B group`; `cs:(int^2^2->bool)->bool`;
                 `(f:int^2^2->B)(ring_mat2 (-- &1) (&0) (&0) (-- &1))`]
    GROUP_SUM_CONST) THEN
  ASM_SIMP_TAC[]);;

let COHCARRIER_HECKE_T_APPLY_PARABOLIC = prove
 (`!r M (H:int->bool) l (V:B group) (e:R->B->B) f g.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e))) /\
        prime l /\ ~(l divides M) /\
        (!P Q. coprime(&l * P,Q)
               ==> ?g. g IN cohcarrier_gamma_h M H /\
                       g$1$1 * P + g$1$2 * Q = &l * P /\
                       g$2$1 * P + g$2$2 * Q = Q) /\
        (!P Q. coprime(P,&l * Q)
               ==> ?g. g IN cohcarrier_gamma_h M H /\
                       g$1$1 * P + g$1$2 * Q = P /\
                       g$2$1 * P + g$2$2 * Q = &l * Q) /\
        (ring_mat2 (-- &1) (&0) (&0) (-- &1) IN cohcarrier_gamma_h M H \/
         ODD l) /\
        g IN cohcarrier_gamma_h M H /\
        ring_matrix_trace integer_ring g pow 2 = &4
        ==> cohcarrier_hecke_t M H l (V,e) f g = group_pow V (f g) (l + 1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`M:num`; `H:int->bool`] COHCARRIER_GAMMA_H_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `g:int^2^2` SL2_EXISTS_EQ_CONJ_T_ZPOW_OF_TRACE_SQ_EQ_FOUR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      concl th = `cohcarrier_gamma_h M (H:int->bool) SUBSET
                  group_carrier(special_linear_group integer_ring)`)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `eps:int^2^2` (X_CHOOSE_THEN `d:int^2^2`
    (X_CHOOSE_THEN `h:int` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_T_ZPOW_UNIP_MAT] THEN
  ABBREV_TAC `p = (d:int^2^2)$1$1` THEN ABBREV_TAC `q = (d:int^2^2)$2$1` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `coprime(p:int,q)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `d:int^2^2` SL2_INTEGER_DET) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (fun th ->
    is_disj(concl th) && is_eq(lhand(concl th)))) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SPECIAL_LINEAR_GROUP_INTEGER_MAT2]) THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
    MATCH_MP_TAC COHCARRIER_HECKE_T_SIGN_UNIP THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[INT_POW_ONE];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_mat2 (-- &1) (&0) (&0) (-- &1) IN cohcarrier_gamma_h M (H:int->bool)`
  THENL
   [ALL_TAC;
    MATCH_MP_TAC COHCARRIER_HECKE_T_SIGN_UNIP THEN
    EXISTS_TAC `r:R ring` THEN
    SUBGOAL_THEN `ODD l` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_POW_NEG; INT_POW_ONE; GSYM NOT_ODD]] THEN
  ABBREV_TAC
   `w = group_mul (special_linear_group integer_ring)
         (ring_mat2 (&1) (&0) (&0) (&1)) (cohcarrier_unip_mat p q h)` THEN
  SUBGOAL_THEN `(w:int^2^2) IN cohcarrier_gamma_h M (H:int->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `w = group_mul (special_linear_group integer_ring)
           (ring_mat2 (-- &1) (&0) (&0) (-- &1))
           (group_mul (special_linear_group integer_ring)
             (ring_mat2 (-- &1) (&0) (&0) (-- &1))
             (cohcarrier_unip_mat p q h))`
    SUBST1_TAC THENL
     [EXPAND_TAC "w" THEN
      REWRITE_TAC[cohcarrier_unip_mat; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                  RING_MAT2_EQ] THEN
      CONV_TAC INT_RING;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring)
     (ring_mat2 (-- &1) (&0) (&0) (-- &1)) (cohcarrier_unip_mat p q h) =
    group_mul (special_linear_group integer_ring)
     (ring_mat2 (-- &1) (&0) (&0) (-- &1)) w`
  SUBST1_TAC THENL
   [EXPAND_TAC "w" THEN
    REWRITE_TAC[cohcarrier_unip_mat; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                RING_MAT2_EQ] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_H1_HOMOMORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime 0` THEN
    REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`] COHCARRIER_HECKE_T_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`;
                 `cohcarrier_hecke_t M H l (V:B group,e:R->B->B) f:int^2^2->B`]
    COHCARRIER_H1_HOMOMORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`] COHCARRIER_HECKE_T_NEG_ONE) THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`; `&1:int`; `p:int`; `q:int`;
                 `h:int`] COHCARRIER_HECKE_T_SIGN_UNIP) THEN
  ASM_REWRITE_TAC[INT_POW_ONE] THEN
  REPEAT DISCH_TAC THEN ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW]);;

(* ------------------------------------------------------------------------- *)
(* COHCARRIER_HECKE_T_SUB_SMUL_PARABOLIC: under the column conjugations and  *)
(* with -1 in Gamma_H(M) or l odd, T_l f - (l + 1) f is in                   *)
(* period_parabolic_homs (the scalar l + 1 is the module scalar ring_of_num  *)
(* r (l + 1), as in COHCARRIER_TW_SMUL; MODULE_OF_NUM_SMUL).                 *)
(* COHCARRIER_HECKE_T_SUB_SMUL_MEM_PARABOLIC_HOMS_GAMMA_H: M nonzero, l      *)
(* prime not dividing M with l = 1 mod M; for l = 2 then M = 1 and -1 is in  *)
(* Gamma_H(1). COHCARRIER_HECKE_T_SUB_SMUL_MEM_PARABOLIC_HOMS_TOP: H the     *)
(* whole unit group (Gamma_H(M) = Gamma_0(M), COHCARRIER_GAMMA_H_TOP), l     *)
(* prime not dividing M with l = 1 mod t whenever t^2 divides M; -1 is in    *)
(* Gamma_0(M).                                                               *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKE_T_SUB_SMUL_PARABOLIC = prove
 (`!r M (H:int->bool) l (V:B group) (e:R->B->B) f.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r (V,e) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e))) /\
        prime l /\ ~(l divides M) /\
        (!P Q. coprime(&l * P,Q)
               ==> ?g. g IN cohcarrier_gamma_h M H /\
                       g$1$1 * P + g$1$2 * Q = &l * P /\
                       g$2$1 * P + g$2$2 * Q = Q) /\
        (!P Q. coprime(P,&l * Q)
               ==> ?g. g IN cohcarrier_gamma_h M H /\
                       g$1$1 * P + g$1$2 * Q = P /\
                       g$2$1 * P + g$2$2 * Q = &l * Q) /\
        (ring_mat2 (-- &1) (&0) (&0) (-- &1) IN cohcarrier_gamma_h M H \/
         ODD l)
        ==> group_div (FST(cohcarrier_h1 M H (V,e)))
             (cohcarrier_hecke_t M H l (V,e) f)
             (SND(cohcarrier_h1 M H (V,e)) (ring_of_num r (l + 1)) f) IN
            period_parabolic_homs (cohcarrier_gamma_h M H) (V,e)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime 0` THEN
    REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`] COHCARRIER_HECKE_T_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `(V:B group,e:R->B->B)`] MODULE_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `D = group_div (FST(cohcarrier_h1 M H (V:B group,e:R->B->B)))
                   (cohcarrier_hecke_t M H l (V,e) f)
                    (SND(cohcarrier_h1 M H (V,e))
                       (ring_of_num r (l + 1)) f)` THEN
  SUBGOAL_THEN
   `(D:int^2^2->B) IN group_carrier(FST(cohcarrier_h1 M H (V,e:R->B->B)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:R ring`;
                   `FST(cohcarrier_h1 M H (V:B group,e:R->B->B))`;
                   `SND(cohcarrier_h1 M H (V:B group,e:R->B->B))`]
      MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `(V:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> UNDISCH_TAC
   `(D:int^2^2->B) IN group_carrier(FST(cohcarrier_h1 M H (V,e:R->B->B)))` THEN
   REWRITE_TAC[th; IN_ELIM_THM; FST]) THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; IN_ELIM_THM;
                  FST] THEN
  X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `g:int^2^2`] COHCARRIER_H1_EVALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  MP_TAC(ISPECL [`r:R ring`;
                 `FST(cohcarrier_h1 M H (V:B group,e:R->B->B))`;
                 `SND(cohcarrier_h1 M H (V:B group,e:R->B->B))`;
                 `V:B group`; `e:R->B->B`; `\f:int^2^2->B. f g`]
    MODULE_HOMOMORPHISM_SMUL) THEN
  ASM_REWRITE_TAC[PAIR; FST] THEN
  DISCH_THEN(MP_TAC o SPECL [`ring_of_num r (l + 1):R`; `f:int^2^2->B`]) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPECL
   [`cohcarrier_hecke_t M H l (V:B group,e:R->B->B) f:int^2^2->B`;
    `SND(cohcarrier_h1 M H (V:B group,e:R->B->B))
       (ring_of_num r (l + 1)) (f:int^2^2->B)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:R ring`;
                   `FST(cohcarrier_h1 M H (V:B group,e:R->B->B))`;
                   `SND(cohcarrier_h1 M H (V:B group,e:R->B->B))`]
      MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `l:num`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`; `g:int^2^2`]
    COHCARRIER_HECKE_T_APPLY_PARABOLIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`;
                 `e:R->B->B`; `f:int^2^2->B`]
    COHCARRIER_H1_HOMOMORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `V:B group`; `e:R->B->B`] MODULE_OF_NUM_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SIMP_TAC[GROUP_DIV_REFL; GROUP_POW]);;

let COHCARRIER_HECKE_T_SUB_SMUL_MEM_PARABOLIC_HOMS_GAMMA_H = prove
 (`!r M (H:int->bool) l (V:B group) (e:R->B->B) f.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\ prime l /\ ~(l divides M) /\ (l == 1) (mod M) /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> group_div (FST(cohcarrier_h1 M H (V,e)))
             (cohcarrier_hecke_t M H l (V,e) f)
             (SND(cohcarrier_h1 M H (V,e)) (ring_of_num r (l + 1)) f) IN
            period_parabolic_homs (cohcarrier_gamma_h M H) (V,e)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_HECKE_T_SUB_SMUL_PARABOLIC THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_COL_CONJ_OF_CONG] THEN
  MP_TAC(SPEC `l:num` PRIME_ODD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (fun th -> REWRITE_TAC[th])) THEN
  DISJ1_TAC THEN
  SUBGOAL_THEN `M = 1` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `(2 == 1) (mod M)` THEN
    REWRITE_TAC[num_congruent] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `!x y n:int. (x == y) (mod n) ==> n divides (x - y)`)) THEN
    CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[GSYM num_divides; DIVIDES_ONE];
    ALL_TAC] THEN
  REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[INT_DIVIDES_1] THEN
  MP_TAC(SPECL [`1`; `H:int->bool`] COHCARRIER_GAMMA_H_ONE_REM_IN) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[]);;

let COHCARRIER_HECKE_T_SUB_SMUL_MEM_PARABOLIC_HOMS_TOP = prove
 (`!r M l (V:B group) (e:R->B->B) f.
        module r (V,e) /\ prime l /\ ~(l divides M) /\
        (!t. (t * t) divides M ==> (l == 1) (mod t)) /\
        f IN group_carrier(FST(cohcarrier_h1 M
               (group_carrier(unit_group(integer_mod_ring M))) (V,e)))
        ==> group_div (FST(cohcarrier_h1 M
                 (group_carrier(unit_group(integer_mod_ring M))) (V,e)))
             (cohcarrier_hecke_t M
                (group_carrier(unit_group(integer_mod_ring M))) l (V,e) f)
             (SND(cohcarrier_h1 M
                (group_carrier(unit_group(integer_mod_ring M))) (V,e))
               (ring_of_num r (l + 1)) f) IN
            period_parabolic_homs
             (cohcarrier_gamma_h M
                (group_carrier(unit_group(integer_mod_ring M)))) (V,e)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_HECKE_T_SUB_SMUL_PARABOLIC THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_TOP] THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA0_COL_CONJ_OF_SQ_CONG] THEN
  DISJ1_TAC THEN REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_DIVIDES_0]);;
