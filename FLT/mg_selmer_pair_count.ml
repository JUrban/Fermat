(* ========================================================================= *)
(* The count on a chain for the groups of pairs of a cocycle and a point.    *)
(*                                                                           *)
(* The step lemma (SELMER_PAIR_STEP_CARD_LE): for a piece (U,t,L) the order  *)
(* of H^1 times the order of t is at most the number of the cocycles that    *)
(* occur in pairs times the order of H^0. The chain: for stable subgroups    *)
(* 1 = W 0 <= W 1 <= ... <= W n = U the subadditivity of the six-term        *)
(* sequence (SELMER_PAIR_CARD_LE) along W i <= W (i + 1) with the quotient   *)
(* W (i + 1) / W i gives a bound for U from bounds for the steps             *)
(* (SELMER_PAIR_CHAIN_CARD_LE, with weights); the orders of the traces of a  *)
(* subgroup on the steps multiply to its order (CARD_SUBGROUP_CHAIN_TRACES); *)
(* so if at every step the number of cocycles that occur in pairs is at most *)
(* the order of the trace of a subgroup u0, then                             *)
(* |H^1(U)| |t| <= |H^0(U)| |u0| (SELMER_PAIR_CHAIN_COUNT).                  *)
(* ========================================================================= *)

let mg_selmer_pair_count_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_selmer_pair.ml";;
type_invention_error := true;;

let mg_selmer_pair_count_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The step lemma.                                                           *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_STEP_ARITH = prove
 (`!h1 b z n u h0 t.
        h1 * b = z /\ z <= n * u /\ b * h0 = u * t /\ ~(u = 0)
        ==> h1 * t <= n * h0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `u * (h1 * t) <= u * (n * h0)` MP_TAC THENL
   [SUBGOAL_THEN `u * h1 * t = h1 * (u * t)` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `u * t`)) THEN
    SUBGOAL_THEN `h1 * b * h0 = (h1 * b) * h0 /\ u * n * h0 = (n * u) * h0`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[MULT_AC]; ASM_REWRITE_TAC[LE_MULT_RCANCEL]];
    ASM_REWRITE_TAC[LE_MULT_LCANCEL]]);;

let SELMER_PAIR_COBOUNDARIES_CARD = prove
 (`!(G:K group) ip dp (U:B group) act t.
        selmer_pair_structure G (ip,dp) U act t /\ FINITE(group_carrier U)
        ==> CARD(selmer_pair_coboundaries G U act t) *
            CARD(selmer_pair_invariants G U act t) =
            CARD(group_carrier U) * CARD t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_STRUCTURE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    MATCH_MP GROUP_HOMOMORPHISM_GROUP_ACTION_COBOUNDARY) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  ABBREV_TAC
   `bh = \(s:B,w:B). group_action_coboundary (G:K group) (U:B group) act s,
                     group_mul U s w` THEN
  SUBGOAL_THEN
   `!s w. (bh:B#B->(K->B)#B) (s,w) =
          group_action_coboundary (G:K group) (U:B group) act s,
          group_mul U s w`
  ASSUME_TAC THENL [EXPAND_TAC "bh" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (prod_group U U,
      prod_group (product_group (group_carrier (G:K group)) (\a. (U:B group)))
                 U) (bh:B#B->(K->B)#B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                    FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; PAIR_EQ] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
    ABELIAN_GROUP_WORD_EQ_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(group_carrier U CROSS t) subgroup_of prod_group (U:B group) U /\
    FINITE(group_carrier (U:B group) CROSS (t:B->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[subgroup_of; SUBSET; FORALL_PAIR_THM; PROD_GROUP;
                  IN_CROSS] THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; IN_SUBGROUP_ID;
                   IN_SUBGROUP_INV; IN_SUBGROUP_MUL];
      MATCH_MP_TAC FINITE_CROSS THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier (U:B group)` THEN
      ASM_REWRITE_TAC[SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`prod_group (U:B group) U`;
    `prod_group (product_group (group_carrier (G:K group)) (\a. (U:B group)))
                U`;
    `bh:B#B->(K->B)#B`; `group_carrier (U:B group) CROSS (t:B->bool)`]
   CARD_IMAGE_SUBGROUP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE (bh:B#B->(K->B)#B) (group_carrier U CROSS t) =
    selmer_pair_coboundaries (G:K group) (U:B group) act t`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_IMAGE; EXISTS_PAIR_THM;
                IN_CROSS; IN_SELMER_PAIR_COBOUNDARIES] THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(group_carrier U CROSS t) INTER
    group_kernel
     (prod_group U U,
      prod_group (product_group (group_carrier (G:K group)) (\a. (U:B group)))
                 U) (bh:B#B->(K->B)#B) =
    IMAGE (\w. group_inv U w,w) (selmer_pair_invariants G U act t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_INTER; IN_IMAGE; IN_CROSS;
                group_kernel; IN_ELIM_THM; selmer_pair_invariants] THEN
    ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`s:B`; `w:B`] THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `s = group_inv U (w:B)` SUBST_ALL_TAC THENL
       [UNDISCH_TAC `group_mul U (s:B) w = group_id U` THEN
        ASM_SIMP_TAC[GROUP_RULE
         `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
                    ==> (group_mul G x y = group_id G <=>
                         x = group_inv G y)`];
        ALL_TAC] THEN
      REWRITE_TAC[] THEN
      UNDISCH_TAC
       `group_action_coboundary (G:K group) (U:B group) act (group_inv U w) =
        group_id (product_group (group_carrier G) (\a. U))` THEN
      ASM_SIMP_TAC[GROUP_ACTION_COBOUNDARY_EQ_ID; GROUP_INV;
                   GROUP_INV_EQ];
      DISCH_THEN(X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV; GROUP_ACTION_COBOUNDARY_EQ_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (\w:B. group_inv U w,w) (selmer_pair_invariants G U act t)) =
    CARD(selmer_pair_invariants (G:K group) (U:B group) act t) /\
    CARD(group_carrier (U:B group) CROSS (t:B->bool)) =
    CARD(group_carrier U) * CARD t`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CARD_IMAGE_INJ THEN SIMP_TAC[PAIR_EQ] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier (U:B group)` THEN
      ASM_SIMP_TAC[SUBSET; selmer_pair_invariants; IN_ELIM_THM];
      MATCH_MP_TAC CARD_CROSS THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier (U:B group)` THEN
      ASM_REWRITE_TAC[SUBSET]];
    REWRITE_TAC[]]);;

let SELMER_PAIR_STEP_CARD_LE = prove
 (`!(G:K group) ip dp (U:B group) act t L.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L /\
        FINITE(group_carrier U) /\
        FINITE(IMAGE FST (selmer_pair_cocycles G (ip,dp) U act t L))
        ==> FINITE(selmer_pair_cocycles G (ip,dp) U act t L) /\
            CARD(group_carrier(selmer_pair_cohomology G (ip,dp) U act t L)) *
            CARD t <=
            CARD(IMAGE FST (selmer_pair_cocycles G (ip,dp) U act t L)) *
            CARD(selmer_pair_invariants G U act t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `selmer_pair_cocycles (G:K group) (ip,dp) (U:B group) act t L SUBSET
    IMAGE FST (selmer_pair_cocycles G (ip,dp) U act t L) CROSS
    group_carrier U`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`c:K->B`; `x:B`] THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM] THEN
      MAP_EVERY EXISTS_TAC [`c:K->B`; `x:B`] THEN ASM_REWRITE_TAC[];
      POP_ASSUM MP_TAC THEN SIMP_TAC[IN_SELMER_PAIR_COCYCLES]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(selmer_pair_cocycles (G:K group) (ip,dp) (U:B group) act t L)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
     `IMAGE FST (selmer_pair_cocycles (G:K group) (ip,dp) (U:B group)
                   act t L) CROSS group_carrier U` THEN
    ASM_SIMP_TAC[FINITE_CROSS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SELMER_PAIR_STEP_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`CARD(selmer_pair_coboundaries (G:K group) (U:B group) act t)`;
    `CARD(selmer_pair_cocycles (G:K group) (ip,dp) (U:B group) act t L)`;
    `CARD(group_carrier (U:B group))`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SELMER_PAIR_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    TRANS_TAC LE_TRANS
     `CARD(IMAGE FST (selmer_pair_cocycles (G:K group) (ip,dp) (U:B group)
                        act t L) CROSS group_carrier U)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[FINITE_CROSS];
      MATCH_MP_TAC EQ_IMP_LE THEN MATCH_MP_TAC CARD_CROSS THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC SELMER_PAIR_COBOUNDARIES_CARD THEN
    MAP_EVERY EXISTS_TAC [`ip:K->bool`; `dp:K->bool`] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[CARD_EQ_0] THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_NONEMPTY THEN
    EXISTS_TAC `U:B group` THEN REWRITE_TAC[CARRIER_SUBGROUP_OF]]);;

(* ------------------------------------------------------------------------- *)
(* The quotient of a stable subgroup by a stable subgroup: the action on the *)
(* cosets by images, and the coset map as an equivariant epimorphism.        *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_ACTION_EPIMORPHIC_IMAGE = prove
 (`!(G:K group) (U:B group) act (U'':C group) act'' q.
        abelian_group_action G U act /\ group_epimorphism (U,U'') q /\
        (!a x. a IN group_carrier G /\ x IN group_carrier U
               ==> q(act a x) = act'' a (q x))
        ==> abelian_group_action G U'' act''`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o GSYM))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  REWRITE_TAC[abelian_group_action; group_action; GROUP_HOMOMORPHISM] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`U:B group`; `U'':C group`; `q:B->C`]
      ABELIAN_GROUP_EPIMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM) o
    GEN_REWRITE_RULE I [group_epimorphism]) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  DISCH_THEN(ASSUME_TAC o GSYM o CONJUNCT2) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; SUBSET] THEN
  REWRITE_TAC[RIGHT_IMP_FORALL_THM; IMP_IMP; GSYM CONJ_ASSOC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_ID; FUN_IN_IMAGE]);;

let SELMER_PAIR_QUOTIENT_PIECE = prove
 (`!(G:K group) (U:B group) act h k.
        abelian_group_action G U act /\
        k subgroup_of U /\ h subgroup_of U /\ h SUBSET k /\
        (!a x. a IN group_carrier G /\ x IN h ==> act a x IN h) /\
        (!a x. a IN group_carrier G /\ x IN k ==> act a x IN k)
        ==> group_epimorphism
             (subgroup_generated U k,
              quotient_group (subgroup_generated U k) h)
             (right_coset (subgroup_generated U k) h) /\
            group_kernel
             (subgroup_generated U k,
              quotient_group (subgroup_generated U k) h)
             (right_coset (subgroup_generated U k) h) = h /\
            (!a x. a IN group_carrier G /\ x IN k
                   ==> right_coset (subgroup_generated U k) h (act a x) =
                       IMAGE (act a)
                             (right_coset (subgroup_generated U k) h x)) /\
            abelian_group_action G
              (quotient_group (subgroup_generated U k) h)
              (\a. IMAGE (act a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  SUBGOAL_THEN
   `(h:B->bool) normal_subgroup_of subgroup_generated U k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
                 SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN h ==> x IN group_carrier U) /\
    (!x:B. x IN k ==> x IN group_carrier U)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN group_carrier G /\ x IN k
          ==> right_coset (subgroup_generated U k) h ((act:K->B->B) a x) =
              IMAGE (act a) (right_coset (subgroup_generated U k) h x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[right_coset; group_setmul; IN_SING; EXTENSION; IN_IMAGE;
                IN_ELIM_THM; CONJUNCT2 SUBGROUP_GENERATED] THEN
    X_GEN_TAC `z:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `n:B` (X_CHOOSE_THEN `y:B`
        STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC
       `group_mul U ((act:K->B->B) (group_inv G a) n) x` THEN
      SUBGOAL_THEN
       `(act:K->B->B) (group_inv G a) n IN h /\
        act a (act (group_inv G a) n) = n`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV] THEN
        SUBGOAL_THEN
         `(act:K->B->B) a (act (group_inv G a) n) =
          act (group_mul G a (group_inv G a)) n`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[GROUP_INV]; ASM_SIMP_TAC[GROUP_MUL_RINV]];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MAP_EVERY EXISTS_TAC
         [`(act:K->B->B) (group_inv G a) n`; `x:B`] THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `w:B` (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `n:B` (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)))) THEN
      MAP_EVERY EXISTS_TAC [`(act:K->B->B) a n`; `(act:K->B->B) a x`] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_EPIMORPHISM_RIGHT_COSET; GROUP_KERNEL_RIGHT_COSET] THEN
  MP_TAC(ISPECL
   [`G:K group`; `subgroup_generated (U:B group) k`; `act:K->B->B`;
    `quotient_group (subgroup_generated (U:B group) k) h`;
    `\a:K. IMAGE ((act:K->B->B) a)`;
    `right_coset (subgroup_generated (U:B group) k) h`]
   ABELIAN_GROUP_ACTION_EPIMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[GROUP_EPIMORPHISM_RIGHT_COSET; ABELIAN_GROUP_ACTION_SUBGROUP;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* The traces of a subgroup on the steps of a chain multiply to its order.   *)
(* ------------------------------------------------------------------------- *)

let CARD_SUBGROUP_CHAIN_TRACES = prove
 (`!(U:B group) W s n.
        abelian_group U /\ FINITE(group_carrier U) /\
        W 0 = {group_id U} /\ W n = group_carrier U /\
        (!i. i <= n ==> W i subgroup_of U) /\
        (!i. i < n ==> W i SUBSET W (SUC i)) /\
        s subgroup_of U
        ==> nproduct {i | i < n}
             (\i. CARD(IMAGE (right_coset (subgroup_generated U (W (SUC i)))
                                          (W i))
                             (s INTER W (SUC i)))) =
            CARD s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET group_carrier U /\ FINITE s`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m <= n
        ==> nproduct {i | i < m}
             (\i. CARD(IMAGE (right_coset (subgroup_generated U (W (SUC i)))
                                          ((W:num->B->bool) i))
                             (s INTER W (SUC i)))) =
            CARD(s INTER W m)`
  (MP_TAC o SPEC `n:num`) THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN
      ASM_REWRITE_TAC[NUMSEG_CLAUSES_LT; NPRODUCT_CLAUSES] THEN
      SUBGOAL_THEN `s INTER {group_id (U:B group)} = {group_id U}`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`U:B group`; `s:B->bool`] IN_SUBGROUP_ID) THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        REWRITE_TAC[CARD_SING]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `m <= n /\ m < n` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NUMSEG_CLAUSES_LT] THEN
    SIMP_TAC[NPRODUCT_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(W:num->B->bool) m normal_subgroup_of
      subgroup_generated U (W (SUC m)) /\
      (s INTER W (SUC m)) subgroup_of subgroup_generated U (W (SUC m)) /\
      (s INTER W (SUC m)) INTER W m = s INTER W m`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
                   SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
                   SUBGROUP_OF_INTER; INTER_SUBSET] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check (fun th ->
        can (find_term (fun u -> u = `(SUBSET):(B->bool)->(B->bool)->bool`))
            (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (U:B group) (W (SUC m))`;
      `quotient_group (subgroup_generated (U:B group) (W (SUC m))) (W m)`;
      `right_coset (subgroup_generated (U:B group) (W (SUC m))) (W m)`;
      `s INTER (W:num->B->bool) (SUC m)`] CARD_IMAGE_SUBGROUP_KERNEL) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; GROUP_KERNEL_RIGHT_COSET;
                 FINITE_INTER];
    ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The chain.                                                                *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_CHAIN_ARITH = prove
 (`!x y x' x'' a b a1 b1 h h''.
        x * h * h'' <= x' * x'' * y /\ x' * a <= h * b /\
        x'' * a1 <= h'' * b1 /\ ~(h = 0) /\ ~(h'' = 0)
        ==> x * (a1 * a) <= y * (b1 * b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h * h'') * (x * (a1 * a)) <= (h * h'') * (y * (b1 * b))`
  MP_TAC THENL
   [TRANS_TAC LE_TRANS `(x' * x'' * y) * (a1 * a)` THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(h * h'') * x * a1 * a = (x * h * h'') * (a1 * a)`
      SUBST1_TAC THENL
       [REWRITE_TAC[MULT_AC]; ASM_REWRITE_TAC[LE_MULT_RCANCEL]];
      SUBGOAL_THEN
       `(x' * x'' * y) * a1 * a = ((x' * a) * (x'' * a1)) * y /\
        (h * h'') * y * b1 * b = ((h * b) * (h'' * b1)) * y`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
      REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
      MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[LE_MULT_LCANCEL; MULT_EQ_0]]);;

let SELMER_PAIR_TRIVIAL_PIECE = prove
 (`!(G:K group) ip dp (U:B group) act t L.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L
        ==> FINITE(selmer_pair_cocycles G (ip,dp)
                    (subgroup_generated U {group_id U}) act
                    (t INTER {group_id U}) L) /\
            CARD(group_carrier(selmer_pair_cohomology G (ip,dp)
                    (subgroup_generated U {group_id U}) act
                    (t INTER {group_id U}) L)) <=
            CARD(selmer_pair_invariants G
                    (subgroup_generated U {group_id U}) act
                    (t INTER {group_id U}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_STRUCTURE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  SUBGOAL_THEN
   `IMAGE FST (selmer_pair_cocycles G (ip,dp)
                (subgroup_generated U {group_id U}) act
                (t INTER {group_id U}) L) SUBSET
    {group_id (product_group (group_carrier (G:K group))
                             (\a. (U:B group)))}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_SING;
                IN_SELMER_PAIR_COCYCLES] THEN
    SIMP_TAC[GROUP_ACTION_COCYCLES_SUBGROUP; TRIVIAL_SUBGROUP_OF; IN_SING] THEN
    MAP_EVERY X_GEN_TAC [`c:K->B`; `x:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[PRODUCT_GROUP] THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier (G:K group)` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(c:K->B) IN group_action_cocycles G U act` THEN
      SIMP_TAC[group_action_cocycles; IN_ELIM_THM; IN_COCHAIN_GROUP];
      ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`;
    `subgroup_generated (U:B group) {group_id U}`; `act:K->B->B`;
    `t INTER {group_id (U:B group)}`; `L:(K->B)->bool`]
   SELMER_PAIR_STEP_CARD_LE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SELMER_PAIR_STRUCTURE_SUBGROUP THEN
      ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF; IN_SING] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC SELMER_COCYCLE_CONDITION_SUBGROUP THEN
      ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF];
      SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; TRIVIAL_SUBGROUP_OF;
               FINITE_SING];
      ASM_SMT_TAC[FINITE_SUBSET; FINITE_SING]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `CARD(t INTER {group_id (U:B group)}) = 1` SUBST1_TAC THENL
   [SUBGOAL_THEN `t INTER {group_id (U:B group)} = {group_id U}`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`U:B group`; `t:B->bool`] IN_SUBGROUP_ID) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      REWRITE_TAC[CARD_SING]];
    ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES] THEN
  MATCH_MP_TAC(prove
   (`!c h1 h0. c <= 1 ==> h1 <= c * h0 ==> h1 <= h0`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[ARITH_RULE `c <= 1 <=> c = 0 \/ c = 1`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC)) THEN
  TRANS_TAC LE_TRANS
   `CARD {group_id (product_group (group_carrier (G:K group))
                                  (\a. (U:B group)))}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[FINITE_SING];
    REWRITE_TAC[CARD_SING; LE_REFL]]);;

let CARD_NONZERO_MEMBER = prove
 (`!s (x:A). FINITE s /\ x IN s ==> ~(CARD s = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
  ASM SET_TAC[]);;

let SELMER_PAIR_CHAIN_CARD_LE = prove
 (`!(G:K group) ip dp (U:B group) act t L W LL na nb n.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L /\
        FINITE(group_carrier U) /\
        W 0 = {group_id U} /\ W n = group_carrier U /\
        (!i. i <= n
             ==> W i subgroup_of U /\
                 !a x. a IN group_carrier G /\ x IN W i ==> act a x IN W i) /\
        (!i. i < n ==> W i SUBSET W (SUC i)) /\
        (!i. i < n
             ==> selmer_cocycle_condition G
                   (quotient_group (subgroup_generated U (W (SUC i))) (W i))
                   (\a. IMAGE (act a)) (LL i) /\
                 (!c. c IN group_action_cocycles G
                             (subgroup_generated U (W (SUC i))) act /\
                      c IN L
                      ==> RESTRICTION (group_carrier G)
                            (\a. right_coset
                                   (subgroup_generated U (W (SUC i))) (W i)
                                   (c a)) IN LL i) /\
                 FINITE(selmer_pair_cocycles G (ip,dp)
                   (quotient_group (subgroup_generated U (W (SUC i))) (W i))
                   (\a. IMAGE (act a))
                   (IMAGE (right_coset (subgroup_generated U (W (SUC i)))
                                       (W i))
                          (t INTER W (SUC i)))
                   (LL i)) /\
                 CARD(group_carrier(selmer_pair_cohomology G (ip,dp)
                   (quotient_group (subgroup_generated U (W (SUC i))) (W i))
                   (\a. IMAGE (act a))
                   (IMAGE (right_coset (subgroup_generated U (W (SUC i)))
                                       (W i))
                          (t INTER W (SUC i)))
                   (LL i))) * na i <=
                 CARD(selmer_pair_invariants G
                   (quotient_group (subgroup_generated U (W (SUC i))) (W i))
                   (\a. IMAGE (act a))
                   (IMAGE (right_coset (subgroup_generated U (W (SUC i)))
                                       (W i))
                          (t INTER W (SUC i)))) * nb i)
        ==> FINITE(selmer_pair_cocycles G (ip,dp) U act t L) /\
            CARD(group_carrier(selmer_pair_cohomology G (ip,dp) U act t L)) *
            nproduct {i | i < n} na <=
            CARD(selmer_pair_invariants G U act t) *
            nproduct {i | i < n} nb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_STRUCTURE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  SUBGOAL_THEN
   `!m. m <= n
        ==> FINITE(selmer_pair_cocycles (G:K group) (ip,dp)
                    (subgroup_generated (U:B group) (W m)) act
                    (t INTER W m) L) /\
            CARD(group_carrier(selmer_pair_cohomology G (ip,dp)
                    (subgroup_generated U (W m)) act (t INTER W m) L)) *
            nproduct {i | i < m} na <=
            CARD(selmer_pair_invariants G (subgroup_generated U (W m)) act
                    (t INTER W m)) *
            nproduct {i | i < m} nb`
  (MP_TAC o SPEC `n:num`) THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[LE_REFL; SUBGROUP_GENERATED_GROUP_CARRIER] THEN
    SUBGOAL_THEN `t INTER group_carrier (U:B group) = t` SUBST1_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `(!x:B. x IN t ==> x IN s) ==> t INTER s = t`) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[]]] THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN
    ASM_REWRITE_TAC[NUMSEG_CLAUSES_LT; NPRODUCT_CLAUSES; MULT_CLAUSES] THEN
    MATCH_MP_TAC SELMER_PAIR_TRIVIAL_PIECE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `m <= n /\ m < n` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check (fun th ->
    can (find_term (fun u -> u = `LL:num->(K->B->bool)->bool`))
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `m:num` o check (fun th ->
    can (find_term (fun u -> u = `(<=):num->num->bool`)) (concl th) &&
    is_forall(concl th) &&
    can (find_term (fun u -> u = `(subgroup_of):(B->bool)->B group->bool`))
        (concl th))) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `SUC m` o check (fun th ->
    can (find_term (fun u -> u = `(<=):num->num->bool`)) (concl th) &&
    is_forall(concl th) &&
    can (find_term (fun u -> u = `(subgroup_of):(B->bool)->B group->bool`))
        (concl th))) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `m:num` o check (fun th ->
    can (find_term (fun u -> u = `(SUBSET):(B->bool)->(B->bool)->bool`))
        (concl th) && is_forall(concl th))) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
  MP_TAC(ISPECL
   [`G:K group`; `U:B group`; `act:K->B->B`; `(W:num->B->bool) m`;
    `(W:num->B->bool) (SUC m)`] SELMER_PAIR_QUOTIENT_PIECE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `(W:num->B->bool) (SUC m)`]
   SELMER_PAIR_STRUCTURE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `U:B group`; `act:K->B->B`; `L:(K->B)->bool`;
    `(W:num->B->bool) (SUC m)`] SELMER_COCYCLE_CONDITION_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(t INTER W (SUC m)) INTER W m = t INTER (W:num->B->bool) m /\
    FINITE((W:num->B->bool) (SUC m))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(W:num->B->bool) m SUBSET W (SUC m)` THEN SET_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier (U:B group)` THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`;
    `subgroup_generated (U:B group) (W (SUC m))`; `act:K->B->B`;
    `t INTER (W:num->B->bool) (SUC m)`; `L:(K->B)->bool`;
    `quotient_group (subgroup_generated (U:B group) (W (SUC m))) (W m)`;
    `\a:K. IMAGE ((act:K->B->B) a)`;
    `(LL:num->(K->B->bool)->bool) m`;
    `right_coset (subgroup_generated (U:B group) (W (SUC m))) (W m)`]
   SELMER_PAIR_CARD_LE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_GENERATED_IDEMPOT] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[NUMSEG_CLAUSES_LT] THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  MATCH_MP_TAC SELMER_PAIR_CHAIN_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`CARD(group_carrier(selmer_pair_cohomology (G:K group) (ip,dp)
            (subgroup_generated (U:B group) ((W:num->B->bool) m))
            (act:K->B->B) (t INTER W m) L))`;
    `CARD(group_carrier(selmer_pair_cohomology (G:K group) (ip,dp)
            (quotient_group
              (subgroup_generated (U:B group) ((W:num->B->bool) (SUC m)))
              (W m))
            (\a. IMAGE ((act:K->B->B) a))
            (IMAGE (right_coset (subgroup_generated U (W (SUC m))) (W m))
                   (t INTER W (SUC m)))
            ((LL:num->(K->B->bool)->bool) m)))`;
    `CARD(selmer_pair_invariants (G:K group)
            (subgroup_generated (U:B group) ((W:num->B->bool) m))
            (act:K->B->B) (t INTER W m))`;
    `CARD(selmer_pair_invariants (G:K group)
            (quotient_group
              (subgroup_generated (U:B group) ((W:num->B->bool) (SUC m)))
              (W m))
            (\a. IMAGE ((act:K->B->B) a))
            (IMAGE (right_coset (subgroup_generated U (W (SUC m))) (W m))
                   (t INTER W (SUC m))))`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_NONZERO_MEMBER THEN EXISTS_TAC `group_id U:B` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier (U:B group)` THEN
      ASM_SIMP_TAC[SUBSET; selmer_pair_invariants; IN_ELIM_THM; IN_INTER];
      ASM_SIMP_TAC[selmer_pair_invariants; IN_ELIM_THM; IN_INTER;
                   IN_SUBGROUP_ID]];
    MATCH_MP_TAC CARD_NONZERO_MEMBER THEN EXISTS_TAC
     `right_coset (subgroup_generated (U:B group) ((W:num->B->bool) (SUC m)))
                  (W m) (group_id U)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
       `IMAGE (right_coset
                (subgroup_generated (U:B group) ((W:num->B->bool) (SUC m)))
                (W m))
              (t INTER W (SUC m))` THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_INTER] THEN
      SIMP_TAC[SUBSET; selmer_pair_invariants; IN_ELIM_THM];
      REWRITE_TAC[selmer_pair_invariants; IN_ELIM_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN
        ASM_SIMP_TAC[IN_INTER; IN_SUBGROUP_ID];
        X_GEN_TAC `a:K` THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o SPECL [`a:K`; `group_id U:B`] o check (fun th ->
          is_forall(concl th) && can (find_term (fun u -> u =
           `right_coset
             (subgroup_generated (U:B group) ((W:num->B->bool) (SUC m)))
             (W m)`)) (concl th))) THEN
        (ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBGROUP_ID]; ALL_TAC]) THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]]]]);;

let SELMER_PAIR_CHAIN_COUNT = prove
 (`!(G:K group) ip dp (U:B group) act t L W LL u0 n.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L /\
        FINITE(group_carrier U) /\
        W 0 = {group_id U} /\ W n = group_carrier U /\
        (!i. i <= n
             ==> W i subgroup_of U /\
                 !a x. a IN group_carrier G /\ x IN W i ==> act a x IN W i) /\
        (!i. i < n ==> W i SUBSET W (SUC i)) /\
        u0 subgroup_of U /\
        (!i. i < n
             ==> selmer_cocycle_condition G
                   (quotient_group (subgroup_generated U (W (SUC i))) (W i))
                   (\a. IMAGE (act a)) (LL i) /\
                 (!c. c IN group_action_cocycles G
                             (subgroup_generated U (W (SUC i))) act /\
                      c IN L
                      ==> RESTRICTION (group_carrier G)
                            (\a. right_coset
                                   (subgroup_generated U (W (SUC i))) (W i)
                                   (c a)) IN LL i) /\
                 FINITE(IMAGE FST (selmer_pair_cocycles G (ip,dp)
                   (quotient_group (subgroup_generated U (W (SUC i))) (W i))
                   (\a. IMAGE (act a))
                   (IMAGE (right_coset (subgroup_generated U (W (SUC i)))
                                       (W i))
                          (t INTER W (SUC i)))
                   (LL i))) /\
                 CARD(IMAGE FST (selmer_pair_cocycles G (ip,dp)
                   (quotient_group (subgroup_generated U (W (SUC i))) (W i))
                   (\a. IMAGE (act a))
                   (IMAGE (right_coset (subgroup_generated U (W (SUC i)))
                                       (W i))
                          (t INTER W (SUC i)))
                   (LL i))) <=
                 CARD(IMAGE (right_coset (subgroup_generated U (W (SUC i)))
                                         (W i))
                            (u0 INTER W (SUC i))))
        ==> FINITE(selmer_pair_cocycles G (ip,dp) U act t L) /\
            CARD(group_carrier(selmer_pair_cohomology G (ip,dp) U act t L)) *
            CARD t <=
            CARD(selmer_pair_invariants G U act t) * CARD u0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_STRUCTURE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  MP_TAC(ISPECL
   [`U:B group`; `W:num->B->bool`; `t:B->bool`; `n:num`]
   CARD_SUBGROUP_CHAIN_TRACES) THEN
  MP_TAC(ISPECL
   [`U:B group`; `W:num->B->bool`; `u0:B->bool`; `n:num`]
   CARD_SUBGROUP_CHAIN_TRACES) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `L:(K->B)->bool`; `W:num->B->bool`;
    `LL:num->(K->B->bool)->bool`;
    `\i. CARD(IMAGE (right_coset
                      (subgroup_generated (U:B group)
                                          ((W:num->B->bool) (SUC i)))
                      (W i))
                    (t INTER W (SUC i)))`;
    `\i. CARD(IMAGE (right_coset
                      (subgroup_generated (U:B group)
                                          ((W:num->B->bool) (SUC i)))
                      (W i))
                    (u0 INTER W (SUC i)))`;
    `n:num`] SELMER_PAIR_CHAIN_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    can (find_term (fun u -> u = `LL:num->(K->B->bool)->bool`))
        (concl th))) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i <= n /\ SUC i <= n` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    can (find_term (fun u -> u = `(<=):num->num->bool`)) (concl th) &&
    is_forall(concl th) &&
    can (find_term (fun u -> u = `(subgroup_of):(B->bool)->B group->bool`))
        (concl th))) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `SUC i` o check (fun th ->
    can (find_term (fun u -> u = `(<=):num->num->bool`)) (concl th) &&
    is_forall(concl th) &&
    can (find_term (fun u -> u = `(subgroup_of):(B->bool)->B group->bool`))
        (concl th))) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    can (find_term (fun u -> u = `(SUBSET):(B->bool)->(B->bool)->bool`))
        (concl th) && is_forall(concl th))) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
  MP_TAC(ISPECL
   [`G:K group`; `U:B group`; `act:K->B->B`; `(W:num->B->bool) i`;
    `(W:num->B->bool) (SUC i)`] SELMER_PAIR_QUOTIENT_PIECE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`; `(W:num->B->bool) (SUC i)`]
   SELMER_PAIR_STRUCTURE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE((W:num->B->bool) (SUC i))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier (U:B group)` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`;
    `subgroup_generated (U:B group) (W (SUC i))`; `act:K->B->B`;
    `t INTER (W:num->B->bool) (SUC i)`;
    `quotient_group (subgroup_generated (U:B group) (W (SUC i))) (W i)`;
    `\a:K. IMAGE ((act:K->B->B) a)`;
    `right_coset (subgroup_generated (U:B group) (W (SUC i))) (W i)`]
   SELMER_PAIR_STRUCTURE_EPIMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`;
    `quotient_group (subgroup_generated (U:B group) (W (SUC i))) (W i)`;
    `\a:K. IMAGE ((act:K->B->B) a)`;
    `IMAGE (right_coset (subgroup_generated (U:B group) (W (SUC i))) (W i))
           (t INTER W (SUC i))`;
    `(LL:num->(K->B->bool)->bool) i`] SELMER_PAIR_STEP_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] LE_TRANS) THEN
  GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
  ASM_REWRITE_TAC[LE_MULT_RCANCEL]);;

the_interface := mg_selmer_pair_count_saved_interface;;
type_invention_error := mg_selmer_pair_count_saved_tie;;
