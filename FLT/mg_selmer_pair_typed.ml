(* ========================================================================= *)
(* The count on a chain for the groups of pairs of a cocycle and a point,    *)
(* with the two typed conditions away from the marked place.                 *)
(*                                                                           *)
(* The admitted cocycles are those of selmer_typed_condition (nr,il) U u0 fl *)
(* (trivial on the set nr, with values in the subgroup u0 on the set il, and *)
(* in a given admitted set fl). Let nr act trivially on U and let u0 hold    *)
(* the displacements a x / x, a in il. For stable subgroups h <= k of U the  *)
(* quotient k / h with the action on cosets inherits these data: nr acts     *)
(* trivially, the image of u0 meet k is a subgroup that holds the            *)
(* displacements of il (SELMER_TYPED_DATA_QUOTIENT_PIECE), the image of      *)
(* t meet k gives the structure at the marked place                          *)
(* (SELMER_PAIR_STRUCTURE_QUOTIENT_PIECE), and the typed condition of U      *)
(* passes to the typed condition of the quotient as soon as fl passes to the *)
(* admitted set chosen there (SELMER_TYPED_CONDITION_QUOTIENT_PIECE). So on  *)
(* a chain 1 = W 0 <= W 1 <= ... <= W n = U of stable subgroups, if at every *)
(* step the cocycles that occur in pairs are at most as many as the image of *)
(* u0 meet W (i + 1), then |H^1(U)| |t| <= |H^0(U)| |u0|                     *)
(* (SELMER_PAIR_TYPED_CHAIN_COUNT). When the pair cocycles are finitely many *)
(* a set of as many pairs as H^1 has elements represents every pair cocycle  *)
(* modulo pair coboundaries (SELMER_PAIR_COCYCLES_REPRESENTATIVES).          *)
(* ========================================================================= *)

let mg_selmer_pair_typed_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_selmer_pair_count.ml";;
type_invention_error := true;;

let mg_selmer_pair_typed_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A finite quotient group has a set of representatives of its own order;    *)
(* a group killed by n has only epimorphic images killed by n; three small   *)
(* lemmas on orders, on the displacements of an endomorphism and on chains   *)
(* of sets.                                                                  *)
(* ------------------------------------------------------------------------- *)

let FINITE_QUOTIENT_GROUP_REPRESENTATIVES = prove
 (`!(G:A group) n.
        n normal_subgroup_of G /\ FINITE(group_carrier(quotient_group G n))
        ==> ?r. FINITE r /\ ~(r = {}) /\ r SUBSET group_carrier G /\
                CARD r = CARD(group_carrier(quotient_group G n)) /\
                !x. x IN group_carrier G
                    ==> ?y. y IN r /\ group_div G x y IN n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `group_carrier(quotient_group G (n:A->bool)) = group_cosets G n`
  SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `n:A->bool`]
    RIGHT_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `r:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `n:A->bool`; `r:A->bool`]
    RIGHT_COSET_REPRESENTATIVES_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G ==> ?y. y IN r /\ group_div G x y IN n`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o EXISTENCE) THEN
    EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(x:A) IN right_coset G n y` THEN
    MP_TAC(ISPECL [`G:A group`; `n:A->bool`; `x:A`; `y:A`]
      IN_RIGHT_COSET) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[group_div]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_id G:A`) THEN
  REWRITE_TAC[GROUP_ID] THEN SET_TAC[]);;

let GROUP_POW_EQ_ID_EPIMORPHIC_IMAGE = prove
 (`!(G:A group) (H:B group) f n.
        group_epimorphism (G,H) f /\
        (!x. x IN group_carrier G ==> group_pow G x n = group_id G)
        ==> !y. y IN group_carrier H ==> group_pow H y n = group_id H`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SIMP_TAC[]);;

(* A group of prime order q is not killed by q^0. *)

let GROUP_POW_EXP_PRIME_ORDER_NONZERO = prove
 (`!(G:A group) q m.
        prime q /\ CARD(group_carrier G) = q /\
        (!x. x IN group_carrier G ==> group_pow G x (q EXP m) = group_id G)
        ==> ~(m = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `group_carrier G = {group_id G:A}` ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(a:A) IN s /\ (!x. x IN s ==> x = a) ==> s = {a}`) THEN
    REWRITE_TAC[GROUP_ID] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
    ASM_SIMP_TAC[EXP; GROUP_POW_1];
    ASM_MESON_TAC[CARD_SING; PRIME_1]]);;

(* The displacement f x / x of an endomorphism f of an abelian group, at an  *)
(* element killed by n, is killed by n.                                      *)

let GROUP_HOMOMORPHISM_DISPLACEMENT_POW = prove
 (`!(G:A group) f x n.
        abelian_group G /\ group_homomorphism (G,G) f /\
        x IN group_carrier G /\ group_pow G x n = group_id G
        ==> group_pow G (group_div G (f x) x) n = group_id G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:A->A) x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[group_div; ABELIAN_GROUP_MUL_POW; GROUP_INV;
               GSYM GROUP_INV_POW] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID]);;

(* A chain of sets that grows at every step below n grows between any two    *)
(* indices up to n.                                                          *)

let SUBSET_CHAIN_LE = prove
 (`!(s:num->A->bool) n.
        (!i. i < n ==> s i SUBSET s (SUC i))
        ==> !i j. i <= j /\ j <= n ==> s i SUBSET s j`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[LE; SUBSET_REFL];
    REWRITE_TAC[LE] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[SUBSET_REFL];
      TRANS_TAC SUBSET_TRANS `(s:num->A->bool) j` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `SUC j <= n` THEN ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC `SUC j <= n` THEN ARITH_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* The quotient of a stable subgroup k by a stable subgroup h: the structure *)
(* at the marked place and the data of the typed conditions.                 *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_STRUCTURE_QUOTIENT_PIECE = prove
 (`!(G:K group) ip dp (U:B group) act t h k.
        selmer_pair_structure G (ip,dp) U act t /\
        k subgroup_of U /\ h subgroup_of U /\ h SUBSET k /\
        (!a x. a IN group_carrier G /\ x IN h ==> act a x IN h) /\
        (!a x. a IN group_carrier G /\ x IN k ==> act a x IN k)
        ==> selmer_pair_structure G (ip,dp)
              (quotient_group (subgroup_generated U k) h)
              (\a. IMAGE (act a))
              (IMAGE (right_coset (subgroup_generated U k) h) (t INTER k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP SELMER_PAIR_STRUCTURE) THEN
  MP_TAC(ISPECL [`G:K group`; `U:B group`; `act:K->B->B`; `h:B->bool`;
                 `k:B->bool`] SELMER_PAIR_QUOTIENT_PIECE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`;
    `subgroup_generated (U:B group) k`; `act:K->B->B`; `t INTER k:B->bool`;
    `quotient_group (subgroup_generated (U:B group) k) h`;
    `\a:K. IMAGE ((act:K->B->B) a)`;
    `right_coset (subgroup_generated (U:B group) k) h`]
   SELMER_PAIR_STRUCTURE_EPIMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SELMER_PAIR_STRUCTURE_SUBGROUP THEN ASM_REWRITE_TAC[]);;

let SELMER_TYPED_DATA_QUOTIENT_PIECE = prove
 (`!(G:K group) (U:B group) act nr il u0 h k.
        abelian_group_action G U act /\
        k subgroup_of U /\ h subgroup_of U /\ h SUBSET k /\
        (!a x. a IN group_carrier G /\ x IN h ==> act a x IN h) /\
        (!a x. a IN group_carrier G /\ x IN k ==> act a x IN k) /\
        nr SUBSET group_carrier G /\ il SUBSET group_carrier G /\
        (!a x. a IN nr /\ x IN group_carrier U ==> act a x = x) /\
        u0 subgroup_of U /\
        (!a x. a IN il /\ x IN group_carrier U
               ==> group_div U (act a x) x IN u0)
        ==> (!a c. a IN nr /\
                   c IN group_carrier
                         (quotient_group (subgroup_generated U k) h)
                   ==> IMAGE (act a) c = c) /\
            IMAGE (right_coset (subgroup_generated U k) h) (u0 INTER k)
            subgroup_of quotient_group (subgroup_generated U k) h /\
            (!a c. a IN il /\
                   c IN group_carrier
                         (quotient_group (subgroup_generated U k) h)
                   ==> group_div (quotient_group (subgroup_generated U k) h)
                                 (IMAGE (act a) c) c IN
                       IMAGE (right_coset (subgroup_generated U k) h)
                             (u0 INTER k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!a:K. a IN nr ==> a IN group_carrier G) /\
    (!a:K. a IN il ==> a IN group_carrier G) /\
    (!x:B. x IN k ==> x IN group_carrier U)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `U:B group`; `act:K->B->B`; `h:B->bool`;
                 `k:B->bool`] SELMER_PAIR_QUOTIENT_PIECE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `group_carrier(quotient_group (subgroup_generated U k) h) =
    IMAGE (right_coset (subgroup_generated (U:B group) k) h) k`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `right_coset (subgroup_generated U k) h ((act:K->B->B) a x)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `subgroup_generated (U:B group) k` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
                 SUBGROUP_OF_INTER; INTER_SUBSET];
    X_GEN_TAC `a:K` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(act:K->B->B) a x IN k` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div (quotient_group (subgroup_generated U k) h)
        (IMAGE ((act:K->B->B) a) (right_coset (subgroup_generated U k) h x))
        (right_coset (subgroup_generated U k) h x) =
      right_coset (subgroup_generated U k) h (group_div U (act a x) x)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`subgroup_generated (U:B group) k`;
        `quotient_group (subgroup_generated (U:B group) k) h`;
        `right_coset (subgroup_generated (U:B group) k) h`]
       GROUP_HOMOMORPHISM_DIV) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   GROUP_DIV_SUBGROUP_GENERATED] THEN
      DISCH_THEN(MP_TAC o SPECL [`(act:K->B->B) a x`; `x:B`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[IN_INTER] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* The typed condition on a quotient of stable subgroups is admitted, and    *)
(* the typed condition of U passes to it along the coset map, when the given *)
(* admitted set fl'' of the quotient receives the cocycles of fl.            *)
(* ------------------------------------------------------------------------- *)

let SELMER_TYPED_CONDITION_QUOTIENT_PIECE = prove
 (`!(G:K group) (U:B group) act nr il u0 fl fl'' h k.
        abelian_group_action G U act /\
        k subgroup_of U /\ h subgroup_of U /\ h SUBSET k /\
        (!a x. a IN group_carrier G /\ x IN h ==> act a x IN h) /\
        (!a x. a IN group_carrier G /\ x IN k ==> act a x IN k) /\
        nr SUBSET group_carrier G /\ il SUBSET group_carrier G /\
        (!a x. a IN nr /\ x IN group_carrier U ==> act a x = x) /\
        u0 subgroup_of U /\
        (!a x. a IN il /\ x IN group_carrier U
               ==> group_div U (act a x) x IN u0) /\
        selmer_cocycle_condition G
          (quotient_group (subgroup_generated U k) h)
          (\a. IMAGE (act a)) fl'' /\
        (!c. c IN group_action_cocycles G (subgroup_generated U k) act /\
             c IN fl
             ==> RESTRICTION (group_carrier G)
                   (\a. right_coset (subgroup_generated U k) h (c a)) IN
                 fl'')
        ==> selmer_cocycle_condition G
              (quotient_group (subgroup_generated U k) h)
              (\a. IMAGE (act a))
              (selmer_typed_condition (nr,il)
                (quotient_group (subgroup_generated U k) h)
                (IMAGE (right_coset (subgroup_generated U k) h)
                       (u0 INTER k))
                fl'') /\
            (!c. c IN group_action_cocycles G (subgroup_generated U k) act /\
                 c IN selmer_typed_condition (nr,il) U u0 fl
                 ==> RESTRICTION (group_carrier G)
                       (\a. right_coset (subgroup_generated U k) h (c a)) IN
                     selmer_typed_condition (nr,il)
                       (quotient_group (subgroup_generated U k) h)
                       (IMAGE (right_coset (subgroup_generated U k) h)
                              (u0 INTER k))
                       fl'')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `U:B group`; `act:K->B->B`; `nr:K->bool`; `il:K->bool`;
    `u0:B->bool`; `h:B->bool`; `k:B->bool`]
   SELMER_TYPED_DATA_QUOTIENT_PIECE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `U:B group`; `act:K->B->B`; `h:B->bool`;
                 `k:B->bool`] SELMER_PAIR_QUOTIENT_PIECE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SELMER_COCYCLE_CONDITION_TYPED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `c:K->B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `subgroup_generated (U:B group) k`; `act:K->B->B`;
    `nr:K->bool`; `il:K->bool`; `u0 INTER k:B->bool`; `fl:(K->B)->bool`;
    `quotient_group (subgroup_generated (U:B group) k) h`;
    `fl'':(K->(B->bool))->bool`;
    `right_coset (subgroup_generated (U:B group) k) h`]
   SELMER_TYPED_CONDITION_QUOTIENT) THEN
  ASM_SIMP_TAC[GROUP_EPIMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`G:K group`; `U:B group`; `act:K->B->B`; `nr:K->bool`; `il:K->bool`;
    `u0:B->bool`; `fl:(K->B)->bool`; `k:B->bool`; `c:K->B`]
   SELMER_TYPED_CONDITION_SUBGROUP_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The count on a chain with the typed conditions: if at every step the      *)
(* cocycles that occur in pairs are at most as many as the image of          *)
(* u0 meet W (i + 1), then |H^1(U)| |t| <= |H^0(U)| |u0|.                    *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_TYPED_CHAIN_COUNT = prove
 (`!(G:K group) ip dp (U:B group) act t nr il u0 fl W FL n.
        selmer_pair_structure G (ip,dp) U act t /\
        FINITE(group_carrier U) /\
        nr SUBSET group_carrier G /\ il SUBSET group_carrier G /\
        (!a x. a IN nr /\ x IN group_carrier U ==> act a x = x) /\
        u0 subgroup_of U /\
        (!a x. a IN il /\ x IN group_carrier U
               ==> group_div U (act a x) x IN u0) /\
        selmer_cocycle_condition G U act fl /\
        W 0 = {group_id U} /\ W n = group_carrier U /\
        (!i. i <= n
             ==> W i subgroup_of U /\
                 !a x. a IN group_carrier G /\ x IN W i ==> act a x IN W i) /\
        (!i. i < n ==> W i SUBSET W (SUC i)) /\
        (!i. i < n
             ==> selmer_cocycle_condition G
                   (quotient_group (subgroup_generated U (W (SUC i))) (W i))
                   (\a. IMAGE (act a)) (FL i) /\
                 (!c. c IN group_action_cocycles G
                             (subgroup_generated U (W (SUC i))) act /\
                      c IN fl
                      ==> RESTRICTION (group_carrier G)
                            (\a. right_coset
                                   (subgroup_generated U (W (SUC i))) (W i)
                                   (c a)) IN FL i) /\
                 FINITE(IMAGE FST (selmer_pair_cocycles G (ip,dp)
                   (quotient_group (subgroup_generated U (W (SUC i))) (W i))
                   (\a. IMAGE (act a))
                   (IMAGE (right_coset (subgroup_generated U (W (SUC i)))
                                       (W i))
                          (t INTER W (SUC i)))
                   (selmer_typed_condition (nr,il)
                     (quotient_group (subgroup_generated U (W (SUC i)))
                                     (W i))
                     (IMAGE (right_coset (subgroup_generated U (W (SUC i)))
                                         (W i))
                            (u0 INTER W (SUC i)))
                     (FL i)))) /\
                 CARD(IMAGE FST (selmer_pair_cocycles G (ip,dp)
                   (quotient_group (subgroup_generated U (W (SUC i))) (W i))
                   (\a. IMAGE (act a))
                   (IMAGE (right_coset (subgroup_generated U (W (SUC i)))
                                       (W i))
                          (t INTER W (SUC i)))
                   (selmer_typed_condition (nr,il)
                     (quotient_group (subgroup_generated U (W (SUC i)))
                                     (W i))
                     (IMAGE (right_coset (subgroup_generated U (W (SUC i)))
                                         (W i))
                            (u0 INTER W (SUC i)))
                     (FL i)))) <=
                 CARD(IMAGE (right_coset (subgroup_generated U (W (SUC i)))
                                         (W i))
                            (u0 INTER W (SUC i))))
        ==> FINITE(selmer_pair_cocycles G (ip,dp) U act t
                     (selmer_typed_condition (nr,il) U u0 fl)) /\
            CARD(group_carrier
                  (selmer_pair_cohomology G (ip,dp) U act t
                     (selmer_typed_condition (nr,il) U u0 fl))) *
            CARD t <=
            CARD(selmer_pair_invariants G U act t) * CARD u0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["ps"; "fin"; "nrg"; "ilg"; "nrt"; "u0s"; "dis"; "adm"; "w0";
           "wn"; "chain"; "inc"; "steps"] (CONJUNCTS th))) THEN
  USE_THEN "ps"
   (ASSUME_TAC o CONJUNCT1 o MATCH_MP SELMER_PAIR_STRUCTURE) THEN
  MP_TAC(ISPECL
   [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`; `act:K->B->B`;
    `t:B->bool`;
    `selmer_typed_condition (nr:K->bool,il:K->bool) (U:B group) u0
                            (fl:(K->B)->bool)`;
    `W:num->B->bool`;
    `\i. selmer_typed_condition (nr:K->bool,il:K->bool)
           (quotient_group
             (subgroup_generated (U:B group) ((W:num->B->bool) (SUC i)))
             (W i))
           (IMAGE (right_coset (subgroup_generated U (W (SUC i))) (W i))
                  (u0 INTER W (SUC i)))
           ((FL:num->(K->(B->bool))->bool) i)`;
    `u0:B->bool`; `n:num`]
   SELMER_PAIR_CHAIN_COUNT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SELMER_COCYCLE_CONDITION_TYPED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i <= n /\ SUC i <= n` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `i:num < n` THEN ARITH_TAC; ALL_TAC] THEN
  USE_THEN "chain" (fun th ->
    STRIP_ASSUME_TAC(MP (SPEC `SUC i` th) (ASSUME `SUC i <= n`))) THEN
  USE_THEN "chain" (fun th ->
    STRIP_ASSUME_TAC(MP (SPEC `i:num` th) (ASSUME `i:num <= n`))) THEN
  USE_THEN "inc" (fun th ->
    ASSUME_TAC(MP (SPEC `i:num` th) (ASSUME `i:num < n`))) THEN
  USE_THEN "steps" (fun th ->
    STRIP_ASSUME_TAC(MP (SPEC `i:num` th) (ASSUME `i:num < n`))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SELMER_TYPED_CONDITION_QUOTIENT_PIECE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Representatives: finitely many pair cocycles have a set of as many pairs  *)
(* as H^1 has elements that meets every class modulo pair coboundaries.      *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_COCYCLES_REPRESENTATIVES = prove
 (`!(G:K group) ip dp (U:B group) act t L.
        selmer_pair_structure G (ip,dp) U act t /\
        selmer_cocycle_condition G U act L /\
        FINITE(selmer_pair_cocycles G (ip,dp) U act t L)
        ==> ?rp. FINITE rp /\ ~(rp = {}) /\
                 rp SUBSET selmer_pair_cocycles G (ip,dp) U act t L /\
                 CARD rp =
                 CARD(group_carrier
                       (selmer_pair_cohomology G (ip,dp) U act t L)) /\
                 !c x. (c,x) IN selmer_pair_cocycles G (ip,dp) U act t L
                       ==> ?c0 x0.
                             (c0,x0) IN rp /\
                             group_div
                              (prod_group
                                (product_group (group_carrier G) (\a. U)) U)
                              (c,x) (c0,x0) IN
                             selmer_pair_coboundaries G U act t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`;
                 `act:K->B->B`; `t:B->bool`; `L:(K->B)->bool`]
    SUBGROUP_OF_SELMER_PAIR_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`;
                 `act:K->B->B`; `t:B->bool`]
    SUBGROUP_OF_SELMER_PAIR_COBOUNDARIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `ip:K->bool`; `dp:K->bool`; `U:B group`;
                 `act:K->B->B`; `t:B->bool`; `L:(K->B)->bool`]
    SELMER_PAIR_COBOUNDARIES_SUBSET_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SELMER_PAIR_STRUCTURE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABELIAN_GROUP_ACTION) THEN
  SUBGOAL_THEN
   `selmer_pair_coboundaries G U act t normal_subgroup_of
    subgroup_generated
     (prod_group (product_group (group_carrier (G:K group))
                                (\a. (U:B group))) U)
     (selmer_pair_cocycles G (ip,dp) U act t L)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
                 ABELIAN_PROD_GROUP; ABELIAN_PRODUCT_GROUP;
                 SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated
      (prod_group (product_group (group_carrier (G:K group))
                                 (\a. (U:B group))) U)
      (selmer_pair_cocycles G (ip,dp) U act t L)`;
    `selmer_pair_coboundaries (G:K group) (U:B group) act t`]
   FINITE_QUOTIENT_GROUP_REPRESENTATIVES) THEN
  ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_DIV_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[selmer_pair_cohomology] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `rp:(K->B)#B->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`c:K->B`; `x:B`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(c:K->B,x:B)`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN DISCH_THEN ACCEPT_TAC);;

the_interface := mg_selmer_pair_typed_saved_interface;;
type_invention_error := mg_selmer_pair_typed_saved_tie;;
