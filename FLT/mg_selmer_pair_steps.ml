(* ========================================================================= *)
(* The step statement of the count in cocycles: at a step of prime order q   *)
(* the cocycles that occur in pairs are at most as many as the trace u0.     *)
(*                                                                           *)
(* Setting (FLT/mg_selmer_pair_inertia.ml): k an algebraically closed        *)
(* field of characteristic 0, Galois over its prime field, with Galois group *)
(* G; valuations (vp,mp) over p and (vq,mq) over q; U a G-module of order q, *)
(* flat over Z localized at q, with the trivial action or with the action    *)
(* through the cyclotomic character modulo q; u0 a subgroup of U that holds  *)
(* the displacements of the inertia group over q. A pair (c,x) consists of a *)
(* cocycle c that is flat for the modulus q^m, trivial on a set nr that      *)
(* holds the inertia groups over the primes outside {p,q}, with values in u0 *)
(* on the inertia group over q, and of x in U with c = dx on the inertia     *)
(* group over p (selmer_pair_cocycles with selmer_typed_condition).          *)
(*                                                                           *)
(* SELMER_PAIR_STEP_COCYCLES_CARD_LE_GEN: the set of the first components c  *)
(* is finite with at most CARD u0 elements. The cases:                       *)
(*  - trivial action, q odd or u0 = 1: c is a homomorphism, trivial on the   *)
(*    inertia groups over p (c = dx = 1 there, and the valuations over p are *)
(*    conjugate), over q (flatness at an odd prime; or the values in u0) and *)
(*    over the other primes; it is continuous, so it is trivial by           *)
(*    QBAR_ALGEBRAIC_CLOSURE_HOMOMORPHISM_UNRAMIFIED_TRIVIAL: one cocycle;   *)
(*  - q = 2 (the action on a group of order 2 is trivial) and u0 = U: c is   *)
(*    trivial on the inertia groups over the odd primes: at most two         *)
(*    cocycles by KUMMER_RATIONAL_UNIT_TWO;                                  *)
(*  - cyclotomic action, q odd: by QBAR_INERTIA_MOVES_PRIME_ROOT_OF_UNITY an *)
(*    element of the inertia group over q moves a q-th root of unity, so it  *)
(*    has a displacement other than 1 on U and u0 = U; by                    *)
(*    KUMMER_RATIONAL_UNIT_MU every c is a coboundary: at most q cocycles.   *)
(* SELMER_PAIR_STEP_COCYCLES_CARD_LE: the same with nr the set of all        *)
(* elements of inertia groups over the primes outside {p,q}, written out.    *)
(*                                                                           *)
(* The four theorems named in the cases are read by needs lines, from        *)
(* FLT/mg_galois_unramified_qbar.ml (the first),                             *)
(* FLT/mg_kummer_rational_two.ml (the second),                               *)
(* FLT/mg_galois_unramified_cyc.ml (the third) and                           *)
(* FLT/mg_kummer_rational_mu.ml (the fourth); the theorems of this file      *)
(* use them at their own types.                                              *)
(* ========================================================================= *)

let mg_selmer_pair_steps_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_selmer_pair_inertia.ml";;
type_invention_error := false;;
needs "FLT/mg_kummer_rational_mu.ml";;
type_invention_error := false;;
needs "FLT/mg_kummer_rational_two.ml";;
type_invention_error := false;;
needs "FLT/mg_galois_unramified_qbar.ml";;
type_invention_error := false;;
needs "FLT/mg_galois_unramified_cyc.ml";;
type_invention_error := true;;

let mg_selmer_pair_steps_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A variant of prove that admits no premise but the statements of the four  *)
(* theorems named in the header: the theorems proved with it have none.      *)
(* ------------------------------------------------------------------------- *)

let e5s_prove =
  let given =
    map concl [QBAR_ALGEBRAIC_CLOSURE_HOMOMORPHISM_UNRAMIFIED_TRIVIAL;
               QBAR_INERTIA_MOVES_PRIME_ROOT_OF_UNITY;
               KUMMER_RATIONAL_UNIT_MU; KUMMER_RATIONAL_UNIT_TWO] in
  fun (tm,tac) ->
    let th = TAC_PROOF(([],tm),tac) in
    let t' = concl th in
    let th' =
      if t' = tm then th else
      try EQ_MP (ALPHA t' tm) th
      with Failure _ -> failwith "e5s_prove: wrong theorem" in
    if forall (fun h -> exists (aconv h) given) (hyp th') then th'
    else failwith "e5s_prove: a premise that is not one of the four";;

(* ------------------------------------------------------------------------- *)
(* The trivial action: a flat cocycle that is trivial on the inertia group   *)
(* of one valuation over q and on the inertia groups over the other primes   *)
(* is the trivial cocycle.                                                   *)
(* ------------------------------------------------------------------------- *)

let SELMER_ETALE_COCYCLE_EQ_TRIVIAL = e5s_prove
 (`!(k:D ring) q vq mq (U:B group) act c n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        prime q /\ valuation_lies_over k (vq,mq) q /\ 2 <= n /\
        (!a y. a IN group_carrier
                     (galois_group (subfield_generated k {},k) I) /\
               y IN group_carrier U
               ==> act a y = y) /\
        c IN group_action_cocycles
               (galois_group (subfield_generated k {},k) I) U act /\
        c IN selmer_flat_cocycles
               (subring_generated k (rat_localized_at k q),k) (\y. y)
               U act n /\
        (!a. a IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k vq) mq)
             ==> c a = group_id U) /\
        (!r v mm a.
             prime r /\ ~(r = q) /\
             valuation_lies_over k (v,mm) r /\
             a IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) mm)
             ==> c a = group_id U)
        ==> c = RESTRICTION
                 (group_carrier (galois_group (subfield_generated k {},k) I))
                 (\a. group_id U)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:D ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group (subfield_generated k {},k) (I:D->D),U:B group) c`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ACTION_COCYCLE_HOMOMORPHISM THEN
    EXISTS_TAC `act:(D->D)->B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> (c:(D->D)->B) a IN group_carrier U /\
            (act:(D->D)->B->B) a (group_id U) = group_id U`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN_GROUP_ACTION_COCYCLES]; ASM_SIMP_TAC[GROUP_ID]];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_ACTION_COCYCLE_EQ_TRIVIAL THEN
  EXISTS_TAC `act:(D->D)->B->B` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SPECL [`k:D ring`; `U:B group`; `c:(D->D)->B`]
    QBAR_ALGEBRAIC_CLOSURE_HOMOMORPHISM_UNRAMIFIED_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:D ring`; `q:num`; `U:B group`; `act:(D->D)->B->B`;
      `c:(D->D)->B`; `n:num`] SELMER_FLAT_COCYCLE_FINITE_LEVEL) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`r:num`; `v:D->bool`; `mm:D->bool`; `a:D->D`] THEN
    STRIP_TAC THEN ASM_CASES_TAC `r:num = q` THENL
     [UNDISCH_THEN `r:num = q` SUBST_ALL_TAC THEN
      MP_TAC(ISPECL
       [`k:D ring`; `q:num`; `vq:D->bool`; `mq:D->bool`; `v:D->bool`;
        `mm:D->bool`; `U:B group`; `c:(D->D)->B`]
       GALOIS_REP_TRIVIAL_ON_INERTIA_AT_ONE_PLACE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`r:num`; `v:D->bool`; `mm:D->bool`; `a:D->D`]) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The trivial action, q odd or u0 = 1: one cocycle.                         *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_STEP_ETALE_ONE = e5s_prove
 (`!(k:D ring) p q vp mp vq mq (U:B group) act dp t u0 m nr.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        prime p /\ prime q /\
        valuation_lies_over k (vp,mp) p /\ valuation_lies_over k (vq,mq) q /\
        ~(m = 0) /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = q /\
        (!r v mm a.
             prime r /\ ~(r = p) /\ ~(r = q) /\
             valuation_lies_over k (v,mm) r /\
             a IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) mm)
             ==> a IN nr) /\
        (!a x. a IN group_carrier
                     (galois_group (subfield_generated k {},k) I) /\
               x IN group_carrier U
               ==> act a x = x) /\
        u0 subgroup_of U /\
        (~(q = 2) \/ u0 = {group_id U})
        ==> FINITE(IMAGE FST
             (selmer_pair_cocycles
               (galois_group (subfield_generated k {},k) I)
               (group_carrier
                 (inertia_group (subfield_generated k {},k) I
                    (subring_generated k vp) mp),dp)
               U act t
               (selmer_typed_condition
                 (nr,
                  group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k vq) mq))
                 U u0
                 (selmer_flat_cocycles
                   (subring_generated k (rat_localized_at k q),k) (\c. c)
                   U act (q EXP m))))) /\
            CARD(IMAGE FST
             (selmer_pair_cocycles
               (galois_group (subfield_generated k {},k) I)
               (group_carrier
                 (inertia_group (subfield_generated k {},k) I
                    (subring_generated k vp) mp),dp)
               U act t
               (selmer_typed_condition
                 (nr,
                  group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k vq) mq))
                 U u0
                 (selmer_flat_cocycles
                   (subring_generated k (rat_localized_at k q),k) (\c. c)
                   U act (q EXP m))))) <=
            CARD u0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `2 <= q EXP m` ASSUME_TAC THENL
   [MATCH_MP_TAC EXP_GE_2 THEN ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {RESTRICTION
             (group_carrier
               (galois_group (subfield_generated (k:D ring) {},k) I))
             (\a:D->D. group_id (U:B group))} /\
    CARD {RESTRICTION
           (group_carrier
             (galois_group (subfield_generated (k:D ring) {},k) I))
           (\a:D->D. group_id (U:B group))} <= CARD(u0:B->bool)`
  MP_TAC THENL
   [REWRITE_TAC[FINITE_SING; CARD_SING] THEN
    MP_TAC(ISPECL [`{group_id (U:B group)}`; `u0:B->bool`] CARD_SUBSET) THEN
    REWRITE_TAC[CARD_SING; SING_SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[IN_SUBGROUP_ID; SUBGROUP_OF_IMP_SUBSET; FINITE_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC SELMER_PAIR_COCYCLES_FST_CARD_LE THEN
  REWRITE_TAC[IN_SING] THEN
  MAP_EVERY X_GEN_TAC [`c:(D->D)->B`; `x:B`] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:D ring`; `q:num`; `vq:D->bool`; `mq:D->bool`; `U:B group`;
    `act:(D->D)->B->B`; `c:(D->D)->B`; `q EXP m`]
   SELMER_ETALE_COCYCLE_EQ_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `a:D->D` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(a:D->D) IN
      group_carrier (galois_group (subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_INERTIA_GROUP_IMP_GALOIS_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:(D->D)->B) a IN group_carrier U` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GROUP_ACTION_COCYCLES]; ALL_TAC] THEN
    UNDISCH_TAC `~(q = 2) \/ u0 = {group_id (U:B group)}` THEN
    STRIP_TAC THENL [ALL_TAC; ASM_SMT_TAC[IN_SING]] THEN
    SUBGOAL_THEN
     `group_pow U ((c:(D->D)->B) a) q = group_id U /\
      (act:(D->D)->B->B) a (group_id U) = group_id U`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`U:B group`; `(c:(D->D)->B) a`]
          GROUP_POW_GROUP_ORDER) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[GROUP_ID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. b IN group_carrier
                (inertia_group (subfield_generated k {},k) (I:D->D)
                   (subring_generated k vq) mq)
          ==> (act:(D->D)->B->B) b ((c:(D->D)->B) a) = c a`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_INERTIA_GROUP_IMP_GALOIS_GROUP]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:D ring`; `q:num`; `vq:D->bool`; `mq:D->bool`; `U:B group`;
      `act:(D->D)->B->B`; `c:(D->D)->B`; `q EXP m`; `1`; `a:D->D`]
     SELMER_FLAT_COCYCLE_TRIVIAL_ON_INERTIA) THEN
    ASM_REWRITE_TAC[EXP_1];
    MATCH_MP_TAC SELMER_ETALE_COCYCLE_TRIVIAL_AWAY THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `vp:D->bool`; `mp:D->bool`; `act:(D->D)->B->B`; `x:B`;
      `nr:(D->D)->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The trivial action on a module of order 2: at most two cocycles.          *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_STEP_ETALE_TWO = e5s_prove
 (`!(k:D ring) p vp mp (U:B group) act dp t il u0 m nr.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (vp,mp) p /\
        ~(m = 0) /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = 2 /\
        abelian_group_action (galois_group (subfield_generated k {},k) I)
                             U act /\
        (!r v mm a.
             prime r /\ ~(r = p) /\ ~(r = 2) /\
             valuation_lies_over k (v,mm) r /\
             a IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) mm)
             ==> a IN nr) /\
        (!a x. a IN group_carrier
                     (galois_group (subfield_generated k {},k) I) /\
               x IN group_carrier U
               ==> act a x = x)
        ==> FINITE(IMAGE FST
             (selmer_pair_cocycles
               (galois_group (subfield_generated k {},k) I)
               (group_carrier
                 (inertia_group (subfield_generated k {},k) I
                    (subring_generated k vp) mp),dp)
               U act t
               (selmer_typed_condition (nr,il) U u0
                 (selmer_flat_cocycles
                   (subring_generated k (rat_localized_at k 2),k) (\c. c)
                   U act (2 EXP m))))) /\
            CARD(IMAGE FST
             (selmer_pair_cocycles
               (galois_group (subfield_generated k {},k) I)
               (group_carrier
                 (inertia_group (subfield_generated k {},k) I
                    (subring_generated k vp) mp),dp)
               U act t
               (selmer_typed_condition (nr,il) U u0
                 (selmer_flat_cocycles
                   (subring_generated k (rat_localized_at k 2),k) (\c. c)
                   U act (2 EXP m))))) <= 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:D ring`; `U:B group`; `act:(D->D)->B->B`; `m:num`]
   KUMMER_RATIONAL_UNIT_TWO) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SELMER_PAIR_COCYCLES_FST_CARD_LE THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:(D->D)->B`; `x:B`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SELMER_ETALE_COCYCLE_TRIVIAL_AWAY THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `vp:D->bool`; `mp:D->bool`; `act:(D->D)->B->B`; `x:B`;
    `nr:(D->D)->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The trivial action: at most CARD u0 cocycles.                             *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_STEP_ETALE = e5s_prove
 (`!(k:D ring) p q vp mp vq mq (U:B group) act dp t u0 m nr.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        prime p /\ prime q /\
        valuation_lies_over k (vp,mp) p /\ valuation_lies_over k (vq,mq) q /\
        ~(m = 0) /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = q /\
        abelian_group_action (galois_group (subfield_generated k {},k) I)
                             U act /\
        (!r v mm a.
             prime r /\ ~(r = p) /\ ~(r = q) /\
             valuation_lies_over k (v,mm) r /\
             a IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) mm)
             ==> a IN nr) /\
        (!a x. a IN group_carrier
                     (galois_group (subfield_generated k {},k) I) /\
               x IN group_carrier U
               ==> act a x = x) /\
        u0 subgroup_of U
        ==> FINITE(IMAGE FST
             (selmer_pair_cocycles
               (galois_group (subfield_generated k {},k) I)
               (group_carrier
                 (inertia_group (subfield_generated k {},k) I
                    (subring_generated k vp) mp),dp)
               U act t
               (selmer_typed_condition
                 (nr,
                  group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k vq) mq))
                 U u0
                 (selmer_flat_cocycles
                   (subring_generated k (rat_localized_at k q),k) (\c. c)
                   U act (q EXP m))))) /\
            CARD(IMAGE FST
             (selmer_pair_cocycles
               (galois_group (subfield_generated k {},k) I)
               (group_carrier
                 (inertia_group (subfield_generated k {},k) I
                    (subring_generated k vp) mp),dp)
               U act t
               (selmer_typed_condition
                 (nr,
                  group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k vq) mq))
                 U u0
                 (selmer_flat_cocycles
                   (subring_generated k (rat_localized_at k q),k) (\c. c)
                   U act (q EXP m))))) <=
            CARD u0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`U:B group`; `q:num`]
    PRIME_ORDER_IMP_NO_PROPER_SUBGROUPS) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(MP_TAC o SPEC `u0:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `q = 2 /\ u0 = group_carrier (U:B group)` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SELMER_PAIR_STEP_ETALE_TWO THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SELMER_PAIR_STEP_ETALE_ONE THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The cyclotomic action, q odd: the displacements of the inertia group over *)
(* q generate U, so a subgroup that holds them is U.                         *)
(* ------------------------------------------------------------------------- *)

let SELMER_STEP_CYCLOTOMIC_DISPLACEMENTS = e5s_prove
 (`!(k:D ring) q vq mq (U:B group) act u0.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        prime q /\ ~(q = 2) /\ valuation_lies_over k (vq,mq) q /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = q /\
        (!a x. a IN group_carrier
                     (galois_group (subfield_generated k {},k) I) /\
               x IN group_carrier U
               ==> act a x = group_zpow U x (cyclotomic_character k q a)) /\
        u0 subgroup_of U /\
        (!a x. a IN group_carrier
                     (inertia_group (subfield_generated k {},k) I
                        (subring_generated k vq) mq) /\
               x IN group_carrier U
               ==> group_div U (act a x) x IN u0)
        ==> u0 = group_carrier U`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:D ring`; `q:num`; `vq:D->bool`; `mq:D->bool`]
    QBAR_INERTIA_MOVES_PRIME_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:D->D` (X_CHOOSE_THEN `z:D`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(a0:D->D) IN group_carrier (galois_group (subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_INERTIA_GROUP_IMP_GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_domain (k:D ring) /\ ~(q = 0) /\ 1 < q /\
    ring_automorphism k (a0:D->D)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
                    ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
      ASM_MESON_TAC[PRIME_0];
      MP_TAC(SPEC `q:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_order (k:D ring) z = q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ORDER_UNIQUE_PRIME] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `z:D`; `a0:D->D`]
    CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `chi = cyclotomic_character (k:D ring) q a0` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o SPEC `z:D`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
              IN_INTEGER_MOD_RING_CARRIER] THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((&q:int) divides (chi - &1))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `chi:int = &1` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `(&q:int) divides (chi - &1)` THEN
      REWRITE_TAC[INTEGER_RULE
       `(d:int) divides (x - y) <=> (x == y) (mod d)`] THEN
      REWRITE_TAC[GSYM INT_REM_EQ] THEN
      ASM_SIMP_TAC[INT_REM_LT; INT_POS; INT_OF_NUM_LT];
      ALL_TAC] THEN
    UNDISCH_TAC `~((a0:D->D) z = z)` THEN
    ASM_SIMP_TAC[NUM_OF_INT_OF_NUM; RING_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x:B. x IN group_carrier U /\ ~(x = group_id U)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `group_carrier (U:B group) = {group_id U}` THENL
     [UNDISCH_TAC `CARD(group_carrier (U:B group)) = q` THEN
      ASM_REWRITE_TAC[CARD_SING] THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_SMT_TAC[PRIME_1];
      MP_TAC(ISPEC `U:B group` GROUP_ID) THEN
      UNDISCH_TAC `~(group_carrier (U:B group) = {group_id U})` THEN
      SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_element_order U (x:B) = q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME] THEN
    MP_TAC(ISPECL [`U:B group`; `x:B`] GROUP_POW_GROUP_ORDER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_div U ((act:(D->D)->B->B) a0 x) x IN u0`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(group_div U ((act:(D->D)->B->B) a0 x) x = group_id U)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_div U ((act:(D->D)->B->B) a0 x) x =
      group_zpow U x (chi - &1)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_ZPOW_SUB; GROUP_ZPOW_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_EQ_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`U:B group`; `q:num`]
    PRIME_ORDER_IMP_NO_PROPER_SUBGROUPS) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(MP_TAC o SPEC `u0:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC ACCEPT_TAC) THEN
  UNDISCH_TAC `group_div U ((act:(D->D)->B->B) a0 x) x IN u0` THEN
  ASM_REWRITE_TAC[IN_SING]);;

(* ------------------------------------------------------------------------- *)
(* The cyclotomic action, q odd: every cocycle that occurs in a pair is a    *)
(* coboundary, so there are at most q = CARD u0 of them.                     *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_STEP_CYCLOTOMIC = e5s_prove
 (`!(k:D ring) p q vp mp vq mq (U:B group) act dp t u0 m nr.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        prime p /\ prime q /\ ~(q = 2) /\ ~(p = q) /\
        valuation_lies_over k (vp,mp) p /\ valuation_lies_over k (vq,mq) q /\
        ~(m = 0) /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = q /\
        abelian_group_action (galois_group (subfield_generated k {},k) I)
                             U act /\
        (!r v mm a.
             prime r /\ ~(r = p) /\ ~(r = q) /\
             valuation_lies_over k (v,mm) r /\
             a IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) mm)
             ==> a IN nr) /\
        (!a x. a IN group_carrier
                     (galois_group (subfield_generated k {},k) I) /\
               x IN group_carrier U
               ==> act a x = group_zpow U x (cyclotomic_character k q a)) /\
        u0 subgroup_of U /\
        (!a x. a IN group_carrier
                     (inertia_group (subfield_generated k {},k) I
                        (subring_generated k vq) mq) /\
               x IN group_carrier U
               ==> group_div U (act a x) x IN u0)
        ==> FINITE(IMAGE FST
             (selmer_pair_cocycles
               (galois_group (subfield_generated k {},k) I)
               (group_carrier
                 (inertia_group (subfield_generated k {},k) I
                    (subring_generated k vp) mp),dp)
               U act t
               (selmer_typed_condition
                 (nr,
                  group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k vq) mq))
                 U u0
                 (selmer_flat_cocycles
                   (subring_generated k (rat_localized_at k q),k) (\c. c)
                   U act (q EXP m))))) /\
            CARD(IMAGE FST
             (selmer_pair_cocycles
               (galois_group (subfield_generated k {},k) I)
               (group_carrier
                 (inertia_group (subfield_generated k {},k) I
                    (subring_generated k vp) mp),dp)
               U act t
               (selmer_typed_condition
                 (nr,
                  group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k vq) mq))
                 U u0
                 (selmer_flat_cocycles
                   (subring_generated k (rat_localized_at k q),k) (\c. c)
                   U act (q EXP m))))) <=
            CARD u0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `u0 = group_carrier (U:B group)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC SELMER_STEP_CYCLOTOMIC_DISPLACEMENTS THEN
    MAP_EVERY EXISTS_TAC
     [`k:D ring`; `q:num`; `vq:D->bool`; `mq:D->bool`;
      `act:(D->D)->B->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE
            (group_action_coboundary
              (galois_group (subfield_generated (k:D ring) {},k) I)
              (U:B group) act)
            (group_carrier U)) /\
    CARD(IMAGE
          (group_action_coboundary
            (galois_group (subfield_generated (k:D ring) {},k) I)
            (U:B group) act)
          (group_carrier U)) <= CARD(group_carrier U)`
  MP_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; CARD_IMAGE_LE]; ALL_TAC] THEN
  MATCH_MP_TAC SELMER_PAIR_COCYCLES_FST_CARD_LE THEN
  MAP_EVERY X_GEN_TAC [`c:(D->D)->B`; `x:B`] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN
  MP_TAC(SPECL
   [`k:D ring`; `q:num`; `p:num`; `vp:D->bool`; `mp:D->bool`; `U:B group`;
    `act:(D->D)->B->B`; `m:num`; `c:(D->D)->B`; `x:B`]
   KUMMER_RATIONAL_UNIT_MU) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`r:num`; `v:D->bool`; `mm:D->bool`; `a:D->D`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(a:D->D) IN nr` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`r:num`; `v:D->bool`; `mm:D->bool`] THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The step statement, for a set nr that holds the inertia groups of the     *)
(* valuations over the primes outside {p,q}.                                 *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_STEP_COCYCLES_CARD_LE_GEN = e5s_prove
 (`!(k:D ring) p q vp mp vq mq (U:B group) act t u0 m nr.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        prime p /\ prime q /\ ~(q = p) /\
        valuation_lies_over k (vp,mp) p /\ valuation_lies_over k (vq,mq) q /\
        ~(m = 0) /\
        CARD(group_carrier U) = q /\
        selmer_pair_structure
         (galois_group (subfield_generated k {},k) I)
         (group_carrier
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k vp) mp),
          group_carrier
           (decomposition_group (subfield_generated k {},k) I mp))
         U act t /\
        flat_galois_module
         (subring_generated k (rat_localized_at k q),k) (\c. c) U act /\
        (!r v mm a.
             prime r /\ ~(r = p) /\ ~(r = q) /\
             valuation_lies_over k (v,mm) r /\
             a IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) mm)
             ==> a IN nr) /\
        ((!a x. a IN group_carrier
                      (galois_group (subfield_generated k {},k) I) /\
                x IN group_carrier U
                ==> act a x = x) \/
         (!a x. a IN group_carrier
                      (galois_group (subfield_generated k {},k) I) /\
                x IN group_carrier U
                ==> act a x =
                    group_zpow U x (cyclotomic_character k q a))) /\
        u0 subgroup_of U /\
        (!a x. a IN group_carrier
                     (inertia_group (subfield_generated k {},k) I
                        (subring_generated k vq) mq) /\
               x IN group_carrier U
               ==> group_div U (act a x) x IN u0)
        ==> FINITE(IMAGE FST
             (selmer_pair_cocycles
               (galois_group (subfield_generated k {},k) I)
               (group_carrier
                 (inertia_group (subfield_generated k {},k) I
                    (subring_generated k vp) mp),
                group_carrier
                 (decomposition_group (subfield_generated k {},k) I mp))
               U act t
               (selmer_typed_condition
                 (nr,
                  group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k vq) mq))
                 U u0
                 (selmer_flat_cocycles
                   (subring_generated k (rat_localized_at k q),k) (\c. c)
                   U act (q EXP m))))) /\
            CARD(IMAGE FST
             (selmer_pair_cocycles
               (galois_group (subfield_generated k {},k) I)
               (group_carrier
                 (inertia_group (subfield_generated k {},k) I
                    (subring_generated k vp) mp),
                group_carrier
                 (decomposition_group (subfield_generated k {},k) I mp))
               U act t
               (selmer_typed_condition
                 (nr,
                  group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k vq) mq))
                 U u0
                 (selmer_flat_cocycles
                   (subring_generated k (rat_localized_at k q),k) (\c. c)
                   U act (q EXP m))))) <=
            CARD u0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(group_carrier (U:B group))` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated k (rat_localized_at k q):D ring`; `k:D ring`;
      `\c:D. c`; `U:B group`; `act:(D->D)->B->B`]
     FLAT_GALOIS_MODULE_FINITE_ABELIAN) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INCLUSION;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [selmer_pair_structure]) THEN
  SUBGOAL_THEN
   `(!a x. a IN group_carrier
                 (galois_group (subfield_generated k {},k) I) /\
           x IN group_carrier U
           ==> (act:(D->D)->B->B) a x = x) \/
    ~(q = 2) /\
    (!a x. a IN group_carrier
                 (galois_group (subfield_generated k {},k) I) /\
           x IN group_carrier (U:B group)
           ==> (act:(D->D)->B->B) a x =
               group_zpow U x (cyclotomic_character k q a))`
  MP_TAC THENL
   [ASM_CASES_TAC `q = 2` THENL
     [DISJ1_TAC THEN
      MATCH_MP_TAC ABELIAN_GROUP_ACTION_ORDER_2_TRIVIAL THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC SELMER_PAIR_STEP_ETALE THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SELMER_PAIR_STEP_CYCLOTOMIC THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The step statement with nr the set of the elements of the inertia groups  *)
(* of the valuations over the primes outside {p,q}, written out. (The        *)
(* antecedent "this set acts trivially on U" is not used.)                   *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_STEP_COCYCLES_CARD_LE = e5s_prove
 (`!(k:D ring) p q vp mp vq mq (U:B group) act t u0 m.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    prime p /\ prime q /\ ~(q = p) /\
    valuation_lies_over k (vp,mp) p /\ valuation_lies_over k (vq,mq) q /\
    ~(m = 0) /\
    CARD(group_carrier U) = q /\
    selmer_pair_structure
     (galois_group(subfield_generated k {},k) I)
     (group_carrier
       (inertia_group (subfield_generated k {},k) I
                      (subring_generated k vp) mp),
      group_carrier
       (decomposition_group (subfield_generated k {},k) I mp))
     U act t /\
    flat_galois_module
     (subring_generated k (rat_localized_at k q),k) (\c. c) U act /\
    (!a x. a IN {a | ?r v mm.
                        prime r /\ ~(r IN {p,q}) /\
                        valuation_lies_over k (v,mm) r /\
                        a IN group_carrier
                              (inertia_group (subfield_generated k {},k) I
                                 (subring_generated k v) mm)} /\
           x IN group_carrier U
           ==> act a x = x) /\
    ((!a x. a IN group_carrier
                  (galois_group(subfield_generated k {},k) I) /\
            x IN group_carrier U
            ==> act a x = x) \/
     (!a x. a IN group_carrier
                  (galois_group(subfield_generated k {},k) I) /\
            x IN group_carrier U
            ==> act a x = group_zpow U x (cyclotomic_character k q a))) /\
    u0 subgroup_of U /\
    (!a x. a IN group_carrier
                 (inertia_group (subfield_generated k {},k) I
                                (subring_generated k vq) mq) /\
           x IN group_carrier U
           ==> group_div U (act a x) x IN u0)
    ==> FINITE(IMAGE FST
         (selmer_pair_cocycles
           (galois_group(subfield_generated k {},k) I)
           (group_carrier
             (inertia_group (subfield_generated k {},k) I
                            (subring_generated k vp) mp),
            group_carrier
             (decomposition_group (subfield_generated k {},k) I mp))
           U act t
           (selmer_typed_condition
             ({a | ?r v mm.
                      prime r /\ ~(r IN {p,q}) /\
                      valuation_lies_over k (v,mm) r /\
                      a IN group_carrier
                            (inertia_group (subfield_generated k {},k) I
                               (subring_generated k v) mm)},
              group_carrier
               (inertia_group (subfield_generated k {},k) I
                              (subring_generated k vq) mq))
             U u0
             (selmer_flat_cocycles
               (subring_generated k (rat_localized_at k q),k) (\c. c)
               U act (q EXP m))))) /\
        CARD(IMAGE FST
         (selmer_pair_cocycles
           (galois_group(subfield_generated k {},k) I)
           (group_carrier
             (inertia_group (subfield_generated k {},k) I
                            (subring_generated k vp) mp),
            group_carrier
             (decomposition_group (subfield_generated k {},k) I mp))
           U act t
           (selmer_typed_condition
             ({a | ?r v mm.
                      prime r /\ ~(r IN {p,q}) /\
                      valuation_lies_over k (v,mm) r /\
                      a IN group_carrier
                            (inertia_group (subfield_generated k {},k) I
                               (subring_generated k v) mm)},
              group_carrier
               (inertia_group (subfield_generated k {},k) I
                              (subring_generated k vq) mq))
             U u0
             (selmer_flat_cocycles
               (subring_generated k (rat_localized_at k q),k) (\c. c)
               U act (q EXP m))))) <=
        CARD u0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SELMER_PAIR_STEP_COCYCLES_CARD_LE_GEN THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[]);;

the_interface := mg_selmer_pair_steps_saved_interface;;
type_invention_error := mg_selmer_pair_steps_saved_tie;;
