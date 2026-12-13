(* ========================================================================= *)
(* The count on a chain for the groups of pairs of a cocycle and a point,    *)
(* with the flat condition.                                                  *)
(*                                                                           *)
(* Let r be a principal ideal domain inside a field w with the descent       *)
(* property of FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE, and let the group    *)
(* galois_group (r,w) u act on a finite abelian group U killed by nn that    *)
(* is flat over r (flat_galois_module). The admitted cocycles are those of   *)
(* selmer_typed_condition (nr,il) U u0 (selmer_flat_cocycles (r,w) u U act   *)
(* nn): trivial on nr, with values in u0 on il, and with a flat extension    *)
(* of the integers modulo nn by U. A stable subgroup of a flat module and    *)
(* the quotient of a stable subgroup by a stable subgroup are flat           *)
(* (FLAT_GALOIS_MODULE_SUBGROUP_GENERATED, FLAT_GALOIS_MODULE_QUOTIENT_      *)
(* PIECE), and the flat condition passes to such a quotient with the same    *)
(* modulus nn (SELMER_FLAT_CONDITION_QUOTIENT_PIECE, from the three laws     *)
(* SELMER_COCYCLE_CONDITION_FLAT, SELMER_FLAT_COCYCLES_SUBGROUP and          *)
(* SELMER_FLAT_COCYCLES_QUOTIENT). So on a chain of stable subgroups of U a  *)
(* bound at every step for the cocycles that occur in pairs gives            *)
(* |H^1(U)| |t| <= |H^0(U)| |u0| and a set of at most that many pairs that   *)
(* represents every pair cocycle modulo pair coboundaries                    *)
(* (SELMER_PAIR_FLAT_CHAIN_COUNT). The base that is used over an algebraic   *)
(* closure k of the rationals is the localization of the integers at a       *)
(* prime (QBAR_RAT_LOCALIZED_FLAT_SETTING).                                  *)
(* ========================================================================= *)

let mg_selmer_pair_flat_chain_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_selmer_pair_flat.ml";;
type_invention_error := false;;
needs "FLT/mg_selmer_pair_typed.ml";;
type_invention_error := false;;
needs "FLT/qbar.ml";;

let mg_selmer_pair_flat_chain_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A stable subgroup of a flat module is flat, and so is the quotient of a   *)
(* stable subgroup by a stable subgroup, with the action on cosets.          *)
(* ------------------------------------------------------------------------- *)

let FLAT_GALOIS_MODULE_SUBGROUP_GENERATED = prove
 (`!(r:A ring) (w:D ring) u (U:B group) act h.
        PID r /\ field w /\ ring_monomorphism (r,w) u /\
        (!y. y IN ring_carrier w /\
             (!s. s IN group_carrier(galois_group (r,w) u) ==> s y = y)
             ==> ?p d. p IN ring_carrier r /\ d IN ring_carrier r /\
                       ~(d = ring_0 r) /\ ring_mul w (u d) y = u p) /\
        flat_galois_module (r,w) u U act /\ h subgroup_of U /\
        (!a x. a IN group_carrier(galois_group (r,w) u) /\ x IN h
               ==> act a x IN h)
        ==> flat_galois_module (r,w) u (subgroup_generated U h) act`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`; `U:B group`; `act:(D->D)->B->B`;
    `subgroup_generated (U:B group) h`; `act:(D->D)->B->B`; `\x:B. x`]
   FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE) THEN
  ASM_SIMP_TAC[GROUP_MONOMORPHISM_INCLUSION;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let FLAT_GALOIS_MODULE_SUBGROUP_GENERATED_MONO = prove
 (`!(r:A ring) (w:D ring) u (U:B group) act v h.
        PID r /\ field w /\ ring_monomorphism (r,w) u /\
        (!y. y IN ring_carrier w /\
             (!s. s IN group_carrier(galois_group (r,w) u) ==> s y = y)
             ==> ?p d. p IN ring_carrier r /\ d IN ring_carrier r /\
                       ~(d = ring_0 r) /\ ring_mul w (u d) y = u p) /\
        flat_galois_module (r,w) u (subgroup_generated U v) act /\
        h subgroup_of U /\ h SUBSET v /\
        (!a x. a IN group_carrier(galois_group (r,w) u) /\ x IN h
               ==> act a x IN h)
        ==> flat_galois_module (r,w) u (subgroup_generated U h) act`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`; `subgroup_generated (U:B group) v`;
    `act:(D->D)->B->B`; `subgroup_generated (U:B group) h`;
    `act:(D->D)->B->B`; `\x:B. x`]
   FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC GROUP_MONOMORPHISM_BETWEEN_SUBGROUPS THEN
  ASM_REWRITE_TAC[GROUP_MONOMORPHISM_ID; IMAGE_ID]);;

let FLAT_GALOIS_MODULE_QUOTIENT_PIECE = prove
 (`!(r:A ring) (w:D ring) u (U:B group) act h k.
        PID r /\ field w /\ ring_monomorphism (r,w) u /\
        (!y. y IN ring_carrier w /\
             (!s. s IN group_carrier(galois_group (r,w) u) ==> s y = y)
             ==> ?p d. p IN ring_carrier r /\ d IN ring_carrier r /\
                       ~(d = ring_0 r) /\ ring_mul w (u d) y = u p) /\
        abelian_group_action (galois_group (r,w) u) U act /\
        flat_galois_module (r,w) u U act /\
        k subgroup_of U /\ h subgroup_of U /\ h SUBSET k /\
        (!a x. a IN group_carrier(galois_group (r,w) u) /\ x IN h
               ==> act a x IN h) /\
        (!a x. a IN group_carrier(galois_group (r,w) u) /\ x IN k
               ==> act a x IN k)
        ==> flat_galois_module (r,w) u (subgroup_generated U k) act /\
            flat_galois_module (r,w) u
              (quotient_group (subgroup_generated U k) h)
              (\a. IMAGE (act a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC FLAT_GALOIS_MODULE_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group (r:A ring,w:D ring) (u:A->D)`; `U:B group`;
    `act:(D->D)->B->B`; `h:B->bool`; `k:B->bool`]
   SELMER_PAIR_QUOTIENT_PIECE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`; `subgroup_generated (U:B group) k`;
    `act:(D->D)->B->B`;
    `quotient_group (subgroup_generated (U:B group) k) h`;
    `\a:D->D. IMAGE ((act:(D->D)->B->B) a)`;
    `right_coset (subgroup_generated (U:B group) k) h`]
   FLAT_GALOIS_MODULE_EPIMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* The localization of the integers at a prime q inside k as a base for flat *)
(* modules: a principal ideal domain, its inclusion, the acting group and    *)
(* the descent.                                                              *)
(* ------------------------------------------------------------------------- *)

let QBAR_RAT_LOCALIZED_FLAT_SETTING = prove
 (`!(k:A ring) q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\ prime q
        ==> PID(subring_generated k (rat_localized_at k q)) /\ field k /\
            ring_monomorphism
             (subring_generated k (rat_localized_at k q),k) (\c. c) /\
            galois_group
             (subring_generated k (rat_localized_at k q),k) (\c. c) =
            galois_group(subfield_generated k {},k) I /\
            (!y. y IN ring_carrier k /\
                 (!s. s IN group_carrier
                            (galois_group(subfield_generated k {},k) I)
                      ==> s y = y)
                 ==> ?p d. p IN ring_carrier
                             (subring_generated k (rat_localized_at k q)) /\
                           d IN ring_carrier
                             (subring_generated k (rat_localized_at k q)) /\
                           ~(d = ring_0
                              (subring_generated k (rat_localized_at k q))) /\
                           ring_mul k d y = p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] RAT_LOCALIZED_AT_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] RAT_LOCALIZED_AT_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION]);;

(* ------------------------------------------------------------------------- *)
(* The flat condition on a quotient of stable subgroups: it is admitted, and *)
(* the flat cocycles of U with values in the larger subgroup pass to it      *)
(* along the coset map, with the same modulus.                               *)
(* ------------------------------------------------------------------------- *)

let SELMER_FLAT_CONDITION_QUOTIENT_PIECE = prove
 (`!(r:A ring) (w:D ring) u (U:B group) act nn h k.
        PID r /\ field w /\ ring_monomorphism (r,w) u /\
        (!y. y IN ring_carrier w /\
             (!s. s IN group_carrier(galois_group (r,w) u) ==> s y = y)
             ==> ?p d. p IN ring_carrier r /\ d IN ring_carrier r /\
                       ~(d = ring_0 r) /\ ring_mul w (u d) y = u p) /\
        abelian_group_action (galois_group (r,w) u) U act /\
        ~(nn = 0) /\
        (!x. x IN group_carrier U ==> group_pow U x nn = group_id U) /\
        flat_galois_module (r,w) u U act /\
        k subgroup_of U /\ h subgroup_of U /\ h SUBSET k /\
        (!a x. a IN group_carrier(galois_group (r,w) u) /\ x IN h
               ==> act a x IN h) /\
        (!a x. a IN group_carrier(galois_group (r,w) u) /\ x IN k
               ==> act a x IN k)
        ==> selmer_cocycle_condition (galois_group (r,w) u)
              (quotient_group (subgroup_generated U k) h)
              (\a. IMAGE (act a))
              (selmer_flat_cocycles (r,w) u
                (quotient_group (subgroup_generated U k) h)
                (\a. IMAGE (act a)) nn) /\
            (!c. c IN group_action_cocycles (galois_group (r,w) u)
                        (subgroup_generated U k) act /\
                 c IN selmer_flat_cocycles (r,w) u U act nn
                 ==> RESTRICTION (group_carrier(galois_group (r,w) u))
                       (\a. right_coset (subgroup_generated U k) h (c a)) IN
                     selmer_flat_cocycles (r,w) u
                       (quotient_group (subgroup_generated U k) h)
                       (\a. IMAGE (act a)) nn)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN k ==> x IN group_carrier U` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group (r:A ring,w:D ring) (u:A->D)`; `U:B group`;
    `act:(D->D)->B->B`; `h:B->bool`; `k:B->bool`]
   SELMER_PAIR_QUOTIENT_PIECE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`; `U:B group`; `act:(D->D)->B->B`;
    `h:B->bool`; `k:B->bool`] FLAT_GALOIS_MODULE_QUOTIENT_PIECE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abelian_group_action (galois_group (r:A ring,w:D ring) (u:A->D))
      (subgroup_generated (U:B group) k) act`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_ACTION_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (U:B group) k`;
    `quotient_group (subgroup_generated (U:B group) k) h`;
    `right_coset (subgroup_generated (U:B group) k) h`; `nn:num`]
   GROUP_POW_EQ_ID_EPIMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `w:D ring`; `u:A->D`;
      `quotient_group (subgroup_generated (U:B group) k) h`;
      `\a:D->D. IMAGE ((act:(D->D)->B->B) a)`; `nn:num`]
     SELMER_COCYCLE_CONDITION_FLAT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `c:(D->D)->B` THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`r:A ring`; `w:D ring`; `u:A->D`; `U:B group`; `act:(D->D)->B->B`;
    `nn:num`; `k:B->bool`; `c:(D->D)->B`] SELMER_FLAT_COCYCLES_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `w:D ring`; `u:A->D`; `subgroup_generated (U:B group) k`;
    `act:(D->D)->B->B`; `nn:num`;
    `quotient_group (subgroup_generated (U:B group) k) h`;
    `\a:D->D. IMAGE ((act:(D->D)->B->B) a)`;
    `right_coset (subgroup_generated (U:B group) k) h`; `c:(D->D)->B`]
   SELMER_FLAT_COCYCLES_QUOTIENT) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* The count on a chain with the typed flat condition, over any base: if at  *)
(* every step the cocycles that occur in pairs are at most as many as the    *)
(* image of u0 meet W (i + 1), then |H^1(U)| |t| <= |H^0(U)| |u0|, and a set *)
(* of at most that many pairs represents every pair cocycle modulo pair      *)
(* coboundaries.                                                             *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_FLAT_CHAIN_COUNT = prove
 (`!(r:A ring) (w:D ring) u ip dp (U:B group) act t nr il u0 nn W n.
    PID r /\ field w /\ ring_monomorphism (r,w) u /\
    (!y. y IN ring_carrier w /\
         (!s. s IN group_carrier(galois_group (r,w) u) ==> s y = y)
         ==> ?p d. p IN ring_carrier r /\ d IN ring_carrier r /\
                   ~(d = ring_0 r) /\ ring_mul w (u d) y = u p) /\
    ~(nn = 0) /\
    FINITE(group_carrier U) /\
    (!x. x IN group_carrier U ==> group_pow U x nn = group_id U) /\
    selmer_pair_structure (galois_group (r,w) u) (ip,dp) U act t /\
    flat_galois_module (r,w) u U act /\
    nr SUBSET group_carrier(galois_group (r,w) u) /\
    il SUBSET group_carrier(galois_group (r,w) u) /\
    (!a x. a IN nr /\ x IN group_carrier U ==> act a x = x) /\
    u0 subgroup_of U /\
    (!a x. a IN il /\ x IN group_carrier U
           ==> group_div U (act a x) x IN u0) /\
    W 0 = {group_id U} /\ W n = group_carrier U /\
    (!i. i <= n
         ==> W i subgroup_of U /\
             !a x. a IN group_carrier(galois_group (r,w) u) /\ x IN W i
                   ==> act a x IN W i) /\
    (!i. i < n ==> W i SUBSET W (SUC i)) /\
    (!i. i < n
         ==> FINITE(IMAGE FST
              (selmer_pair_cocycles (galois_group (r,w) u) (ip,dp)
                (quotient_group (subgroup_generated U (W (SUC i))) (W i))
                (\a. IMAGE (act a))
                (IMAGE (right_coset (subgroup_generated U (W (SUC i))) (W i))
                       (t INTER W (SUC i)))
                (selmer_typed_condition (nr,il)
                  (quotient_group (subgroup_generated U (W (SUC i))) (W i))
                  (IMAGE (right_coset (subgroup_generated U (W (SUC i)))
                                      (W i))
                         (u0 INTER W (SUC i)))
                  (selmer_flat_cocycles (r,w) u
                    (quotient_group (subgroup_generated U (W (SUC i))) (W i))
                    (\a. IMAGE (act a)) nn)))) /\
             CARD(IMAGE FST
              (selmer_pair_cocycles (galois_group (r,w) u) (ip,dp)
                (quotient_group (subgroup_generated U (W (SUC i))) (W i))
                (\a. IMAGE (act a))
                (IMAGE (right_coset (subgroup_generated U (W (SUC i))) (W i))
                       (t INTER W (SUC i)))
                (selmer_typed_condition (nr,il)
                  (quotient_group (subgroup_generated U (W (SUC i))) (W i))
                  (IMAGE (right_coset (subgroup_generated U (W (SUC i)))
                                      (W i))
                         (u0 INTER W (SUC i)))
                  (selmer_flat_cocycles (r,w) u
                    (quotient_group (subgroup_generated U (W (SUC i))) (W i))
                    (\a. IMAGE (act a)) nn)))) <=
             CARD(IMAGE (right_coset (subgroup_generated U (W (SUC i))) (W i))
                        (u0 INTER W (SUC i))))
    ==> FINITE
         (selmer_pair_cocycles (galois_group (r,w) u) (ip,dp) U act t
           (selmer_typed_condition (nr,il) U u0
             (selmer_flat_cocycles (r,w) u U act nn))) /\
        CARD(group_carrier
         (selmer_pair_cohomology (galois_group (r,w) u) (ip,dp) U act t
           (selmer_typed_condition (nr,il) U u0
             (selmer_flat_cocycles (r,w) u U act nn)))) *
        CARD t <=
        CARD(selmer_pair_invariants (galois_group (r,w) u) U act t) *
        CARD u0 /\
        ?rp. FINITE rp /\ ~(rp = {}) /\
             rp SUBSET
             (selmer_pair_cocycles (galois_group (r,w) u) (ip,dp) U act t
               (selmer_typed_condition (nr,il) U u0
                 (selmer_flat_cocycles (r,w) u U act nn))) /\
             CARD rp * CARD t <=
             CARD(selmer_pair_invariants (galois_group (r,w) u) U act t) *
             CARD u0 /\
             !c x. (c,x) IN
                   (selmer_pair_cocycles (galois_group (r,w) u) (ip,dp)
                     U act t
                     (selmer_typed_condition (nr,il) U u0
                       (selmer_flat_cocycles (r,w) u U act nn)))
                   ==> ?c0 x0.
                         (c0,x0) IN rp /\
                         group_div
                          (prod_group
                            (product_group
                              (group_carrier(galois_group (r,w) u))
                              (\a. U))
                            U)
                          (c,x) (c0,x0) IN
                         selmer_pair_coboundaries
                          (galois_group (r,w) u) U act t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["pid"; "fld"; "mono"; "desc"; "nn0"; "fin"; "kill"; "ps"; "flat";
           "nrg"; "ilg"; "nrt"; "u0s"; "dis"; "w0"; "wn"; "chain"; "inc";
           "steps"] (CONJUNCTS th))) THEN
  USE_THEN "ps"
   (ASSUME_TAC o CONJUNCT1 o MATCH_MP SELMER_PAIR_STRUCTURE) THEN
  MP_TAC(SPECL
   [`r:A ring`; `w:D ring`; `u:A->D`; `U:B group`; `act:(D->D)->B->B`;
    `nn:num`] SELMER_COCYCLE_CONDITION_FLAT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`galois_group (r:A ring,w:D ring) (u:A->D)`; `U:B group`;
    `act:(D->D)->B->B`; `nr:(D->D)->bool`; `il:(D->D)->bool`; `u0:B->bool`;
    `selmer_flat_cocycles (r:A ring,w:D ring) (u:A->D) (U:B group) act nn`]
   SELMER_COCYCLE_CONDITION_TYPED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group (r:A ring,w:D ring) (u:A->D)`; `ip:(D->D)->bool`;
      `dp:(D->D)->bool`; `U:B group`; `act:(D->D)->B->B`; `t:B->bool`;
      `nr:(D->D)->bool`; `il:(D->D)->bool`; `u0:B->bool`;
      `selmer_flat_cocycles (r:A ring,w:D ring) (u:A->D) (U:B group) act nn`;
      `W:num->B->bool`;
      `\i. selmer_flat_cocycles (r:A ring,w:D ring) (u:A->D)
             (quotient_group
               (subgroup_generated (U:B group) ((W:num->B->bool) (SUC i)))
               (W i))
             (\a. IMAGE ((act:(D->D)->B->B) a)) nn`;
      `n:num`]
     SELMER_PAIR_TYPED_CHAIN_COUNT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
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
    MATCH_MP_TAC SELMER_FLAT_CONDITION_QUOTIENT_PIECE THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`galois_group (r:A ring,w:D ring) (u:A->D)`; `ip:(D->D)->bool`;
      `dp:(D->D)->bool`; `U:B group`; `act:(D->D)->B->B`; `t:B->bool`;
      `selmer_typed_condition (nr:(D->D)->bool,il:(D->D)->bool) (U:B group)
         u0 (selmer_flat_cocycles (r:A ring,w:D ring) (u:A->D) U act nn)`]
     SELMER_PAIR_COCYCLES_REPRESENTATIVES) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `rp:((D->D)->B)#B->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_selmer_pair_flat_chain_saved_interface;;
type_invention_error := mg_selmer_pair_flat_chain_saved_tie;;
