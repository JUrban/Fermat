(* ========================================================================= *)
(* The count on a chain with the flat condition over an algebraic closure of *)
(* the rationals.                                                            *)
(*                                                                           *)
(* Let k be an algebraically closed field of characteristic 0 that is Galois *)
(* over its prime field, p and q distinct primes, and U a finite module of   *)
(* the Galois group killed by q^m that is flat over the localization of the  *)
(* integers at q. The conditions: trivial on the inertia groups of the       *)
(* places over the primes other than p and q, values in a subgroup u0 on the *)
(* inertia group of a place over q, a flat extension, and the structure t at *)
(* a place over p. If U has a chain of stable subgroups whose steps have the *)
(* order q and carry the trivial action or the action through the cyclotomic *)
(* character modulo q, then |H^1(U)| |t| <= |H^0(U)| |u0|, and a set of at   *)
(* most that many pairs represents every pair cocycle modulo pair            *)
(* coboundaries (SELMER_PAIR_FLAT_CHAIN_COUNT_QBAR). This is                 *)
(* SELMER_PAIR_FLAT_CHAIN_COUNT over the localization of the integers at q   *)
(* with the bound for one step, SELMER_PAIR_STEP_COCYCLES_CARD_LE of         *)
(* FLT/mg_selmer_pair_steps.ml. A step of order q is not killed by q^0,      *)
(* so the modulus q^m of a step is not 1.                                    *)
(* ========================================================================= *)

let mg_selmer_count_typed_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_selmer_pair_steps.ml";;
type_invention_error := false;;
needs "FLT/mg_selmer_pair_flat_chain.ml";;

let mg_selmer_count_typed_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;
(* A variant of prove that rejects a premise that is not closed; the theorem *)
(* proved with it has no premise.                                            *)

let selmer_count_prove (t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  let th' = if t' = t then th else
            try EQ_MP (ALPHA t' t) th
            with Failure _ -> failwith "selmer_count_prove: wrong theorem" in
  if forall (fun a -> frees a = []) (hyp th') then th'
  else failwith "selmer_count_prove: a premise is not closed";;

(* ------------------------------------------------------------------------- *)
(* The count over an algebraic closure k of the rationals: U a finite module *)
(* killed by q^m, flat over the localization of the integers at q,           *)
(* unramified outside {p,q}, with a structure t at a place over p and a      *)
(* subgroup u0 that holds the displacements of the inertia group at a place  *)
(* over q; W a chain of stable subgroups from 1 to U whose steps have the    *)
(* order q and carry the trivial action or the action through the            *)
(* cyclotomic character modulo q.                                            *)
(* ------------------------------------------------------------------------- *)

let SELMER_PAIR_FLAT_CHAIN_COUNT_QBAR = selmer_count_prove
 (`!(k:A ring) p q vp mp vq mq (U:B group) act t u0 m n W.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    prime p /\ prime q /\ ~(q = p) /\
    valuation_lies_over k (vp,mp) p /\ valuation_lies_over k (vq,mq) q /\
    FINITE(group_carrier U) /\
    (!x. x IN group_carrier U
         ==> group_pow U x (q EXP m) = group_id U) /\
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
    (!a x. a IN
           {a | ?r v mm.
                  prime r /\ ~(r IN {p,q}) /\
                  valuation_lies_over k (v,mm) r /\
                  a IN group_carrier
                        (inertia_group (subfield_generated k {},k) I
                                       (subring_generated k v) mm)} /\
           x IN group_carrier U
           ==> act a x = x) /\
    u0 subgroup_of U /\
    (!a x. a IN group_carrier
                 (inertia_group (subfield_generated k {},k) I
                                (subring_generated k vq) mq) /\
           x IN group_carrier U
           ==> group_div U (act a x) x IN u0) /\
    W 0 = {group_id U} /\ W n = group_carrier U /\
    (!i. i <= n
         ==> W i subgroup_of U /\
             !a x. a IN group_carrier
                         (galois_group(subfield_generated k {},k) I) /\
                   x IN W i
                   ==> act a x IN W i) /\
    (!i. i < n
         ==> W i SUBSET W (SUC i) /\
             CARD(group_carrier
                   (quotient_group
                     (subgroup_generated U (W (SUC i))) (W i))) = q /\
             ((!a c. a IN group_carrier
                           (galois_group(subfield_generated k {},k) I) /\
                     c IN group_carrier
                           (quotient_group
                             (subgroup_generated U (W (SUC i))) (W i))
                     ==> IMAGE (act a) c = c) \/
              (!a c. a IN group_carrier
                           (galois_group(subfield_generated k {},k) I) /\
                     c IN group_carrier
                           (quotient_group
                             (subgroup_generated U (W (SUC i))) (W i))
                     ==> IMAGE (act a) c =
                         group_zpow
                          (quotient_group
                            (subgroup_generated U (W (SUC i))) (W i))
                          c (cyclotomic_character k q a))))
    ==> FINITE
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
               U act (q EXP m)))) /\
        CARD(group_carrier
         (selmer_pair_cohomology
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
               U act (q EXP m))))) *
        CARD t <=
        CARD(selmer_pair_invariants
              (galois_group(subfield_generated k {},k) I) U act t) *
        CARD u0 /\
        ?rp. FINITE rp /\ ~(rp = {}) /\
             rp SUBSET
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
                   U act (q EXP m)))) /\
             CARD rp * CARD t <=
             CARD(selmer_pair_invariants
                   (galois_group(subfield_generated k {},k) I) U act t) *
             CARD u0 /\
             !c x. (c,x) IN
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
                       U act (q EXP m))))
                   ==> ?c0 x0.
                         (c0,x0) IN rp /\
                         group_div
                          (prod_group
                            (product_group
                              (group_carrier
                                (galois_group(subfield_generated k {},k) I))
                              (\a. U))
                            U)
                          (c,x) (c0,x0) IN
                         selmer_pair_coboundaries
                          (galois_group(subfield_generated k {},k) I)
                          U act t`,
  let gal = `galois_group(subfield_generated (k:A ring) {},k) I`
  and zq = `subring_generated (k:A ring) (rat_localized_at k q)`
  and ipt =
   `group_carrier
     (inertia_group (subfield_generated (k:A ring) {},k) I
                    (subring_generated k vp) mp)`
  and dpt =
   `group_carrier
     (decomposition_group (subfield_generated (k:A ring) {},k) I mp)`
  and ilt =
   `group_carrier
     (inertia_group (subfield_generated (k:A ring) {},k) I
                    (subring_generated k vq) mq)`
  and nrt =
   `{a | ?r v mm.
           prime r /\ ~(r IN {p,q}) /\
           valuation_lies_over (k:A ring) (v,mm) r /\
           a IN group_carrier
                 (inertia_group (subfield_generated k {},k) I
                                (subring_generated k v) mm)}`
  and wi = `(W:num->B->bool) i` and ws = `(W:num->B->bool) (SUC i)`
  and vi = `subgroup_generated (U:B group) ((W:num->B->bool) (SUC i))`
  and pit =
   `quotient_group
     (subgroup_generated (U:B group) ((W:num->B->bool) (SUC i))) (W i)`
  and qi =
   `right_coset
     (subgroup_generated (U:B group) ((W:num->B->bool) (SUC i))) (W i)`
  and acti = `\a:A->A. IMAGE ((act:(A->A)->B->B) a)`
  and ti =
   `IMAGE (right_coset
            (subgroup_generated (U:B group) ((W:num->B->bool) (SUC i)))
            (W i))
          (t INTER W (SUC i))`
  and u0i =
   `IMAGE (right_coset
            (subgroup_generated (U:B group) ((W:num->B->bool) (SUC i)))
            (W i))
          (u0 INTER W (SUC i))` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["ac"; "ch0"; "gal"; "prp"; "prq"; "qp"; "vlp"; "vlq"; "fin";
           "kill"; "ps"; "flat"; "nrt"; "u0s"; "dis"; "w0"; "wn"; "chain";
           "steps"] (CONJUNCTS th))) THEN
  MP_TAC(SPECL [`k:A ring`; `q:num`] QBAR_RAT_LOCALIZED_FLAT_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["pid"; "fld"; "mono"; "gg"; "desc"] (CONJUNCTS th))) THEN
  USE_THEN "ps"
   (ASSUME_TAC o CONJUNCT1 o MATCH_MP SELMER_PAIR_STRUCTURE) THEN
  USE_THEN "prq"
   (ASSUME_TAC o MATCH_MP (MESON[PRIME_0] `!q. prime q ==> ~(q = 0)`)) THEN
  SUBGOAL_THEN
   (vsubst [ilt,`il:(A->A)->bool`; nrt,`nr:(A->A)->bool`;
            gal,`gg:(A->A)group`]
     `il SUBSET group_carrier(gg:(A->A)group) /\
      nr SUBSET group_carrier gg`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; inertia_group] THEN
      SMT_TAC[SUBSET; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [zq; `k:A ring`; `\c:A. c`; ipt; dpt; `U:B group`;
    `act:(A->A)->B->B`; `t:B->bool`; nrt; ilt; `u0:B->bool`; `q EXP m`;
    `W:num->B->bool`; `n:num`]
   SELMER_PAIR_FLAT_CHAIN_COUNT) THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "steps" (fun th ->
      MP_TAC(MP (SPEC `i:num` th) (ASSUME `i:num < n`))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i <= n /\ SUC i <= n` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `i:num < n` THEN ARITH_TAC; ALL_TAC] THEN
  USE_THEN "chain" (fun th ->
    STRIP_ASSUME_TAC(MP (SPEC `SUC i` th) (ASSUME `SUC i <= n`))) THEN
  USE_THEN "chain" (fun th ->
    STRIP_ASSUME_TAC(MP (SPEC `i:num` th) (ASSUME `i:num <= n`))) THEN
  USE_THEN "steps" (fun th ->
    MP_TAC(MP (SPEC `i:num` th) (ASSUME `i:num < n`))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "etmu"))) THEN
  SUBGOAL_THEN `!x:B. x IN W (SUC i) ==> x IN group_carrier U`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE `s SUBSET t ==> !x:B. x IN s ==> x IN t`) THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [gal; `U:B group`; `act:(A->A)->B->B`; wi; ws]
    SELMER_PAIR_QUOTIENT_PIECE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [gal; ipt; dpt; `U:B group`; `act:(A->A)->B->B`; `t:B->bool`; wi; ws]
   SELMER_PAIR_STRUCTURE_QUOTIENT_PIECE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [gal; `U:B group`; `act:(A->A)->B->B`; nrt; ilt; `u0:B->bool`; wi; ws]
   SELMER_TYPED_DATA_QUOTIENT_PIECE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [zq; `k:A ring`; `\c:A. c`; `U:B group`; `act:(A->A)->B->B`; wi; ws]
   FLAT_GALOIS_MODULE_QUOTIENT_PIECE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [vi; pit; qi; `q EXP m`]
    GROUP_POW_EQ_ID_EPIMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [pit; `q:num`; `m:num`]
    GROUP_POW_EXP_PRIME_ORDER_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `q:num`; `vp:A->bool`; `mp:A->bool`; `vq:A->bool`;
    `mq:A->bool`; pit; acti; ti; u0i; `m:num`]
   SELMER_PAIR_STEP_COCYCLES_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

the_interface := mg_selmer_count_typed_saved_interface;;
type_invention_error := mg_selmer_count_typed_saved_tie;;
