(* ========================================================================= *)
(* The count for a chain in the torsion of J_0(p).                           *)
(*                                                                           *)
(* Let k be an algebraic closure of the rationals, p and q distinct primes,  *)
(* and u a subgroup of J = jzero k h p killed by q^m with a chain of         *)
(* subgroups, each mapped to itself by the automorphisms of k, whose steps   *)
(* have the order q and carry the trivial action or the action through the   *)
(* cyclotomic character modulo q (jzero_cyclotomic_chain). Then the pairs of *)
(* a cocycle with values in u and a point of u that satisfy the conditions   *)
(* of the count (trivial on the inertia groups at the places over the primes *)
(* other than p and q, values in the displacements of the inertia group at a *)
(* place over q, a flat extension, and the classes of                        *)
(* jzero_inertia_divisible at a place over p) are represented, modulo pair   *)
(* coboundaries, by a finite set rp of pairs with                            *)
(* |rp| |u meet GOOD| <= |H^0| |u meet K0| (JZERO_CYCLOTOMIC_CHAIN_COUNT).   *)
(* This is SELMER_PAIR_FLAT_CHAIN_COUNT_QBAR for the module u: the action is *)
(* that of X0GOOD_JZERO_FACTS, u is finite by JZERO_TORSION_FINITE, the      *)
(* structure at p is X0GOOD_GROUP, and two theorems on J_0(p) are used: the  *)
(* flat model of the q^m-torsion, of which u is a stable subgroup            *)
(* (MG_ACL_SA_FLAT_MODEL), and the triviality of the displacements of        *)
(* q-power order of the inertia groups at the primes other than p and q      *)
(* (X0_DOOR_UNRAMIFIED).                                                     *)
(* ========================================================================= *)

let mg_eisenstein_count_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_acl_joins.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvelocalplaces.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_prolongtuple.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "Library/agm.ml";;
needs "FLT/modcurve_affinebaseint.ml";;
needs "FLT/modcurve_coeffprim_state.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "Library/agm.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0door_end.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_eisenstein_part.ml";;
type_invention_error := false;;
needs "FLT/mg_x0good_group.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_selmer_pair_flat.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_selmer_count_typed.ml";;

let mg_eisenstein_count_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

let JZERO_CYCLOTOMIC_CHAIN_COUNT = prove
 (`!(k:A ring) (h:real->A) p q vp mp vq mq m n wc u.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ prime q /\ ~(q = p) /\ q divides p - 1 /\
    valuation_lies_over k (vp,mp) p /\ valuation_lies_over k (vq,mq) q /\
    jzero_cyclotomic_chain k h p q n wc u /\
    (!x. x IN u
         ==> group_pow (jzero k h p) x (q EXP m) = group_id (jzero k h p))
    ==> ?rp. FINITE rp /\ ~(rp = {}) /\
             rp SUBSET
             (selmer_pair_cocycles
               (galois_group(subfield_generated k {},k) I)
               (group_carrier
                 (inertia_group (subfield_generated k {},k) I
                                (subring_generated k vp) mp),
                group_carrier
                 (decomposition_group (subfield_generated k {},k) I mp))
               (subgroup_generated (jzero k h p) u) (mg_jzero_act k)
               (u INTER jzero_inertia_divisible k h p (vp,mp) q)
               (selmer_typed_condition
                 (galois_inertia_away k {p,q},
                  group_carrier
                   (inertia_group (subfield_generated k {},k) I
                                  (subring_generated k vq) mq))
                 (subgroup_generated (jzero k h p) u)
                 (u INTER jzero_inertia_displacements k h p (vq,mq))
                 (selmer_flat_cocycles
                   (subring_generated k (rat_localized_at k q),k) (\c. c)
                   (subgroup_generated (jzero k h p) u)
                   (mg_jzero_act k) (q EXP m)))) /\
             CARD rp *
             CARD(u INTER jzero_inertia_divisible k h p (vp,mp) q) <=
             CARD(selmer_pair_invariants
                   (galois_group(subfield_generated k {},k) I)
                   (subgroup_generated (jzero k h p) u) (mg_jzero_act k)
                   (u INTER jzero_inertia_divisible k h p (vp,mp) q)) *
             CARD(u INTER jzero_inertia_displacements k h p (vq,mq)) /\
             !c x. (c,x) IN
                   (selmer_pair_cocycles
                     (galois_group(subfield_generated k {},k) I)
                     (group_carrier
                       (inertia_group (subfield_generated k {},k) I
                                      (subring_generated k vp) mp),
                      group_carrier
                       (decomposition_group (subfield_generated k {},k) I mp))
                     (subgroup_generated (jzero k h p) u) (mg_jzero_act k)
                     (u INTER jzero_inertia_divisible k h p (vp,mp) q)
                     (selmer_typed_condition
                       (galois_inertia_away k {p,q},
                        group_carrier
                         (inertia_group (subfield_generated k {},k) I
                                        (subring_generated k vq) mq))
                       (subgroup_generated (jzero k h p) u)
                       (u INTER jzero_inertia_displacements k h p (vq,mq))
                       (selmer_flat_cocycles
                         (subring_generated k (rat_localized_at k q),k) (\c. c)
                         (subgroup_generated (jzero k h p) u)
                         (mg_jzero_act k) (q EXP m))))
                   ==> ?c0 x0.
                         (c0,x0) IN rp /\
                         group_div
                          (prod_group
                            (product_group
                              (group_carrier
                                (galois_group(subfield_generated k {},k) I))
                              (\a. subgroup_generated (jzero k h p) u))
                            (subgroup_generated (jzero k h p) u))
                          (c,x) (c0,x0) IN
                         selmer_pair_coboundaries
                          (galois_group(subfield_generated k {},k) I)
                          (subgroup_generated (jzero k h p) u)
                          (mg_jzero_act k)
                          (u INTER
                           jzero_inertia_divisible k h p (vp,mp) q)`,
  let jz = `jzero (k:A ring) h p` in
  let tj = hd(snd(dest_type(type_of jz))) in
  let ty tm = inst [tj,`:C`] tm in
  let act = `mg_jzero_act (k:A ring)`
  and zq = `subring_generated (k:A ring) (rat_localized_at k q)`
  and ug = `subgroup_generated (jzero (k:A ring) h p) u`
  and tg = `u INTER jzero_inertia_divisible (k:A ring) h p (vp,mp) q`
  and u0g = `u INTER jzero_inertia_displacements (k:A ring) h p (vq,mq)`
  and tset =
   `{z | z IN group_carrier(jzero (k:A ring) h p) /\
         group_pow (jzero k h p) z (q EXP m) = group_id(jzero k h p)}`
  and uv = ty `u:C->bool` and wc = ty `wc:num->C->bool` and xv = ty `x:C`
  and inert = prove
   (`!(k:A ring) v mm a.
        a IN group_carrier
              (inertia_group (subfield_generated k {},k) I
                             (subring_generated k v) mm)
        ==> a IN group_carrier(galois_group(subfield_generated k {},k) I)`,
    REWRITE_TAC[inertia_group] THEN
    MESON_TAC[SUBSET; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["ac"; "ch0"; "gal"; "hom"; "prp"; "prq"; "qp"; "qdiv"; "vlp";
           "vlq"; "cc"; "kill"] (CONJUNCTS th))) THEN
  USE_THEN "cc" (fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["c0"; "cn"; "cch"; "cst"]
          (CONJUNCTS(REWRITE_RULE[jzero_cyclotomic_chain] th)))) THEN
  USE_THEN "cch" (fun th ->
    MP_TAC(MP (SPEC `n:num` th) (ARITH_RULE `(n:num) <= n`))) THEN
  USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "usub") (LABEL_TAC "ustab")) THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`] X0GOOD_JZERO_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["jab"; "jact"; "jhom"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `abelian_group_action (galois_group(subfield_generated (k:A ring) {},k) I)
      (jzero k h p) (mg_jzero_act k)`
  (LABEL_TAC "aaj") THENL
   [ASM_REWRITE_TAC[abelian_group_action]; ALL_TAC] THEN
  USE_THEN "aaj" (fun th ->
    LABEL_TAC "jcl"
     (CONJUNCT1(CONJUNCT2(MATCH_MP ABELIAN_GROUP_ACTION th)))) THEN
  SUBGOAL_THEN
   `abelian_group_action (galois_group(subfield_generated (k:A ring) {},k) I)
      (subgroup_generated (jzero k h p) u) (mg_jzero_act k)`
  (LABEL_TAC "aau") THENL
   [MATCH_MP_TAC ABELIAN_GROUP_ACTION_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (jzero (k:A ring) h p) u) = u`
  (LABEL_TAC "ucar") THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN u ==> x IN group_carrier(jzero (k:A ring) h p)`
  (LABEL_TAC "uj") THENL
   [MATCH_MP_TAC(SET_RULE
     `(s:C->bool) SUBSET t ==> !x. x IN s ==> x IN t`) THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[qbar_setting]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "fld" (CONJUNCT1 th) THEN
    LABEL_TAC "algx" (el 4 (CONJUNCTS th))) THEN
  USE_THEN "prp"
   (ASSUME_TAC o MATCH_MP (MESON[PRIME_0] `!p. prime p ==> ~(p = 0)`)) THEN
  USE_THEN "prq"
   (ASSUME_TAC o MATCH_MP (MESON[PRIME_0] `!q. prime q ==> ~(q = 0)`)) THEN
  SUBGOAL_THEN `~((q:num) divides p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `q:num`] QBAR_RAT_LOCALIZED_FLAT_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["pid"; "fld2"; "mono"; "gg"; "desc"] (CONJUNCTS th))) THEN
  MP_TAC(SPECL
   [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vp:A->bool`; `mp:A->bool`]
   X0GOOD_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gsub") (LABEL_TAC "gstab")) THEN
  SUBGOAL_THEN (ty `!i. i <= n ==> (wc:num->C->bool) i SUBSET u`)
  (LABEL_TAC "wcu") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [wc; `n:num`] SUBSET_CHAIN_LE) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "cst" (fun th ->
        MP_TAC(MP (SPEC `j:num` th) (ASSUME `j:num < n`))) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `n:num`]) THEN
    ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `u SUBSET
    {z | z IN group_carrier(jzero (k:A ring) h p) /\
         group_pow (jzero k h p) z (q EXP m) = group_id(jzero k h p)}`
  (LABEL_TAC "utor") THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier
              (decomposition_group (subfield_generated (k:A ring) {},k) I mp)
        ==> a IN group_carrier(galois_group(subfield_generated k {},k) I)`
  (LABEL_TAC "dpg") THENL
   [REWRITE_TAC[decomposition_group] THEN
    MESON_TAC[SUBSET; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `q:num`; `vp:A->bool`; `mp:A->bool`; `vq:A->bool`;
    `mq:A->bool`; ug; act; tg; u0g; `m:num`; `n:num`; wc]
   SELMER_PAIR_FLAT_CHAIN_COUNT_QBAR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     (replicate (FIRST_ASSUM ACCEPT_TAC) 8 @
      [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
       EXISTS_TAC tset THEN ASM_REWRITE_TAC[] THEN
       MATCH_MP_TAC JZERO_TORSION_FINITE THEN ASM_REWRITE_TAC[EXP_EQ_0];
       ASM_REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED;
                       CONJUNCT2 SUBGROUP_GENERATED];
       ASM_REWRITE_TAC[selmer_pair_structure] THEN REPEAT CONJ_TAC THENL
        [REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
         REWRITE_TAC[decomposition_group;
                     GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
         ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
                      SUBGROUP_OF_INTER; INTER_SUBSET];
         REWRITE_TAC[IN_INTER; IN_JZERO_INERTIA_DIVISIBLE] THEN
         REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
         REWRITE_TAC[EXP] THEN STRIP_TAC THEN
         FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
         ASM_SIMP_TAC[GROUP_POW_1];
         REWRITE_TAC[IN_INTER] THEN REPEAT STRIP_TAC THENL
          [USE_THEN "ustab" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
           USE_THEN "gstab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
       MP_TAC(ISPECL
        [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `m:num`]
        MG_ACL_SA_FLAT_MODEL) THEN
       ASM_REWRITE_TAC[GSYM mg_jzero_act; ETA_AX] THEN DISCH_TAC THEN
       MP_TAC(ISPECL [zq; `k:A ring`; `\c:A. c`; jz; act; tset; uv]
         FLAT_GALOIS_MODULE_SUBGROUP_GENERATED_MONO) THEN
       ASM_REWRITE_TAC[];
       ASM_REWRITE_TAC[IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY;
                       DE_MORGAN_THM] THEN
       REPEAT STRIP_TAC THEN
       FIRST_ASSUM(ASSUME_TAC o MATCH_MP inert) THEN
       MP_TAC(ISPECL [jz; `mg_jzero_act (k:A ring) a`; xv; `q EXP m`]
         GROUP_HOMOMORPHISM_DISPLACEMENT_POW) THEN
       ASM_SIMP_TAC[] THEN DISCH_TAC THEN
       MP_TAC(ISPECL
        [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `r:num`; `v:A->bool`;
         `mm:A->bool`; `a:A->A`; xv; `m:num`] X0_DOOR_UNRAMIFIED) THEN
       ASM_SIMP_TAC[];
       ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
                    INTER_SUBSET] THEN
       MATCH_MP_TAC SUBGROUP_OF_INTER THEN
       ASM_REWRITE_TAC[jzero_inertia_displacements;
                       SUBGROUP_SUBGROUP_GENERATED];
       ASM_REWRITE_TAC[GROUP_DIV_SUBGROUP_GENERATED; IN_INTER] THEN
       MAP_EVERY X_GEN_TAC [`a:A->A`; xv] THEN STRIP_TAC THEN
       FIRST_ASSUM(ASSUME_TAC o MATCH_MP inert) THEN CONJ_TAC THENL
        [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_SIMP_TAC[];
         REWRITE_TAC[jzero_inertia_displacements] THEN
         MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN CONJ_TAC THENL
          [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
           FIRST_ASSUM(ASSUME_TAC o MATCH_MP inert) THEN
           MATCH_MP_TAC GROUP_DIV THEN ASM_SIMP_TAC[];
           REWRITE_TAC[IN_ELIM_THM] THEN
           MAP_EVERY EXISTS_TAC [`a:A->A`; xv] THEN ASM_SIMP_TAC[]]];
       ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED];
       ASM_REWRITE_TAC[];
       X_GEN_TAC `i:num` THEN DISCH_TAC THEN
       USE_THEN "cch" (fun th ->
         STRIP_ASSUME_TAC(MP (SPEC `i:num` th) (ASSUME `i:num <= n`))) THEN
       USE_THEN "wcu" (fun th ->
         ASSUME_TAC(MP (SPEC `i:num` th) (ASSUME `i:num <= n`))) THEN
       ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ];
       X_GEN_TAC `i:num` THEN DISCH_TAC THEN
       SUBGOAL_THEN `SUC i <= n` ASSUME_TAC THENL
        [UNDISCH_TAC `i:num < n` THEN ARITH_TAC; ALL_TAC] THEN
       USE_THEN "wcu" (fun th ->
         ASSUME_TAC(MP (SPEC `SUC i` th) (ASSUME `SUC i <= n`))) THEN
       SUBGOAL_THEN
        `subgroup_generated (subgroup_generated (jzero (k:A ring) h p) u)
                            (wc (SUC i)) =
         subgroup_generated (jzero k h p) (wc (SUC i))`
       SUBST1_TAC THENL
        [MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN ASM_REWRITE_TAC[];
         ALL_TAC] THEN
       USE_THEN "cst" (fun th ->
         ACCEPT_TAC(MP (SPEC `i:num` th) (ASSUME `i:num < n`)))]);
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[galois_inertia_away] THEN DISCH_THEN ACCEPT_TAC]);;

the_interface := mg_eisenstein_count_saved_interface;;
type_invention_error := mg_eisenstein_count_saved_tie;;
