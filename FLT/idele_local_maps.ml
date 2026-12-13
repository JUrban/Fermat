(* ========================================================================= *)
(* The local idele maps of a number field at a prime, as maps of modules     *)
(* over the decomposition group, and a lemma on Sylow subgroups.             *)
(*                                                                           *)
(* Let l/k be a Galois extension of number fields and W a nonzero prime of   *)
(* l. The units of the completion of l at W are a module over the            *)
(* decomposition group of W (GROUP_MODULE_DECOMPOSITION_COMPLETION_UNITS); y *)
(* |-> (1; y at W, 1 elsewhere) is a homomorphism into the ideles            *)
(* (LOCAL_IDELE_GROUP_HOMOMORPHISM) on which an automorphism s acts by       *)
(* moving the entry to the prime s(W) (ADELE_TRANSPORT_LOCAL_IDELE), and its *)
(* composition with the class map is a homomorphism of modules over the      *)
(* decomposition group into the idele classes (LOCAL_IDELE_CLASS_MAP).       *)
(* SYLOW_CONJUGATE_INTER_DIVIDES: for a Sylow p-subgroup P and a subgroup D  *)
(* of a finite group, some conjugate of D meets P in a group whose order is  *)
(* divisible by every power of p that divides the order of D.                *)
(*                                                                           *)
(* The five theorems are those of FLT/ideleclass_invariants.ml,              *)
(* restated with the same names and proofs; that file goes on to the         *)
(* invariant systems of the idele class group, which a reader of these       *)
(* lemmas need not load.                                                     *)
(* ========================================================================= *)

let idele_local_maps_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/sidele_cohomology.ml";;
type_invention_error := idele_local_maps_saved_tie;;

let idele_local_maps_saved_interface = !the_interface;;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A conjugate of a subgroup meeting a Sylow subgroup.                       *)
(* ------------------------------------------------------------------------- *)

let SYLOW_CONJUGATE_INTER_DIVIDES = prove
 (`!G p v P (D:A->bool).
        FINITE(group_carrier G) /\ prime p /\
        P subgroup_of G /\ CARD P = p EXP v /\
        ~(p EXP (v + 1) divides CARD(group_carrier G)) /\
        D subgroup_of G
        ==> ?s. s IN group_carrier G /\
                !n. p EXP n divides CARD D
                    ==> p EXP n divides
                        CARD(IMAGE (group_conjugation G s) D INTER P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(D:A->bool) /\ ~(CARD D = 0)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier(G:A group)`
       THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
      DISCH_TAC THEN ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `group_id(G:A group)` THEN ASM_SIMP_TAC[IN_SUBGROUP_ID]];
    ALL_TAC] THEN
  ABBREV_TAC `w = index p (CARD(D:A->bool))` THEN
  SUBGOAL_THEN `p EXP w divides CARD(D:A->bool)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PRIMEPOW_DIVIDES_INDEX; LE_REFL]; ALL_TAC] THEN
  (* a Sylow subgroup Q of D *)
  MP_TAC(ISPECL [`subgroup_generated G (D:A->bool)`; `p:num`; `w:num`]
    SYLOW_THEOREM) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC) THEN
  (* Q lies in a conjugate of P *)
  MP_TAC(ISPECL [`G:A group`; `p:num`; `v:num`; `w:num`; `P:A->bool`;
                 `Q:A->bool`] SYLOW_THEOREM_CONJUGATE_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `group_inv G (a:A)` THEN ASM_SIMP_TAC[GROUP_INV] THEN
  SUBGOAL_THEN
   `IMAGE (group_conjugation G (group_inv G a)) (Q:A->bool) SUBSET
    IMAGE (group_conjugation G (group_inv G a)) D INTER P`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET_INTER] THEN CONJ_TAC THENL
     [ASM SET_TAC[];
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `IMAGE (group_conjugation G (group_inv G a))
                   (IMAGE (group_conjugation G (a:A)) P)` THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN DISCH_TAC
          THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_CONJUGATION_LINV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (group_conjugation G (group_inv G a)) (Q:A->bool)) = p EXP w /\
    IMAGE (group_conjugation G (group_inv G a)) (Q:A->bool) subgroup_of G /\
    IMAGE (group_conjugation G (group_inv G a)) D INTER P subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_homomorphism(G,G) (group_conjugation G (group_inv G (a:A)))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV; GROUP_ISOMORPHISM_CONJUGATION;
                   GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `CARD(Q:A->bool)`)) THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN
      CONJ_TAC THENL [ALL_TAC;
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `D:A->bool` THEN
        ASM_REWRITE_TAC[]] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `group_inv G (a:A)`; `x:A`; `y:A`]
        GROUP_CONJUGATION_EQ) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN
      ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p EXP w divides
    CARD(IMAGE (group_conjugation G (group_inv G a)) (D:A->bool) INTER P)`
  ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o check (fun th
       ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rhs(concl th) = `p EXP w`)) THEN
    MP_TAC(ISPECL
     [`subgroup_generated G
        (IMAGE (group_conjugation G (group_inv G a)) (D:A->bool) INTER P)`;
      `IMAGE (group_conjugation G (group_inv G a)) (Q:A->bool)`]
      LAGRANGE_THEOREM) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_INTER; SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier(G:A group)` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `p EXP w` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_EXP_LE_IMP THEN
  EXPAND_TAC "w" THEN
  UNDISCH_TAC `p EXP n divides CARD(D:A->bool)` THEN
  ASM_REWRITE_TAC[PRIMEPOW_DIVIDES_INDEX] THEN
  ASM_MESON_TAC[PRIME_1]);;

(* ------------------------------------------------------------------------- *)
(* The units of a completion as a module over the decomposition group; the   *)
(* local idele map and the local idele class map.                            *)
(* ------------------------------------------------------------------------- *)

let ADELE_TRANSPORT_LOCAL_IDELE = prove
 (`!k l (h:A->B) sg W y.
        number_field l /\ sg IN group_carrier(galois_group(k,l) h) /\
        prime_ideal (ring_of_integers l) W /\ ~(W = {ring_0 l})
        ==> adele_transport (l,l) sg
             (ring_1(infinite_adele_ring l),
              RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\
                               ~(Q = {ring_0 l})}
               (\Q. if Q = W then y
                    else ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers l) Q)))) =
            (ring_1(infinite_adele_ring l),
             RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\
                              ~(Q = {ring_0 l})}
              (\Q. if Q = IMAGE sg W
                   then adic_completion_field_hom
                         (ring_of_integers l,ring_of_integers l) sg W
                         (IMAGE sg W) y
                   else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers l) Q))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,l) (sg:B->B) /\
    ring_isomorphism(ring_of_integers l,ring_of_integers l) sg`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      REWRITE_TAC[GSYM ring_automorphism] THEN
      ASM_MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM]];
    ALL_TAC] THEN
  REWRITE_TAC[adele_transport; PAIR_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `Q:B->bool` THEN
  REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
              RING_OF_INTEGERS] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  (* the contraction of Q is W exactly when Q is sg W *)
  SUBGOAL_THEN
   `{x | x IN ring_carrier(ring_of_integers l) /\ (sg:B->B) x IN Q} = W <=>
    Q = IMAGE sg W`
  SUBST1_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
    SUBGOAL_THEN `(W:B->bool) SUBSET ring_carrier(ring_of_integers l) /\
                  (Q:B->bool) SUBSET ring_carrier(ring_of_integers l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PROPER_IDEAL_IMP_SUBSET; PRIME_IMP_PROPER_IDEAL];
      ALL_TAC] THEN
    EQ_TAC THENL
     [DISCH_THEN(SUBST1_TAC o SYM) THEN ASM SET_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      lhs(concl th) = `Q:B->bool`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
    SUBGOAL_THEN `(W:B->bool) SUBSET ring_carrier(ring_of_integers l)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[PROPER_IDEAL_IMP_SUBSET; PRIME_IMP_PROPER_IDEAL];
      ASM SET_TAC[]];
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`;
                   `{x | x IN ring_carrier(ring_of_integers l) /\
                         (sg:B->B) x IN Q}`; `Q:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
    ASM_SMT_TAC[ring_monomorphism]]);;

let GROUP_MODULE_DECOMPOSITION_COMPLETION_UNITS = prove
 (`!k l (h:A->B) W.
        number_field l /\ prime_ideal (ring_of_integers l) W /\ ~(W = {ring_0
            l})
        ==> group_module integer_ring (decomposition_group(k,l) h W)
             (unit_group (fraction_ring(adic_completion_ring (ring_of_integers
                 (l:B ring)) W)),\n x. group_zpow (unit_group
                 (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                 ring)) W))) x n)
             (\f y. adic_completion_field_hom
                     (ring_of_integers l,ring_of_integers l) f W W y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(l:B ring)) /\
                ~(W = {ring_0(ring_of_integers l)})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(decomposition_group(k,l) (h:A->B) W)
        ==> ring_isomorphism(ring_of_integers l,ring_of_integers l) f /\
            IMAGE f W = W /\
            ring_isomorphism((fraction_ring(adic_completion_ring
                (ring_of_integers (l:B ring))
                W)),(fraction_ring(adic_completion_ring (ring_of_integers (l:B
                ring)) W)))
             (adic_completion_field_hom
               (ring_of_integers l,ring_of_integers l) f W W)`
  (LABEL_TAC "iso") THENL
   [GEN_TAC THEN REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN STRIP_TAC
       THEN
    MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM ring_automorphism] THEN
      ASM_MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                     `f:B->B`; `W:B->bool`; `W:B->bool`]
        ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_MODULE_UNIT_GROUP_ACTION THEN REWRITE_TAC[ETA_AX] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_action] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `(fraction_ring(adic_completion_ring (ring_of_integers (l:B
          ring)) W))` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "iso" (MP_TAC o C MATCH_MP (ASSUME
        `(g:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) W)`)) THEN
      SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[DECOMPOSITION_GROUP] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_I THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`;
          `x:(num->B->bool)#(num->B->bool)->bool`] THEN STRIP_TAC THEN
      USE_THEN "iso" (MP_TAC o C MATCH_MP (ASSUME
        `(f:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) W)`)) THEN
      USE_THEN "iso" (MP_TAC o C MATCH_MP (ASSUME
        `(g:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) W)`)) THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[DECOMPOSITION_GROUP] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_COMPOSE
        THEN
      ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN
    USE_THEN "iso" (MP_TAC o C MATCH_MP (ASSUME
      `(g:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) W)`)) THEN
    SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]]);;

let LOCAL_IDELE_GROUP_HOMOMORPHISM = prove
 (`!l:B ring W.
        number_field l /\ prime_ideal (ring_of_integers l) W /\ ~(W = {ring_0
            l})
        ==> group_homomorphism (unit_group (fraction_ring(adic_completion_ring
            (ring_of_integers (l:B ring)) W)),unit_group(adele_ring l))
             (\y. (ring_1(infinite_adele_ring l),
              RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\
                               ~(Q = {ring_0 l})}
               (\Q. if Q = W then y
                    else ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers l) Q)))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1] THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; RING_OF_INTEGERS] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[RING_UNIT_1];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{W:B->bool}` THEN
      REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `Q:B->bool` THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      ASM_CASES_TAC `Q:B->bool = W` THEN ASM_REWRITE_TAC[] THEN
      SMT_TAC[RING_UNIT_1; SUBRING_GENERATED]];
    MAP_EVERY X_GEN_TAC [`y:(num->B->bool)#(num->B->bool)->bool`;
        `z:(num->B->bool)#(num->B->bool)->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ] THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN
      REWRITE_TAC[RING_1];
      REWRITE_TAC[FINITE_ADELE_RING; RING_OF_INTEGERS] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN
      REWRITE_TAC[RING_1]]]);;

let LOCAL_IDELE_CLASS_MAP = prove
 (`!k l (h:A->B) W.
        number_field l /\ prime_ideal (ring_of_integers l) W /\ ~(W = {ring_0
            l})
        ==> module_homomorphism integer_ring
             ((unit_group (fraction_ring(adic_completion_ring (ring_of_integers
                 (l:B ring)) W)),\n x. group_zpow (unit_group
                 (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                 ring)) W))) x n),(quotient_module (unit_group(adele_ring l),
               \n x. group_zpow (unit_group(adele_ring l)) x n)
              (principal_ideles l)))
             (\y. right_coset (unit_group(adele_ring l)) (principal_ideles l)
                   (ring_1(infinite_adele_ring l),
              RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\
                               ~(Q = {ring_0 l})}
               (\Q. if Q = W then y
                    else ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers l) Q))))) /\
            !f y. f IN group_carrier(decomposition_group(k,l) h W) /\
                  y IN group_carrier(unit_group
                      (fraction_ring(adic_completion_ring (ring_of_integers
                        (l:B
                      ring)) W)))
                  ==> right_coset (unit_group(adele_ring l)) (principal_ideles
                      l)
                       (ring_1(infinite_adele_ring l),
              RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\
                               ~(Q = {ring_0 l})}
               (\Q. if Q = W then adic_completion_field_hom (ring_of_integers
                   l,ring_of_integers l)
                              f W W y
                    else ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers l) Q)))) =
                      group_quotient_module_action
                       (unit_group(adele_ring l),
                        \n x. group_zpow (unit_group(adele_ring l)) x n)
                       (principal_ideles l) (adele_transport (l,l)) f
                           (right_coset (unit_group(adele_ring l))
                               (principal_ideles l) (ring_1(infinite_adele_ring
                                   l),
              RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\
                               ~(Q = {ring_0 l})}
               (\Q. if Q = W then y
                    else ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers l) Q)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k,l) (h:A->B)`;
    `(unit_group(adele_ring l),
      \n x. group_zpow (unit_group(adele_ring (l:B ring))) x n)`;
    `adele_transport (l:B ring,l)`; `principal_ideles (l:B ring)`]
   GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[group_module_homomorphism; FST] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `(unit_group(adele_ring l),
                 \n x. group_zpow (unit_group(adele_ring (l:B ring))) x n)`
                   THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    REWRITE_TAC[FST] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(MATCH_MP GROUP_MODULE_ACTION (MATCH_MP
        (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W:B->bool`]
          GROUP_MODULE_DECOMPOSITION_COMPLETION_UNITS)
        (CONJ (ASSUME `number_field(l:B ring)`)
         (CONJ (ASSUME `prime_ideal (ring_of_integers l) (W:B->bool)`)
               (ASSUME `~(W = {ring_0(l:B ring)})`))))) THEN
      SIMP_TAC[];
      MP_TAC(MATCH_MP GROUP_MODULE_ACTION (CONJUNCT1(MP
        (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES)
        (ASSUME `number_field(l:B ring)`)))) THEN
      SIMP_TAC[];
      MP_TAC(ISPECL [`l:B ring`; `W:B->bool`] LOCAL_IDELE_GROUP_HOMOMORPHISM)
          THEN
      ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `y:(num->B->bool)#(num->B->bool)->bool`]
      THEN
        STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B)) /\ IMAGE f W = W`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(f:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) W)` THEN
      SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`; `W:B->bool`;
                   `y:(num->B->bool)#(num->B->bool)->bool`]
                       ADELE_TRANSPORT_LOCAL_IDELE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `W:B->bool`] LOCAL_IDELE_GROUP_HOMOMORPHISM)
      THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:(num->B->bool)#(num->B->bool)->bool` o
        CONJUNCT1) THEN
    ASM_REWRITE_TAC[]]);;

the_interface := idele_local_maps_saved_interface;;
type_invention_error := idele_local_maps_saved_tie;;
