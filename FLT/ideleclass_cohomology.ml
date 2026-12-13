(* ========================================================================= *)
(* Cohomology of the idele class group. Let l/k be a Galois extension of     *)
(* number fields with group G and let C_l = I_l/l^x be the idele class       *)
(* group. Then H^1(S, C_l) is trivial for every subgroup S of G, for every   *)
(* cyclic subgroup S the groups H^0_T(S, C_l) and H^2(S, C_l) have |S|       *)
(* elements, and for every subgroup S the group H^2(S, C_l) is finite with   *)
(* at most |S| elements. For cyclic l/k the norm index [I_k : k^x N(I_l)] is *)
(* then [l:k].                                                               *)
(*                                                                           *)
(* Everything rests on the second inequality of prime degree                 *)
(* (NUMBER_FIELD_NORM_INDEX_PRIME_DEGREE of FLT/second_inequality.ml): for   *)
(* l/k Galois of prime degree p, the norm index is finite and divides p.     *)
(* Only the proof of IDELE_CLASS_GROUP_COHOMOLOGY_PRIME cites it; the other  *)
(* theorems reach it through that one.                                       *)
(*                                                                           *)
(* Section 1. If [l:k] = p is prime, then G is cyclic, the first inequality  *)
(* of FLT/first_inequality.ml gives p | NI and the second inequality gives   *)
(* NI | p, so NI = p.                                                        *)
(* Then |H^0_T| = p by IDELE_CLASS_TATE_COHOMOLOGY_0_NORM_QUOTIENT and       *)
(* |H^-1_T| = 1 by the Herbrand quotient of FLT/sidele_cohomology.ml. So     *)
(* H^1 is trivial, and H^2 has p elements by                                 *)
(* IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC_SIZE of FLT/sidele_cohomology.ml      *)
(* (IDELE_CLASS_GROUP_COHOMOLOGY_PRIME).                                     *)
(*                                                                           *)
(* Section 2. H^1(S, C_l) is trivial for every subgroup S of G               *)
(* (IDELE_CLASS_GROUP_COHOMOLOGY_1_TRIVIAL). This is                         *)
(* GROUP_COHOMOLOGY_1_TRIVIAL_SUBGROUPS of FLT/classformation.ml. Its        *)
(* hypothesis, for K normal of prime index in a subgroup H, is that H^1(H/K, *)
(* (C_l)^K) is trivial. By IDELE_CLASS_GROUP_COHOMOLOGY_QUOTIENT of          *)
(* FLT/ideleclass_descent.ml that group is isomorphic to H^1(Gal(l^K/l^H),   *)
(* C_l^K), where l^K/l^H is a Galois extension of number fields              *)
(* (NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD,                                *)
(* GALOIS_GROUP_QUOTIENT_FIXED_FIELDS) of the prime degree [H:K]. So section *)
(* 1 applies.                                                                *)
(*                                                                           *)
(* Section 3. For cyclic l/k, H^1(G, C_l) is trivial by section 2, so H^0_T  *)
(* and H^2 have [l:k] elements by IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC_SIZE   *)
(* (IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC). The same holds for a cyclic        *)
(* subgroup S, with |S| elements, because the S-module C_l is the            *)
(* Gal(l/l^S)-module C_l of the fixed field l^S                              *)
(* (IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC_SUBGROUP, by                         *)
(* NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD). The first inequality           *)
(* identifies H^0_T with the norm quotient I_k/k^x N(I_l), so the norm index *)
(* of a cyclic extension is its degree (IDELE_NORM_INDEX_CYCLIC).            *)
(*                                                                           *)
(* Section 4. For every subgroup S of G, H^2(S, C_l) is finite with at most  *)
(* |S| elements (IDELE_CLASS_GROUP_COHOMOLOGY_2_BOUND).                      *)
(* This is GROUP_COHOMOLOGY_2_BOUND_SUBGROUPS of FLT/classformation.ml,      *)
(* with section 2 for its H^1 hypothesis. Its other hypothesis, for K normal *)
(* of prime index in a subgroup H, bounds H^2(H/K, (C_l)^K) by [H:K]; by     *)
(* IDELE_CLASS_GROUP_COHOMOLOGY_QUOTIENT in degree 2 that group is           *)
(* isomorphic to H^2(Gal(l^K/l^H), C_l^K), which has [H:K] elements by       *)
(* section 1.                                                                *)
(*                                                                           *)
(* The file loads FLT/ideleclass_descent.ml, FLT/classformation.ml and       *)
(* FLT/second_inequality.ml.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

needs "FLT/ideleclass_descent.ml";;
needs "FLT/classformation.ml";;
needs "FLT/second_inequality.ml";;

(* ------------------------------------------------------------------------- *)
(* Extensions of prime degree (IDELE_CLASS_GROUP_COHOMOLOGY_PRIME).          *)
(* ------------------------------------------------------------------------- *)

let IDELE_CLASS_GROUP_COHOMOLOGY_PRIME = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ prime(extension_degree(k,l) h)
        ==> trivial_group(FST(group_cohomology (galois_group(k,l) h)
                               (quotient_module
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l))
                                 (group_quotient_module_action
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l)
                                 (adele_transport (l,l))) 1)) /\
            group_carrier(FST(group_cohomology (galois_group(k,l) h)
                               (quotient_module
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l))
                                 (group_quotient_module_action
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l)
                                 (adele_transport (l,l))) 2)) HAS_SIZE
            extension_degree(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k,l) (h:A->B))) /\
    CARD(group_carrier(galois_group(k,l) h)) = extension_degree(k,l) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP; GSYM GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  SUBGOAL_THEN `cyclic_group(galois_group(k,l) (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC_SIZE) THEN
    ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    NUMBER_FIELD_FIRST_INEQUALITY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `extension_degree(k,l) (h:A->B)`]
    NUMBER_FIELD_NORM_INDEX_PRIME_DEGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `CARD(group_carrier(quotient_group
    (unit_group(adele_ring (k:A ring)))
    (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
    (IMAGE (idelic_norm (k,l) h) (group_carrier(unit_group(adele_ring l))))))) =
    extension_degree(k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ANTISYM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELE_CLASS_TATE_COHOMOLOGY_0_NORM_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELE_CLASS_GROUP_TATE_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD(group_carrier(FST(group_tate_cohomology_0 (galois_group(k,l) h)
          (quotient_module
            (unit_group(adele_ring l),\n x. group_zpow
            (unit_group(adele_ring l)) x n) (principal_ideles l))
            (group_quotient_module_action
            (unit_group(adele_ring l),\n x. group_zpow
            (unit_group(adele_ring l)) x n) (principal_ideles l)
            (adele_transport (l,l)))))) = extension_degree(k,l) (h:A->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ o
      check (fun th -> is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "isomorphic_group")) THEN
    ASM_SMT_TAC[CARD_EQ_CARD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(FST(group_tate_cohomology_minus1 integer_ring
      (galois_group(k,l) (h:A->
          B)) (quotient_module
            (unit_group(adele_ring l),\n x. group_zpow
            (unit_group(adele_ring l)) x n) (principal_ideles l))
            (group_quotient_module_action
            (unit_group(adele_ring l),\n x. group_zpow
            (unit_group(adele_ring l)) x n) (principal_ideles l)
            (adele_transport (l,l)))))) = 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SMT[EQ_MULT_LCANCEL; MULT_CLAUSES]
     `!n m:num. ~(n = 0) /\ n = n * m ==> m = 1`) THEN
    EXISTS_TAC `extension_degree(k,l) (h:A->B)` THEN
    ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cyclic_group]) THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k,l) (h:A->
      B)`; `quotient_module
        (unit_group(adele_ring (l:B ring)),\n x. group_zpow
        (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring))`;
                 `group_quotient_module_action
                   (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring (l:B ring))) x n)
                   (principal_ideles (l:B ring))
                   (adele_transport ((l:B ring),(l:B ring)))`;
                   `s:B->B`] GROUP_COHOMOLOGY_1_TATE_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(((num->B->B)->((B->complex)->complex)#((B->
      bool)->(num->B->bool)#(num->B->bool)->bool)->bool)->bool)->(((B->
          complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)->
              bool)->bool`
    (MP_TAC o MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY o
     MATCH_MP MODULE_ISOMORPHISM_IMP_ISOMORPHIC_GROUP o CONJUNCT1)) THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[GSYM GROUP_CARRIER_HAS_SIZE_1; HAS_SIZE]);;

(* ------------------------------------------------------------------------- *)
(* H^1 of the idele class group under every subgroup of the Galois group     *)
(* (IDELE_CLASS_GROUP_COHOMOLOGY_1_TRIVIAL).                                 *)
(* ------------------------------------------------------------------------- *)

let IDELE_CLASS_GROUP_COHOMOLOGY_1_TRIVIAL = prove
 (`!k:A ring l:B ring h S.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ S subgroup_of galois_group(k,l) h
        ==> trivial_group(FST(group_cohomology
                               (subgroup_generated (galois_group(k,l) h) S)
                               (quotient_module
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l))
                                 (group_quotient_module_action
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l)
                                 (adele_transport (l,l))) 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module integer_ring (galois_group(k,l) (h:A->
       B)) (quotient_module
         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
         (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring)))
         (group_quotient_module_action
         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
         (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring))
         (adele_transport ((l:B ring),(l:B ring))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `galois_group(k,l) (h:A->
        B)`; `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
          (unit_group(adele_ring (l:B ring))) x n)`;
                   `adele_transport (l:B ring,l)`;
                   `principal_ideles (l:B ring)`]
                     GROUP_MODULE_QUOTIENT_MODULE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k,l) (h:A->
      B)`; `quotient_module
        (unit_group(adele_ring (l:B ring)),\n x. group_zpow
        (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring))`;
                 `group_quotient_module_action
                   (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring (l:B ring))) x n)
                   (principal_ideles (l:B ring))
                   (adele_transport ((l:B ring),(l:B ring)))`]
                   GROUP_COHOMOLOGY_1_TRIVIAL_SUBGROUPS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `S:(B->B)->bool`) THEN ASM_REWRITE_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`H:(B->B)->bool`; `K:(B->B)->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `H:(B->B)->bool`;
                 `K:(B->B)->
                     bool`; `1`] IDELE_CLASS_GROUP_COHOMOLOGY_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CHOOSE_THEN (MP_TAC o MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY o
    MATCH_MP MODULE_ISOMORPHISM_IMP_ISOMORPHIC_GROUP)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `(K:(B->B)->bool) subgroup_of galois_group(k,l) (h:A->B) /\ K SUBSET H`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `H:(B->B)->bool`]
    NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `K:(B->B)->bool`]
    NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `H:(B->B)->bool`;
                 `K:(B->B)->bool`] GALOIS_GROUP_QUOTIENT_FIXED_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `p:((B->B)->bool)->B->B` (ASSUME_TAC o CONJUNCT1)))) THEN
  MP_TAC(ISPECL [`subfield_generated (l:B ring) (fixed_field l (H:(B->B)->
      bool))`; `subfield_generated (l:B ring) (fixed_field l (K:(B->B)->
          bool))`; `I:B->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `extension_degree(subfield_generated (l:B ring) (fixed_field l (H:(B->B)->
       bool)),subfield_generated (l:B ring) (fixed_field l (K:(B->B)->
           bool))) (I:B->B) =
    CARD(group_carrier(quotient_group
      (subgroup_generated (galois_group(k,l) (h:A->B)) H) K))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->
       B`; `subfield_generated (l:B ring) (fixed_field l (H:(B->B)->
           bool))`; `subfield_generated (l:B ring) (fixed_field l (K:(B->B)->
               bool))`] GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `quotient_group (subgroup_generated (galois_group(k,l) (h:A->B)) H) K
      isomorphic_group galois_group(subfield_generated (l:B ring)
        (fixed_field l (H:(B->B)->bool)),subfield_generated (l:B ring)
        (fixed_field l (K:(B->B)->bool))) (I:B->B)`
    ASSUME_TAC THENL
     [REWRITE_TAC[isomorphic_group] THEN
      EXISTS_TAC `p:((B->B)->bool)->B->B` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier(galois_group(subfield_generated
      (l:B ring) (fixed_field l (H:(B->B)->bool)),subfield_generated (l:B ring)
      (fixed_field l (K:(B->B)->bool))) (I:B->B)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
    UNDISCH_TAC `FINITE(group_carrier(galois_group(subfield_generated (l:B ring)
      (fixed_field l (H:(B->B)->bool)),subfield_generated (l:B ring)
      (fixed_field l (K:(B->B)->bool))) (I:B->B)))` THEN
    MESON_TAC[CARD_EQ_CARD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (l:B ring) (fixed_field l (H:(B->B)->
      bool))`; `subfield_generated (l:B ring) (fixed_field l (K:(B->B)->
          bool))`; `I:B->B`]
    IDELE_CLASS_GROUP_COHOMOLOGY_PRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

(* ------------------------------------------------------------------------- *)
(* The cyclic case, for the whole group and for cyclic subgroups, and the    *)
(* norm index of a cyclic extension (IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC,    *)
(* IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC_SUBGROUP, IDELE_NORM_INDEX_CYCLIC).   *)
(* ------------------------------------------------------------------------- *)

let IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h)
        ==> trivial_group(FST(group_cohomology (galois_group(k,l) h)
                               (quotient_module
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l))
                                 (group_quotient_module_action
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l)
                                 (adele_transport (l,l))) 1)) /\
            group_carrier(FST(group_tate_cohomology_0 (galois_group(k,l) h)
                               (quotient_module
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l))
                                 (group_quotient_module_action
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l)
                                 (adele_transport (l,l))))) HAS_SIZE
            extension_degree(k,l) h /\
            group_carrier(FST(group_cohomology (galois_group(k,l) h)
                               (quotient_module
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l))
                                 (group_quotient_module_action
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l)
                                 (adele_transport (l,l))) 2)) HAS_SIZE
            extension_degree(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `trivial_group(FST(group_cohomology (galois_group(k,l) (h:A->B))
                       (quotient_module
                         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                         (unit_group(adele_ring (l:B ring))) x n)
                         (principal_ideles (l:B ring)))
                         (group_quotient_module_action
                         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                         (unit_group(adele_ring (l:B ring))) x n)
                         (principal_ideles (l:B ring))
                         (adele_transport ((l:B ring),(l:B ring)))) 1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `group_carrier(galois_group(k,l) (h:A->B))`]
      IDELE_CLASS_GROUP_COHOMOLOGY_1_TRIVIAL) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_GENERATED_GROUP_CARRIER];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC_SIZE THEN
  ASM_REWRITE_TAC[]);;

let IDELE_NORM_INDEX_CYCLIC = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h)
        ==> group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l)))))) HAS_SIZE
            extension_degree(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELE_CLASS_GROUP_COHOMOLOGY_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    IDELE_CLASS_TATE_COHOMOLOGY_0_NORM_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
  UNDISCH_TAC
   `group_carrier(FST(group_tate_cohomology_0 (galois_group(k,l) (h:A->B))
      (quotient_module (unit_group(adele_ring (l:B ring)),\n x. group_zpow
        (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring)))
        (group_quotient_module_action
        (unit_group(adele_ring (l:B ring)),\n x. group_zpow
        (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring))
        (adele_transport ((l:B ring),(l:B ring)))))) HAS_SIZE
        extension_degree(k,l) h` THEN
  REWRITE_TAC[HAS_SIZE] THEN SMT_TAC[CARD_EQ_CARD]);;

(* ------------------------------------------------------------------------- *)
(* The bound on H^2 under every subgroup of the Galois group                 *)
(* (IDELE_CLASS_GROUP_COHOMOLOGY_2_BOUND).                                   *)
(* ------------------------------------------------------------------------- *)

let IDELE_CLASS_GROUP_COHOMOLOGY_2_BOUND = prove
 (`!k:A ring l:B ring h S.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ S subgroup_of galois_group(k,l) h
        ==> FINITE(group_carrier(FST(group_cohomology
                               (subgroup_generated (galois_group(k,l) h) S)
                               (quotient_module
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l))
                                 (group_quotient_module_action
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l)
                                 (adele_transport (l,l))) 2))) /\
            CARD(group_carrier(FST(group_cohomology
                               (subgroup_generated (galois_group(k,l) h) S)
                               (quotient_module
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l))
                                 (group_quotient_module_action
                                 (unit_group(adele_ring l),\n x. group_zpow
                                 (unit_group(adele_ring l)) x n)
                                 (principal_ideles l)
                                 (adele_transport (l,l))) 2))) <= CARD S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module integer_ring (galois_group(k,l) (h:A->
       B)) (quotient_module
         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
         (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring)))
         (group_quotient_module_action
         (unit_group(adele_ring (l:B ring)),\n x. group_zpow
         (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring))
         (adele_transport ((l:B ring),(l:B ring))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `galois_group(k,l) (h:A->
        B)`; `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
          (unit_group(adele_ring (l:B ring))) x n)`;
                   `adele_transport (l:B ring,l)`;
                   `principal_ideles (l:B ring)`]
                     GROUP_MODULE_QUOTIENT_MODULE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k,l) (h:A->
      B)`; `quotient_module
        (unit_group(adele_ring (l:B ring)),\n x. group_zpow
        (unit_group(adele_ring (l:B ring))) x n) (principal_ideles (l:B ring))`;
                 `group_quotient_module_action
                   (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring (l:B ring))) x n)
                   (principal_ideles (l:B ring))
                   (adele_transport ((l:B ring),(l:B ring)))`]
                   GROUP_COHOMOLOGY_2_BOUND_SUBGROUPS) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `S:(B->B)->bool`) THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `U:(B->B)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC IDELE_CLASS_GROUP_COHOMOLOGY_1_TRIVIAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`H:(B->B)->bool`; `K:(B->B)->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `H:(B->B)->bool`;
                 `K:(B->B)->
                     bool`; `2`] IDELE_CLASS_GROUP_COHOMOLOGY_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CHOOSE_THEN (ASSUME_TAC o
    MATCH_MP MODULE_ISOMORPHISM_IMP_ISOMORPHIC_GROUP)) THEN
  SUBGOAL_THEN
   `(K:(B->B)->bool) subgroup_of galois_group(k,l) (h:A->B) /\ K SUBSET H`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `H:(B->B)->bool`]
    NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `K:(B->B)->bool`]
    NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `H:(B->B)->bool`;
                 `K:(B->B)->bool`] GALOIS_GROUP_QUOTIENT_FIXED_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `p:((B->B)->bool)->B->B` (ASSUME_TAC o CONJUNCT1)))) THEN
  MP_TAC(ISPECL [`subfield_generated (l:B ring) (fixed_field l (H:(B->B)->
      bool))`; `subfield_generated (l:B ring) (fixed_field l (K:(B->B)->
          bool))`; `I:B->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `extension_degree(subfield_generated (l:B ring) (fixed_field l (H:(B->B)->
       bool)),subfield_generated (l:B ring) (fixed_field l (K:(B->B)->
           bool))) (I:B->B) =
    CARD(group_carrier(quotient_group
      (subgroup_generated (galois_group(k,l) (h:A->B)) H) K))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->
       B`; `subfield_generated (l:B ring) (fixed_field l (H:(B->B)->
           bool))`; `subfield_generated (l:B ring) (fixed_field l (K:(B->B)->
               bool))`] GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `quotient_group (subgroup_generated (galois_group(k,l) (h:A->B)) H) K
      isomorphic_group galois_group(subfield_generated (l:B ring)
        (fixed_field l (H:(B->B)->bool)),subfield_generated (l:B ring)
        (fixed_field l (K:(B->B)->bool))) (I:B->B)`
    ASSUME_TAC THENL
     [REWRITE_TAC[isomorphic_group] THEN
      EXISTS_TAC `p:((B->B)->bool)->B->B` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier(galois_group(subfield_generated
      (l:B ring) (fixed_field l (H:(B->B)->bool)),subfield_generated (l:B ring)
      (fixed_field l (K:(B->B)->bool))) (I:B->B)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
    UNDISCH_TAC `FINITE(group_carrier(galois_group(subfield_generated (l:B ring)
      (fixed_field l (H:(B->B)->bool)),subfield_generated (l:B ring)
      (fixed_field l (K:(B->B)->bool))) (I:B->B)))` THEN
    MESON_TAC[CARD_EQ_CARD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (l:B ring) (fixed_field l (H:(B->B)->
      bool))`; `subfield_generated (l:B ring) (fixed_field l (K:(B->B)->
          bool))`; `I:B->B`]
    IDELE_CLASS_GROUP_COHOMOLOGY_PRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM((fun th ->
    MP_TAC(MATCH_MP ISOMORPHIC_GROUP_CARD_EQ th) THEN
    MP_TAC(MATCH_MP ISOMORPHIC_GROUP_FINITENESS th)) o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                         "isomorphic_group" with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CARD_EQ_CARD; LE_REFL]);;
