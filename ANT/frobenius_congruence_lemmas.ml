(* ========================================================================= *)
(* Lemmas on the Frobenius elements of a Galois number field at the primes   *)
(* over a rational prime that the proofs of this repository use beside       *)
(* ANT/frobenius_congruence.ml.                                              *)
(* ========================================================================= *)

needs "ANT/frobenius_congruence.ml";;

let NUMBER_FIELD_FROBENIUS_CONJUGATE_PRIMES_Q = prove
 (`!(l:A ring) p Q Q'.
        number_field l /\ galois_extension(subfield_generated l {},l) I /\
        prime p /\
        unramified (integer_ring,ring_of_integers l) (ring_of_int l)
                   (ideal_generated integer_ring {&p}) /\
        prime_ideal (ring_of_integers l) Q /\ ring_of_num l p IN Q /\
        prime_ideal (ring_of_integers l) Q' /\ ring_of_num l p IN Q'
        ==> group_carrier
             (inertia_group(subfield_generated l {},l) I
                           (ring_of_integers l) Q) = {I} /\
            frobenius_element (subfield_generated l {},l) I
                              (ring_of_integers l) Q IN
            group_carrier(galois_group(subfield_generated l {},l) I) /\
            ?f. f IN group_carrier
                      (galois_group(subfield_generated l {},l) I) /\
                frobenius_element (subfield_generated l {},l) I
                                  (ring_of_integers l) Q' =
                group_conjugation (galois_group(subfield_generated l {},l) I)
                  f
                  (frobenius_element (subfield_generated l {},l) I
                                     (ring_of_integers l) Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`l:A ring`; `p:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  MP_TAC(ISPECL [`l:A ring`; `p:num`] SPLITTING_TYPES_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `q = ideal_generated (ring_of_integers(subfield_generated l {}))
                        {ring_of_num (l:A ring) p}` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = {ring_0(subfield_generated l {}:A ring)})`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (I:A->A) q SUBSET Q /\ IMAGE (I:A->A) q SUBSET Q'`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l {}:A ring`; `l:A ring`;
                 `q:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_GALOIS_SPLITTING_TYPES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ramification_index
     (ring_of_integers(subfield_generated l {}),ring_of_integers l)
     (I:A->A) Q = 1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED; weakly_unramified];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated l {}:A ring`; `l:A ring`;
                   `q:A->bool`; `Q:A->bool`]
      NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[DECOMPOSITION_GROUP] THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l {}:A ring`; `l:A ring`;
                 `q:A->bool`; `Q:A->bool`; `Q':A->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `f:A->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated l {}:A ring`; `l:A ring`;
    `group_carrier(galois_group(subfield_generated l {},l) (I:A->A))`;
    `q:A->bool`; `Q:A->bool`; `f:A->A`]
   NUMBER_FIELD_FROBENIUS_CONJUGATE_PRIME) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN SIMP_TAC[]);;

let NUMBER_FIELD_FROBENIUS_DIVISION_PRIMES_Q = prove
 (`!(l:A ring) p a.
        number_field l /\ galois_extension(subfield_generated l {},l) I /\
        prime p /\
        unramified (integer_ring,ring_of_integers l) (ring_of_int l)
                   (ideal_generated integer_ring {&p}) /\
        a IN group_carrier(galois_group(subfield_generated l {},l) I) /\
        (?Q u. prime_ideal (ring_of_integers l) Q /\ ring_of_num l p IN Q /\
               u IN group_carrier
                     (galois_group(subfield_generated l {},l) I) /\
               group_carrier
                (subgroup_generated
                  (galois_group(subfield_generated l {},l) I)
                  {frobenius_element (subfield_generated l {},l) I
                                     (ring_of_integers l) Q}) =
               IMAGE (group_conjugation
                       (galois_group(subfield_generated l {},l) I) u)
                (group_carrier
                  (subgroup_generated
                    (galois_group(subfield_generated l {},l) I) {a})))
        ==> !Q. prime_ideal (ring_of_integers l) Q /\ ring_of_num l p IN Q
                ==> group_carrier
                     (inertia_group(subfield_generated l {},l) I
                                   (ring_of_integers l) Q) = {I} /\
                    group_element_order
                     (galois_group(subfield_generated l {},l) I)
                     (frobenius_element (subfield_generated l {},l) I
                                        (ring_of_integers l) Q) =
                    group_element_order
                     (galois_group(subfield_generated l {},l) I) a /\
                    ?u. u IN group_carrier
                              (galois_group(subfield_generated l {},l) I) /\
                        group_carrier
                         (subgroup_generated
                           (galois_group(subfield_generated l {},l) I)
                           {frobenius_element (subfield_generated l {},l) I
                                              (ring_of_integers l) Q}) =
                        IMAGE (group_conjugation
                                (galois_group(subfield_generated l {},l) I) u)
                         (group_carrier
                           (subgroup_generated
                             (galois_group(subfield_generated l {},l) I)
                             {a}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `Q':A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `p:num`; `Q:A->bool`; `Q':A->bool`]
    NUMBER_FIELD_FROBENIUS_CONJUGATE_PRIMES_Q) THEN
  MP_TAC(ISPECL [`l:A ring`; `p:num`; `Q':A->bool`; `Q':A->bool`]
    NUMBER_FIELD_FROBENIUS_CONJUGATE_PRIMES_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(subfield_generated l {},l) (I:A->A)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_MESON_TAC[number_field];
    ALL_TAC] THEN
  ABBREV_TAC `G = galois_group(subfield_generated l {},l) (I:A->A)` THEN
  ABBREV_TAC
   `w = frobenius_element (subfield_generated l {},l) (I:A->A)
                          (ring_of_integers l) Q` THEN
  SUBGOAL_THEN
   `group_conjugation G f (w:A->A) IN group_carrier G /\
    group_conjugation G (group_mul G f u) (a:A->A) IN group_carrier G /\
    group_mul G f (u:A->A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G {group_conjugation G f (w:A->A)}) =
    group_carrier
     (subgroup_generated G {group_conjugation G (group_mul G f u) (a:A->A)})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_CONJUGATION_CONJUGATION] THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_SUBGROUP_GENERATED_SING; GROUP_CONJUGATION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:(A->A)group`; `group_conjugation G f (w:A->A)`]
      CARD_CYCLIC_SUBGROUP_ORDER) THEN
    MP_TAC(ISPECL
     [`G:(A->A)group`; `group_conjugation G (group_mul G f u) (a:A->A)`]
     CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_CONJUGATION] THEN
    SUBGOAL_THEN
     `FINITE(group_carrier
       (subgroup_generated G
         {group_conjugation G (group_mul G f u) (a:A->A)}))`
     (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(G:(A->A)group)` THEN
      ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      MESON_TAC[]];
    EXISTS_TAC `group_mul G f (u:A->A)` THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_SUBGROUP_GENERATED_SING]]);;
