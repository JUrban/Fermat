(* ========================================================================= *)
(* Local fields: uniformizers and solvable Galois groups of finite           *)
(* extensions of Q_p. Let h make k a finite extension of Q_p, let j: k -> l  *)
(* be a field extension and g a nonarchimedean absolute value of l whose     *)
(* unit ball is the integral closure of Z_p in l                             *)
(* (PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE of FLT/localfield_absval.ml),   *)
(* and write |x| for g(j x). Some t in k has 0 < |t| < 1, and every nonzero  *)
(* y in k has |y| = |t|^i for an integer i                                   *)
(* (PADIC_FINITE_EXTENSION_UNIFORMIZER_ABSOLUTE_VALUE).                      *)
(* For l finite and normal over k, the Galois group of l over k is solvable  *)
(* (PADIC_FINITE_EXTENSION_GALOIS_GROUP_SOLVABLE, in a general form: l need  *)
(* not lie in an algebraic closure of k). Section 1 has the group theory     *)
(* input, that a finite p-group is solvable                                  *)
(* (FINITE_PGROUP_IMP_SOLVABLE_GROUP), and section 2 the two theorems.       *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "FLT/localfield_cyclo.ml";;
needs "ANT/ramification_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* Uniformizers and solvable Galois groups. The integral closure O_k of Z_p  *)
(* in k is a DVR with field of fractions k (PADIC_FINITE_EXTENSION_DVR of    *)
(* FLT/localfield_cyclo.ml, INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS of           *)
(* FLT/localfield_absval.ml), the absolute value g o j of k has unit ball    *)
(* O_k, and DVR_ABSOLUTE_VALUE_UNIFORMIZER_ZPOW of FLT/localfield_cyclo.ml   *)
(* applies to a generator t of the maximal ideal of O_k. For the Galois      *)
(* group G of l over k (normal, hence Galois in characteristic 0), the       *)
(* integral closure b of Z_p in l is a DVR, stable under G                   *)
(* (INTEGRAL_ELEMENT_AUTOMORPHISM of FLT/localfield_qbarp.ml); G permutes    *)
(* the maximal ideals of b (GALOIS_GROUP_ACTION_SUBRING of                   *)
(* ANT/decomposition.ml), so it fixes the only one, Q, and the decomposition *)
(* group D_Q is G. Then D_Q/I_Q is isomorphic to the Galois group of the     *)
(* finite residue field extension (DECOMPOSITION_GROUP_RESIDUE_EPIMORPHISM,  *)
(* FIRST_GROUP_ISOMORPHISM_THEOREM), which is cyclic                         *)
(* (CYCLIC_GALOIS_GROUP_FINITE_FIELD of Library/galois.ml); I_Q/G_1 is       *)
(* cyclic (INERTIA_GROUP_TAME_QUOTIENT of ANT/ramification_groups.ml) and    *)
(* G_1 is a p-group (INERTIA_GROUP_WILD_PGROUP), solvable by section 1;      *)
(* SOLVABLE_GROUP_NORMAL_EXTENSION, applied twice, gives the solvability of  *)
(* G.                                                                        *)
(* ------------------------------------------------------------------------- *)

let PADIC_FINITE_EXTENSION_GALOIS_GROUP_SOLVABLE = prove
 (`!p (k:B ring) (l:C ring) h j.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        finite_extension(k,l) j /\ normal_extension(k,l) j
        ==> solvable_group(galois_group(k,l) j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,k)
     (h:((num->int->bool)#(num->int->bool)->bool)->B) /\
    field_extension(k:B ring,l:C ring) j /\
    field_extension(padic_number_field p,l) ((j:B->C) o h) /\
    finite_extension(padic_number_field p,l) ((j:B->C) o h) /\
    field(l:C ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[finite_extension];
      ASM_MESON_TAC[finite_extension];
      ASM_SMT_TAC[finite_extension; FIELD_EXTENSION_TRANS];
      MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN EXISTS_TAC `k:B ring` THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[finite_extension; field_extension]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,padic_number_field p)
     (padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,k)
     ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
      padic_integer_inclusion p) /\
    ring_homomorphism(padic_integer_ring p,l)
     (((j:B->C) o h) o padic_integer_inclusion p) /\
    ring_homomorphism(k:B ring,l:C ring) j`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE) THEN
    TRY(EXISTS_TAC `padic_number_field p`) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(k:B ring,l:C ring) j` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[galois_extension] THEN
    MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP PADIC_NUMBER_FIELD_CHAR) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC
   `icl = {x | integral_element (padic_integer_ring p,l:C ring)
                (((j:B->C) o
                  (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
                 padic_integer_inclusion p) x}` THEN
  POP_ASSUM(LABEL_TAC "icldef") THEN
  SUBGOAL_THEN `(icl:C->bool) subring_of l` ASSUME_TAC THENL
   [USE_THEN "icldef" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `b = subring_generated (l:C ring) icl` THEN
  SUBGOAL_THEN
   `ring_carrier b = (icl:C->bool) /\
    subring_generated l (ring_carrier b) = (b:C ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (j:B->C))
        ==> IMAGE f (ring_carrier b) SUBSET ring_carrier (b:C ring)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:C->C` THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    USE_THEN "icldef" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `l:C ring`;
      `((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
       padic_integer_inclusion p`; `f:C->C`; `x:C`]
      INTEGRAL_ELEMENT_AUTOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
        REWRITE_TAC[o_THM] THEN
        MP_TAC(ISPECL [`padic_integer_ring p`; `k:B ring`;
                       `(h:((num->int->bool)#(num->int->bool)->bool)->B) o
                        padic_integer_inclusion p`; `a:num->int->bool`]
          RING_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_REWRITE_TAC[o_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
        ASM_SMT_TAC[integral_element]];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `l:C ring`;
                 `(j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)`]
    PADIC_FINITE_EXTENSION_DVR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?Q:C->bool. maximal_ideal b Q` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [DVR]) THEN
    REWRITE_TAC[local_ring; EXISTS_UNIQUE_DEF] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dedekind_domain(b:C ring) /\ prime_ideal b Q /\ ring_ideal b Q /\
    ~(Q = {ring_0 l}) /\ field_of_fractions (b,l) I /\
    FINITE(ring_carrier(quotient_ring b Q))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[DVR_IMP_DEDEKIND];
      ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL];
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
      DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [DVR]) THEN
      REWRITE_TAC[GSYM MAXIMAL_IDEAL_0] THEN
      SUBGOAL_THEN `ring_0 b = ring_0 (l:C ring)` SUBST1_TAC THENL
       [EXPAND_TAC "b" THEN REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
        ASM_SMT_TAC[]];
      MP_TAC(ISPECL
       [`padic_integer_ring p`; `l:C ring`;
        `(j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)`]
        INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS) THEN
      REWRITE_TAC[GSYM padic_number_field; GSYM padic_integer_inclusion] THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
      MP_TAC(ISPECL [`p:num`; `l:C ring`;
                     `(j:B->C) o
                      (h:((num->int->bool)#(num->int->bool)->bool)->B)`;
                     `Q:C->bool`] PADIC_FINITE_EXTENSION_RESIDUE_FIELD) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!Q':C->bool. maximal_ideal b Q' ==> Q' = Q`
  (LABEL_TAC "uniq") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [DVR]) THEN
    UNDISCH_TAC `maximal_ideal b (Q:C->bool)` THEN
    REWRITE_TAC[local_ring; EXISTS_UNIQUE_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `decomposition_group(k,l) (j:B->C) Q = galois_group(k,l) j`
  (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[decomposition_group] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM SUBGROUP_GENERATED_GROUP_CARRIER] THEN
    AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `f:C->C` THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    USE_THEN "uniq" MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `b:C ring`]
      GALOIS_GROUP_ACTION_SUBRING) THEN
    ASM_REWRITE_TAC[group_action] THEN
    DISCH_THEN(MP_TAC o SPECL [`f:C->C`; `Q:C->bool`] o
      CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REMOVE_THEN "uniq" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `group_carrier(inertia_group(k,l) (j:B->C) b Q) SUBSET
    {f | f IN group_carrier(galois_group(k,l) j) /\ IMAGE f Q = Q} /\
    group_carrier(inertia_group(k,l) (j:B->C) b (ideal_pow b Q 2)) SUBSET
    {f | f IN group_carrier(galois_group(k,l) j) /\ IMAGE f Q = Q /\
         !x. x IN ring_carrier b ==> ring_sub l (f x) x IN Q} /\
    group_carrier(inertia_group(k,l) (j:B->C) b (ideal_pow b Q 2)) SUBSET
    group_carrier(inertia_group(k,l) j b Q)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `b:C ring`; `Q:C->bool`]
      (CONJUNCT1 INERTIA_GROUP)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[CONJUNCT1 DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `b:C ring`;
                   `Q:C->bool`; `0`; `1`] INERTIA_GROUP_IDEAL_POW_MONO) THEN
    ASM_REWRITE_TAC[ARITH; LE_0; MATCH_MP IDEAL_POW_1
                      (ASSUME `ring_ideal b (Q:C->bool)`)] THEN
    DISCH_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subgroup_generated (decomposition_group(k,l) (j:B->C) Q)
      (group_carrier(inertia_group(k,l) j b Q)) =
    inertia_group(k,l) j b Q /\
    subgroup_generated (inertia_group(k,l) (j:B->C) b Q)
      (group_carrier(inertia_group(k,l) j b (ideal_pow b Q 2))) =
    inertia_group(k,l) j b (ideal_pow b Q 2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[decomposition_group] THEN
      MP_TAC(ISPECL
       [`galois_group(k,l) (j:B->C)`;
        `group_carrier(inertia_group(k,l) (j:B->C) b Q)`;
        `{f | f IN group_carrier(galois_group(k,l) (j:B->C)) /\
              IMAGE f Q = Q}`] SUBGROUP_GENERATED_IDEMPOT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `b:C ring`;
                     `Q:C->bool`] (CONJUNCT1 INERTIA_GROUP)) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[CONJUNCT1 DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[inertia_group];
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [inertia_group] THEN
      MP_TAC(ISPECL
       [`galois_group(k,l) (j:B->C)`;
        `group_carrier(inertia_group(k,l) (j:B->C) b (ideal_pow b Q 2))`;
        `{f | f IN group_carrier(galois_group(k,l) (j:B->C)) /\
              IMAGE f Q = Q /\
              !x. x IN ring_carrier b ==> ring_sub l (f x) x IN Q}`]
        SUBGROUP_GENERATED_IDEMPOT) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `b:C ring`;
                     `ideal_pow b (Q:C->bool) 2`]
        (CONJUNCT1 INERTIA_GROUP)) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[CONJUNCT1 DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[inertia_group]];
    ALL_TAC] THEN
  MATCH_MP_TAC SOLVABLE_GROUP_NORMAL_EXTENSION THEN
  EXISTS_TAC `group_carrier(inertia_group(k,l) (j:B->C) b Q)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INERTIA_GROUP_NORMAL_SUBGROUP THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `b:C ring`; `Q:C->bool`]
      DECOMPOSITION_GROUP_RESIDUE_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[CONJUNCT1 DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `b:C ring`; `Q:C->bool`]
      DECOMPOSITION_GROUP_RESIDUE_EPIMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `rmap = \f X. if X IN ring_carrier(quotient_ring b Q)
                   then IMAGE (f:C->C) X else X` THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`decomposition_group(k,l) (j:B->C) Q`;
                   `galois_group
                     (subring_generated (quotient_ring b Q)
                       (IMAGE (ring_coset b Q o (j:B->C))
                         {a | a IN ring_carrier k /\ j a IN ring_carrier b}),
                      quotient_ring b (Q:C->bool)) I`;
                   `rmap:(C->C)->(C->bool)->(C->bool)`]
      FIRST_GROUP_ISOMORPHISM_THEOREM) THEN
    ASM_REWRITE_TAC[group_image] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
      [group_epimorphism]) THEN
    REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_GROUP_ABELIANNESS) THEN
    MATCH_MP_TAC CYCLIC_IMP_ABELIAN_GROUP THEN
    MATCH_MP_TAC CYCLIC_GALOIS_GROUP_FINITE_FIELD THEN
    ASM_REWRITE_TAC[field_extension] THEN
    SUBGOAL_THEN `field(quotient_ring b (Q:C->bool))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_IMP_FIELD THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED;
                   FIELD_IMP_INTEGRAL_DOMAIN] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `ring_carrier(quotient_ring b (Q:C->bool))` THEN
      ASM_REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET];
      MP_TAC(ISPECL [`quotient_ring b (Q:C->bool)`;
                     `IMAGE (ring_coset b Q o (j:B->C))
                        {a | a IN ring_carrier k /\ j a IN ring_carrier b}`]
        RING_MONOMORPHISM_INCLUSION) THEN
      ASM_REWRITE_TAC[GSYM I_DEF]];
    MATCH_MP_TAC SOLVABLE_GROUP_NORMAL_EXTENSION THEN
    EXISTS_TAC
     `group_carrier(inertia_group(k,l) (j:B->C) b (ideal_pow b Q 2))` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_THEN
       `subgroup_generated (decomposition_group(k,l) (j:B->C) Q)
          (group_carrier(inertia_group(k,l) j b Q)) =
        inertia_group(k,l) j b Q` (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `b:C ring`;
                     `Q:C->bool`; `1`] INERTIA_GROUP_IDEAL_POW_NORMAL) THEN
      ASM_REWRITE_TAC[ARITH];
      MATCH_MP_TAC CYCLIC_IMP_ABELIAN_GROUP THEN
      MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `b:C ring`;
                     `Q:C->bool`] INERTIA_GROUP_TAME_QUOTIENT) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC FINITE_PGROUP_IMP_SOLVABLE_GROUP THEN
      EXISTS_TAC `ring_char(quotient_ring b (Q:C->bool))` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_QUOTIENT_RING];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `group_carrier(galois_group(k,l) (j:B->C))` THEN
        ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
        ASM SET_TAC[];
        MATCH_MP_TAC INERTIA_GROUP_WILD_PGROUP THEN ASM_REWRITE_TAC[]]]]);;
