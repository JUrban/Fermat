(* ========================================================================= *)
(* Divisor-symbol Artin reciprocity for abelian extensions of number fields. *)
(*                                                                           *)
(* A1 (NUMBER_FIELD_NORM_INDEX_ABELIAN), A2 (IDELIC_ARTIN_MAP_ABELIAN), A3   *)
(* (IDELIC_ARTIN_RECIPROCITY_ABELIAN) and A4                                 *)
(* (IDELIC_ARTIN_MAP_ABELIAN_FROBENIUS) pass from cyclic to abelian Galois   *)
(* groups through the cyclic quotients of a finite abelian group             *)
(* (FINITE_ABELIAN_GROUP_CYCLIC_QUOTIENT_EXISTS and _INTERS) and the fixed   *)
(* fields of their kernels (GALOIS_EXTENSION_ABELIAN_FIXED_FIELD,            *)
(* FIXED_FIELD_INTER_COMPOSITUM). A5 (DIVISOR_SYMBOL_ARTIN_RECIPROCITY)      *)
(* gives the divisor-symbol form of reciprocity for a modulus, from A3, A4   *)
(* and ideles adjusted at 1 (IDELE_ADJUSTER_ONE_FINITE_ADELE_VALUATION); A6  *)
(* (DIVISOR_SYMBOL_ARTIN_RECIPROCITY_24) is the form with 24 that the proof  *)
(* uses.                                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 10 theorems of this file are kept.   *)

needs "FLT/heckechar.ml";;
needs "FLT/idelic_compositum.ml";;
needs "FLT/artin_symbol.ml";;
needs "FLT/second_inequality.ml";;
needs "ANT/decomposition_field.ml";;

(* ------------------------------------------------------------------------- *)
(* Section 1. Fixed fields in abelian Galois extensions.                     *)
(* ------------------------------------------------------------------------- *)

let FIXED_FIELD_INTER_COMPOSITUM = prove
 (`!k:A ring l:B ring h H1 H2.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\
    H1 subgroup_of galois_group(k,l) h /\ H2 subgroup_of galois_group(k,l) h
    ==> subfield_generated
         (subfield_generated l (fixed_field l (H1 INTER H2)))
         (fixed_field l H1 UNION fixed_field l H2) =
        subfield_generated l (fixed_field l (H1 INTER H2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `finite_extension(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
     `!k:A ring l:B ring h.
        field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> finite_extension(k,l) h`) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `H1:(B->B)->bool`;
                 `H2:(B->B)->bool`] FIXED_FIELD_INTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED;
              SUBFIELD_GENERATED_IDEMPOT]);;

let GALOIS_EXTENSION_ABELIAN_FIXED_FIELD = prove
 (`!k:A ring l:B ring h H.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
    H subgroup_of galois_group(k,l) h
    ==> number_field(subfield_generated l (fixed_field l H)) /\
        ring_homomorphism(k,subfield_generated l (fixed_field l H)) h /\
        ring_homomorphism(subfield_generated l (fixed_field l H),l) I /\
        galois_extension(k,subfield_generated l (fixed_field l H)) h /\
        abelian_group
         (galois_group(k,subfield_generated l (fixed_field l H)) h) /\
        galois_extension(subfield_generated l (fixed_field l H),l) I /\
        galois_group(subfield_generated l (fixed_field l H),l) I =
        subgroup_generated (galois_group(k,l) h) H /\
        extension_degree(k,subfield_generated l (fixed_field l H)) h *
        CARD H =
        CARD(group_carrier(galois_group(k,l) h)) /\
        group_epimorphism
         (galois_group(k,l) h,
          galois_group(k,subfield_generated l (fixed_field l H)) h)
         (\s x. if x IN fixed_field l H then s x else x) /\
        {s | s IN group_carrier(galois_group(k,l) h) /\
             (\x. if x IN fixed_field l H then s x else x) = I} = H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\
                finite_extension(k,l) (h:A->B) /\ normal_extension(k,l) h`
  STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN CONJ_TAC THENL
    [MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
      `!k:A ring l:B ring h.
         field k /\ number_field l /\ ring_homomorphism(k,l) h
         ==> finite_extension(k,l) h`) THEN
     ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
     ASM_MESON_TAC[galois_extension]];
   ALL_TAC] THEN
  SUBGOAL_THEN `fixed_field l (H:(B->B)->bool) subfield_of l /\
                IMAGE (h:A->B) (ring_carrier k) SUBSET fixed_field l H /\
                group_carrier(galois_group
                  (subfield_generated l (fixed_field l H),l) I) = H`
  STRIP_ASSUME_TAC THENL
  [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
     FUNDAMENTAL_THEOREM_OF_GALOIS_THEORY) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
   ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(H:(B->B)->bool) normal_subgroup_of
                galois_group(k:A ring,l:B ring) h` ASSUME_TAC THENL
  [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `normal_extension(k:A ring,
                  subfield_generated l (fixed_field l (H:(B->B)->bool)))
                 (h:A->B) /\
                extension_degree(k,subfield_generated l (fixed_field l H)) h *
                CARD H = CARD(group_carrier(galois_group(k,l) h))`
  STRIP_ASSUME_TAC THENL
  [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
     FUNDAMENTAL_THEOREM_OF_GALOIS_THEORY) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(fun th ->
     MP_TAC(SPEC `fixed_field (l:B ring) (H:(B->B)->bool)`
       (el 4 (CONJUNCTS th))) THEN
     MP_TAC(SPEC `fixed_field (l:B ring) (H:(B->B)->bool)`
       (el 5 (CONJUNCTS th)))) THEN
   ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(k:A ring,
                  subfield_generated l (fixed_field l (H:(B->B)->bool)))
                 (h:A->B)` ASSUME_TAC THENL
  [MATCH_MP_TAC NUMBER_FIELD_GALOIS_INTERMEDIATE THEN ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `H:(B->B)->bool`]
    NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `fixed_field (l:B ring) (H:(B->B)->bool)`]
    GALOIS_GROUP_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_id(galois_group(k:A ring,
                  subfield_generated l (fixed_field l (H:(B->B)->bool)))
                 (h:A->B)) = I` ASSUME_TAC THENL
  [REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,
                  subfield_generated l (fixed_field l (H:(B->B)->bool)))
                 (h:A->B)` ASSUME_TAC THENL
  [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ;
                CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(galois_group(k:A ring,
                  subfield_generated l (fixed_field l (H:(B->B)->bool)))
                 (h:A->B))` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`;
     `galois_group(k:A ring,
        subfield_generated l (fixed_field l (H:(B->B)->bool))) (h:A->B)`;
     `\(f:B->B) (x:B). if x IN fixed_field l (H:(B->B)->bool)
                       then f x else x`] ABELIAN_GROUP_EPIMORPHIC_IMAGE) THEN
   ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(rator(rator(lhand(concl th))))) = "group_kernel"
    with Failure _ -> false)) THEN
  ASM_SIMP_TAC[group_kernel]);;

(* ------------------------------------------------------------------------- *)
(* Section 2. The idelic Artin map of an abelian extension (A1-A4).          *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_NORM_INDEX_ABELIAN =
  let l2 = prove
   (`!k:A ring l:B ring h.
       number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
       galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h)
       ==> FINITE(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l))))))) /\
           CARD(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l))))))) =
           CARD(group_carrier(galois_group(k,l) h))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      IDELIC_ARTIN_MAP_CYCLIC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)))) THEN
    REWRITE_TAC[GSYM group_kernel] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIRST_GROUP_EPIMORPHISM_THEOREM) THEN
    SUBGOAL_THEN `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
       `!k:A ring l:B ring h.
          field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> finite_extension(k,l) h`) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP ISOMORPHIC_GROUP_CARD_EQ th) THEN
                          MP_TAC(MATCH_MP ISOMORPHIC_GROUP_FINITENESS th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[GSYM CARD_EQ_CARD]) in
  let a1g = prove
   (`!G:A group.
       ~cyclic_group G ==> ?x. x IN group_carrier G /\ ~(x = group_id G)`,
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `(a:A) IN s /\ ~(s = {a}) ==> ?x. x IN s /\ ~(x = a)`) THEN
    REWRITE_TAC[GROUP_ID] THEN
    ASM_MESON_TAC[TRIVIAL_IMP_CYCLIC_GROUP; trivial_group]) in
  let a1n = prove
   (`!d c n. (d:num) * c = n /\ 1 < c /\ ~(n = 0) ==> d < n`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MATCH_MP_TAC(ARITH_RULE `(d:num) * 1 < d * c ==> d < d * c`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    ASM_REWRITE_TAC[LT_MULT_LCANCEL]) in
  prove
   (`!k:A ring l:B ring h.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
    ==> FINITE(group_carrier(quotient_group (unit_group(adele_ring k))
          (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
            (IMAGE (idelic_norm (k,l) h)
                   (group_carrier(unit_group(adele_ring l))))))) /\
        CARD(group_carrier(quotient_group (unit_group(adele_ring k))
          (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
            (IMAGE (idelic_norm (k,l) h)
                   (group_carrier(unit_group(adele_ring l))))))) divides
        CARD(group_carrier(galois_group(k,l) h))`,
    SUBGOAL_THEN
    `!n k:A ring l:B ring h.
       CARD(group_carrier(galois_group(k,l) h)) = n /\
       number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
       galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
       ==> FINITE(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l))))))) /\
           CARD(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l))))))) divides n`
    (fun th -> REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC th THEN
               ASM_REWRITE_TAC[]) THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(LABEL_TAC "ih") THEN
    MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `cyclic_group(galois_group(k:A ring,l:B ring) h)` THENL
    [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] l2) THEN
     ASM_REWRITE_TAC[] THEN SIMP_TAC[DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h))`
    ASSUME_TAC THENL
    [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
     MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
      `!k:A ring l:B ring h.
         field k /\ number_field l /\ ring_homomorphism(k,l) h
         ==> finite_extension(k,l) h`) THEN
     ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPEC `galois_group(k:A ring,l:B ring) h` a1g) THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:B->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~((n:num) = 0)` ASSUME_TAC THENL
    [UNDISCH_TAC
      `CARD(group_carrier(galois_group(k:A ring,l:B ring) h)) = n` THEN
     DISCH_THEN(SUBST1_TAC o SYM) THEN
     ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
     EXISTS_TAC `sg:B->B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `hsub = group_carrier(subgroup_generated
    (galois_group(k:A ring,l:B ring) h) {sg:B->B})` THEN
    SUBGOAL_THEN
    `(hsub:(B->B)->bool) subgroup_of galois_group(k:A ring,l:B ring) h`
    ASSUME_TAC THENL
    [EXPAND_TAC "hsub" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
     ALL_TAC] THEN
    SUBGOAL_THEN `(I:B->B) IN hsub /\ (sg:B->B) IN hsub` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
      [UNDISCH_TAC `(hsub:(B->B)->bool) subgroup_of
                    galois_group(k:A ring,l:B ring) h` THEN
       SIMP_TAC[subgroup_of; CONJUNCT1(CONJUNCT2 GALOIS_GROUP)];
       EXPAND_TAC "hsub" THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
       ASM_REWRITE_TAC[SING_SUBSET; IN_SING]];
     ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(hsub:(B->B)->bool) /\ 1 < CARD hsub`
    STRIP_ASSUME_TAC THENL
    [SUBGOAL_THEN `FINITE(hsub:(B->B)->bool)` ASSUME_TAC THENL
      [MATCH_MP_TAC FINITE_SUBSET THEN
       EXISTS_TAC `group_carrier(galois_group(k:A ring,l:B ring) h)` THEN
       ASM_REWRITE_TAC[] THEN
       UNDISCH_TAC `(hsub:(B->B)->bool) subgroup_of
                    galois_group(k:A ring,l:B ring) h` THEN
       SIMP_TAC[subgroup_of];
       ALL_TAC] THEN
     ASM_REWRITE_TAC[] THEN
     MP_TAC(ISPECL [`{sg:B->B, I}`; `hsub:(B->B)->bool`] CARD_SUBSET) THEN
     ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
     ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                  NOT_IN_EMPTY] THEN
     ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
    `cyclic_group(subgroup_generated (galois_group(k:A ring,l:B ring) h)
                    (hsub:(B->B)->bool)) /\
     group_carrier(subgroup_generated (galois_group(k,l) h) hsub) = hsub`
    STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
     EXPAND_TAC "hsub" THEN
     REWRITE_TAC[SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED;
                 CYCLIC_GROUP_GENERATED];
     ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `hsub:(B->B)->bool`]
      GALOIS_EXTENSION_ABELIAN_FIXED_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC
    `mf = subfield_generated l (fixed_field l (hsub:(B->B)->bool))` THEN
    SUBGOAL_THEN `finite_extension(k:A ring,mf:B ring) h` ASSUME_TAC THENL
    [MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
      `!k:A ring l:B ring h.
         field k /\ number_field l /\ ring_homomorphism(k,l) h
         ==> finite_extension(k,l) h`) THEN
     ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `CARD(group_carrier(galois_group(k:A ring,mf:B ring) h)) =
                 extension_degree(k,mf) h` ASSUME_TAC THENL
    [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `mf:B ring`]
       GALOIS_EXTENSION_EQ_CARD) THEN
     ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `extension_degree(k:A ring,mf:B ring) h < n` ASSUME_TAC THENL
    [MATCH_MP_TAC a1n THEN
     EXISTS_TAC `CARD(hsub:(B->B)->bool)` THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    MP_TAC(ISPECL [`mf:B ring`; `l:B ring`; `I:B->B`] l2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC
      `CARD(group_carrier(galois_group(k:A ring,mf:B ring) h))`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`k:A ring`; `mf:B ring`; `h:A->B`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `mf:B ring`; `l:B ring`; `h:A->B`; `I:B->B`]
      NUMBER_FIELD_NORM_INDEX_TOWER) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `extension_degree(k:A ring,mf:B ring) h * CARD(hsub:(B->B)->bool) = n` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o
      check (can (term_match [] `(a:num) divides b`) o concl))) THEN
    MESON_TAC[DIVIDES_TRANS; DIVIDES_MUL_R]);;

let FIXED_FIELD_GALOIS_GROUP_SUBFIELD = prove
 (`!k:A ring l:B ring h H.
     number_field l /\ H SUBSET group_carrier(galois_group(k,l) h)
     ==> fixed_field l H subfield_of l /\
         ring_carrier(subfield_generated l (fixed_field l H)) =
         fixed_field l H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `fixed_field l (H:(B->B)->bool) subfield_of l` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; SUBSET; ring_endomorphism];
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]]);;

let IDELIC_ARTIN_MAP_ABELIAN =
  let a2c = prove
   (`!k:A ring m:B ring h.
       number_field k /\ number_field m /\ ring_homomorphism(k,m) h /\
       galois_extension(k,m) h /\ cyclic_group(galois_group(k,m) h)
       ==> ?art. group_homomorphism(unit_group(adele_ring k),
                                    galois_group(k,m) h) art /\
                 (!x. x IN principal_ideles k
                      ==> art x = group_id(galois_group(k,m) h)) /\
                 ?S m0. FINITE S /\
                        (!P. P IN S
                             ==> prime_ideal (ring_of_integers k) P /\
                                 ~(P = {ring_0 k})) /\
                        (!P Q. prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k}) /\ ~(P IN S) /\
                               prime_ideal (ring_of_integers m) Q /\
                               IMAGE h P SUBSET Q
                               ==> group_carrier(inertia_group(k,m) h
                                     (ring_of_integers m) Q) = {I}) /\
                        ring_ideal (ring_of_integers k) m0 /\
                        ~(m0 = {ring_0 k}) /\
                        (!P. prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k}) /\ m0 SUBSET P
                             ==> P IN S) /\
                        !x. idele_adjuster k m0 x (ring_1 k)
                            ==> art x = idele_frobenius_outside (k,m) h S x`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`]
      IDELIC_ARTIN_MAP_CYCLIC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `art:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    EXISTS_TAC `art:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_epimorphism]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IDELIC_ARTIN_MAP_KILLS_PRINCIPAL THEN ASM_REWRITE_TAC[]) in
  let a2q = prove
   (`!k:A ring l:B ring h N.
       number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
       galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
       N subgroup_of galois_group(k,l) h /\
       cyclic_group(quotient_group (galois_group(k,l) h) N)
       ==> !m. m = subfield_generated l (fixed_field l N)
               ==> ?art. group_homomorphism(unit_group(adele_ring k),
                                    galois_group(k,m) h) art /\
                 (!x. x IN principal_ideles k
                      ==> art x = group_id(galois_group(k,m) h)) /\
                 ?S m0. FINITE S /\
                        (!P. P IN S
                             ==> prime_ideal (ring_of_integers k) P /\
                                 ~(P = {ring_0 k})) /\
                        (!P Q. prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k}) /\ ~(P IN S) /\
                               prime_ideal (ring_of_integers m) Q /\
                               IMAGE h P SUBSET Q
                               ==> group_carrier(inertia_group(k,m) h
                                     (ring_of_integers m) Q) = {I}) /\
                        ring_ideal (ring_of_integers k) m0 /\
                        ~(m0 = {ring_0 k}) /\
                        (!P. prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k}) /\ m0 SUBSET P
                             ==> P IN S) /\
                        !x. idele_adjuster k m0 x (ring_1 k)
                            ==> art x = idele_frobenius_outside (k,m) h S x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:B ring` THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC a2c THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `N:(B->B)->bool`]
      GALOIS_EXTENSION_ABELIAN_FIXED_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FIRST_GROUP_EPIMORPHISM_THEOREM) THEN
    REWRITE_TAC[group_kernel; CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CYCLICITY) THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
        ==> ?art. group_homomorphism(unit_group(adele_ring k),
                                 galois_group(k,l) h) art /\
                  (!x. x IN principal_ideles k
                       ==> art x = group_id(galois_group(k,l) h)) /\
                  ?S m0. FINITE S /\
                         (!P. P IN S
                              ==> prime_ideal (ring_of_integers k) P /\
                                  ~(P = {ring_0 k})) /\
                         (!P Q. prime_ideal (ring_of_integers k) P /\
                                ~(P = {ring_0 k}) /\ ~(P IN S) /\
                                prime_ideal (ring_of_integers l) Q /\
                                IMAGE h P SUBSET Q
                                ==> group_carrier(inertia_group(k,l) h
                                      (ring_of_integers l) Q) = {I}) /\
                         ring_ideal (ring_of_integers k) m0 /\
                         ~(m0 = {ring_0 k}) /\
                         (!P. prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}) /\ m0 SUBSET P
                              ==> P IN S) /\
                         !x. idele_adjuster k m0 x (ring_1 k)
                             ==> art x = idele_frobenius_outside (k,l) h S x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
       `!k:A ring l:B ring h.
          field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> finite_extension(k,l) h`) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    ABBREV_TAC
    `fam = {N | N subgroup_of galois_group(k:A ring,l:B ring) h /\
                {I:B->B} SUBSET N /\
                cyclic_group(quotient_group (galois_group(k,l) h) N)}` THEN
    SUBGOAL_THEN
    `!fs. FINITE fs
          ==> fs SUBSET fam
              ==> !m. m = subfield_generated l (fixed_field l
                      (group_carrier(galois_group(k:A ring,l:B ring) h) INTER
                       INTERS fs))
                      ==> ?art. group_homomorphism(unit_group(adele_ring k),
                                    galois_group(k,m) h) art /\
                 (!x. x IN principal_ideles k
                      ==> art x = group_id(galois_group(k,m) h)) /\
                 ?S m0. FINITE S /\
                        (!P. P IN S
                             ==> prime_ideal (ring_of_integers k) P /\
                                 ~(P = {ring_0 k})) /\
                        (!P Q. prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k}) /\ ~(P IN S) /\
                               prime_ideal (ring_of_integers m) Q /\
                               IMAGE h P SUBSET Q
                               ==> group_carrier(inertia_group(k,m) h
                                     (ring_of_integers m) Q) = {I}) /\
                        ring_ideal (ring_of_integers k) m0 /\
                        ~(m0 = {ring_0 k}) /\
                        (!P. prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k}) /\ m0 SUBSET P
                             ==> P IN S) /\
                        !x. idele_adjuster k m0 x (ring_1 k)
                            ==> art x = idele_frobenius_outside (k,m) h S x`
    MP_TAC THENL
    [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[EMPTY_SUBSET; INTERS_0; INTER_UNIV] THEN
      MATCH_MP_TAC a2q THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
      MATCH_MP_TAC TRIVIAL_IMP_CYCLIC_GROUP THEN
      REWRITE_TAC[TRIVIAL_QUOTIENT_GROUP_SELF];
      ALL_TAC] THEN
     MAP_EVERY X_GEN_TAC [`n0:(B->B)->bool`; `fs:((B->B)->bool)->bool`] THEN
     REWRITE_TAC[INSERT_SUBSET] THEN
     DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
     STRIP_TAC THEN REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN(LABEL_TAC "ih2") THEN
     X_GEN_TAC `m:B ring` THEN DISCH_THEN SUBST1_TAC THEN
     UNDISCH_TAC `(n0:(B->B)->bool) IN fam` THEN EXPAND_TAC "fam" THEN
     REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
     REWRITE_TAC[INTERS_INSERT] THEN
     ONCE_REWRITE_TAC[SET_RULE
      `(a:(B->B)->bool) INTER (b INTER c) = b INTER (a INTER c)`] THEN
     ABBREV_TAC `h2 = group_carrier(galois_group(k:A ring,l:B ring) h) INTER
                      INTERS(fs:((B->B)->bool)->bool)` THEN
     SUBGOAL_THEN
     `(h2:(B->B)->bool) subgroup_of galois_group(k:A ring,l:B ring) h`
     ASSUME_TAC THENL
     [EXPAND_TAC "h2" THEN REWRITE_TAC[GSYM INTERS_INSERT] THEN
      MATCH_MP_TAC SUBGROUP_OF_INTERS THEN
      REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; CARRIER_SUBGROUP_OF] THEN
      X_GEN_TAC `n1:(B->B)->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(n1:(B->B)->bool) IN fam` MP_TAC THENL
       [UNDISCH_TAC `(fs:((B->B)->bool)->bool) SUBSET fam` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        EXPAND_TAC "fam" THEN SIMP_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
     SUBGOAL_THEN `(n0 INTER h2:(B->B)->bool) subgroup_of
                   galois_group(k:A ring,l:B ring) h`
      ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_INTER]; ALL_TAC] THEN
     MAP_EVERY (fun t ->
       MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; t]
         GALOIS_EXTENSION_ABELIAN_FIXED_FIELD) THEN
       ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
       MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; t]
         FIXED_FIELD_GALOIS_GROUP_SUBFIELD) THEN
       ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN STRIP_TAC)
      [`n0:(B->B)->bool`; `h2:(B->B)->bool`; `n0 INTER h2:(B->B)->bool`] THEN
     MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n0:(B->B)->bool`]
       a2q) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(MP_TAC o SPEC
       `subfield_generated l (fixed_field l (n0:(B->B)->bool))`) THEN
     REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `art1:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))
         THEN
     REMOVE_THEN "ih2" (MP_TAC o SPEC
       `subfield_generated l (fixed_field l (h2:(B->B)->bool))`) THEN
     REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `art2:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))
         THEN
     SUBGOAL_THEN
     `ring_homomorphism(subfield_generated l (fixed_field l (n0:(B->B)->bool)),
                        subfield_generated l (fixed_field l (n0 INTER h2))) I /\
      ring_homomorphism(subfield_generated l (fixed_field l (h2:(B->B)->bool)),
                        subfield_generated l (fixed_field l (n0 INTER h2))) I`
     STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ; IMAGE_I]
       THEN
      CONJ_TAC THEN MATCH_MP_TAC FIXED_FIELD_ANTIMONO THEN SET_TAC[];
      ALL_TAC] THEN
     MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n0:(B->B)->bool`;
                    `h2:(B->B)->bool`] FIXED_FIELD_INTER_COMPOSITUM) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     MP_TAC(ISPECL
      [`k:A ring`; `subfield_generated l (fixed_field l (n0:(B->B)->bool))`;
       `subfield_generated l (fixed_field l (h2:(B->B)->bool))`;
       `subfield_generated l (fixed_field l (n0 INTER h2:(B->B)->bool))`;
       `h:A->B`; `h:A->B`; `I:B->B`; `I:B->B`;
       `art1:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`;
       `art2:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`]
       IDELIC_ARTIN_MAP_COMPOSITUM) THEN
     ASM_REWRITE_TAC[I_O_ID; IMAGE_I; I_THM] THEN
     DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN MATCH_MP_TAC MONO_EXISTS THEN
     GEN_TAC THEN
     (MATCH_ACCEPT_TAC(TAUT `p /\ q /\ r /\ s /\ t ==> p /\ q /\ r`) ORELSE
      SIMP_TAC[]);
     DISCH_THEN(MP_TAC o SPEC `fam:((B->B)->bool)->bool`) THEN ANTS_TAC THENL
      [MATCH_MP_TAC FINITE_SUBSET THEN
       EXISTS_TAC `{s:(B->B)->bool |
          s SUBSET group_carrier(galois_group(k:A ring,l:B ring) h)}` THEN
       ASM_SIMP_TAC[FINITE_POWERSET] THEN EXPAND_TAC "fam" THEN
       REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[subgroup_of; SUBSET];
       ALL_TAC] THEN
     REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(MP_TAC o SPEC `l:B ring`) THEN
     ANTS_TAC THENL
      [MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`; `{I:B->B}`]
         FINITE_ABELIAN_GROUP_CYCLIC_QUOTIENT_INTERS) THEN
       ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
        [MP_TAC(ISPEC `galois_group(k:A ring,l:B ring) h` TRIVIAL_SUBGROUP_OF)
          THEN
         REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)]; ALL_TAC] THEN
       DISCH_THEN SUBST1_TAC THEN
       SUBGOAL_THEN `fixed_field l {I:B->B} = ring_carrier l` SUBST1_TAC THENL
        [REWRITE_TAC[fixed_field; IN_SING; FORALL_UNWIND_THM2; I_THM] THEN
         SET_TAC[];
         REWRITE_TAC[SUBFIELD_GENERATED_RING_CARRIER]];
       DISCH_THEN ACCEPT_TAC]]);;

let IDELIC_ARTIN_RECIPROCITY_ABELIAN =
  let a3o = prove
   (`!k:A ring l:B ring h
     (art:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B).
       number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
       galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
       group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h) art /\
       (!x. x IN principal_ideles k
            ==> art x = group_id(galois_group(k,l) h)) /\
       (?S m0. FINITE S /\
               (!P. P IN S
                    ==> prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k})) /\
               (!P Q. prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\ ~(P IN S) /\
                      prime_ideal (ring_of_integers l) Q /\
                      IMAGE h P SUBSET Q
                      ==> group_carrier(inertia_group(k,l) h
                            (ring_of_integers l) Q) = {I}) /\
               ring_ideal (ring_of_integers k) m0 /\
               ~(m0 = {ring_0 k}) /\
               (!P. prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0 k}) /\ m0 SUBSET P
                    ==> P IN S) /\
               !x. idele_adjuster k m0 x (ring_1 k)
                   ==> art x = idele_frobenius_outside (k,l) h S x)
       ==> IMAGE art (group_carrier(unit_group(adele_ring k))) =
           group_carrier(galois_group(k,l) h)`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
       `!k:A ring l:B ring h.
          field k /\ number_field l /\ ring_homomorphism(k,l) h
          ==> finite_extension(k,l) h`) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`group_carrier(unit_group(adele_ring(k:A ring)))`;
                   `unit_group(adele_ring(k:A ring))`;
                   `galois_group(k:A ring,l:B ring) h`;
                   `art:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`]
      (GEN_ALL SUBGROUP_OF_HOMOMORPHIC_IMAGE)) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN DISCH_TAC THEN
    ASM_CASES_TAC
     `IMAGE (art:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
       (group_carrier(unit_group(adele_ring k))) =
      group_carrier(galois_group(k:A ring,l:B ring) h)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`;
     `IMAGE (art:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
       (group_carrier(unit_group(adele_ring k)))`]
         FINITE_ABELIAN_GROUP_CYCLIC_QUOTIENT_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:(B->B)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `N:(B->B)->bool`]
      GALOIS_EXTENSION_ABELIAN_FIXED_FIELD) THEN
    ASM_REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `N:(B->B)->bool`]
      FIXED_FIELD_GALOIS_GROUP_SUBFIELD) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN STRIP_TAC THEN
    SUBGOAL_THEN `cyclic_group(galois_group(k:A ring,
       subfield_generated l (fixed_field l (N:(B->B)->bool))) h)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`;
       `galois_group(k:A ring,
          subfield_generated l (fixed_field l (N:(B->B)->bool))) h`;
       `(\s:B->B x:B. if x IN fixed_field l (N:(B->B)->bool) then s x
                      else x)`] FIRST_GROUP_EPIMORPHISM_THEOREM) THEN
      REWRITE_TAC[group_kernel; CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
      BETA_TAC THEN ASM_REWRITE_TAC[group_epimorphism] THEN
      DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CYCLICITY) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
       `subfield_generated l (fixed_field l (N:(B->B)->bool))`; `h:A->B`]
      IDELIC_ARTIN_MAP_CYCLIC) THEN
    ASM_REWRITE_TAC[group_epimorphism] THEN
    DISCH_THEN(X_CHOOSE_THEN `artc:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`k:A ring`;
       `subfield_generated l (fixed_field l (N:(B->B)->bool))`; `h:A->B`;
       `artc:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`]
      IDELIC_ARTIN_MAP_KILLS_PRINCIPAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
    `!s y. s IN group_carrier(galois_group(k:A ring,l:B ring) h) /\
           y IN ring_carrier(subfield_generated l
                  (fixed_field l (N:(B->B)->bool)))
           ==> s(I y) =
               I((\s:B->B x:B. if x IN fixed_field l N then s x else x) s y)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[I_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
       `subfield_generated l (fixed_field l (N:(B->B)->bool))`;
       `h:A->B`; `h:A->B`; `I:B->B`;
       `art:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`;
       `(\s:B->B x:B. if x IN fixed_field l (N:(B->B)->bool) then s x
                      else x)`] IDELIC_ARTIN_MAP_RESTRICT) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`;
       `subfield_generated l (fixed_field l (N:(B->B)->bool))`; `h:A->B`;
       `(\s:B->B x:B. if x IN fixed_field l (N:(B->B)->bool) then s x
                      else x) o
        (art:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)`;
       `artc:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`]
      IDELIC_ARTIN_MAP_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "uq") THEN
    SUBGOAL_THEN
    `!x. x IN group_carrier(unit_group(adele_ring(k:A ring)))
         ==> (artc:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) x = I`
    (LABEL_TAC "triv") THENL
    [X_GEN_TAC `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
     USE_THEN "uq" (MP_TAC o SPEC `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[o_THM] THEN BETA_TAC THEN
     SUBGOAL_THEN `(art:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) x IN N`
     MP_TAC THENL
      [UNDISCH_TAC `IMAGE (art:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
      (group_carrier(unit_group(adele_ring k))) SUBSET N` THEN
       REWRITE_TAC[SUBSET; IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
       EXISTS_TAC `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     FIRST_ASSUM(fun th ->
       if is_var(rhs(concl th)) && fst(dest_var(rhs(concl th))) = "N"
       then GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]
       else NO_TAC) THEN
     REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN `group_carrier(galois_group(k:A ring,l:B ring) h) SUBSET N`
    ASSUME_TAC THENL
    [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
     FIRST_ASSUM(fun th ->
       if is_var(rhs(concl th)) && fst(dest_var(rhs(concl th))) = "N"
       then GEN_REWRITE_TAC RAND_CONV [GSYM th]
       else NO_TAC) THEN
     REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN `(\x:B. if x IN fixed_field l (N:(B->B)->bool) then g x
                          else x) IN
       IMAGE (artc:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
       (group_carrier(unit_group(adele_ring k)))` MP_TAC THENL
      [ASM_REWRITE_TAC[] THEN
       UNDISCH_TAC `IMAGE (\s:B->B x:B. if x IN fixed_field l
                       (N:(B->B)->bool) then s x else x)
           (group_carrier(galois_group(k:A ring,l:B ring) h)) =
         group_carrier(galois_group(k,subfield_generated l
           (fixed_field l N)) h)` THEN
       DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
       EXISTS_TAC `g:B->B` THEN BETA_TAC THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     REWRITE_TAC[IN_IMAGE] THEN
     DISCH_THEN(X_CHOOSE_THEN `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
     USE_THEN "triv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    UNDISCH_TAC `~(N = group_carrier(galois_group(k:A ring,l:B ring) h))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]) in
  let a3k = prove
   (`!k:A ring l:B ring h
     (art:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B).
       number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
       galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
       group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h) art /\
       (!x. x IN principal_ideles k
            ==> art x = group_id(galois_group(k,l) h)) /\
       (?S m0. FINITE S /\
               (!P. P IN S
                    ==> prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k})) /\
               (!P Q. prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\ ~(P IN S) /\
                      prime_ideal (ring_of_integers l) Q /\
                      IMAGE h P SUBSET Q
                      ==> group_carrier(inertia_group(k,l) h
                            (ring_of_integers l) Q) = {I}) /\
               ring_ideal (ring_of_integers k) m0 /\
               ~(m0 = {ring_0 k}) /\
               (!P. prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0 k}) /\ m0 SUBSET P
                    ==> P IN S) /\
               !x. idele_adjuster k m0 x (ring_1 k)
                   ==> art x = idele_frobenius_outside (k,l) h S x)
       ==> {x | x IN group_carrier(unit_group(adele_ring k)) /\
                art x = group_id(galois_group(k,l) h)} =
           group_setmul (unit_group(adele_ring k)) (principal_ideles k)
            (IMAGE (idelic_norm (k,l) h)
                   (group_carrier(unit_group(adele_ring l))))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
                         ASSUME_TAC(MATCH_MP a3o th) THEN
                         MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SUBGOAL_THEN
     `!y. y IN group_carrier(unit_group(adele_ring(l:B ring)))
          ==> (art:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
              (idelic_norm (k:A ring,l) h y) =
              group_id(galois_group(k,l) h)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC IDELIC_ARTIN_MAP_KILLS_NORMS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p z. p IN principal_ideles k /\
            z IN group_carrier(unit_group(adele_ring(l:B ring)))
            ==> group_mul (unit_group(adele_ring k)) p
                  (idelic_norm (k:A ring,l) h z) IN
                group_carrier(unit_group(adele_ring k)) /\
                (art:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
                (group_mul (unit_group(adele_ring k)) p
                  (idelic_norm (k,l) h z)) =
                group_id(galois_group(k,l) h)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `p IN group_carrier(unit_group(adele_ring(k:A ring))) /\
        idelic_norm (k,l:B ring) h z IN group_carrier(unit_group(adele_ring k))`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(ISPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
            GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
          ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]];
        ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_LID; GROUP_ID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_setmul (unit_group(adele_ring(k:A ring))) (principal_ideles k)
       (IMAGE (idelic_norm (k,l:B ring) h)
              (group_carrier(unit_group(adele_ring l)))) SUBSET
      {x | x IN group_carrier(unit_group(adele_ring k)) /\
           (art:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B) x =
           group_id(galois_group(k,l) h)}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_GROUP_SETMUL; IN_IMAGE; IN_ELIM_THM] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_setmul (unit_group(adele_ring(k:A ring))) (principal_ideles k)
       (IMAGE (idelic_norm (k,l:B ring) h)
              (group_carrier(unit_group(adele_ring l)))) subgroup_of
      unit_group(adele_ring k)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBGROUP_SETMUL THEN
      ASM_SIMP_TAC[ABELIAN_UNIT_GROUP; PRINCIPAL_IDELES_SUBGROUP] THEN
      MP_TAC(ISPECL [`unit_group(adele_ring (l:B ring))`;
                     `unit_group(adele_ring (k:A ring))`;
                     `idelic_norm (k:A ring,l:B ring) (h:A->B)`]
        SUBGROUP_GROUP_IMAGE) THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IDELIC_NORM; group_image];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_setmul (unit_group(adele_ring(k:A ring))) (principal_ideles k)
       (IMAGE (idelic_norm (k,l:B ring) h)
              (group_carrier(unit_group(adele_ring l)))) normal_subgroup_of
      unit_group(adele_ring k)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_NORM_INDEX_ABELIAN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`unit_group(adele_ring(k:A ring))`; `galois_group(k:A ring,l:B ring) h`;
      `group_setmul (unit_group(adele_ring(k:A ring))) (principal_ideles k)
        (IMAGE (idelic_norm (k,l:B ring) h)
               (group_carrier(unit_group(adele_ring l))))`;
      `art:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`]
     QUOTIENT_GROUP_UNIVERSAL_EPIMORPHISM) THEN
    ASM_REWRITE_TAC[group_epimorphism; group_kernel] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `artq:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)->B->B`
     (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qim"))
                      (LABEL_TAC "univ"))) THEN
    SUBGOAL_THEN `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h))`
    ASSUME_TAC THENL
     [USE_THEN "qim" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FINITE_IMAGE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `CARD(group_carrier(galois_group(k:A ring,l:B ring) h)) =
      CARD(group_carrier(quotient_group (unit_group(adele_ring k))
        (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
          (IMAGE (idelic_norm (k,l) h)
                 (group_carrier(unit_group(adele_ring l)))))))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
       [USE_THEN "qim"
         (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
        MATCH_MP_TAC CARD_IMAGE_LE THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
        ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b. a IN group_carrier(quotient_group (unit_group(adele_ring k))
              (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
                (IMAGE (idelic_norm (k:A ring,l:B ring) h)
                       (group_carrier(unit_group(adele_ring l)))))) /\
            b IN group_carrier(quotient_group (unit_group(adele_ring k))
              (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
                (IMAGE (idelic_norm (k,l) h)
                       (group_carrier(unit_group(adele_ring l)))))) /\
            (artq:(((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)
                  ->B->B) a = artq b
            ==> a = b`
    (LABEL_TAC "inj") THENL
     [MP_TAC(ISPECL
       [`artq:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)->B->B`;
        `group_carrier(quotient_group (unit_group(adele_ring(k:A ring)))
           (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
             (IMAGE (idelic_norm (k,l:B ring) h)
                    (group_carrier(unit_group(adele_ring l))))))`]
       CARD_IMAGE_EQ_INJ) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`unit_group(adele_ring(k:A ring))`;
      `group_setmul (unit_group(adele_ring(k:A ring))) (principal_ideles k)
        (IMAGE (idelic_norm (k,l:B ring) h)
               (group_carrier(unit_group(adele_ring l))))`;
      `x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
     RIGHT_COSET_EQ_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`unit_group(adele_ring(k:A ring))`;
      `group_setmul (unit_group(adele_ring(k:A ring))) (principal_ideles k)
        (IMAGE (idelic_norm (k,l:B ring) h)
               (group_carrier(unit_group(adele_ring l))))`]
     RIGHT_COSET_ID) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    REMOVE_THEN "inj" MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`unit_group(adele_ring(k:A ring))`;
      `group_setmul (unit_group(adele_ring(k:A ring))) (principal_ideles k)
        (IMAGE (idelic_norm (k,l:B ring) h)
               (group_carrier(unit_group(adele_ring l))))`]
     (CONJUNCT1 QUOTIENT_GROUP)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SIMPLE_IMAGE; ETA_AX] THEN
    SIMP_TAC[FUN_IN_IMAGE; GROUP_ID;
             ASSUME `x IN group_carrier(unit_group(adele_ring(k:A ring)))`] THEN
    USE_THEN "univ" (fun th ->
      SIMP_TAC[th; GROUP_ID;
              ASSUME `x IN group_carrier(unit_group(adele_ring(k:A ring)))`])
                THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
        ==> ?art. group_epimorphism(unit_group(adele_ring k),galois_group(k,l)
            h)
                   art /\
                  {x | x IN group_carrier(unit_group(adele_ring k)) /\
                       art x = group_id(galois_group(k,l) h)} =
                  group_setmul (unit_group(adele_ring k)) (principal_ideles k)
                   (IMAGE (idelic_norm (k,l) h)
                          (group_carrier(unit_group(adele_ring l)))) /\
                  ?S m0. FINITE S /\
                         (!P. P IN S
                              ==> prime_ideal (ring_of_integers k) P /\
                                  ~(P = {ring_0 k})) /\
                         (!P Q. prime_ideal (ring_of_integers k) P /\
                                ~(P = {ring_0 k}) /\ ~(P IN S) /\
                                prime_ideal (ring_of_integers l) Q /\
                                IMAGE h P SUBSET Q
                                ==> group_carrier(inertia_group(k,l) h
                                      (ring_of_integers l) Q) = {I}) /\
                         ring_ideal (ring_of_integers k) m0 /\
                         ~(m0 = {ring_0 k}) /\
                         (!P. prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}) /\ m0 SUBSET P
                              ==> P IN S) /\
                         !x. idele_adjuster k m0 x (ring_1 k)
                             ==> art x = idele_frobenius_outside (k,l) h S x`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP IDELIC_ARTIN_MAP_ABELIAN) THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `art:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `art:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`] a3o) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `art:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B`] a3k) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_REWRITE_TAC[group_epimorphism]);;
