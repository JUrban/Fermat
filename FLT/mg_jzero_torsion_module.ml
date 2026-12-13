(* ========================================================================= *)
(* The torsion of J_0(N) as a Galois module at finite level.                 *)
(*                                                                           *)
(* For an algebraic closure k of the rationals (through h), N not 0 and n    *)
(* not 0, the classes of J_0(N) killed by n (the group subgroup_generated    *)
(* (jzero k h N) {z | n z = 0}) with the action of the Galois group of k     *)
(* over the rationals on classes of divisors, sg |-> IMAGE (frag_extend      *)
(* (frag_of o IMAGE (laurent_coeffmap (k,k) sg))):                           *)
(*                                                                           *)
(*  - JZERO_TORSION_GALOIS_MODULE: J_0(N) is abelian; the classes killed by  *)
(*    n are a subgroup, the carrier of the subgroup that they generate, and  *)
(*    finitely many (JZERO_TORSION_FINITE); the Galois group maps them to    *)
(*    themselves (JZERO_GALOIS_ACTION), acting by group homomorphisms of     *)
(*    J_0(N) (GALOIS_GROUP_JZERO_HOMOMORPHISM) and of the torsion; an        *)
(*    automorphism that fixes a suitable finite set of elements of k fixes   *)
(*    every class killed by n (JZERO_IS_OPEN_STABILIZER,                     *)
(*    GALOIS_ACTION_OPEN_STABILIZERS_FINITE_FIXING). These are the           *)
(*    antecedents on the module of the theorems on Hopf orders and flat      *)
(*    Galois modules (hopf_order, flat_galois_module).                       *)
(*  - JZERO_TORSION_DECOMPOSITION_ACTION: the decomposition group of a set m *)
(*    acts on the classes killed by n, by homomorphisms: the restriction of  *)
(*    the first to a subgroup (GROUP_ACTION_FROM_SUBGROUP).                  *)
(*  - GROUP_ACTION_TORSION_SUBGROUP: an action of a group on                 *)
(*    an abelian group H by homomorphisms maps the subgroup of the elements  *)
(*    killed by n to itself, by homomorphisms.                               *)
(*                                                                           *)
(* The text is read with num on top; the interface and type_invention_error  *)
(* are restored at the end.                                                  *)
(* ========================================================================= *)

let mg_jzero_torsion_module_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_rb_jzero.ml";;
type_invention_error := mg_jzero_torsion_module_saved_tie;;

let mg_jzero_torsion_module_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* An action of a group on an abelian group H by homomorphisms maps the      *)
(* subgroup of the elements killed by n to itself, by homomorphisms.         *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_TORSION_SUBGROUP = prove
 (`!(G:A group) (H:B group) (act:A->B->B) n.
        abelian_group H /\
        group_action G (group_carrier H) act /\
        (!a. a IN group_carrier G ==> group_homomorphism(H,H) (act a))
        ==> group_carrier
             (subgroup_generated H
               {z | z IN group_carrier H /\ group_pow H z n = group_id H}) =
            {z | z IN group_carrier H /\ group_pow H z n = group_id H} /\
            group_action G
             (group_carrier
               (subgroup_generated H
                 {z | z IN group_carrier H /\ group_pow H z n = group_id H}))
             act /\
            (!a. a IN group_carrier G
                 ==> group_homomorphism
                      (subgroup_generated H
                        {z | z IN group_carrier H /\
                             group_pow H z n = group_id H},
                       subgroup_generated H
                        {z | z IN group_carrier H /\
                             group_pow H z n = group_id H})
                      (act a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `t = {z:B | z IN group_carrier H /\ group_pow H z n = group_id H}` THEN
  SUBGOAL_THEN `(t:B->bool) subgroup_of H` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC SUBGROUP_OF_LOWER_ORDER_ALT THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a z. a IN group_carrier G /\ z IN t ==> (act:A->B->B) a z IN t`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `z:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_homomorphism(H,H) ((act:A->B->B) a)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`H:B group`; `H:B group`; `(act:A->B->B) a`]
        GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`z:B`; `n:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_homomorphism])];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ACTION_ON_SUBSET THEN
    EXISTS_TAC `group_carrier(H:B group)` THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The classes of J_0(N) killed by n as a Galois module at finite level.     *)
(* ------------------------------------------------------------------------- *)

let JZERO_TORSION_GALOIS_MODULE = prove
 (`!(k:B ring) (h:real->B) N n.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ ~(n = 0)
        ==> abelian_group (jzero k h N) /\
            {z | z IN group_carrier(jzero k h N) /\
                 group_pow (jzero k h N) z n = group_id(jzero k h N)}
            subgroup_of jzero k h N /\
            group_carrier
             (subgroup_generated (jzero k h N)
               {z | z IN group_carrier(jzero k h N) /\
                    group_pow (jzero k h N) z n = group_id(jzero k h N)}) =
            {z | z IN group_carrier(jzero k h N) /\
                 group_pow (jzero k h N) z n = group_id(jzero k h N)} /\
            abelian_group
             (subgroup_generated (jzero k h N)
               {z | z IN group_carrier(jzero k h N) /\
                    group_pow (jzero k h N) z n = group_id(jzero k h N)}) /\
            FINITE
             (group_carrier
               (subgroup_generated (jzero k h N)
                 {z | z IN group_carrier(jzero k h N) /\
                      group_pow (jzero k h N) z n =
                      group_id(jzero k h N)})) /\
            group_action (galois_group(rational_field,k) h)
             (group_carrier
               (subgroup_generated (jzero k h N)
                 {z | z IN group_carrier(jzero k h N) /\
                      group_pow (jzero k h N) z n =
                      group_id(jzero k h N)}))
             (\sg. IMAGE (frag_extend
                     (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))) /\
            (!sg. sg IN group_carrier(galois_group(rational_field,k) h)
                  ==> group_homomorphism (jzero k h N,jzero k h N)
                       (IMAGE (frag_extend
                         (frag_of o IMAGE (laurent_coeffmap (k,k) sg))))) /\
            (!sg. sg IN group_carrier(galois_group(rational_field,k) h)
                  ==> group_homomorphism
                       (subgroup_generated (jzero k h N)
                         {z | z IN group_carrier(jzero k h N) /\
                              group_pow (jzero k h N) z n =
                              group_id(jzero k h N)},
                        subgroup_generated (jzero k h N)
                         {z | z IN group_carrier(jzero k h N) /\
                              group_pow (jzero k h N) z n =
                              group_id(jzero k h N)})
                       (IMAGE (frag_extend
                         (frag_of o IMAGE (laurent_coeffmap (k,k) sg))))) /\
            (?s. FINITE s /\ s SUBSET ring_carrier k /\
                 !sg. sg IN group_carrier(galois_group(rational_field,k) h) /\
                      (!x. x IN s ==> sg x = x)
                      ==> !y. y IN group_carrier
                                (subgroup_generated (jzero k h N)
                                  {z | z IN group_carrier(jzero k h N) /\
                                       group_pow (jzero k h N) z n =
                                       group_id(jzero k h N)})
                              ==> IMAGE (frag_extend
                                    (frag_of o
                                     IMAGE (laurent_coeffmap (k,k) sg))) y =
                                  y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[algebraic_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(jzero (k:B ring) (h:real->B) N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[jzero] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
      MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(rational_field,k) (h:real->B)`;
    `jzero (k:B ring) (h:real->B) N`;
    `\sg:B->B. IMAGE (frag_extend
                 (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))`;
    `n:num`] GROUP_ACTION_TORSION_SUBGROUP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC JZERO_GALOIS_ACTION THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_JZERO_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car")
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `FINITE
     (group_carrier
       (subgroup_generated (jzero (k:B ring) (h:real->B) N)
         {z | z IN group_carrier(jzero k h N) /\
              group_pow (jzero k h N) z n = group_id(jzero k h N)}))`
  ASSUME_TAC THENL
   [USE_THEN "car" SUBST1_TAC THEN
    MATCH_MP_TAC JZERO_TORSION_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SUBGROUP_OF_LOWER_ORDER_ALT THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "car" ACCEPT_TAC;
    MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_JZERO_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [`h:real->B`; `rational_field`; `k:B ring`;
      `group_carrier(jzero (k:B ring) (h:real->B) N)`;
      `\sg:B->B. IMAGE (frag_extend
                   (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))`;
      `group_carrier
        (subgroup_generated (jzero (k:B ring) (h:real->B) N)
          {z | z IN group_carrier(jzero k h N) /\
               group_pow (jzero k h N) z n = group_id(jzero k h N)})`]
      GALOIS_ACTION_OPEN_STABILIZERS_FINITE_FIXING) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC JZERO_GALOIS_ACTION THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC JZERO_IS_OPEN_STABILIZER THEN
      EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]]]);;

(* ------------------------------------------------------------------------- *)
(* The decomposition group of a set m acts on the classes of J_0(N) killed   *)
(* by n, by homomorphisms: the restriction of the action of the Galois group *)
(* to a subgroup.                                                            *)
(* ------------------------------------------------------------------------- *)

let JZERO_TORSION_DECOMPOSITION_ACTION = prove
 (`!(k:B ring) (h:real->B) N n m.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ ~(n = 0)
     ==> group_action (decomposition_group(rational_field,k) h m)
          (group_carrier
            (subgroup_generated (jzero k h N)
              {z | z IN group_carrier(jzero k h N) /\
                   group_pow (jzero k h N) z n = group_id(jzero k h N)}))
          (\sg. IMAGE (frag_extend
                  (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))) /\
         (!sg. sg IN group_carrier(decomposition_group(rational_field,k) h m)
               ==> group_homomorphism
                    (subgroup_generated (jzero k h N)
                      {z | z IN group_carrier(jzero k h N) /\
                           group_pow (jzero k h N) z n =
                           group_id(jzero k h N)},
                     subgroup_generated (jzero k h N)
                      {z | z IN group_carrier(jzero k h N) /\
                           group_pow (jzero k h N) z n =
                           group_id(jzero k h N)})
                    (IMAGE (frag_extend
                      (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MAP_EVERY ASSUME_TAC
   (filter (not o is_eq o concl)
     (CONJUNCTS(MATCH_MP JZERO_TORSION_GALOIS_MODULE th)))) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[decomposition_group] THEN
    MATCH_MP_TAC GROUP_ACTION_FROM_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `sg:B->B` THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_jzero_torsion_module_saved_interface;;
type_invention_error := mg_jzero_torsion_module_saved_tie;;
