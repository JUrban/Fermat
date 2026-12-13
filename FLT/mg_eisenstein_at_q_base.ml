(* ========================================================================= *)
(* THE TORSION OF J_0(p) OVER AN ALGEBRAIC CLOSURE OF THE RATIONALS AT A     *)
(* PLACE: THE GROUP OF THE INERTIA DISPLACEMENTS AND THE WEIL PAIRING ON THE *)
(* CLASSES KILLED BY n AS A PAIRING OF A GROUP WITH ITSELF.                  *)
(*                                                                           *)
(* Setting: k an algebraically closed field of characteristic 0 that is      *)
(* Galois over its prime field, h the homomorphism of the rational field     *)
(* into k, J = jzero k h p with the action mg_jzero_act k of the             *)
(* automorphisms of k, (v,m) a valuation ring of k with its maximal ideal.   *)
(*  - JZERO_INERTIA_DISPLACEMENTS_FACTS: the automorphisms of k act on J by  *)
(*    homomorphisms and as a group; the inertia group lies in the            *)
(*    decomposition group; K0 = jzero_inertia_displacements k h p (v,m) is a *)
(*    subgroup of J mapped to itself by the decomposition group, and a       *)
(*    homomorphism of J that takes the same value on x and on a x, a in the  *)
(*    inertia group, is trivial on K0.                                       *)
(*  - JZERO_TORSION_WEIL_PAIRING_FACTS: the classes killed by n as a group G *)
(*    (finite, abelian, with the operations of J, mapped to itself by the    *)
(*    automorphisms of k) and a divisorial Weil pairing e of the level n as  *)
(*    a pairing of G with itself: values n-th roots of unity,                *)
(*    multiplicative in each argument, nondegenerate on both sides, and      *)
(*    e (g x) (g y) = g (e x y) for an automorphism g of k.                  *)
(*  - RESTRICTION_LT_1_IN_PRODUCT_GROUP: functions on the index set          *)
(*    {i | i < 1} in a product of groups.                                    *)
(* The file needs FLT/mg_eisenstein_part.ml, FLT/                            *)
(* mg_ip_dual_base.ml, FLT/mg_weil_orth.ml and FLT/                          *)
(* mg_eisenstein_at_q_lib.ml; no statement is taken as a premise. Its text   *)
(* is read with num on top, then real, then int; the interface and           *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_eisenstein_at_q_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_eisenstein_part.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_dual_base.ml";;
type_invention_error := false;;
needs "FLT/mg_weil_orth.ml";;
type_invention_error := false;;
needs "FLT/mg_eisenstein_at_q_lib.ml";;
type_invention_error := true;;

let mg_eisenstein_at_q_base_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The group of the inertia displacements at a place of k.                   *)
(* ------------------------------------------------------------------------- *)

let JZERO_INERTIA_DISPLACEMENTS_FACTS = prove
 (`!(k:A ring) (h:real->A) p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> (!g. g IN group_carrier
                       (galois_group (subfield_generated k {},k) I)
                 ==> group_homomorphism (jzero k h p,jzero k h p)
                                        (mg_jzero_act k g)) /\
            group_action (galois_group (subfield_generated k {},k) I)
                         (group_carrier (jzero k h p)) (mg_jzero_act k) /\
            group_carrier
             (inertia_group (subfield_generated k {},k) I
                            (subring_generated k v) m) SUBSET
            group_carrier
             (decomposition_group (subfield_generated k {},k) I m) /\
            group_carrier
             (decomposition_group (subfield_generated k {},k) I m) SUBSET
            group_carrier (galois_group (subfield_generated k {},k) I) /\
            jzero_inertia_displacements k h p (v,m) subgroup_of jzero k h p /\
            (!g y. g IN group_carrier
                         (decomposition_group (subfield_generated k {},k) I
                                              m) /\
                   y IN jzero_inertia_displacements k h p (v,m)
                   ==> mg_jzero_act k g y IN
                       jzero_inertia_displacements k h p (v,m)) /\
            (!(G':C group) red.
                   group_homomorphism (jzero k h p,G') red /\
                   (!sg x. sg IN group_carrier
                                  (inertia_group (subfield_generated k {},k) I
                                     (subring_generated k v) m) /\
                           x IN group_carrier(jzero k h p)
                           ==> red (mg_jzero_act k sg x) = red x)
                   ==> !y. y IN jzero_inertia_displacements k h p (v,m)
                           ==> red y = group_id G')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[jzero_inertia_displacements; SUBGROUP_SUBGROUP_GENERATED] THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group (subfield_generated (k:A ring) {},k) I)
        ==> group_homomorphism (jzero k h p,jzero k h p) (mg_jzero_act k g)`
  (LABEL_TAC "hom") THENL
   [X_GEN_TAC `g:A->A` THEN REWRITE_TAC[mg_jzero_act] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    MATCH_MP_TAC GALOIS_GROUP_JZERO_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action (galois_group (subfield_generated (k:A ring) {},k) I)
                 (group_carrier (jzero k h p)) (mg_jzero_act k)`
  (LABEL_TAC "act") THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] JZERO_GALOIS_ACTION) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; mg_jzero_act];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (inertia_group (subfield_generated (k:A ring) {},k) I
                    (subring_generated k v) m) normal_subgroup_of
    decomposition_group (subfield_generated k {},k) I m`
  MP_TAC THENL
   [MATCH_MP_TAC MG_INERTIA_NORMAL_IN_DECOMPOSITION THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [NORMAL_SUBGROUP_CONJUGATION] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "isub") (LABEL_TAC "nor")) THEN
  SUBGOAL_THEN
   `group_carrier
     (inertia_group (subfield_generated (k:A ring) {},k) I
                    (subring_generated k v) m) SUBSET
    group_carrier
     (decomposition_group (subfield_generated k {},k) I m) /\
    group_carrier
     (decomposition_group (subfield_generated (k:A ring) {},k) I m) SUBSET
    group_carrier (galois_group (subfield_generated k {},k) I)`
  (CONJUNCTS_THEN2 (LABEL_TAC "i1") (LABEL_TAC "i2")) THENL
   [CONJ_TAC THENL
     [USE_THEN "isub" (ACCEPT_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET);
      REWRITE_TAC[decomposition_group;
                  GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group (subfield_generated (k:A ring) {},k) I`;
      `jzero (k:A ring) h p`; `mg_jzero_act (k:A ring)`;
      `group_carrier
        (inertia_group (subfield_generated (k:A ring) {},k) I
                       (subring_generated k v) m)`;
      `group_carrier
        (decomposition_group (subfield_generated (k:A ring) {},k) I m)`]
     GROUP_ACTION_DISPLACEMENTS_STABLE) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "hom" ACCEPT_TAC;
      USE_THEN "act" ACCEPT_TAC;
      REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED];
      USE_THEN "i1" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`g:A->A`; `a:A->A`] THEN STRIP_TAC THEN
      USE_THEN "nor" (MP_TAC o SPEC `g:A->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_conjugation] THEN
      DISCH_THEN(MP_TAC o SPEC `a:A->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[CONJUNCT2 DECOMPOSITION_GROUP; CONJUNCT2 GALOIS_GROUP]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_DISPLACEMENTS_TRIVIAL THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "act" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_action]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "i1" MP_TAC THEN USE_THEN "i2" MP_TAC THEN
      REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The classes of J killed by n as a group G, with the action of the         *)
(* automorphisms of k and a divisorial Weil pairing of the level n: its      *)
(* laws in the form of a pairing of G with itself into the n-th roots of     *)
(* unity of k.                                                               *)
(* ------------------------------------------------------------------------- *)

let JZERO_TORSION_WEIL_PAIRING_FACTS = prove
 (`!(k:A ring) (h:real->A) p n G.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\ ~(p = 0) /\ ~(n = 0) /\
        G = subgroup_generated (jzero k h p)
              {x | x IN group_carrier (jzero k h p) /\
                   group_pow (jzero k h p) x n = group_id (jzero k h p)}
        ==> abelian_group G /\ FINITE(group_carrier G) /\
            group_carrier G =
            {x | x IN group_carrier (jzero k h p) /\
                 group_pow (jzero k h p) x n = group_id (jzero k h p)} /\
            group_mul G = group_mul (jzero k h p) /\
            group_inv G = group_inv (jzero k h p) /\
            group_id G = group_id (jzero k h p) /\
            (!g. g IN group_carrier
                       (galois_group (subfield_generated k {},k) I)
                 ==> group_homomorphism (G,G) (mg_jzero_act k g)) /\
            ?e. curve_divisorial_weil_pairing
                  (k,modular_function_field_bar k h p) (laurent_const k) n e /\
                (!x y. x IN group_carrier G /\ y IN group_carrier G
                       ==> e x y IN ring_carrier k /\
                           ring_pow k (e x y) n = ring_1 k) /\
                (!x x' y. x IN group_carrier G /\ x' IN group_carrier G /\
                          y IN group_carrier G
                          ==> e (group_mul G x x') y =
                              ring_mul k (e x y) (e x' y)) /\
                (!x y y'. x IN group_carrier G /\ y IN group_carrier G /\
                          y' IN group_carrier G
                          ==> e x (group_mul G y y') =
                              ring_mul k (e x y) (e x y')) /\
                (!x. x IN group_carrier G /\
                     (!y. y IN group_carrier G ==> e x y = ring_1 k)
                     ==> x = group_id G) /\
                (!y. y IN group_carrier G /\
                     (!x. x IN group_carrier G ==> e x y = ring_1 k)
                     ==> y = group_id G) /\
                (!g x y. g IN group_carrier
                               (galois_group (subfield_generated k {},k) I) /\
                         x IN group_carrier G /\ y IN group_carrier G
                         ==> e (mg_jzero_act k g x) (mg_jzero_act k g y) =
                             g (e x y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `field(modular_function_field_bar (k:A ring) h p)`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier (jzero (k:A ring) h p) /\
         group_pow (jzero k h p) x n = group_id (jzero k h p)}
    subgroup_of jzero k h p`
  ASSUME_TAC THENL
   [REWRITE_TAC[jzero] THEN MATCH_MP_TAC CURVE_PIC0_TORSION_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated (jzero (k:A ring) h p)
       {x | x IN group_carrier (jzero k h p) /\
            group_pow (jzero k h p) x n = group_id (jzero k h p)}) =
    {x | x IN group_carrier (jzero k h p) /\
         group_pow (jzero k h p) x n = group_id (jzero k h p)}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group (subfield_generated (k:A ring) {},k) I)
        ==> group_homomorphism (jzero k h p,jzero k h p) (mg_jzero_act k g)`
  (LABEL_TAC "homJ") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN REWRITE_TAC[mg_jzero_act] THEN
    MATCH_MP_TAC GALOIS_GROUP_JZERO_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN REWRITE_TAC[jzero] THEN
    MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC JZERO_TORSION_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN
    USE_THEN "homJ" (MP_TAC o SPEC `g:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:mg_jzero_class` THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW th) THEN
      STRIP_ASSUME_TAC
       (REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] th)) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (jzero (k:A ring) h p) (mg_jzero_act k g x) n =
      mg_jzero_act k g (group_pow (jzero k h p) x n)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `n:num`]
    MODULAR_FUNCTION_FIELD_BAR_WEIL_PAIRING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `e:mg_jzero_class->mg_jzero_class->A` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[jzero; mg_jzero_act] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:mg_jzero_class`; `y:mg_jzero_class`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `modular_function_field_bar (k:A ring) h p`;
      `laurent_const (k:A ring)`; `n:num`;
      `e:mg_jzero_class->mg_jzero_class->A`; `x:mg_jzero_class`;
      `y:mg_jzero_class`] CURVE_DIVISORIAL_WEIL_PAIRING_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_MUL_RIGHT THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_LEFT_NONDEGENERATE THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `e:mg_jzero_class->mg_jzero_class->A`] THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_RIGHT_NONDEGENERATE THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `e:mg_jzero_class->mg_jzero_class->A`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`g:A->A`; `x:mg_jzero_class`; `y:mg_jzero_class`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `g:A->A`]
      MODULAR_FUNCTION_FIELD_BAR_GALOIS_SEMILINEAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `modular_function_field_bar (k:A ring) h p`;
      `laurent_const (k:A ring)`; `n:num`;
      `e:mg_jzero_class->mg_jzero_class->A`;
      `laurent_coeffmap (k:A ring,k) g`; `g:A->A`]
     CURVE_PIC0_TORSION_SEMILINEAR_FACTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:mg_jzero_class`; `y:mg_jzero_class`] o
      CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Functions on the index set {i | i < 1} in a product of groups.            *)
(* ------------------------------------------------------------------------- *)

let RESTRICTION_LT_1_IN_PRODUCT_GROUP = prove
 (`!(G:A group) g.
        g 0 IN group_carrier G
        ==> RESTRICTION {i:num | i < 1} g IN
            group_carrier(product_group {i | i < 1} (\i. G))`,
  REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; IN_ELIM_THM;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i = 0` SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN ARITH_TAC; ASM_REWRITE_TAC[]]);;

the_interface := mg_eisenstein_at_q_base_saved_interface;;
type_invention_error := mg_eisenstein_at_q_base_saved_tie;;
