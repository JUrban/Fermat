(* ========================================================================= *)
(* The idele class group of a number field as a topological group.           *)
(*                                                                           *)
(* Two new constants: idele_class_group k, the quotient of the unit group of *)
(* the adele ring of k by the principal ideles, and idele_class_topology k,  *)
(* the quotient topology of the idele topology. Lemmas: the idele class      *)
(* group is a Hausdorff locally compact topological group with a continuous  *)
(* open quotient map; the finite, infinite and full idele topologies and the *)
(* idele class topology are second countable; the principal ideles are       *)
(* countable. Main theorem                                                   *)
(* HAUSDORFF_SECOND_COUNTABLE_LOCALLY_COMPACT_IDELE_CLASS: the idele class   *)
(* group is T2, second countable and locally compact; its Haar measure is in *)
(* HAUSDORFF_SECOND_COUNTABLE_LOCALLY_COMPACT_HAAR_IDELE_CLASS.              *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 18 theorems of this file are kept.   *)

needs "FLT/fundomain.ml";;
needs "FLT/adeles_topology.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/ideles.ml";;
needs "FLT/unit_ideles.ml";;

(* ------------------------------------------------------------------------- *)
(* The idele class group and its topology.                                   *)
(* ------------------------------------------------------------------------- *)

let idele_class_group = new_definition
 `idele_class_group (k:A ring) =
        quotient_group (unit_group(adele_ring k)) (principal_ideles k)`;;

let idele_class_topology = new_definition
 `idele_class_topology (k:A ring) =
        quotient_topology (idele_topology k,
                           right_coset (unit_group(adele_ring k))
                                       (principal_ideles k))`;;

(* ------------------------------------------------------------------------- *)
(* Second countability of the idele topologies.                              *)
(* ------------------------------------------------------------------------- *)

(* The finite idele topology of a Dedekind domain with countable carrier     *)
(* (the restricted product of the unit groups of the adic completions) is    *)
(* second countable.                                                         *)
let SECOND_COUNTABLE_FINITE_IDELE_TOPOLOGY = prove
 (`!r:A ring. dedekind_domain r /\ COUNTABLE(ring_carrier r)
      ==> second_countable (finite_idele_topology r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_idele_topology] THEN
  MATCH_MP_TAC SECOND_COUNTABLE_RESTRICTED_PRODUCT_TOPOLOGY THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC COUNTABLE_SUBSET THEN
    EXISTS_TAC `{j | ring_ideal (r:A ring) j}` THEN
    ASM_SIMP_TAC[COUNTABLE_NOETHERIAN_RING_IDEALS;
                 DEDEKIND_IMP_NOETHERIAN] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[PRIME_IMP_RING_IDEAL];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_INTEGRAL_UNITS] THEN
    MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_ADIC_COMPLETION_FIELD_TOPOLOGY]]);;

(* The infinite idele topology of a number field is second countable.        *)
let SECOND_COUNTABLE_INFINITE_IDELE_TOPOLOGY = prove
 (`!k:A ring. number_field k ==> second_countable (infinite_idele_topology k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[infinite_idele_topology] THEN
  MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY]);;

(* The idele topology of a number field (the product of the infinite and     *)
(* finite parts) is second countable.                                        *)
let SECOND_COUNTABLE_IDELE_TOPOLOGY = prove
 (`!k:A ring. number_field k ==> second_countable (idele_topology k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[idele_topology] THEN
  MATCH_MP_TAC SECOND_COUNTABLE_PROD_TOPOLOGY THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_IDELE_TOPOLOGY] THEN
  MATCH_MP_TAC SECOND_COUNTABLE_FINITE_IDELE_TOPOLOGY THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* The idele class group: topological group, second countable, countable     *)
(* principal ideles.                                                         *)
(* ------------------------------------------------------------------------- *)

(* The idele class group is a Hausdorff locally compact topological group,   *)
(* and the quotient map from the ideles is continuous and open.              *)
let IDELE_CLASS_TOPOLOGY_BASIC = prove
 (`!k:A ring.
        number_field k
        ==> topological_group (idele_class_group k) (idele_class_topology k) /\
            hausdorff_space (idele_class_topology k) /\
            locally_compact_space (idele_class_topology k) /\
            continuous_map (idele_topology k,idele_class_topology k)
              (right_coset (unit_group(adele_ring k)) (principal_ideles k)) /\
            open_map (idele_topology k,idele_class_topology k)
              (right_coset (unit_group(adele_ring k)) (principal_ideles k))`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[idele_class_group; idele_class_topology; principal_ideles] THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELE_CLASS_GROUP] THEN
  SUBGOAL_THEN
   `IMAGE (adele_map k) {x | ring_unit k x} normal_subgroup_of
    unit_group(adele_ring (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
                 SUBGROUP_ADELE_MAP_UNITS]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_GROUP_IDELES) THEN
  MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`;
                 `idele_topology (k:A ring)`;
                 `IMAGE (adele_map (k:A ring)) {x | ring_unit k x}`]
                OPEN_MAP_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_QUOTIENT_TOPOLOGY] THEN
  MP_TAC(ISPECL
   [`idele_topology (k:A ring)`;
    `quotient_topology (idele_topology (k:A ring),
       right_coset (unit_group(adele_ring (k:A ring)))
         (IMAGE (adele_map k) {x | ring_unit k x}))`;
    `right_coset (unit_group(adele_ring (k:A ring)))
       (IMAGE (adele_map k) {x | ring_unit k x})`]
   LOCALLY_COMPACT_SPACE_CONTINUOUS_OPEN_MAP_IMAGE) THEN
  ASM_SIMP_TAC[TOPSPACE_QUOTIENT_TOPOLOGY;
               LOCALLY_COMPACT_SPACE_IDELE_TOPOLOGY;
               CONTINUOUS_MAP_QUOTIENT_TOPOLOGY]);;

(* The principal ideles of a number field form a countable set.              *)
let COUNTABLE_PRINCIPAL_IDELES = prove
 (`!k:A ring. number_field k ==> COUNTABLE (principal_ideles k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[principal_ideles] THEN
  MATCH_MP_TAC COUNTABLE_IMAGE THEN
  MATCH_MP_TAC COUNTABLE_SUBSET THEN EXISTS_TAC `ring_carrier (k:A ring)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      COUNTABLE_FIELD_OF_FRACTIONS) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; COUNTABLE_RING_OF_INTEGERS];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; ring_unit] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Pushing a Haar measure of the ideles to the idele class group.            *)
(* ------------------------------------------------------------------------- *)

(* The hypotheses on the quotient map used to push a Haar measure of the     *)
(* ideles forward to the idele class group.                                  *)

let IDELE_CLASS_MAP_HAAR_PUSHFORWARD_HYPS = prove
 (`!k:A ring.
        number_field k
        ==> abelian_group (unit_group(adele_ring k)) /\
            abelian_group (idele_class_group k) /\
            group_homomorphism (unit_group(adele_ring k),idele_class_group k)
              (right_coset (unit_group(adele_ring k)) (principal_ideles k)) /\
            IMAGE (right_coset (unit_group(adele_ring k)) (principal_ideles k))
                  (group_carrier(unit_group(adele_ring k))) =
            group_carrier(idele_class_group k) /\
            principal_ideles k subgroup_of unit_group(adele_ring k) /\
            (!z. z IN principal_ideles k
                 ==> right_coset (unit_group(adele_ring k))
                                 (principal_ideles k) z =
                     group_id(idele_class_group k)) /\
            compact_in (idele_topology k)
                       {group_id(unit_group(adele_ring k))} /\
            group_kernel (unit_group(adele_ring k),idele_class_group k)
              (right_coset (unit_group(adele_ring k)) (principal_ideles k))
            SUBSET group_setmul (unit_group(adele_ring k)) (principal_ideles k)
                     {group_id(unit_group(adele_ring k))}`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `principal_ideles (k:A ring) subgroup_of unit_group(adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[principal_ideles; SUBGROUP_ADELE_MAP_UNITS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `principal_ideles (k:A ring) normal_subgroup_of unit_group(adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[idele_class_group] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ABELIAN_UNIT_GROUP];
    ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP; ABELIAN_UNIT_GROUP];
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_EPIMORPHISM_RIGHT_COSET) THEN
    SIMP_TAC[group_epimorphism];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[RIGHT_COSET_EQ_SUBGROUP; SUBGROUP_OF_IMP_SUBSET; SUBSET];
    REWRITE_TAC[COMPACT_IN_SING] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TOPOLOGICAL_GROUP_IDELES) THEN
    SIMP_TAC[topological_group; GROUP_ID];
    ASM_SIMP_TAC[GROUP_KERNEL_RIGHT_COSET; GROUP_SETMUL_RID;
                 SUBGROUP_OF_IMP_SUBSET; SUBSET_REFL]]);;

(* Borel sets of the idele class topology are measurable for the             *)
(* pushforward of a Haar measure m of the ideles restricted to a             *)
(* fundamental domain d of the principal ideles.                             *)

let IDELE_CLASS_PUSHFORWARD_MEASURE_BOREL = prove
 (`!(k:A ring) m d.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        fundamental_domain (principal_ideles k)
                           (group_mul(unit_group(adele_ring k))) m d
        ==> measure_carrier
             (pushforward_measure
               (right_coset (unit_group(adele_ring k)) (principal_ideles k))
               (group_carrier(idele_class_group k))
               (restrict_measure m d)) =
            group_carrier(idele_class_group k) /\
            !t. borel_in (idele_class_topology k) t
                ==> t IN measure_sets
                         (pushforward_measure
                           (right_coset (unit_group(adele_ring k))
                                        (principal_ideles k))
                           (group_carrier(idele_class_group k))
                           (restrict_measure m d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IDELE_CLASS_TOPOLOGY_BASIC) THEN
  SUBGOAL_THEN
   `topspace(idele_topology(k:A ring)) =
    group_carrier(unit_group(adele_ring k)) /\
    topspace(idele_class_topology k) = group_carrier(idele_class_group k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN
   `d IN measure_sets m /\
    d SUBSET group_carrier(unit_group(adele_ring(k:A ring))) /\
    !x. x IN d
        ==> right_coset (unit_group(adele_ring k)) (principal_ideles k) x IN
            group_carrier(idele_class_group k)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ (b ==> c) ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[fundamental_domain];
      ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER; haar_measure; radon_measure;
                    topological_group];
      DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o
                  GEN_REWRITE_RULE I [continuous_map]) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PUSHFORWARD_RESTRICT_MEASURE] THEN
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[BOREL_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN d /\
         right_coset (unit_group(adele_ring(k:A ring))) (principal_ideles k) x
         IN t} =
    d INTER
    {x | x IN group_carrier(unit_group(adele_ring k)) /\
         right_coset (unit_group(adele_ring k)) (principal_ideles k) x IN t}`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HAAR_MEASURE_PREIMAGE_BOREL THEN
  MAP_EVERY EXISTS_TAC
   [`idele_topology(k:A ring)`; `idele_class_topology(k:A ring)`] THEN
  ASM_REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Pushing a Haar measure of the ideles to the idele class group, part 2:    *)
(* the Radon clauses, left invariance and the Haar measure.                  *)
(* ------------------------------------------------------------------------- *)

(* Compact sets of the idele class group have finite measure for the         *)
(* pushforward n of m restricted to d (n as in the section above).           *)

let IDELE_CLASS_PUSHFORWARD_MEASURE_COMPACT_FINITE =
 let adt = fst(dest_fun_ty(type_of `group_carrier(unit_group(adele_ring(k:A
   ring)))`)) in
 let gv = mk_var("g", mk_fun_ty `:num` (mk_fun_ty adt bool_ty)) and kv =
   mk_var("K", mk_fun_ty adt bool_ty)
 and mv = mk_var("m", mk_type("measure_space",[adt]))
 and av = mk_var("a", mk_fun_ty `:num` (mk_fun_ty adt bool_ty)) and fv =
   mk_var("f", mk_fun_ty `:num` adt)
 and xv = mk_var("x", adt) and yv = mk_var("y", adt) in
 prove(`!(k:A ring) m d.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        fundamental_domain (principal_ideles k)
                           (group_mul(unit_group(adele_ring k))) m d
        ==> !c. compact_in (idele_class_topology k) c
                ==> c IN measure_finite
                         (pushforward_measure
                           (right_coset (unit_group(adele_ring k))
                                        (principal_ideles k))
                           (group_carrier(idele_class_group k))
                           (restrict_measure m d))`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP IDELE_CLASS_PUSHFORWARD_MEASURE_BOREL th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    IDELE_CLASS_MAP_HAAR_PUSHFORWARD_HYPS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IDELE_CLASS_TOPOLOGY_BASIC)) THEN
  (SUBGOAL_THEN
   `topspace(idele_topology(k:A ring)) = group_carrier(unit_group(adele_ring
     k)) /\
    topspace(idele_class_topology k) = group_carrier(idele_class_group k)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[haar_measure; topological_group]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `d IN measure_sets m /\
    d SUBSET group_carrier(unit_group(adele_ring(k:A ring)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain; MEASURE_SETS_SUBSET_CARRIER;
     haar_measure;
                  radon_measure; topological_group]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x. x IN d
        ==> right_coset (unit_group(adele_ring(k:A ring))) (principal_ideles k)
          x IN
            group_carrier(idele_class_group k)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC]) THEN
  (GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[PUSHFORWARD_RESTRICT_MEASURE]) THEN
  (CONJ_TAC THENL [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`idele_topology(k:A ring)`; `idele_class_topology(k:A ring)`;
   `right_coset (unit_group(adele_ring(k:A ring))) (principal_ideles k)`;
   mk_var("c",type_of `group_carrier(idele_class_group(k:A ring))`)]
   COMPACT_IN_OPEN_MAP_LIFT) THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[haar_measure];
    DISCH_THEN(X_CHOOSE_THEN (mk_var("K",mk_fun_ty adt bool_ty))
      STRIP_ASSUME_TAC)]) THEN
  (SUBGOAL_THEN
  `K SUBSET group_carrier(unit_group(adele_ring(k:A ring))) /\
   K IN measure_finite m /\ K IN measure_sets m` STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; haar_measure; radon_measure;
                 MEASURE_FINITE_IMP_SETS]; ALL_TAC]) THEN
  (MP_TAC(ISPEC `principal_ideles(k:A ring)`
    COUNTABLE_AS_INJECTIVE_IMAGE_SUBSET) THEN
  ASM_SIMP_TAC[COUNTABLE_PRINCIPAL_IDELES] THEN
  DISCH_THEN(X_CHOOSE_THEN (mk_var("f",mk_fun_ty `:num` adt))
   (X_CHOOSE_THEN `s:num->bool` STRIP_ASSUME_TAC))) THEN
  (UNDISCH_TAC `principal_ideles(k:A ring) = IMAGE f (s:num->bool)` THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN DISCH_TAC) THEN
  (SUBGOAL_THEN
  `(!a y. a IN group_carrier(unit_group(adele_ring(k:A ring))) /\
          y IN group_carrier(unit_group(adele_ring k))
          ==> group_mul (unit_group(adele_ring k))
                (group_inv (unit_group(adele_ring k)) a)
                (group_mul (unit_group(adele_ring k)) a y) = y) /\
   (!x y. x IN group_carrier(unit_group(adele_ring(k:A ring))) /\
          y IN group_carrier(unit_group(adele_ring k))
          ==> group_mul (unit_group(adele_ring k))
                (group_div (unit_group(adele_ring k)) x y) y = x)`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID]];
   ALL_TAC]) THEN
  (SUBGOAL_THEN
  `{x | x IN d /\ right_coset (unit_group(adele_ring(k:A ring)))
    (principal_ideles k) x IN c}
   IN measure_sets m` ASSUME_TAC THENL
  [SUBGOAL_THEN `c IN measure_sets (pushforward_measure
      (right_coset (unit_group(adele_ring(k:A ring))) (principal_ideles k))
      (group_carrier (idele_class_group k)) (restrict_measure m d))` MP_TAC
        THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[CLOSED_IMP_BOREL_IN; COMPACT_IN_IMP_CLOSED_IN];
    ASM_SIMP_TAC[PUSHFORWARD_RESTRICT_MEASURE]];
   ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!n. n IN (s:num->bool) ==> f n IN principal_ideles(k:A ring) /\
                  f n IN group_carrier(unit_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC]) THEN
  (SUBGOAL_THEN `?N. measure_null m N /\
       (!i j y. i IN (s:num->bool) /\ j IN s /\ ~(i = j) /\
          y IN left_coset (unit_group(adele_ring(k:A ring)))
                 (group_inv (unit_group(adele_ring k)) (f i)) d /\
          y IN left_coset (unit_group(adele_ring k))
                 (group_inv (unit_group(adele_ring k)) (f j)) d ==> y IN N)`
                   (X_CHOOSE_THEN (mk_var("N",mk_fun_ty adt bool_ty))
                     STRIP_ASSUME_TAC)) THENL
  [(EXISTS_TAC `UNIONS {(if NUMFST p IN (s:num->bool) /\ NUMSND p IN s /\
    ~(NUMFST p = NUMSND p)
              then left_coset (unit_group(adele_ring(k:A ring)))
                     (group_inv (unit_group(adele_ring k)) (f(NUMFST p))) d
                       INTER
                   left_coset (unit_group(adele_ring k))
                     (group_inv (unit_group(adele_ring k)) (f(NUMSND p))) d
              else {}) | p IN (:num)}`) THEN
  (CONJ_TAC) THENL
   [(MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS) THEN
  (X_GEN_TAC `p:num` THEN COND_CASES_TAC THEN REWRITE_TAC[MEASURE_NULL_EMPTY])
    THEN
  (MP_TAC(ASSUME `fundamental_domain (principal_ideles(k:A ring))
    (group_mul(unit_group(adele_ring k))) m d`) THEN
      REWRITE_TAC[fundamental_domain; left_coset; ETA_AX]) THEN
  (SUBGOAL_THEN `!x h. group_setmul (unit_group(adele_ring(k:A ring))) {x} h =
                   IMAGE (group_mul (unit_group(adele_ring k)) x) h`
   (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[group_setmul] THEN SET_TAC[];
     ALL_TAC]) THEN
  (DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SMT_TAC[IN_SUBGROUP_INV; GROUP_INV_INV]);
    (REPEAT STRIP_TAC THEN REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    EXISTS_TAC `NUMPAIR i j` THEN ASM_REWRITE_TAC[NUMPAIR_DEST; IN_INTER])];
   ALL_TAC] THEN
  (SUBGOAL_THEN `left_invariant_measure (unit_group(adele_ring(k:A ring))) m`
    ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (unit_group(adele_ring(k:A ring)))
     (idele_topology k) m` THEN SIMP_TAC[haar_measure];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `measure_carrier m = group_carrier (unit_group(adele_ring(k:A
    ring)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC]) THEN
  (SUBGOAL_THEN `?g. !n. g n = if n IN (s:num->bool) then (K INTER left_coset
    (unit_group(adele_ring(k:A ring)))
       (group_inv (unit_group(adele_ring k)) (f n)) d) DIFF N else {}`
         (X_CHOOSE_TAC gv) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN MESON_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!n. n IN (s:num->bool) ==> left_coset
    (unit_group(adele_ring(k:A ring)))
       (group_inv (unit_group(adele_ring k)) (f n)) d IN measure_sets m`
         ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE;
     GROUP_INV]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!n.
    (g:num->(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))->bool) n
       IN measure_sets m /\ g n SUBSET K` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[MEASURE_SETS_DIFF; MEASURE_SETS_INTER;
       MEASURE_NULL_IMP_SETS]; SET_TAC[]];
      MESON_TAC[MEASURE_NULL_EMPTY; MEASURE_NULL_IMP_SETS; EMPTY_SUBSET]];
        ALL_TAC]) THEN
  (SUBGOAL_THEN `!n.
    (g:num->(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))->bool) n
       IN measure_finite m` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC kv THEN
     ASM_SMT_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!i j. ~(i = j) ==> DISJOINT
       ((g:num->(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))->bool) i) (g j)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN
     REWRITE_TAC[DISJOINT_EMPTY] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_DIFF; NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `real_summable (from 0) (\n. measure_value m
       ((g:num->(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))->bool) n))` ASSUME_TAC THENL
   [SUBGOAL_THEN `UNIONS
     {(g:num->(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))->bool) n
       | n IN (:num)} IN measure_finite m` ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC kv THEN REPEAT
       CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN ASM_SMT_TAC[];
         ASM_REWRITE_TAC[];
        REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN
          ASM_SMT_TAC[]];
      MP_TAC(ISPECL [mv; gv] MEASURE_FINITE_DISJOINT_UNIONS) THEN
      FIRST [ASM_REWRITE_TAC[] THEN NO_TAC; ASM_MESON_TAC[]]]; ALL_TAC]) THEN
  (SUBGOAL_THEN `?a. !n. a n = if n IN (s:num->bool) then left_coset
    (unit_group(adele_ring(k:A ring))) (f n)
       ((g:num->(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))->bool) n) else {}`
   (X_CHOOSE_THEN av (LABEL_TAC "adef")) THENL [REWRITE_TAC[GSYM SKOLEM_THM]
     THEN MESON_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!n.
    (a:num->(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))->bool) n
       IN measure_finite m /\ measure_value m (a n) = measure_value m (g n)`
         ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN USE_THEN "adef" (fun th -> REWRITE_TAC[th]) THEN
     COND_CASES_TAC THENL
     [MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`; mv;
       mk_comb(fv,`n:num`); mk_comb(gv,`n:num`)]
        LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[SUBSET_TRANS]; ASM_SMT_TAC[]];
      ASM_REWRITE_TAC[MEASURE_FINITE_EMPTY]]; ALL_TAC]) THEN
  (SUBGOAL_THEN `(\n. measure_value m
       ((a:num->(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))->bool) n)) =
       (\n. measure_value m (g n))` (LABEL_TAC "aeq") THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `UNIONS
    {(a:num->(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))->bool) n
       | n IN (:num)} IN measure_finite m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [mv; av; `real_infsum (from 0) (\n. measure_value m
       ((g:num->(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))->bool) n))`]
       MEASURE_VALUE_COUNTABLE_SUBADDITIVE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[];
        USE_THEN "aeq" (fun th -> REWRITE_TAC[th; REAL_SUMS_INFSUM]) THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]]];
      MESON_TAC[]]; ALL_TAC]) THEN
  (SUBGOAL_THEN `N SUBSET group_carrier(unit_group(adele_ring(k:A ring)))`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_NULL_IMP_SETS; MEASURE_SETS_SUBSET_CARRIER];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `!a t. a IN group_carrier(unit_group(adele_ring(k:A ring))) /\
    measure_null m t /\
       t SUBSET group_carrier(unit_group(adele_ring k))
       ==> measure_null m (left_coset (unit_group(adele_ring k)) a t)`
         ASSUME_TAC THENL
   [REWRITE_TAC[measure_null] THEN
     ASM_SMT_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE]; ALL_TAC]) THEN
  (SUBGOAL_THEN `measure_null m (UNIONS {(if n IN (s:num->bool)
       then left_coset (unit_group(adele_ring(k:A ring))) (f n) N else {}) | n
         IN (:num)})` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN X_GEN_TAC `n:num` THEN
     COND_CASES_TAC THEN
    REWRITE_TAC[MEASURE_NULL_EMPTY] THEN ASM_SMT_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!z t. left_coset (unit_group(adele_ring(k:A ring))) z t =
       IMAGE (group_mul (unit_group(adele_ring k)) z) t` ASSUME_TAC THENL
   [REWRITE_TAC[left_coset; group_setmul] THEN SET_TAC[]; ALL_TAC]) THEN
  (MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC
   `UNIONS
     {(a:num->(((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))->bool) n | n IN (:num)}
    UNION UNIONS {(if n IN (s:num->bool) then left_coset
      (unit_group(adele_ring(k:A ring))) (f n) N else {})
                  | n IN (:num)}` THEN REPEAT CONJ_TAC) THENL
  [(FIRST_ASSUM ACCEPT_TAC);
   (MATCH_MP_TAC MEASURE_FINITE_UNION THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC MEASURE_NULL_IMP_FINITE THEN
     FIRST_ASSUM ACCEPT_TAC]);
   (REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; UNIONS_GSPEC; IN_UNIV] THEN
     X_GEN_TAC xv THEN STRIP_TAC) THEN
  (MP_TAC(ASSUME `c SUBSET IMAGE (right_coset (unit_group(adele_ring(k:A
    ring))) (principal_ideles k)) K`) THEN
   REWRITE_TAC[SUBSET; IN_IMAGE] THEN
   DISCH_THEN(MP_TAC o SPEC `right_coset (unit_group(adele_ring(k:A ring)))
     (principal_ideles k) x`) THEN
   ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(X_CHOOSE_THEN yv
     STRIP_ASSUME_TAC)]) THEN
  (SUBGOAL_THEN `x IN group_carrier(unit_group(adele_ring(k:A ring))) /\
       y IN group_carrier(unit_group(adele_ring k))` STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBSET]; ALL_TAC]) THEN
  (SUBGOAL_THEN `group_div (unit_group(adele_ring(k:A ring))) x y IN
    principal_ideles k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RIGHT_COSET_EQ]; ALL_TAC]) THEN
  (SUBGOAL_THEN `?n. n IN (s:num->bool) /\ group_div (unit_group(adele_ring(k:A
    ring))) x y = f n`
   STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `group_mul (unit_group(adele_ring(k:A ring))) (f(n:num)) y = x`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `group_mul (unit_group(adele_ring(k:A ring))) (group_inv
    (unit_group(adele_ring k)) (f(n:num))) x
       = y` ASSUME_TAC THENL [FIRST_ASSUM(SUBST1_TAC o SYM) THEN
         ASM_SMT_TAC[]; ALL_TAC]) THEN
  (ASM_CASES_TAC
    `(y:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))
      IN N` THENL
   [DISJ2_TAC THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
     EXISTS_TAC yv THEN ASM_REWRITE_TAC[];
    DISJ1_TAC THEN EXISTS_TAC `n:num` THEN USE_THEN "adef" (fun th ->
      REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_INTER; IN_DIFF] THEN EXISTS_TAC yv THEN
      ASM_REWRITE_TAC[] THEN
    EXISTS_TAC xv THEN ASM_REWRITE_TAC[]])]);;
