(* ========================================================================= *)
(* Infinite Galois theory (Neukirch, Algebraic Number Theory,                *)
(* Chap. IV, section 1, Proposition (1.1), p. 262, and Theorem (1.2),        *)
(* pp. 263-264, and section 2, Example 1, p. 271). galois_group (k,l) h is a *)
(* subgroup of the symmetric group on ring_carrier l, so krull.ml's          *)
(* pointwise topology applies: krull_topology (k,l) h makes the Galois group *)
(* a topological group (TOPOLOGICAL_GROUP_KRULL_TOPOLOGY), a profinite group *)
(* for a normal extension (PROFINITE_GALOIS_GROUP) and a discrete one for a  *)
(* finite extension (KRULL_TOPOLOGY_FINITE_EXTENSION). For a Galois          *)
(* extension, finite or not, the finite Galois subextensions                 *)
(* finite_galois_subfields (k,l) h are directed and every finite subset of L *)
(* lies in one (galois.ml's FINITE_GALOIS_SUBFIELDS_FINITE). The closure of  *)
(* a subgroup H is Gal(L/L^H) (CLOSURE_OF_KRULL_TOPOLOGY_SUBGROUP), by       *)
(* galois.ml's finite Galois correspondence on a finite Galois subextension, *)
(* so the intermediate fields correspond to the closed subgroups             *)
(* (INFINITE_GALOIS_CORRESPONDENCE_KRULL), the finite ones to the open       *)
(* subgroups (OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE) and the Galois ones to    *)
(* the closed normal subgroups                                               *)
(* (INFINITE_GALOIS_CORRESPONDENCE_NORMAL_KRULL). Restriction to a finite    *)
(* Galois subextension e is a continuous epimorphism onto the discrete       *)
(* Gal(e/k) with open kernel Gal(L/e)                                        *)
(* (GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL), and the restrictions      *)
(* identify Gal(L/k), as a group and as a space, with the inverse limit of   *)
(* the Gal(e/k) (GALOIS_GROUP_INVERSE_LIMIT_KRULL). A compatible family of   *)
(* nonempty sets in the finite Gal(e/k) has a common                         *)
(* lift to Gal(L/k) (GALOIS_GROUP_COMPATIBLE_RESTRICTIONS, the compactness   *)
(* of the Krull topology). The results without topology, among them          *)
(* restriction to a normal subextension (GALOIS_GROUP_RESTRICTION_NORMAL),   *)
(* are in Library/galois.ml and Library/fieldtheory.ml.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 23 theorems of this file are kept.  *)

needs "Library/galois.ml";;
needs "FLT/krull.ml";;
needs "Multivariate/infinite_galois.ml";;

(* ------------------------------------------------------------------------- *)
(* The Krull topology. krull_topology (k,l) h is pointwise_topology on the   *)
(* carrier of galois_group (k,l) h, which that carrier generates in          *)
(* symmetric_group(ring_carrier l) (galois.ml's                              *)
(* SUBGROUP_GENERATED_GALOIS_GROUP), so krull.ml's                           *)
(* TOPOLOGICAL_GROUP_POINTWISE_TOPOLOGY applies. For a normal extension      *)
(* every orbit {f x | f IN Gal} is finite, a set of roots of the minimal     *)
(* polynomial of x (galois.ml's GALOIS_GROUP_ORBIT_FINITE), and a            *)
(* permutation of L that agrees on each finite set with some element of the  *)
(* Galois group is in it (galois.ml's GALOIS_GROUP_LOCAL), so krull.ml's     *)
(* PROFINITE_GROUP_POINTWISE_TOPOLOGY_LOCAL makes the Galois group profinite *)
(* (PROFINITE_GALOIS_GROUP; Neukirch's Proposition (1.1)). A subgroup is     *)
(* open iff it contains the pointwise stabilizer of a finite subset of L     *)
(* (OPEN_IN_KRULL_TOPOLOGY_SUBGROUP); Gal(L/s) is closed for every           *)
(* intermediate field s (CLOSED_IN_KRULL_TOPOLOGY_INTERMEDIATE); for a       *)
(* finite extension the topology is discrete                                 *)
(* (KRULL_TOPOLOGY_FINITE_EXTENSION). For a subset d of the Galois group     *)
(* with the subspace topology, an open set containing the identity contains  *)
(* the elements of d that fix some finite Galois subextension                *)
(* (KRULL_TOPOLOGY_SUBTOPOLOGY_OPEN_FINITE_GALOIS, by krull.ml's             *)
(* POINTWISE_TOPOLOGY_OPEN_SUBGROUPS and galois.ml's                         *)
(* FINITE_GALOIS_SUBFIELDS_FINITE).                                          *)
(* ------------------------------------------------------------------------- *)

let krull_topology = new_definition
 `krull_topology (k:A ring,l:B ring) (h:A->B) =
        pointwise_topology (group_carrier(galois_group(k,l) h))`;;

let TOPOLOGICAL_GROUP_KRULL_TOPOLOGY = prove
 (`!(h:A->B) k l.
        topological_group (galois_group(k,l) h) (krull_topology(k,l) h)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`ring_carrier(l:B ring)`;
                 `group_carrier(galois_group(k,l) (h:A->B))`]
                TOPOLOGICAL_GROUP_POINTWISE_TOPOLOGY) THEN
  REWRITE_TAC[GALOIS_GROUP_SUBGROUP; SUBGROUP_GENERATED_GALOIS_GROUP;
              krull_topology]);;

let PROFINITE_GALOIS_GROUP = prove
 (`!(h:A->B) k l.
        normal_extension(k,l) h
        ==> profinite_group (galois_group(k,l) h) (krull_topology(k,l) h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[krull_topology] THEN
  MP_TAC(ISPECL [`ring_carrier(l:B ring)`;
                 `group_carrier(galois_group(k,l) (h:A->B))`]
                PROFINITE_GROUP_POINTWISE_TOPOLOGY_LOCAL) THEN
  REWRITE_TAC[GALOIS_GROUP_SUBGROUP; SUBGROUP_GENERATED_GALOIS_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GALOIS_GROUP_ORBIT_FINITE; NORMAL_IMP_ALGEBRAIC_EXTENSION;
                 GALOIS_IMP_ALGEBRAIC_EXTENSION];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_LOCAL THEN
    ASM_REWRITE_TAC[]]);;

let OPEN_IN_KRULL_TOPOLOGY_SUBGROUP = prove
 (`!(h:A->B) k l H.
        H subgroup_of galois_group(k,l) h
        ==> (open_in (krull_topology(k,l) h) H <=>
             ?s. FINITE s /\ s SUBSET ring_carrier l /\
                 {f | f IN group_carrier(galois_group(k,l) h) /\
                      !x. x IN s ==> f x = x} SUBSET H)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[krull_topology] THEN
  MATCH_MP_TAC OPEN_IN_POINTWISE_TOPOLOGY_SUBGROUP THEN
  ASM_REWRITE_TAC[GALOIS_GROUP_SUBGROUP; SUBGROUP_GENERATED_GALOIS_GROUP]);;

let CLOSED_IN_KRULL_TOPOLOGY_INTERMEDIATE = prove
 (`!(h:A->B) k l s.
        s subfield_of l /\ IMAGE h (ring_carrier k) SUBSET s
        ==> closed_in (krull_topology(k,l) h)
             (group_carrier(galois_group(subfield_generated l s,l) I))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(subfield_generated l s,l) I) =
    {f | f IN group_carrier(galois_group(k,l) (h:A->B)) /\
         !x. x IN s ==> f x = x}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[IN_GALOIS_GROUP_INTERMEDIATE];
    REWRITE_TAC[krull_topology; CLOSED_IN_POINTWISE_STABILIZER]]);;

let KRULL_TOPOLOGY_FINITE_EXTENSION = prove
 (`!(h:A->B) k l.
        finite_extension(k,l) h
        ==> krull_topology(k,l) h =
            discrete_topology(group_carrier(galois_group(k,l) h))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_T1_SPACE_IMP_DISCRETE_TOPOLOGY THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP; krull_topology;
               TOPSPACE_POINTWISE_TOPOLOGY; HAUSDORFF_IMP_T1_SPACE;
               HAUSDORFF_SPACE_POINTWISE_TOPOLOGY]);;

let KRULL_TOPOLOGY_SUBTOPOLOGY_OPEN_FINITE_GALOIS = prove
 (`!(h:A->B) k l d u.
        galois_extension(k,l) h /\
        d SUBSET group_carrier(galois_group(k,l) h) /\
        open_in (subtopology (krull_topology(k,l) h) d) u /\ I IN u
        ==> ?e. e IN finite_galois_subfields(k,l) h /\
                {f | f IN d /\ !x. x IN e ==> f x = x} SUBSET u`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_IN_SUBTOPOLOGY]) THEN
  REWRITE_TAC[krull_topology] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(B->B)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ring_carrier l:B->bool`;
                 `group_carrier(galois_group(k,l) (h:A->B))`;
                 `w:(B->B)->bool`] POINTWISE_TOPOLOGY_OPEN_SUBGROUPS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GALOIS_GROUP_SUBGROUP] THEN ASM SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:B->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restriction to finite Galois subextensions and compactness. For e in      *)
(* finite_galois_subfields (k,l) h (galois.ml), two elements of the Galois   *)
(* group have the same restriction to e iff they agree on a finite set       *)
(* (galois.ml's FINITE_GALOIS_SUBFIELD_RESTRICTION_EQ), so restriction to e  *)
(* is continuous into the discrete Gal(e/k)                                  *)
(* (CONTINUOUS_MAP_KRULL_TOPOLOGY_RESTRICTION; a field extension is enough). *)
(* Restriction is the map \f x. if x IN e then f x else x of galois.ml's     *)
(* GALOIS_GROUP_RESTRICTION. Compactness: for a normal extension, if each e  *)
(* has a nonempty set S e of elements of Gal(e/k) and restriction maps S e'  *)
(* into S e for e SUBSET e', some element of Gal(l/k) restricts into every S *)
(* e (GALOIS_GROUP_COMPATIBLE_RESTRICTIONS): the preimages of the S e are    *)
(* closed, by the continuity of restriction, and have the finite             *)
(* intersection property, since finitely many e lie in a common one          *)
(* (galois.ml's FINITE_GALOIS_SUBFIELDS_UPPER_BOUNDS) and restriction to it  *)
(* is onto.                                                                  *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_KRULL_TOPOLOGY_RESTRICTION = prove
 (`!(h:A->B) k l e.
        field_extension(k,l) h /\ e IN finite_galois_subfields(k,l) h
        ==> continuous_map
             (krull_topology(k,l) h,
              discrete_topology
               (group_carrier(galois_group(k,subfield_generated l e) h)))
             (\f x. if x IN e then f x else x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e:B->bool`]
                FINITE_GALOIS_SUBFIELD_RESTRICTION_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e:B->bool`]
                GALOIS_GROUP_RESTRICTION_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT1) THEN
  REWRITE_TAC[CONTINUOUS_MAP_INTO_DISCRETE_TOPOLOGY_FIBRES] THEN
  REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `p:B->B` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN
  EXISTS_TAC
   `{g | g IN group_carrier(galois_group(k,l) (h:A->B)) /\
         !x. x IN b ==> g x = (f:B->B) x}` THEN
  ASM_SIMP_TAC[OPEN_IN_POINTWISE_TOPOLOGY_AGREE] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN
  X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Galois correspondence (Neukirch's Theorem (1.2)). For a subgroup H    *)
(* the fixed field L^H is an intermediate field (galois.ml's                 *)
(* FIXED_FIELD_GALOIS_SUBSET), and the closure of H is Gal(L/L^H)            *)
(* (CLOSURE_OF_KRULL_TOPOLOGY_SUBGROUP): an f fixing L^H, restricted to a    *)
(* finite Galois e containing a given finite set, fixes the fixed field of   *)
(* the restriction of H, so it is the restriction of an element of H by      *)
(* galois.ml's finite GALOIS_GROUP_FIXED_FIELD. Hence H is closed iff H =    *)
(* Gal(L/L^H) (CLOSED_IN_KRULL_TOPOLOGY_SUBGROUP), and with galois.ml's      *)
(* FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE the maps s |-> Gal(L/s) and H |->   *)
(* L^H are inverse bijections between the intermediate fields and the closed *)
(* subgroups (INFINITE_GALOIS_CORRESPONDENCE_KRULL). Gal(L/s) is open iff s  *)
(* is finite over k (OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE), and a closed      *)
(* subgroup is normal iff its fixed field is Galois over k                   *)
(* (INFINITE_GALOIS_CORRESPONDENCE_NORMAL_KRULL, from galois.ml's            *)
(* GALOIS_CORRESPONDENCE_NORMAL and GALOIS_EXTENSION_NORMAL_SUBGROUP, which  *)
(* hold for infinite extensions). An open normal subgroup U of the Galois    *)
(* group is Gal(c/e) for its fixed field e, a finite Galois level            *)
(* (GALOIS_GROUP_OPEN_NORMAL_LEVEL). If the Galois group acts on a set N at  *)
(* finite level, the elements fixing some finite set acting trivially, then  *)
(* its stabilizers are Galois-closed: an element fixing the fixed field of   *)
(* the stabilizer of x fixes x                                               *)
(* (GALOIS_ACTION_FINITE_LEVEL_CLOSED_STABILIZERS), since the stabilizer     *)
(* contains an open subgroup, so it is closed.                               *)
(* ------------------------------------------------------------------------- *)

let CLOSURE_OF_KRULL_TOPOLOGY_SUBGROUP = prove
 (`!(h:A->B) k l H.
        galois_extension(k,l) h /\ H subgroup_of galois_group(k,l) h
        ==> (krull_topology(k,l) h) closure_of H =
            group_carrier
             (galois_group(subfield_generated l (fixed_field l H),l) I)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `H:(B->B)->bool`]
                FIXED_FIELD_GALOIS_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  ASM_SIMP_TAC[krull_topology; CLOSURE_OF_POINTWISE_TOPOLOGY] THEN
  ASM_SIMP_TAC[EXTENSION; IN_ELIM_THM; IN_GALOIS_GROUP_INTERMEDIATE;
               IN_FIXED_FIELD] THEN
  X_GEN_TAC `f:B->B` THEN
  ASM_CASES_TAC `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `{x:B}`) THEN
    REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2] THEN
    ASM_MESON_TAC[];
    DISCH_TAC THEN X_GEN_TAC `t:B->bool` THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `t INTER ring_carrier(l:B ring)`]
                FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_SIMP_TAC[FINITE_INTER; INTER_SUBSET; IN_FINITE_GALOIS_SUBFIELDS] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e:B->bool`]
                GALOIS_GROUP_RESTRICTION_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `subfield_generated l (e:B->bool)`;
    `IMAGE (\(g:B->B) x. if x IN e then g x else x) H`]
   GALOIS_GROUP_FIXED_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `galois_group(k,l) (h:A->B)` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `(\x. if x IN e then (f:B->B) x else x) IN
    IMAGE (\(g:B->B) x. if x IN e then g x else x) H`
  MP_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) IN_GALOIS_GROUP_INTERMEDIATE o
      snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism
         (galois_group(k,l) (h:A->B),galois_group(k,subfield_generated l e) h)
         (\(g:B->B) x. if x IN e then g x else x)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `f:B->B` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_FIXED_FIELD; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
      X_GEN_TAC `y:B` THEN
      ASM_CASES_TAC `(y:B) IN e` THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THENL
   [FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B`) THEN
    SUBGOAL_THEN `(x:B) IN e` (fun th -> REWRITE_TAC[th]) THENL
     [ASM SET_TAC[]; MESON_TAC[]];
    SUBGOAL_THEN
     `(f:B->B) permutes ring_carrier l /\ (g:B->B) permutes ring_carrier l`
    MP_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; SUBSET];
      DISCH_THEN(CONJUNCTS_THEN
       (MP_TAC o SPEC `x:B` o CONJUNCT1 o GEN_REWRITE_RULE I [permutes])) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]]]);;

let CLOSED_IN_KRULL_TOPOLOGY_SUBGROUP = prove
 (`!(h:A->B) k l H.
        galois_extension(k,l) h /\ H subgroup_of galois_group(k,l) h
        ==> (closed_in (krull_topology(k,l) h) H <=>
             group_carrier
              (galois_group(subfield_generated l (fixed_field l H),l) I) =
             H)`,
  MESON_TAC[CLOSURE_OF_KRULL_TOPOLOGY_SUBGROUP; CLOSURE_OF_EQ]);;

let INFINITE_GALOIS_CORRESPONDENCE_KRULL = prove
 (`!(h:A->B) k l.
     galois_extension(k,l) h
     ==> (!H. H subgroup_of galois_group(k,l) h /\
              closed_in (krull_topology(k,l) h) H
              ==> fixed_field l H subfield_of l /\
                  IMAGE h (ring_carrier k) SUBSET fixed_field l H /\
                  group_carrier(galois_group
                    (subfield_generated l (fixed_field l H),l) I) = H) /\
         (!s. s subfield_of l /\ IMAGE h (ring_carrier k) SUBSET s
              ==> group_carrier(galois_group(subfield_generated l s,l) I)
                  subgroup_of galois_group(k,l) h /\
                  closed_in (krull_topology(k,l) h)
                   (group_carrier(galois_group(subfield_generated l s,l) I)) /\
                  fixed_field l
                   (group_carrier(galois_group(subfield_generated l s,l) I)) =
                  s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[GSYM CLOSED_IN_KRULL_TOPOLOGY_SUBGROUP] THEN
    MATCH_MP_TAC FIXED_FIELD_GALOIS_SUBSET THEN
    ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION; SUBGROUP_OF_IMP_SUBSET];
    ASM_SIMP_TAC[GALOIS_GROUP_INTERMEDIATE_SUBGROUP;
                 CLOSED_IN_KRULL_TOPOLOGY_INTERMEDIATE] THEN
    ASM_MESON_TAC[FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE]]);;

let OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE = prove
 (`!(h:A->B) k l s.
        galois_extension(k,l) h /\
        s subfield_of l /\ IMAGE h (ring_carrier k) SUBSET s
        ==> (open_in (krull_topology(k,l) h)
              (group_carrier(galois_group(subfield_generated l s,l) I)) <=>
             finite_extension(k,subfield_generated l s) h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  ASM_SIMP_TAC[OPEN_IN_KRULL_TOPOLOGY_SUBGROUP;
               GALOIS_GROUP_INTERMEDIATE_SUBGROUP] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `t:B->bool`]
                  FINITE_GALOIS_SUBFIELDS_FINITE) THEN
    ASM_REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(s:B->bool) SUBSET e` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`]
                    FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE) THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e:B->bool`]
                    FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      MP_TAC(ISPECL
       [`l:B ring`;
        `group_carrier(galois_group(subfield_generated l (e:B->bool),l) I)`;
        `group_carrier(galois_group(subfield_generated l (s:B->bool),l) I)`]
       FIXED_FIELD_ANTIMONO) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      TRANS_TAC SUBSET_TRANS
       `{f | f IN group_carrier(galois_group(k,l) (h:A->B)) /\
             !x. x IN t ==> f x = x}` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; IN_GALOIS_GROUP_INTERMEDIATE] THEN
      ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `s:B->bool`; `e:B->bool`]
                  SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (e:B->bool)`;
                   `s:B->bool`] FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`]
                FINITE_EXTENSION_SUBFIELD_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET_TRANS]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; IN_GALOIS_GROUP_INTERMEDIATE] THEN
  X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET fixed_field l {f:B->B}` MP_TAC THENL
   [UNDISCH_THEN
     `ring_carrier(subfield_generated l
        (IMAGE (h:A->B) (ring_carrier k) UNION b)) = s`
     (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_FIXED_FIELD;
                  IN_SING; FORALL_UNWIND_THM2] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[GALOIS_GROUP_FIXES]] THEN
        UNDISCH_TAC `ring_monomorphism(k:A ring,l:B ring) h` THEN
        REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
        ASM_MESON_TAC[];
        ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]];
      MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
      ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
      ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; ring_endomorphism]];
    REWRITE_TAC[SUBSET; IN_FIXED_FIELD; IN_SING; FORALL_UNWIND_THM2] THEN
    MESON_TAC[]]);;

let INFINITE_GALOIS_CORRESPONDENCE_NORMAL_KRULL = prove
 (`!(h:A->B) k l H.
        galois_extension(k,l) h /\ H subgroup_of galois_group(k,l) h /\
        closed_in (krull_topology(k,l) h) H
        ==> (H normal_subgroup_of galois_group(k,l) h <=>
             galois_extension(k,subfield_generated l (fixed_field l H)) h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
                INFINITE_GALOIS_CORRESPONDENCE_KRULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `H:(B->B)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `fixed_field l (H:(B->B)->bool)`]
                  GALOIS_EXTENSION_NORMAL_SUBGROUP) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `fixed_field l (H:(B->B)->bool)`]
                  GALOIS_CORRESPONDENCE_NORMAL) THEN
    ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION]]);;

let GALOIS_GROUP_OPEN_NORMAL_LEVEL = prove
 (`!(j:B->C) k c U.
        galois_extension(k,c) j /\
        U normal_subgroup_of galois_group(k,c) j /\
        open_in (krull_topology(k,c) j) U
        ==> fixed_field c U IN finite_galois_subfields(k,c) j /\
            group_carrier(galois_group(subfield_generated c
              (fixed_field c U),c) I) = U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `closed_in (krull_topology(k:B ring,c:C ring) (j:B->C)) U`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `galois_group(k:B ring,c:C ring) j` THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`]
    INFINITE_GALOIS_CORRESPONDENCE_KRULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `U:(C->C)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`;
                   `fixed_field (c:C ring) (U:(C->C)->bool)`]
      OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `U:(C->C)->bool`]
      INFINITE_GALOIS_CORRESPONDENCE_NORMAL_KRULL) THEN
    ASM_REWRITE_TAC[]]);;

let GALOIS_ACTION_FINITE_LEVEL_CLOSED_STABILIZERS = prove
 (`!(h:A->B) k l N (act:(B->B)->X->X).
        galois_extension(k,l) h /\
        group_action (galois_group(k,l) h) N act /\
        (?s. FINITE s /\ s SUBSET ring_carrier l /\
             !g. g IN group_carrier(galois_group(k,l) h) /\
                 (!x. x IN s ==> g x = x)
                 ==> !y. y IN N ==> act g y = y)
        ==> !x g. x IN N /\ g IN group_carrier(galois_group(k,l) h) /\
                  (!y. y IN fixed_field l
                             {f | f IN group_carrier(galois_group(k,l) h) /\
                                  act f x = x}
                       ==> g y = y)
                  ==> act g x = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY X_GEN_TAC [`x:X`; `g:B->B`] THEN STRIP_TAC THEN
  ABBREV_TAC
   `H = {f | f IN group_carrier(galois_group(k,l) (h:A->B)) /\
             (act:(B->B)->X->X) f x = x}` THEN
  SUBGOAL_THEN
   `!f. f IN H <=> f IN group_carrier(galois_group(k,l) (h:A->B)) /\
                   (act:(B->B)->X->X) f x = x`
  ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `H subgroup_of galois_group(k,l) (h:A->B)` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[GSYM group_stabilizer] THEN
    MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
    EXISTS_TAC `N:X->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open_in (krull_topology(k,l) (h:A->B)) (H:(B->B)->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[OPEN_IN_KRULL_TOPOLOGY_SUBGROUP] THEN
    EXISTS_TAC `s:B->bool` THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "H" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `closed_in (krull_topology(k,l) (h:A->B)) (H:(B->B)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `galois_group(k,l) (h:A->B)` THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1(MATCH_MP INFINITE_GALOIS_CORRESPONDENCE_KRULL
    (ASSUME `galois_extension(k,l) (h:A->B)`))) THEN
  DISCH_THEN(MP_TAC o SPEC `H:(B->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:B->B) IN H` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`h:A->B`; `g:B->B`; `k:A ring`; `l:B ring`;
                   `fixed_field (l:B ring) H`]
      IN_GALOIS_GROUP_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Restriction and the inverse limit (Neukirch, Chap. IV, section 2,         *)
(* Example 1, p. 271). For e in finite_galois_subfields (k,l) h, restriction *)
(* is a continuous epimorphism onto the discrete Gal(e/k) whose kernel is    *)
(* the open normal subgroup Gal(L/e)                                         *)
(* (GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL); the surjectivity is       *)
(* galois.ml's GALOIS_GROUP_RESTRICTION, from the extension of               *)
(* k-homomorphisms in a normal extension (GALOIS_GROUP_EXTEND_HOMOMORPHISM), *)
(* and Gal(e/k) = Gal(L/k)/Gal(L/e) is GALOIS_GROUP_QUOTIENT. The            *)
(* restrictions f |-> (f|e)_e identify Gal(L/k) with the inverse limit       *)
(* (profinite.ml's inverse_limit_group) of the Gal(e/k) under restriction,   *)
(* as groups and, with the product of the discrete topologies, as spaces     *)
(* (GALOIS_GROUP_INVERSE_LIMIT_KRULL): a compatible family glues to a        *)
(* permutation of L that is locally in the Galois group (galois.ml's         *)
(* GALOIS_GROUP_LOCAL), and a continuous bijection from the compact Gal(L/k) *)
(* onto a Hausdorff space is a homeomorphism. For e SUBSET eF SUBSET e' with *)
(* e' a finite Galois level over e, the index of Gal(k/eF) in Gal(k/e) is    *)
(* that of Gal(e'/eF) in Gal(e'/e) (GALOIS_GROUP_INTERMEDIATE_LEVEL_INDEX).  *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL = prove
 (`!(h:A->B) k l e.
        galois_extension(k,l) h /\ e IN finite_galois_subfields(k,l) h
        ==> group_epimorphism
             (galois_group(k,l) h,galois_group(k,subfield_generated l e) h)
             (\f x. if x IN e then f x else x) /\
            continuous_map
             (krull_topology(k,l) h,
              discrete_topology
               (group_carrier(galois_group(k,subfield_generated l e) h)))
             (\f x. if x IN e then f x else x) /\
            group_kernel
             (galois_group(k,l) h,galois_group(k,subfield_generated l e) h)
             (\f x. if x IN e then f x else x) =
            group_carrier(galois_group(subfield_generated l e,l) I) /\
            group_carrier(galois_group(subfield_generated l e,l) I)
            normal_subgroup_of galois_group(k,l) h /\
            open_in (krull_topology(k,l) h)
                    (group_carrier(galois_group(subfield_generated l e,l) I))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_KRULL_TOPOLOGY_RESTRICTION;
               GALOIS_IMP_FIELD_EXTENSION] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e:B->bool`]
                GALOIS_GROUP_RESTRICTION) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN
  ASM_MESON_TAC[group_epimorphism]);;

let GALOIS_GROUP_INTERMEDIATE_LEVEL_INDEX = prove
 (`!(k:A ring) e e' eF.
        galois_extension(subfield_generated k e,k) I /\
        e' IN finite_galois_subfields(subfield_generated k e,k) I /\
        e subfield_of k /\ eF subfield_of k /\ e SUBSET eF /\ eF SUBSET e'
        ==> CARD {left_coset (galois_group(subfield_generated k e,k) I) g
                    (group_carrier(galois_group(subfield_generated k
                                                eF,k) I)) |g|
                  g IN group_carrier(galois_group(subfield_generated
                                                  k e,k) I)} =
            CARD {left_coset
                  (galois_group(subfield_generated (k:A ring) e,
                                subfield_generated k e') I) g
                    (group_carrier(galois_group(subfield_generated k eF,
                                                subfield_generated k e') I)) |g|
                  g IN group_carrier
                    (galois_group(subfield_generated (k:A ring) e,
                                  subfield_generated k e') I)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
              [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  MP_TAC(ISPECL [`I:A->A`; `(subfield_generated (k:A ring) e)`; `k:A ring`;
                 `e':A->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "EPI" o CONJUNCT1) THEN
  SUBGOAL_THEN `subfield_generated (subfield_generated (k:A ring) e') eF =
                subfield_generated (k:A ring) eF` (LABEL_TAC "SG") THENL
   [MP_TAC(ISPECL [`k:A ring`; `e':A->bool`; `eF:A->bool`]
           SUBFIELD_GENERATED_SUBFIELD_GENERATED) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN
                    SUBST1_TAC] THEN
    AP_TERM_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subfield_generated (k:A ring) e) = e /\
                ring_carrier (subfield_generated (k:A ring) e') = e' /\
                ring_carrier(subfield_generated (k:A ring) eF) = eF`
                  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(galois_group(subfield_generated (k:A ring) eF,
                                           (subfield_generated (k:A ring) e'))
                              I) subgroup_of (galois_group(subfield_generated
                                                           (k:A ring) e,
                                                           subfield_generated k
                                                           e') I)`
  ASSUME_TAC THENL
   [USE_THEN "SG" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC
    GALOIS_GROUP_INTERMEDIATE_SUBGROUP THEN
    ASM_REWRITE_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_EQ; IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(galois_group(subfield_generated (k:A ring) eF,k)
                              I) subgroup_of
                galois_group((subfield_generated (k:A ring) e),k) I`
                  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_INTERMEDIATE_SUBGROUP THEN
    ASM_REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{g | g IN group_carrier(galois_group((subfield_generated
                                          (k:A ring) e),k) I) /\
         (\f:A->A x. if x IN e' then f x else x) g IN
         group_carrier(galois_group(subfield_generated (k:A ring) eF,
                                    (subfield_generated (k:A ring) e')) I)} =
    group_carrier(galois_group(subfield_generated k eF,k) I)`
      (LABEL_TAC "PRE") THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `g:A->A` THEN
    SUBGOAL_THEN `g IN
                  group_carrier(galois_group((subfield_generated
                                              (k:A ring) e),k) I)
                  ==> (\f:A->A x. if x IN e' then f x else x) g IN group_carrier
                    (galois_group(subfield_generated (k:A ring) e,
                                  subfield_generated k e') I)` MP_TAC THENL
     [USE_THEN "EPI" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                      [group_homomorphism] o
        CONJUNCT1 o GEN_REWRITE_RULE I [group_epimorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
    SUBGOAL_THEN `(!x:A. x IN eF ==> x IN e') /\ (!x:A. x IN e ==> x IN eF)`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group((subfield_generated (k:A ring) e),k) (I:A->A)`;
                 `(galois_group(subfield_generated (k:A ring) e,
                                subfield_generated k e') I)`;
                 `\f:A->A x. if x IN e' then f x else x`;
                 `group_carrier(galois_group(subfield_generated (k:A ring) eF,
                                             (subfield_generated
                                              (k:A ring) e')) I)`]
    CARD_EQ_GROUP_COSETS_PREIMAGE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "PRE" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`galois_group((subfield_generated (k:A ring) e),k) (I:A->A)`;
                 `group_carrier(galois_group(subfield_generated
                                             (k:A ring) eF,k) I)`]
    CARD_EQ_LEFT_COSETS_GROUP_COSETS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`(galois_group(subfield_generated (k:A ring) e,
                                subfield_generated k e') I)`;
                 `group_carrier(galois_group(subfield_generated (k:A ring) eF,
                                             (subfield_generated
                                              (k:A ring) e')) I)`]
    CARD_EQ_LEFT_COSETS_GROUP_COSETS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `FINITE
                {left_coset (galois_group(subfield_generated (k:A ring) e,
                                          subfield_generated k e') I) g
                    (group_carrier(galois_group(subfield_generated (k:A ring)
                                                eF,(subfield_generated
                                                    (k:A ring) e')) I)) |g|
                  g IN group_carrier
                    (galois_group(subfield_generated (k:A ring) e,
                                  subfield_generated k e') I)}` ASSUME_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    MATCH_MP_TAC FINITE_GALOIS_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[CARD_EQ_CARD; CARD_FINITE_CONG; CARD_EQ_TRANS; CARD_EQ_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Adjoining a root of unity. If l is generated over k by an element z of    *)
(* order n > 1 and the Galois group is finite, it has fewer than n elements  *)
(* (GALOIS_GROUP_ROOT_OF_UNITY_CARD_LT), as g |-> g(z) maps it injectively   *)
(* into the n-th roots of unity other than 1. So for z of order n > 1 in l   *)
(* and a subfield e, e(z) is finite Galois over e of degree less than n      *)
(* (EXTENSION_DEGREE_ROOT_OF_UNITY_LT).                                      *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_ROOT_OF_UNITY_CARD_LT = prove
 (`!k (l:A ring) z n.
        field l /\ z IN ring_carrier l /\ ring_order l z = n /\ 1 < n /\
        subfield_generated l (IMAGE I (ring_carrier k) UNION {z}) = l /\
        FINITE(group_carrier(galois_group(k,l) I))
        ==> CARD(group_carrier(galois_group(k,l) I)) < n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow l (z:A) n = ring_1 l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `z:A`; `n:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN ASM_ARITH_TAC;
    DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE] o
               CONJUNCT2)] THEN
  SUBGOAL_THEN
   `!f g. f IN group_carrier(galois_group(k,l) I) /\
          g IN group_carrier(galois_group(k,l) I) /\
          (f:A->A) z = g z ==> f = g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_EQ_ON_GENERATORS THEN
    MAP_EVERY EXISTS_TAC [`I:A->A`; `k:A ring`; `l:A ring`; `{z:A}`] THEN
    ASM_REWRITE_TAC[IN_SING] THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\f:A->A. f z) (group_carrier(galois_group(k,l) I)) SUBSET
    {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l} DELETE ring_1 l`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DELETE; IN_ELIM_THM] THEN
    X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:A->A) z IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`z:A`; `n:num`] (MATCH_MP RING_HOMOMORPHISM_POW
        (ASSUME `ring_homomorphism(l,l) (f:A->A)`))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      SUBGOAL_THEN `(z:A) = ring_1 l` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_1] THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN UNDISCH_TAC `ring_order l (z:A) = n` THEN
        ASM_REWRITE_TAC[RING_ORDER_1] THEN ASM_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\f:A->A. f z`; `group_carrier(galois_group(k,l) (I:A->A))`]
    CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC LET_TRANS THEN
  EXISTS_TAC
   `CARD({x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l} DELETE
         ring_1 (l:A ring))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[FINITE_DELETE];
    ASM_SIMP_TAC[CARD_DELETE; IN_ELIM_THM; RING_1; RING_POW_ONE] THEN
    ASM_ARITH_TAC]);;

let EXTENSION_DEGREE_ROOT_OF_UNITY_LT = prove
 (`!l e (z:A) n.
        field l /\ e subfield_of l /\ z IN ring_carrier l /\
        ring_order l z = n /\ 1 < n
        ==> finite_extension(subfield_generated l e,
                             subfield_generated l (z INSERT e)) I /\
            galois_extension(subfield_generated l e,
                             subfield_generated l (z INSERT e)) I /\
            extension_degree(subfield_generated l e,
                             subfield_generated l (z INSERT e)) I < n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow l (z:A) n = ring_1 l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `e:A->bool`; `z:A`; `n:num`]
    CYCLOTOMIC_EXTENSION_ABELIAN_INTERMEDIATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (e:A->bool)`;
                 `subfield_generated l ((z:A) INSERT e)`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GALOIS_GROUP_ROOT_OF_UNITY_CARD_LT THEN
  EXISTS_TAC `z:A` THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(subfield_generated l (z INSERT e))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_ORDER_SUBFIELD_GENERATED;
               CARD_GALOIS_GROUP_LE; CARRIER_SUBFIELD_GENERATED_SUBFIELD;
               IMAGE_I] THEN
  REWRITE_TAC[SET_RULE `e UNION {z:A} = z INSERT e`] THEN
  REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT]);;

(* ------------------------------------------------------------------------- *)
(* Galois extensions of prime degree: composita and injectivity. For         *)
(* subfields e SUBSET m, t of l with m/e of prime degree p and t/e finite of *)
(* degree prime to p, m INTER t = e (SUBFIELD_INTER_PRIME_DEGREE); if m/e is *)
(* Galois, the compositum m t is Galois of degree p over t, by natural       *)
(* irrationalities (GALOIS_COMPOSITUM_PRIME_DEGREE). If m1/e is Galois of    *)
(* degree p, m2/e has degree p, both lie in a finite extension N of e and    *)
(* p^2 does not divide [N:e], then m1 SUBSET m2                              *)
(* (GALOIS_PRIME_DEGREE_SUBFIELD_SUBSET), so m1 = m2 when both are Galois    *)
(* (GALOIS_PRIME_DEGREE_SUBFIELDS_EQ).                                       *)
(* ------------------------------------------------------------------------- *)

let SUBFIELD_INTER_PRIME_DEGREE = prove
 (`!(l:A ring) e m t p.
        field l /\ e subfield_of l /\ m subfield_of l /\ t subfield_of l /\
        e SUBSET m /\ e SUBSET t /\ prime p /\
        field_extension(subfield_generated l e,subfield_generated l m) I /\
        extension_degree(subfield_generated l e,subfield_generated l m) I = p /\
        finite_extension(subfield_generated l e,subfield_generated l t) I /\
        ~(p divides
          extension_degree(subfield_generated l e,subfield_generated l t) I)
        ==> m INTER t = e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated l m) (m INTER t) =
    subfield_generated l (m INTER t:A->bool) /\
    subfield_generated (subfield_generated l t) (m INTER t) =
    subfield_generated l (m INTER t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (e:A->bool)`;
                 `subfield_generated l (m:A->bool)`; `m INTER t:A->bool`]
    EXTENSION_DEGREE_SUBFIELD_GENERATED_DIVIDES) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (e:A->bool)`;
                 `subfield_generated l (t:A->bool)`; `m INTER t:A->bool`]
    EXTENSION_DEGREE_SUBFIELD_GENERATED_DIVIDES) THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; IMAGE_I; SUBSET_INTER;
               FINITE_IMP_FIELD_EXTENSION] THEN
  ABBREV_TAC
   `d = extension_degree(subfield_generated l e,
                         subfield_generated l (m INTER t)) (I:A->A)` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `d = 1` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `prime p`)) THEN
    REWRITE_TAC[prime] THEN
    DISCH_THEN(MP_TAC o SPEC `d:num` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `~(p divides
        extension_degree(subfield_generated l e,subfield_generated l t)
          (I:A->A))` THEN
    UNDISCH_TAC
     `d divides
      extension_degree(subfield_generated l e,subfield_generated l t)
        (I:A->A)` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "d" THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (e:A->bool)`;
                 `subfield_generated l (m INTER t:A->bool)`]
    EXTENSION_DEGREE_EQ_1) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD; IMAGE_I; SUBSET_INTER];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; IMAGE_I;
               SUBFIELD_OF_INTER] THEN
  MESON_TAC[]);;

let GALOIS_COMPOSITUM_PRIME_DEGREE = prove
 (`!(l:A ring) e m t p.
        field l /\ e subfield_of l /\ m subfield_of l /\ t subfield_of l /\
        e SUBSET m /\ e SUBSET t /\ prime p /\
        galois_extension(subfield_generated l e,subfield_generated l m) I /\
        extension_degree(subfield_generated l e,subfield_generated l m) I = p /\
        finite_extension(subfield_generated l e,subfield_generated l t) I /\
        ~(p divides
          extension_degree(subfield_generated l e,subfield_generated l t) I)
        ==> m INTER t = e /\
            finite_extension(subfield_generated l e,subfield_generated l m) I /\
            finite_extension(subfield_generated l t,
                             subfield_generated l (m UNION t)) I /\
            galois_extension(subfield_generated l t,
                             subfield_generated l (m UNION t)) I /\
            extension_degree(subfield_generated l t,
                             subfield_generated l (m UNION t)) I = p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN
   `finite_extension(subfield_generated l e,subfield_generated l m) (I:A->A)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[EXTENSION_DEGREE_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `m INTER t = (e:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_INTER_PRIME_DEGREE THEN
    MAP_EVERY EXISTS_TAC [`l:A ring`; `p:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (e:A->bool)`; `l:A ring`;
                 `m:A->bool`; `t:A->bool`] GALOIS_COMPOSITUM_DEGREE) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (e:A->bool)`; `l:A ring`;
                 `m:A->bool`; `t:A->bool`] GALOIS_COMPOSITUM) THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; IMAGE_I]);;

let GALOIS_PRIME_DEGREE_SUBFIELD_SUBSET = prove
 (`!(l:A ring) e m1 m2 N p.
        field l /\ e subfield_of l /\ m1 subfield_of l /\ m2 subfield_of l /\
        N subfield_of l /\ e SUBSET m1 /\ e SUBSET m2 /\
        m1 SUBSET N /\ m2 SUBSET N /\ prime p /\
        galois_extension(subfield_generated l e,subfield_generated l m1) I /\
        extension_degree(subfield_generated l e,subfield_generated l m1) I =
          p /\
        extension_degree(subfield_generated l e,subfield_generated l m2) I =
          p /\
        finite_extension(subfield_generated l e,subfield_generated l N) I /\
        ~(p EXP 2 divides
          extension_degree(subfield_generated l e,subfield_generated l N) I)
        ==> m1 SUBSET m2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t:A->bool. s subfield_of l /\ s SUBSET t
                  ==> field_extension(subfield_generated l s,
                                      subfield_generated l t) I`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD; IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension(subfield_generated l e,subfield_generated l m1) (I:A->A)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[EXTENSION_DEGREE_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (e:A->bool)`; `l:A ring`;
                 `m1:A->bool`; `m2:A->bool`] GALOIS_COMPOSITUM_DEGREE) THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; IMAGE_I] THEN
  ABBREV_TAC
   `d = extension_degree(subfield_generated l (m1 INTER m2),
                         subfield_generated l m1) (I:A->A)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(d:num) divides p` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `p * d divides
                extension_degree(subfield_generated l e,subfield_generated l N)
                  (I:A->A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `I:A->A`; `subfield_generated l (e:A->bool)`;
                   `subfield_generated l (m2:A->bool)`;
                   `subfield_generated l (m1 UNION m2:A->bool)`]
      EXTENSION_DEGREE_TOWER_LAW) THEN
    ASM_SIMP_TAC[SUBSET_UNION; I_O_ID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (e:A->bool)`;
                   `subfield_generated l (N:A->bool)`; `m1 UNION m2:A->bool`]
      EXTENSION_DEGREE_SUBFIELD_GENERATED_DIVIDES) THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 IMAGE_I] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `subfield_generated (subfield_generated l N) (m1 UNION m2) =
      subfield_generated l (m1 UNION m2:A->bool)`
    (fun th -> SIMP_TAC[th]) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; UNION_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `d = 1` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `prime p`)) THEN
    REWRITE_TAC[prime] THEN
    DISCH_THEN(MP_TAC o SPEC `d:num` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `~(p EXP 2 divides
        extension_degree(subfield_generated l e,subfield_generated l N)
          (I:A->A))` THEN
    UNDISCH_TAC
     `p * d divides
      extension_degree(subfield_generated l e,subfield_generated l N)
        (I:A->A)` THEN
    ASM_REWRITE_TAC[EXP_2] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "d" THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated l (m1 INTER m2:A->bool)`;
                 `subfield_generated l (m1:A->bool)`]
                   EXTENSION_DEGREE_EQ_1) THEN
  ASM_SIMP_TAC[SUBFIELD_OF_INTER; INTER_SUBSET] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; IMAGE_I;
               SUBFIELD_OF_INTER] THEN
  SET_TAC[]);;

let GALOIS_PRIME_DEGREE_SUBFIELDS_EQ = prove
 (`!(l:A ring) e m1 m2 N p.
        field l /\ e subfield_of l /\ m1 subfield_of l /\ m2 subfield_of l /\
        N subfield_of l /\ e SUBSET m1 /\ e SUBSET m2 /\
        m1 SUBSET N /\ m2 SUBSET N /\ prime p /\
        galois_extension(subfield_generated l e,subfield_generated l m1) I /\
        extension_degree(subfield_generated l e,subfield_generated l m1) I =
          p /\
        galois_extension(subfield_generated l e,subfield_generated l m2) I /\
        extension_degree(subfield_generated l e,subfield_generated l m2) I =
          p /\
        finite_extension(subfield_generated l e,subfield_generated l N) I /\
        ~(p EXP 2 divides
          extension_degree(subfield_generated l e,subfield_generated l N) I)
        ==> m1 = m2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC GALOIS_PRIME_DEGREE_SUBFIELD_SUBSET THEN
  MAP_EVERY EXISTS_TAC [`l:A ring`; `e:A->bool`; `N:A->bool`; `p:num`] THEN
  ASM_REWRITE_TAC[]);;
