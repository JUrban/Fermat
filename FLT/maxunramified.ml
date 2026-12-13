(* ========================================================================= *)
(* The maximal extension of a number field unramified outside a set of       *)
(* primes, and Mazur's p-finiteness condition for its Galois group (Mazur,   *)
(* Deformation theory of Galois representations, in                          *)
(* Cornell-Silverman-Stevens, ch. VIII, section 1, pp. 246-247). Let k be a  *)
(* number field, l a Galois extension of k, for example an algebraic closure *)
(* (NUMBER_FIELD_ALGEBRAIC_CLOSURE_GALOIS), and S a set of nonzero primes of *)
(* O_k. A subextension e is unramified outside S (unramified_outside) if     *)
(* every other nonzero prime of O_k is unramified in subfield_generated l e  *)
(* (ANT's textbook unramified; for number fields the same as ANT's           *)
(* weakly_unramified: UNRAMIFIED_OUTSIDE_WEAKLY_UNRAMIFIED and               *)
(* MAXIMAL_UNRAMIFIED_OUTSIDE_WEAKLY_UNRAMIFIED, below). The base h(k) is    *)
(* (UNRAMIFIED_OUTSIDE_BASE), and the property passes to subfields of a      *)
(* finite extension (UNRAMIFIED_OUTSIDE_SUBFIELD, by the tower law for       *)
(* ramification indices) and to composita of finite Galois ones              *)
(* (UNRAMIFIED_OUTSIDE_COMPOSITUM): an element of an inertia group of the    *)
(* compositum restricts into the inertia groups of the factors, which are    *)
(* trivial (INERTIA_GROUP_UNRAMIFIED_SUBFIELD, from                          *)
(* NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP). So K_S, the union of the finite   *)
(* Galois subextensions unramified outside S (maximal_unramified_outside),   *)
(* is a subfield containing h(k) (MAXIMAL_UNRAMIFIED_OUTSIDE), Galois over k *)
(* (GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE), and its finite subextensions are     *)
(* those lying in a finite Galois subextension unramified outside S          *)
(* (MAXIMAL_UNRAMIFIED_OUTSIDE_SUBEXTENSION,                                 *)
(* MAXIMAL_UNRAMIFIED_OUTSIDE_FINITE_GALOIS). G_{K,S} is                     *)
(* galois_group(k,subfield_generated l K_S) h with the Krull topology: it is *)
(* profinite (PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE), its open subgroups *)
(* are the Gal(K_S/E) for the finite subextensions E of K_S                  *)
(* (OPEN_IN_KRULL_TOPOLOGY_UNRAMIFIED_OUTSIDE), and restriction makes it the *)
(* quotient of Gal(l/k) by Gal(l/K_S)                                        *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION). Mazur's p-finiteness       *)
(* condition for G_{K,S} reduces to arithmetic: it holds if each finite      *)
(* subextension E of K_S has only finitely many Galois extensions of degree  *)
(* p inside K_S (P_FINITENESS_CONDITION_UNRAMIFIED_OUTSIDE), in particular   *)
(* under the Hermite-Minkowski statement that l has only finitely many       *)
(* subextensions of each degree over k unramified outside S                  *)
(* (P_FINITENESS_CONDITION_UNRAMIFIED_OUTSIDE_BOUNDED_DEGREE). With          *)
(* PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE these are the hypotheses on the *)
(* group in MAZUR_CONTINUOUS_UNIVERSAL_DEFORMATION_PFINITE (contmazur.ml).   *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 10 theorems of this file are kept.   *)

needs "ANT/nf_decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/unramified_outside.ml";;
needs "FLT/infgalois.ml";;
needs "FLT/pfiniteness.ml";;

(* ------------------------------------------------------------------------- *)
(* Unramified outside S for number fields: unramified_outside and            *)
(* maximal_unramified_outside (ANT/unramified_outside.ml) go through ANT's   *)
(* textbook unramified. For a number field k it agrees with ANT's            *)
(* weakly_unramified at every nonzero prime of O_k (ANT/splitting_types.ml's *)
(* NUMBER_FIELD_UNRAMIFIED_EQ_WEAKLY_UNRAMIFIED), so a finite Galois         *)
(* subextension is unramified outside S iff every nonzero prime of O_k       *)
(* outside S is weakly_unramified in it                                      *)
(* (UNRAMIFIED_OUTSIDE_WEAKLY_UNRAMIFIED), and K_S is the union of those     *)
(* subextensions (MAXIMAL_UNRAMIFIED_OUTSIDE_WEAKLY_UNRAMIFIED).             *)
(* ------------------------------------------------------------------------- *)

let UNRAMIFIED_OUTSIDE_WEAKLY_UNRAMIFIED = prove
 (`!(h:A->B) k l S e.
        number_field k /\ field_extension(k,l) h /\
        e IN finite_galois_subfields(k,l) h
        ==> (unramified_outside (k,l) h S e <=>
             !p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                 ~(p IN S)
                 ==> weakly_unramified
                      (ring_of_integers k,
                       ring_of_integers(subfield_generated l e)) h p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[unramified_outside] THEN
  MATCH_MP_TAC(MESON[]
   `(!p:A->bool. P p ==> (Q p <=> R p))
    ==> ((!p. P p ==> Q p) <=> (!p. P p ==> R p))`) THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC NUMBER_FIELD_UNRAMIFIED_EQ_WEAKLY_UNRAMIFIED THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e:B->bool`]
    FINITE_SUBEXTENSION_NUMBER_FIELD) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[field_extension]) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; NUMBER_FIELD_IMP_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Galois group G_{K,S} = galois_group(k,subfield_generated l K_S) h,    *)
(* with infgalois.ml's Krull topology. It is profinite                       *)
(* (PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE, from PROFINITE_GALOIS_GROUP). *)
(* For a finite subextension e of K_S over Q, the carrier of G_S(e) is an    *)
(* open and closed subgroup of G_S, its subspace topology is the Krull       *)
(* topology of G_S(e), and both groups are profinite                         *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SUBFIELD). A subgroup is open iff it is  *)
(* Gal(K_S/E) for a finite subextension E of K_S, its fixed field: open      *)
(* subgroups are closed (CLOSED_IN_OPEN_SUBGROUP), closed subgroups are      *)
(* Galois groups over their fixed fields                                     *)
(* (INFINITE_GALOIS_CORRESPONDENCE_KRULL), and those are open exactly for    *)
(* finite fixed fields (OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE;                 *)
(* OPEN_IN_KRULL_TOPOLOGY_UNRAMIFIED_OUTSIDE). Restriction from Gal(l/k)     *)
(* onto G_{K,S} is an epimorphism with kernel Gal(l/K_S)                     *)
(* (GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION, from galois.ml's            *)
(* GALOIS_GROUP_RESTRICTION).                                                *)
(* ------------------------------------------------------------------------- *)

let PROFINITE_GALOIS_GROUP_UNRAMIFIED_OUTSIDE = prove
 (`!(h:A->B) k l S.
        number_field k /\ galois_extension(k,l) h
        ==> profinite_group
             (galois_group
               (k,subfield_generated l (maximal_unramified_outside (k,l) h S))
               h)
             (krull_topology
               (k,subfield_generated l (maximal_unramified_outside (k,l) h S))
               h)`,
  MESON_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION;
            GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE; GALOIS_IMP_FIELD_EXTENSION]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SUBFIELD = prove
 (`!(qb:A ring) S e.
        ring_char qb = 0 /\
        galois_extension(subfield_generated qb {},qb) I /\
        e subfield_of qb /\
        e SUBSET maximal_unramified_outside
                   (subfield_generated qb {},qb) I S /\
        finite_extension(subfield_generated qb {},
                         subfield_generated qb e) I
        ==> group_carrier(galois_group(subfield_generated qb e,
              subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I S)) I)
            subgroup_of
            galois_group(subfield_generated qb {},
              subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I S)) I /\
            open_in
             (krull_topology(subfield_generated qb {},
               subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I S)) I)
             (group_carrier(galois_group(subfield_generated qb e,
               subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I S)) I)) /\
            closed_in
             (krull_topology(subfield_generated qb {},
               subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I S)) I)
             (group_carrier(galois_group(subfield_generated qb e,
               subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I S)) I)) /\
            subgroup_generated
             (galois_group(subfield_generated qb {},
               subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I S)) I)
             (group_carrier(galois_group(subfield_generated qb e,
               subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I S)) I)) =
            galois_group(subfield_generated qb e,
              subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I S)) I /\
            subtopology
             (krull_topology(subfield_generated qb {},
               subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I S)) I)
             (group_carrier(galois_group(subfield_generated qb e,
               subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I S)) I)) =
            krull_topology(subfield_generated qb e,
              subfield_generated qb (maximal_unramified_outside
                (subfield_generated qb {},qb) I S)) I /\
            profinite_group
             (galois_group(subfield_generated qb {},
               subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I S)) I)
             (krull_topology(subfield_generated qb {},
               subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I S)) I) /\
            profinite_group
             (galois_group(subfield_generated qb e,
               subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I S)) I)
             (krull_topology(subfield_generated qb e,
               subfield_generated qb (maximal_unramified_outside
                 (subfield_generated qb {},qb) I S)) I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
                MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                 `qb:A ring`; `S:(A->bool)->bool`]
                GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  ABBREV_TAC `K = maximal_unramified_outside
                   (subfield_generated (qb:A ring) {},qb) I
                   (S:(A->bool)->bool)` THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated (qb:A ring) K) e =
    subfield_generated qb (e:A->bool) /\
    e subfield_of subfield_generated qb K /\
    IMAGE (I:A->A) (ring_carrier(subfield_generated qb {})) SUBSET e`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ];
      REWRITE_TAC[IMAGE_I] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN
      UNDISCH_TAC `(e:A->bool) subfield_of qb` THEN
      SIMP_TAC[subfield_of; subring_of]];
    ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL
    [`I:A->A`; `subfield_generated (qb:A ring) {}`;
     `subfield_generated (qb:A ring) K`; `e:A->bool`] th))
   [GALOIS_GROUP_INTERMEDIATE_SUBGROUP;
    GALOIS_GROUP_INTERMEDIATE_SUBGROUP_GENERATED;
    OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE;
    CLOSED_IN_KRULL_TOPOLOGY_INTERMEDIATE] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[krull_topology; pointwise_topology;
                SUBTOPOLOGY_SUBTOPOLOGY] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC(SET_RULE
     `(t:(A->A)->bool) SUBSET s ==> s INTER t = t`) THEN
    ASM_SMT_TAC[subgroup_of];
    DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
      ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated (qb:A ring) {},
        subfield_generated qb K) I`;
      `krull_topology(subfield_generated (qb:A ring) {},
        subfield_generated qb K) I`;
      `group_carrier(galois_group(subfield_generated (qb:A ring) e,
        subfield_generated qb K) I)`] PROFINITE_GROUP_CLOSED_SUBGROUP) THEN
    ASM_REWRITE_TAC[]]);;

let OPEN_IN_KRULL_TOPOLOGY_UNRAMIFIED_OUTSIDE = prove
 (`!(h:A->B) k l S H.
        number_field k /\ galois_extension(k,l) h /\
        H subgroup_of
        galois_group
         (k,subfield_generated l (maximal_unramified_outside (k,l) h S)) h
        ==> (open_in
              (krull_topology
                (k,subfield_generated l (maximal_unramified_outside (k,l) h S))
                h) H <=>
             ?e. e subfield_of l /\ IMAGE h (ring_carrier k) SUBSET e /\
                 e SUBSET maximal_unramified_outside (k,l) h S /\
                 finite_extension(k,subfield_generated l e) h /\
                 H = group_carrier
                      (galois_group
                        (subfield_generated l e,
                         subfield_generated l
                          (maximal_unramified_outside (k,l) h S)) I))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(A->bool)->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(A->bool)->bool`]
    GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = maximal_unramified_outside (k,l) (h:A->B) S` THEN
  SUBGOAL_THEN
   `!e. e SUBSET K
        ==> subfield_generated (subfield_generated l K) e =
            subfield_generated l (e:B->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`galois_group(k,subfield_generated l K) (h:A->B)`;
                   `krull_topology(k,subfield_generated l K) (h:A->B)`;
                   `H:(B->B)->bool`] CLOSED_IN_OPEN_SUBGROUP) THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (K:B->bool)`]
      INFINITE_GALOIS_CORRESPONDENCE_KRULL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `H:(B->B)->bool` o CONJUNCT1) THEN
    ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_carrier(galois_group
       (subfield_generated l (fixed_field (subfield_generated l K) H),
        subfield_generated l K) (I:B->B)) = (H:(B->B)->bool)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th -> MP_TAC th THEN ASM_SIMP_TAC[]); ALL_TAC] THEN
    EXISTS_TAC `fixed_field (subfield_generated l K) (H:(B->B)->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (K:B->bool)`;
                   `fixed_field (subfield_generated l K) (H:(B->B)->bool)`]
      OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE) THEN
    ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ];
    DISCH_THEN(X_CHOOSE_THEN `e:B->bool` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (K:B->bool)`;
                   `e:B->bool`] OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE) THEN
    ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ]]);;

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION = prove
 (`!(h:A->B) k l S.
        number_field k /\ galois_extension(k,l) h
        ==> group_epimorphism
             (galois_group(k,l) h,
              galois_group
               (k,subfield_generated l (maximal_unramified_outside (k,l) h S))
               h)
             (\f x. if x IN maximal_unramified_outside (k,l) h S then f x
                    else x) /\
            group_kernel
             (galois_group(k,l) h,
              galois_group
               (k,subfield_generated l (maximal_unramified_outside (k,l) h S))
               h)
             (\f x. if x IN maximal_unramified_outside (k,l) h S then f x
                    else x) =
            group_carrier
             (galois_group
               (subfield_generated l (maximal_unramified_outside (k,l) h S),
                l) I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(A->bool)->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(A->bool)->bool`]
    GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC GALOIS_GROUP_RESTRICTION THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION]);;

(* ------------------------------------------------------------------------- *)
(* Mazur's p-finiteness condition for G_{K,S}. For a group G and a finite    *)
(* group A, the homomorphisms with a given kernel N are finitely many, being *)
(* determined by their values on the cosets of N, which are finitely many    *)
(* (FINITE_GROUP_HOMOMORPHISMS_KERNEL, by the first isomorphism theorem); so *)
(* a topological group has finitely many continuous homomorphisms to A if    *)
(* only finitely many subgroups occur as their kernels                       *)
(* (FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_KERNELS). For a finite             *)
(* subextension E of K_S and a continuous f from Gal(K_S/E) to Z/p, the      *)
(* kernel is open and normal, so it is Gal(K_S/M) for M its fixed field,     *)
(* finite and Galois over E (GALOIS_EXTENSION_NORMAL_SUBGROUP), and the      *)
(* image of f is trivial or all of Z/p (LAGRANGE_THEOREM): in the second     *)
(* case Gal(M/E) = Gal(K_S/E)/ker f = Z/p, so [M:E] = p                      *)
(* (KERNEL_CONTINUOUS_HOMOMORPHISM_UNRAMIFIED_OUTSIDE). Hence G_{K,S}        *)
(* satisfies the p-finiteness condition if each finite subextension E of K_S *)
(* has only finitely many Galois extensions M of degree p inside K_S, the    *)
(* hypothesis exactly as the arithmetic will provide it                      *)
(* (P_FINITENESS_CONDITION_UNRAMIFIED_OUTSIDE); such an M is unramified      *)
(* outside S with [M:k] = p [E:k], so the Hermite-Minkowski finiteness of    *)
(* the subextensions of l of bounded degree unramified outside S suffices    *)
(* (P_FINITENESS_CONDITION_UNRAMIFIED_OUTSIDE_BOUNDED_DEGREE).               *)
(* ------------------------------------------------------------------------- *)

let FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_KERNELS = prove
 (`!G (top:K topology) (A:B group).
        FINITE(group_carrier A) /\
        FINITE {group_kernel (G,A) f |f|
                f IN continuous_group_homomorphisms (G,top) A}
        ==> FINITE(continuous_group_homomorphisms (G,top) A)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS {{f | f IN EXTENSIONAL (group_carrier G) /\
                 group_homomorphism (G,A) (f:K->B) /\
                 group_kernel (G,A) f = n} |n|
            n IN {group_kernel (G,A) f |f|
                  f IN continuous_group_homomorphisms (G,top) A}}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS] THEN
    ONCE_REWRITE_TAC[SIMPLE_IMAGE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE;
                 FINITE_GROUP_HOMOMORPHISMS_KERNEL];
    REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM] THEN
    X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
    EXISTS_TAC
     `{g | g IN EXTENSIONAL (group_carrier G) /\
           group_homomorphism (G,A) (g:K->B) /\
           group_kernel (G,A) g = group_kernel (G,A) (f:K->B)}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC `group_kernel (G,A) (f:K->B)` THEN REWRITE_TAC[] THEN
      EXISTS_TAC `f:K->B` THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[IN_CONTINUOUS_GROUP_HOMOMORPHISMS]]]);;

let KERNEL_CONTINUOUS_HOMOMORPHISM_UNRAMIFIED_OUTSIDE = prove
 (`!(h:A->B) k l S p e f.
        number_field k /\ galois_extension(k,l) h /\ prime p /\
        e subfield_of l /\ IMAGE h (ring_carrier k) SUBSET e /\
        e SUBSET maximal_unramified_outside (k,l) h S /\
        f IN continuous_group_homomorphisms
              (galois_group(subfield_generated l e,
                 subfield_generated l (maximal_unramified_outside (k,l) h S))
                 I,
               krull_topology(subfield_generated l e,
                 subfield_generated l (maximal_unramified_outside (k,l) h S))
                 I)
              (integer_mod_group p)
        ==> group_kernel
             (galois_group(subfield_generated l e,
                subfield_generated l (maximal_unramified_outside (k,l) h S))
                I,
              integer_mod_group p) f =
            group_carrier
             (galois_group(subfield_generated l e,
                subfield_generated l (maximal_unramified_outside (k,l) h S))
                I) \/
            ?m. m subfield_of l /\ e SUBSET m /\
                m SUBSET maximal_unramified_outside (k,l) h S /\
                galois_extension(subfield_generated l e,subfield_generated l m)
                  I /\
                extension_degree(subfield_generated l e,subfield_generated l m)
                  I = p /\
                group_kernel
                 (galois_group(subfield_generated l e,
                    subfield_generated l (maximal_unramified_outside (k,l) h S))
                    I,
                  integer_mod_group p) f =
                group_carrier
                 (galois_group(subfield_generated l m,
                    subfield_generated l (maximal_unramified_outside (k,l) h S))
                    I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(A->bool)->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(A->bool)->bool`]
    GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ABBREV_TAC `K = maximal_unramified_outside (k,l) (h:A->B) S` THEN
  ABBREV_TAC `L = subfield_generated l (K:B->bool)` THEN
  ABBREV_TAC `E = subfield_generated l (e:B->bool)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier L = (K:B->bool) /\ ring_carrier E = (e:B->bool) /\
    (!s. s subfield_of L <=> s subfield_of l /\ s SUBSET K) /\
    (!s. s SUBSET K ==> subfield_generated L s = subfield_generated l s)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L"; "E"] THEN
    SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
             SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ;
             ASSUME `(K:B->bool) subfield_of l`;
             ASSUME `(e:B->bool) subfield_of l`] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
             ASSUME `(K:B->bool) subfield_of l`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(E,L) (I:B->B)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `L:B ring`; `e:B->bool`]
      GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `N = group_kernel (galois_group(E,L) (I:B->B),
                                integer_mod_group p) f` THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_CONTINUOUS_GROUP_HOMOMORPHISMS] o
    check (fun th -> is_comb(concl th) && is_comb(rator(concl th)) &&
                     rand(rator(concl th)) = `f:(B->B)->int`)) THEN
  SUBGOAL_THEN `open_in (krull_topology(E,L) (I:B->B)) N` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:(B->B)->int`; `krull_topology(E,L) (I:B->B)`;
                   `discrete_topology
                     (group_carrier(integer_mod_group p))`;
                   `{group_id(integer_mod_group p)}`]
      OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[OPEN_IN_DISCRETE_TOPOLOGY; SING_SUBSET; GROUP_ID] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN EXPAND_TAC "N" THEN
    REWRITE_TAC[group_kernel; krull_topology; TOPSPACE_POINTWISE_TOPOLOGY] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `N normal_subgroup_of galois_group(E,L) (I:B->B) /\
    N subgroup_of galois_group(E,L) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN
    ASM_SIMP_TAC[NORMAL_SUBGROUP_GROUP_KERNEL; SUBGROUP_GROUP_KERNEL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `E:B ring`; `L:B ring`]
    INFINITE_GALOIS_CORRESPONDENCE_KRULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `N:(B->B)->bool` o CONJUNCT1)
  THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `galois_group(E,L) (I:B->B)` THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  ABBREV_TAC `m = fixed_field L (N:(B->B)->bool)` THEN
  ASM_SIMP_TAC[IMAGE_I] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(subfield_generated l m,L) (I:B->B)) = N`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> MP_TAC th THEN ASM_SIMP_TAC[]); ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension(E,subfield_generated l m) (I:B->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `E:B ring`; `L:B ring`; `m:B->bool`]
      OPEN_IN_KRULL_TOPOLOGY_INTERMEDIATE) THEN
    ASM_SIMP_TAC[IMAGE_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group(E,L) (I:B->B)`; `integer_mod_group p`;
                 `f:(B->B)->int`] SUBGROUP_GROUP_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(integer_mod_group p)) /\
    CARD(group_carrier(integer_mod_group p)) = p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTEGER_MOD_GROUP; ORDER_INTEGER_MOD_GROUP;
                 PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_image (galois_group(E,L) (I:B->B),integer_mod_group p) f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(integer_mod_group p)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_group p`;
                 `group_image (galois_group(E,L) (I:B->B),integer_mod_group p)
                    f`] LAGRANGE_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `CARD(group_image (galois_group(E,L) (I:B->B),integer_mod_group p) f) =
    1 \/
    CARD(group_image (galois_group(E,L) (I:B->B),integer_mod_group p) f) =
    p`
  MP_TAC THENL
   [MP_TAC(ASSUME `prime p`) THEN REWRITE_TAC[prime] THEN
    DISCH_THEN(MP_TAC o SPEC
     `CARD(group_image (galois_group(E,L) (I:B->B),integer_mod_group p) f)`
     o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN
    UNDISCH_TAC `group_kernel (galois_group(E,L) (I:B->B),integer_mod_group p)
                   f = N` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `group_image (galois_group(E,L) (I:B->B),integer_mod_group p) f =
      {group_id(integer_mod_group p)}`
    MP_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
      ASM_REWRITE_TAC[CARD_SING; SING_SUBSET] THEN
      REWRITE_TAC[group_image; IN_IMAGE] THEN
      EXISTS_TAC `group_id(galois_group(E,L) (I:B->B))` THEN
      REWRITE_TAC[GROUP_ID] THEN
      UNDISCH_TAC `group_homomorphism
        (galois_group(E,L) (I:B->B),integer_mod_group p) f` THEN
      SIMP_TAC[group_homomorphism];
      REWRITE_TAC[group_kernel; group_image] THEN DISCH_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B->B` THEN
      EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(f:(B->B)->int) x IN
        IMAGE f (group_carrier(galois_group(E,L) (I:B->B)))`
      MP_TAC THENL
       [ASM_SIMP_TAC[FUN_IN_IMAGE]; ASM_REWRITE_TAC[IN_SING]]];
    DISJ2_TAC THEN EXISTS_TAC `m:B->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`I:B->B`; `E:B ring`; `L:B ring`; `m:B->bool`]
      GALOIS_EXTENSION_NORMAL_SUBGROUP) THEN
    ASM_SIMP_TAC[IMAGE_I] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`I:B->B`; `E:B ring`; `subfield_generated l (m:B->bool)`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ o
      check (fun th -> is_comb(concl th) && is_comb(rator(concl th)) &&
                       is_const(rator(rator(concl th))) &&
                       fst(dest_const(rator(rator(concl th)))) =
                       "isomorphic_group")) THEN
    MP_TAC(ISPECL [`galois_group(E,L) (I:B->B)`; `integer_mod_group p`;
                   `f:(B->B)->int`] FIRST_GROUP_ISOMORPHISM_THEOREM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REPEAT DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `CARD(group_image (galois_group(E,L) (I:B->B),integer_mod_group p) f)`
    THEN CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC CARD_EQ_CARD_IMP THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL
     [`group_carrier(galois_group(E,subfield_generated l m) (I:B->B))`;
      `group_carrier(quotient_group (galois_group(E,L) (I:B->B)) N)`;
      `group_image (galois_group(E,L) (I:B->B),integer_mod_group p) f`]
     CARD_EQ_TRANS) THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[CARD_EQ_SYM] THEN
    ASM_REWRITE_TAC[]]);;

let P_FINITENESS_CONDITION_UNRAMIFIED_OUTSIDE = prove
 (`!(h:A->B) k l S p.
        number_field k /\ galois_extension(k,l) h /\ prime p /\
        (!e. e subfield_of l /\ IMAGE h (ring_carrier k) SUBSET e /\
             e SUBSET maximal_unramified_outside (k,l) h S /\
             finite_extension(k,subfield_generated l e) h
             ==> FINITE {m | m subfield_of l /\ e SUBSET m /\
                             m SUBSET maximal_unramified_outside (k,l) h S /\
                             galois_extension(subfield_generated l e,
                                              subfield_generated l m) I /\
                             extension_degree(subfield_generated l e,
                                              subfield_generated l m) I = p})
        ==> p_finiteness_condition p
             (galois_group
               (k,subfield_generated l (maximal_unramified_outside (k,l) h S))
               h)
             (krull_topology
               (k,subfield_generated l (maximal_unramified_outside (k,l) h S))
               h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hyp")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(A->bool)->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[p_finiteness_condition] THEN
  X_GEN_TAC `H:(B->B)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(A->bool)->bool`;
                 `H:(B->B)->bool`]
    OPEN_IN_KRULL_TOPOLOGY_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
   (fun th -> is_eq(concl th) && lhs(concl th) = `H:(B->B)->bool`)) THEN
  SUBGOAL_THEN
   `subfield_generated
     (subfield_generated l (maximal_unramified_outside (k,l) (h:A->B) S)) e =
    subfield_generated l e`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subgroup_generated
     (galois_group
       (k,subfield_generated l (maximal_unramified_outside (k,l) h S)) h)
     (group_carrier
       (galois_group
         (subfield_generated l e,
          subfield_generated l (maximal_unramified_outside (k,l) h S)) I)) =
    galois_group
     (subfield_generated l e,
      subfield_generated l (maximal_unramified_outside (k,l) (h:A->B) S)) I /\
    subtopology
     (krull_topology
       (k,subfield_generated l (maximal_unramified_outside (k,l) h S)) h)
     (group_carrier
       (galois_group
         (subfield_generated l e,
          subfield_generated l (maximal_unramified_outside (k,l) h S)) I)) =
    krull_topology
     (subfield_generated l e,
      subfield_generated l (maximal_unramified_outside (k,l) h S)) I`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`h:A->B`; `k:A ring`;
        `subfield_generated l (maximal_unramified_outside (k,l) (h:A->B) S)`;
        `e:B->bool`] GALOIS_GROUP_INTERMEDIATE_SUBGROUP_GENERATED) THEN
      ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ];
      REWRITE_TAC[krull_topology; pointwise_topology; SUBTOPOLOGY_SUBTOPOLOGY]
      THEN AP_TERM_TAC THEN
      MATCH_MP_TAC(SET_RULE `t SUBSET s ==> (s:(B->B)->bool) INTER t = t`)
      THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_CONTINUOUS_GROUP_HOMOMORPHISMS_KERNELS THEN
  ASM_SIMP_TAC[FINITE_INTEGER_MOD_GROUP; PRIME_IMP_NZ] THEN
  USE_THEN "hyp" (MP_TAC o SPEC `e:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `group_carrier
     (galois_group
       (subfield_generated l e,
        subfield_generated l (maximal_unramified_outside (k,l) (h:A->B) S))
       I) INSERT
    IMAGE (\m. group_carrier
                (galois_group
                  (subfield_generated l m,
                   subfield_generated l (maximal_unramified_outside (k,l) h S))
                  I))
          {m | m subfield_of l /\ e SUBSET m /\
               m SUBSET maximal_unramified_outside (k,l) h S /\
               galois_extension(subfield_generated l e,subfield_generated l m)
                 I /\
               extension_degree(subfield_generated l e,subfield_generated l m)
                 I = p}` THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `f:(B->B)->int` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(A->bool)->bool`;
                 `p:num`; `e:B->bool`; `f:(B->B)->int`]
    KERNEL_CONTINUOUS_HOMOMORPHISM_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(q ==> r) ==> (p \/ q ==> p \/ r)`) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `m:B->bool` THEN ASM_REWRITE_TAC[GSYM SUBSET]);;
