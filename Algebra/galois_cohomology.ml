(* ========================================================================= *)
(* Cohomology of the multiplicative group of a Galois extension.             *)
(*                                                                           *)
(* galois_unit_cohomology (k,l) h n is the n-th cohomology module of the     *)
(* Galois group of l over k (through h) acting on the units of l, and        *)
(* relative_brauer_group (k,l) h is the group in degree 2. For an            *)
(* algebraically closed Galois extension c of k, brauer_group (k,c) j is the *)
(* continuous cohomology in degree 2 of the Galois group with its Krull      *)
(* topology, and brauer_cyclic_class (k,c) j l z a is the class in it of the *)
(* cyclic algebra (l/k, z, a), for an intermediate field l of c/k such that  *)
(* the coset of z generates Gal(c/k) / Gal(c/l).                             *)
(*                                                                           *)
(* brauer_restriction (k,c) j l restricts Brauer classes to an intermediate  *)
(* field l, and the Brauer group is abelian (ABELIAN_BRAUER_GROUP). The      *)
(* cohomology of the units is invariant under isomorphism of the top field   *)
(* (GALOIS_UNIT_COHOMOLOGY_ISOMORPHIC). norm_group (k,l) h is the group of   *)
(* norms of units of l; for a finite Galois extension the norm of the Galois *)
(* module of units is the field norm (GROUP_MODULE_NORM_GALOIS_UNIT_GROUP),  *)
(* and the Tate group in degree 0 of the units is k^x / N(l^x)               *)
(* (GALOIS_UNIT_TATE_COHOMOLOGY_0), the class of x going to the class of h x *)
(* (GALOIS_UNIT_TATE_COHOMOLOGY_0_EXPLICIT).                                 *)
(*                                                                           *)
(* Transport along an isomorphism of the top field: the Galois groups        *)
(* (GALOIS_GROUP_TRANSPORT_ISOMORPHISMS) with their Krull topologies         *)
(* (GALOIS_GROUP_TRANSPORT_HOMEOMORPHISMS) and the cohomology of the units,  *)
(* also at a finite Galois level (GALOIS_UNIT_COMPATIBLE_PAIR,               *)
(* GALOIS_UNIT_COHOMOLOGY_TRANSPORT,                                         *)
(* GALOIS_UNIT_COHOMOLOGY_TRANSPORT_CLASS), where the transport also         *)
(* preserves norms, norm groups and the column sums of 2-cochains            *)
(* (ALGEBRA_NORM_TRANSPORT, NORM_GROUP_TRANSPORT,                            *)
(* GALOIS_COCYCLE_SUM_TRANSPORT), and the Brauer group, where the induced    *)
(* map is a homomorphism (BRAUER_GROUP_TRANSPORT). Continuous inflation      *)
(* commutes with compatible maps                                             *)
(* (GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_INFLATION), a compatible pair *)
(* induces one on the levels of the invariants                               *)
(* (GROUP_QUOTIENT_COMPATIBLE_PAIR), and composites of compatible pairs are  *)
(* compatible pairs (GROUP_COMPATIBLE_PAIR_COMPOSE).                         *)
(*                                                                           *)
(* General supplements are in the Library: zmodule (Library/modules.ml);     *)
(* group_cohomology_class, the carry cocycle sum and the cyclic index under  *)
(* isomorphisms (Library/group_cohomology.ml); orders of elements            *)
(* (Library/grouptheory.ml); algebraic_closure (Library/fieldtheory.ml)      *)
(* ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION, ALGEBRAIC_CLOSURE_ISOMORPHIC and  *)
(* the transport of closures and finite Galois subfields                     *)
(* (Library/galois.ml); maps of quotient groups induced by homomorphisms and *)
(* isomorphisms (Library/grouptheory.ml).                                    *)
(* ========================================================================= *)

needs "Library/galois.ml";;
needs "Library/group_cohomology.ml";;
needs "FLT/kummer.ml";;

(* ------------------------------------------------------------------------- *)
(* Names for the cohomology of the multiplicative group of a Galois          *)
(* extension, and the relative Brauer group.                                 *)
(* ------------------------------------------------------------------------- *)

let galois_unit_cohomology = new_definition
 `galois_unit_cohomology (k:A ring,l:B ring) (h:A->B) n =
        group_cohomology (galois_group(k,l) h) (zmodule(unit_group l))
                         (\f x. f x) n`;;

let relative_brauer_group = new_definition
 `relative_brauer_group (k:A ring,l:B ring) (h:A->B) =
        FST(galois_unit_cohomology (k,l) h 2)`;;

let GROUP_MODULE_ZMODULE_UNIT_GROUP = prove
 (`!(h:A->B) k l.
        group_module integer_ring (galois_group(k,l) h)
                     (zmodule(unit_group l)) (\f x. f x)`,
  REWRITE_TAC[zmodule; GROUP_MODULE_GALOIS_UNIT_GROUP]);;

let GALOIS_UNIT_COHOMOLOGY_1 = prove
 (`!(h:A->B) k l.
        finite_extension(k,l) h
        ==> trivial_group(FST(galois_unit_cohomology (k,l) h 1))`,
  REWRITE_TAC[galois_unit_cohomology; zmodule;
              GROUP_COHOMOLOGY_1_GALOIS_UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The Brauer group of a field k as continuous cohomology of the Galois      *)
(* group of an algebraically closed Galois extension c of k.                 *)
(* ------------------------------------------------------------------------- *)

let brauer_group = new_definition
 `brauer_group (k:A ring,c:B ring) (j:A->B) =
        FST(group_continuous_cohomology
             (galois_group(k,c) j) (krull_topology(k,c) j)
             (zmodule(unit_group c)) (\f x. f x) 2)`;;

(* ------------------------------------------------------------------------- *)
(* The Brauer group depends on the base field only through its image.        *)
(* ------------------------------------------------------------------------- *)

let BRAUER_GROUP_EQ_IMAGE = prove
 (`!(h:A->C) (h':B->C) k k' c.
        IMAGE h (ring_carrier k) = IMAGE h' (ring_carrier k')
        ==> brauer_group (k,c) h = brauer_group (k',c) h'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[brauer_group; krull_topology] THEN
  MP_TAC(ISPECL [`h:A->C`; `h':B->C`; `k:A ring`; `k':B ring`; `c:C ring`]
    GALOIS_GROUP_EQ_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let RELATIVE_BRAUER_GROUP_EQ_IMAGE = prove
 (`!(h:A->C) (h':B->C) k k' l.
        IMAGE h (ring_carrier k) = IMAGE h' (ring_carrier k')
        ==> relative_brauer_group (k,l) h = relative_brauer_group (k',l) h'`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[relative_brauer_group; galois_unit_cohomology] THEN
  MP_TAC(ISPECL [`h:A->C`; `h':B->C`; `k:A ring`; `k':B ring`; `l:C ring`]
    GALOIS_GROUP_EQ_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Cyclic classes in the Brauer group. For an intermediate field l of c/k    *)
(* such that the coset of z generates Gal(c/k) / Gal(c/l), and a in k^x,     *)
(* this is the class of the cyclic algebra (l/k, z, a): the inflation of the *)
(* class of the carry cocycle of (z, a) on that finite cyclic quotient, with *)
(* values in the Gal(c/l)-invariants of c^x.                                 *)
(* ------------------------------------------------------------------------- *)

let brauer_cyclic_class = new_definition
 `brauer_cyclic_class (k:A ring,c:B ring) (j:A->B) (l:B ring) (z:B->B) (a:B) =
    group_continuous_inflation (galois_group(k,c) j) (krull_topology(k,c) j)
     (group_carrier(galois_group(l,c) I)) (zmodule(unit_group c)) (\f x. f x) 2
     (group_cohomology_class
       (quotient_group (galois_group(k,c) j)
                       (group_carrier(galois_group(l,c) I)))
       (subgroup_generated (unit_group c)
          (group_invariants
            (subgroup_generated (galois_group(k,c) j)
                                (group_carrier(galois_group(l,c) I)))
            (zmodule(unit_group c)) (\f x. f x)),
        (\n x. group_zpow (unit_group c) x n))
       (group_quotient_action (\f x. f x)) 2
       (group_carry_cocycle
         (quotient_group (galois_group(k,c) j)
                         (group_carrier(galois_group(l,c) I)))
         (subgroup_generated (unit_group c)
            (group_invariants
              (subgroup_generated (galois_group(k,c) j)
                                  (group_carrier(galois_group(l,c) I)))
              (zmodule(unit_group c)) (\f x. f x)),
          (\n x. group_zpow (unit_group c) x n))
         (right_coset (galois_group(k,c) j)
                      (group_carrier(galois_group(l,c) I)) z)
         a))`;;

(* ------------------------------------------------------------------------- *)
(* Restriction of Brauer classes to an intermediate field. (The two          *)
(* identities at the start of the proof are KRULL_TOPOLOGY_INTERMEDIATE_     *)
(* SUBGROUP of FLT/localfield_brauerunr.ml, which is not in the closure of   *)
(* this file; use it once it moves to Library/galois.ml.)                    *)
(* ------------------------------------------------------------------------- *)

let brauer_restriction = new_definition
 `brauer_restriction (k:A ring,c:B ring) (j:A->B) (l:B ring) =
        group_continuous_restriction
          (galois_group(k,c) j) (krull_topology(k,c) j)
          (group_carrier(galois_group(l,c) I))
          (zmodule(unit_group c)) (\f x. f x) 2`;;

let BRAUER_RESTRICTION = prove
 (`!(k:A ring) (c:B ring) j e.
        algebraic_extension (k,c) j /\
        e subfield_of c /\ IMAGE j (ring_carrier k) SUBSET e
        ==> group_homomorphism
             (brauer_group (k,c) j,
              brauer_group (subfield_generated c e,c) I)
             (brauer_restriction (k,c) j (subfield_generated c e))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[brauer_group; brauer_restriction] THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(subfield_generated c e,c) I) SUBSET
    group_carrier(galois_group(k:A ring,c:B ring) j)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    MATCH_MP_TAC GALOIS_GROUP_INTERMEDIATE_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subgroup_generated (galois_group(k:A ring,c:B ring) j)
      (group_carrier(galois_group(subfield_generated c e,c) I)) =
    galois_group(subfield_generated c e,c) I /\
    subtopology (krull_topology(k,c) j)
      (group_carrier(galois_group(subfield_generated c e,c) I)) =
    krull_topology(subfield_generated c e,c) I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
       [GSYM SUBGROUP_GENERATED_GALOIS_GROUP] THEN
      ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT] THEN
      REWRITE_TAC[SUBGROUP_GENERATED_GALOIS_GROUP];
      REWRITE_TAC[krull_topology; pointwise_topology;
                  SUBTOPOLOGY_SUBTOPOLOGY] THEN
      AP_TERM_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group (k:A ring,c:B ring) j`;
    `krull_topology (k:A ring,c:B ring) j`;
    `zmodule(unit_group (c:B ring))`; `\(f:B->B) (x:B). f x`;
    `group_carrier(galois_group (subfield_generated (c:B ring) e,c) I)`;
    `2`] GROUP_CONTINUOUS_RESTRICTION_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[krull_topology; zmodule;
                DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP;
                REWRITE_RULE[krull_topology]
                  DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    ASM_SIMP_TAC[PROFINITE_GROUP_GALOIS_GROUP;
                 CLOSED_IN_GALOIS_GROUP_INTERMEDIATE] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN]]);;

(* ------------------------------------------------------------------------- *)
(* The Brauer group is abelian.                                              *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_BRAUER_GROUP = prove
 (`!(k:A ring) (c:B ring) j.
        algebraic_extension (k,c) j ==> abelian_group(brauer_group (k,c) j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[brauer_group] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group (k:A ring,c:B ring) j`;
    `krull_topology (k:A ring,c:B ring) j`; `zmodule(unit_group (c:B ring))`;
    `\(f:B->B) (x:B). f x`; `2`] MODULE_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[krull_topology; zmodule;
                REWRITE_RULE[krull_topology]
                  DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    ASM_SIMP_TAC[PROFINITE_GROUP_GALOIS_GROUP];
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
    MESON_TAC[MODULE_IMP_ABELIAN_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* Transport along an isomorphism of the top field: the Galois groups        *)
(* (GALOIS_GROUP_TRANSPORT_ISOMORPHISMS, which adapts the proof of           *)
(* ISOMORPHIC_GALOIS_GROUPS of Library/galois.ml) and the cohomology of the  *)
(* units.                                                                    *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_TRANSPORT_ISOMORPHISMS = prove
 (`!(h:A->B) (h':A->C) (f:B->C) f' k l l'.
        ring_homomorphism(k,l) h /\ ring_isomorphisms(l,l') (f,f') /\
        (!x. x IN ring_carrier k ==> f(h x) = h' x)
        ==> group_isomorphisms (galois_group(k,l) h,galois_group(k,l') h')
             ((\s y. if y IN ring_carrier l' then f(s(f' y)) else y),
              (\t x. if x IN ring_carrier l then f'(t(f x)) else x))`,
  let lemma = prove
   (`!(h:A->B) (h':A->C) (f:B->C) f' k l l' s.
        ring_isomorphisms(l,l') (f,f') /\
        (!x. x IN ring_carrier k ==> h x IN ring_carrier l /\ f(h x) = h' x) /\
        s IN group_carrier(galois_group(k,l) h)
        ==> (\y. if y IN ring_carrier l' then f(s(f' y)) else y) IN
            group_carrier(galois_group(k,l') h')`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
    SUBGOAL_THEN `ring_automorphism l' ((f:B->C) o (s:B->B) o (f':C->B))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_automorphism] THEN
      MATCH_MP_TAC RING_ISOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_ISOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
        ASM_REWRITE_TAC[GSYM ring_automorphism] THEN
        ASM_SMT_TAC[ring_isomorphism; RING_ISOMORPHISMS_SYM];
        ASM_MESON_TAC[ring_isomorphism]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RESTRICT_PERMUTES_EQ] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
      REWRITE_TAC[RING_ISOMORPHISM; o_DEF] THEN MESON_TAC[];
      MATCH_MP_TAC RING_AUTOMORPHISM_EQ THEN
      EXISTS_TAC `(f:B->C) o (s:B->B) o (f':C->B)` THEN
      ASM_SIMP_TAC[o_THM];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (is_forall o concl) o
        check (fun th -> free_in `h':A->C` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[GROUP_ISOMORPHISMS; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN MATCH_MP_TAC lemma THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `l:B ring`] THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`s:B->B`; `t:B->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `y:C` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(t:B->B)((f':C->B) y) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_IN_IMAGE;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:B->C)((t:B->B)((f':C->B) y)) IN ring_carrier l'`
      (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `(f:B->C) x IN ring_carrier l'`
        (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SMT_TAC[PERMUTES_IN_IMAGE];
      ASM_SMT_TAC[permutes]];
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC lemma THEN
      MAP_EVERY EXISTS_TAC [`h':A->C`; `l':C ring`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ONCE_REWRITE_TAC[RING_ISOMORPHISMS_SYM] THEN ASM_REWRITE_TAC[];
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
      ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:C` THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `(f':C->B) y IN ring_carrier l`
        (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SMT_TAC[PERMUTES_IN_IMAGE];
      ASM_SMT_TAC[permutes]]]);;

let GALOIS_UNIT_COHOMOLOGY_ISOMORPHIC = prove
 (`!(h:A->B) (h':A->C) (f:B->C) k l l' n.
        ring_homomorphism(k,l) h /\ ring_isomorphism(l,l') f /\
        (!x. x IN ring_carrier k ==> f(h x) = h' x)
        ==> FST(galois_unit_cohomology (k,l) h n) isomorphic_group
            FST(galois_unit_cohomology (k,l') h' n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `f':C->B` o GEN_REWRITE_RULE I
   [ring_isomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  MP_TAC(ISPECL [`h:A->B`; `h':A->C`; `f:B->C`; `f':C->B`; `k:A ring`;
                 `l:B ring`; `l':C ring`]
    GALOIS_GROUP_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE[GROUP_ISOMORPHISMS] th) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[GROUP_ISOMORPHISMS]
      (ONCE_REWRITE_RULE[GROUP_ISOMORPHISMS_SYM] th))) THEN
  REWRITE_TAC[galois_unit_cohomology] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_ISOMORPHIC_GROUP THEN
  EXISTS_TAC `integer_ring` THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
    `galois_group(k:A ring,l':C ring) h'`;
    `zmodule(unit_group(l:B ring))`; `\(s:B->B) (x:B). s x`;
    `zmodule(unit_group(l':C ring))`; `\(t:C->C) (y:C). t y`;
    `\t x. if x IN ring_carrier l then (f':C->B)(t((f:B->C) x)) else x`;
    `\s y. if y IN ring_carrier l' then (f:B->C)(s((f':C->B) y)) else y`;
    `f:B->C`; `f':C->B`; `n:num`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_ISOMORPHISM) THEN
  ANTS_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; MODULE_HOMOMORPHISM_ZMODULE;
               GROUP_HOMOMORPHISM_UNIT_GROUP; ZMODULE; UNIT_GROUP;
               IN_ELIM_THM; RING_UNIT_IN_CARRIER] THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `x:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:C->C)((f:B->C) x) IN ring_carrier l'` ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
    ASM_SIMP_TAC[PERMUTES_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* If u in H^n(G,M) has order |G| and H^n(h,M) has |h| elements, then the    *)
(* restriction of u generates H^n(h,M): cor(res u) = u^[G:h] has order |h|.  *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_RESTRICTION_GENERATES = prove
 (`!G (M:B group#(int->B->B)) (act:K->B->B) h n u.
        group_module integer_ring G M act /\ FINITE(group_carrier G) /\
        h subgroup_of G /\
        u IN group_carrier(FST(group_cohomology G M act n)) /\
        group_element_order (FST(group_cohomology G M act n)) u =
        CARD(group_carrier G) /\
        group_carrier(FST(group_cohomology (subgroup_generated G h) M act n))
        HAS_SIZE CARD h
        ==> subgroup_generated
              (FST(group_cohomology (subgroup_generated G h) M act n))
              {group_cohomology_restriction G h M act n u} =
            FST(group_cohomology (subgroup_generated G h) M act n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `M:B group#(int->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `n:num`]
    GROUP_COHOMOLOGY_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
  MP_TAC(ISPECL [`integer_ring`; `G:K group`; `M:B group#(int->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `n:num`]
    GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN
     `cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)` STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (free_in `cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)` o
           concl)) THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`] LAGRANGE_THEOREM_LEFT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `i = CARD {left_coset G g (h:K->bool) | g | g IN group_carrier G}` THEN
  FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                          ASSUME_TAC th) THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `x = group_cohomology_restriction G (h:K->bool) (M:B group#(int->B->B))
          (act:K->B->B) n u` THEN
  SUBGOAL_THEN
   `(x:((num->K)->B)->bool) IN group_carrier
      (FST(group_cohomology (subgroup_generated G (h:K->bool))
             (M:B group#(int->B->B)) (act:K->B->B) n))`
  ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(h:K->bool) = 0) /\ ~(i = 0)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `~(CARD(group_carrier(G:K group)) = 0)` MP_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY]; ALL_TAC] THEN
    UNDISCH_TAC `i * CARD(h:K->bool) = CARD(group_carrier(G:K group))` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order
      (FST(group_cohomology (subgroup_generated G (h:K->bool))
             (M:B group#(int->B->B)) (act:K->B->B) n)) x = CARD h`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [GSYM DIVIDES_ANTISYM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`FST(group_cohomology (subgroup_generated G (h:K->bool))
               (M:B group#(int->B->B)) (act:K->B->B) n)`;
        `x:((num->K)->B)->bool`] GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE] o
        check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                             "HAS_SIZE" with Failure _ -> false)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC
     `group_element_order
        (FST(group_cohomology G (M:B group#(int->B->B)) (act:K->B->B) n))
        ((cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)) x)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC GROUP_ELEMENT_ORDER_HOMOMORPHIC_IMAGE THEN
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `(cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)) x =
      group_pow (FST(group_cohomology G (M:B group#(int->B->B))
                       (act:K->B->B) n)) u i`
    SUBST1_TAC THENL
     [EXPAND_TAC "x" THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl) o
        check (free_in
          `cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)` o concl)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(group_cohomology G (M:B group#(int->B->B)) (act:K->B->B) n)`;
      `u:((num->K)->B)->bool`; `i:num`] GROUP_ELEMENT_ORDER_POW) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `i * CARD(h:K->bool) = CARD(group_carrier(G:K group))` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[DIV_MULT; DIVIDES_REFL] THEN
    REPEAT(ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC]) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[SUBGROUP_GENERATED_EQ] THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                         "HAS_SIZE" with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
  MP_TAC(ISPECL
   [`FST(group_cohomology (subgroup_generated G (h:K->bool))
           (M:B group#(int->B->B)) (act:K->B->B) n)`;
    `x:((num->K)->B)->bool`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
  ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER]);;

(* ------------------------------------------------------------------------- *)
(* The norm group N(l^x) of a finite extension, and the Tate group in degree *)
(* 0 of the units of a finite Galois extension as k^x / N(l^x).              *)
(* ------------------------------------------------------------------------- *)

let norm_group = new_definition
 `norm_group (k:A ring,l:B ring) (h:A->B) =
        {algebra_norm (k,l) h y | y | ring_unit l y}`;;

let NORM_GROUP_SUBGROUP = prove
 (`!(k:A ring) (l:B ring) h.
        finite_extension (k,l) h
        ==> norm_group (k,l) h subgroup_of unit_group k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_MESON_TAC[finite_extension; field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  DISCH_THEN(X_CHOOSE_TAC `g:num->B`) THEN
  SUBGOAL_THEN
   `!y. ring_unit (l:B ring) y
        ==> ring_unit (k:A ring) (algebra_norm (k,l) h y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `y:B`]
      ALGEBRA_NORM_UNIT) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; norm_group; UNIT_GROUP; SUBSET; FORALL_IN_GSPEC;
              IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[];
    EXISTS_TAC `ring_1 (l:B ring)` THEN
    ASM_SIMP_TAC[ALGEBRA_NORM_1; RING_UNIT_1];
    X_GEN_TAC `x:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC `ring_inv (l:B ring) y` THEN
    ASM_SIMP_TAC[RING_UNIT_INV; ALGEBRA_NORM_INV; RING_UNIT_IN_CARRIER];
    MAP_EVERY X_GEN_TAC [`x:A`; `x':A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
     (X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    EXISTS_TAC `ring_mul (l:B ring) y z` THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; ALGEBRA_NORM_MUL; RING_UNIT_IN_CARRIER]]);;

let GALOIS_UNIT_TATE_COHOMOLOGY_0 = prove
 (`!(k:A ring) (l:B ring) h.
        finite_extension (k,l) h /\ galois_extension (k,l) h
        ==> FST(group_tate_cohomology_0 (galois_group(k,l) h)
                  (zmodule(unit_group l)) (\f x. f x)) isomorphic_group
            quotient_group (unit_group k) (norm_group (k,l) h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ ring_monomorphism(k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  REWRITE_TAC[group_tate_cohomology_0; quotient_module; ZMODULE] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
   [GSYM SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  MATCH_MP_TAC ISOMORPHIC_QUOTIENT_GROUP_INJECTIVE_IMAGE THEN
  EXISTS_TAC `h:A->B` THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP; CARRIER_SUBGROUP_OF;
               SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                 `zmodule(unit_group(l:B ring))`; `\(f:B->B) (x:B). f x`]
    GROUP_MODULE_NORM) THEN
  ASM_REWRITE_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o REWRITE_RULE[ZMODULE] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
   (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `!y. ring_unit (l:B ring) y
        ==> group_module_norm (galois_group(k:A ring,l) h)
              (zmodule(unit_group l)) (\f x. f x) y =
            h(algebra_norm (k,l) h y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `y:B`]
      ALGEBRA_TRACE_NORM_GALOIS) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[group_module_norm; ZMODULE] THEN
    MATCH_MP_TAC UNIT_GROUP_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
    REWRITE_TAC[ring_automorphism] THEN STRIP_TAC THEN
    ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ring_monomorphism; RING_UNIT_IN_CARRIER];
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
                 NORM_GROUP_SUBGROUP];
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
                 ABELIAN_UNIT_GROUP; SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
    ASM_SIMP_TAC[SUBGROUP_GROUP_IMAGE] THEN
    REWRITE_TAC[group_image; SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN CONJ_TAC THENL
     [REWRITE_TAC[group_invariants; SUBSET; IN_ELIM_THM; ZMODULE] THEN
      SIMP_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[ZMODULE]) THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[zmodule] THEN
    ASM_SIMP_TAC[GROUP_INVARIANTS_GALOIS_UNIT_GROUP] THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[UNIT_GROUP; EXTENSION; IN_ELIM_THM; IN_DELETE] THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    REWRITE_TAC[norm_group; group_image; UNIT_GROUP; EXTENSION; IN_IMAGE;
                IN_ELIM_THM] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same with the isomorphism explicit: the class of x in k^x / N(l^x)    *)
(* goes to the class of h x in the Tate group in degree 0.                   *)
(* ------------------------------------------------------------------------- *)

let GALOIS_UNIT_TATE_COHOMOLOGY_0_EXPLICIT = prove
 (`!(k:A ring) (l:B ring) h.
        finite_extension (k,l) h /\ galois_extension (k,l) h
        ==> ?phi. group_isomorphism
                   (quotient_group (unit_group k) (norm_group (k,l) h),
                    FST(group_tate_cohomology_0 (galois_group(k,l) h)
                          (zmodule(unit_group l)) (\f x. f x)))
                   phi /\
                  !x. ring_unit k x
                      ==> phi(right_coset (unit_group k) (norm_group (k,l) h)
                                x) =
                          right_coset
                           (subgroup_generated (unit_group l)
                              (group_invariants (galois_group(k,l) h)
                                 (zmodule(unit_group l)) (\f x. f x)))
                           (group_image (unit_group l,unit_group l)
                              (group_module_norm (galois_group(k,l) h)
                                 (zmodule(unit_group l)) (\f x. f x)))
                           (h x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(l:B ring) /\ ring_monomorphism(k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[finite_extension; field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  ABBREV_TAC
   `GINV = group_invariants (galois_group(k:A ring,l:B ring) h)
            (zmodule(unit_group l)) (\f x. f x)` THEN
  ABBREV_TAC
   `NI = group_image (unit_group(l:B ring),unit_group l)
           (group_module_norm (galois_group(k:A ring,l) h)
              (zmodule(unit_group l)) (\f x. f x))` THEN
  REWRITE_TAC[group_tate_cohomology_0; quotient_module; ZMODULE] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (group_carrier(unit_group k)) = GINV`
  ASSUME_TAC THENL
   [EXPAND_TAC "GINV" THEN REWRITE_TAC[zmodule] THEN
    ASM_SIMP_TAC[GROUP_INVARIANTS_GALOIS_UNIT_GROUP] THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[UNIT_GROUP; EXTENSION; IN_ELIM_THM; IN_DELETE] THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
                 `zmodule(unit_group(l:B ring))`; `\(f:B->B) (x:B). f x`]
    GROUP_MODULE_NORM) THEN
  ASM_REWRITE_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o REWRITE_RULE[ZMODULE] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
   (ASSUME_TAC o REWRITE_RULE[ZMODULE] o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `NI normal_subgroup_of subgroup_generated (unit_group(l:B ring)) GINV`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
                 ABELIAN_UNIT_GROUP; SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "NI" THEN MATCH_MP_TAC SUBGROUP_GROUP_IMAGE THEN
      FIRST_ASSUM ACCEPT_TAC;
      EXPAND_TAC "NI" THEN
      REWRITE_TAC[group_image; SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN CONJ_TAC THENL
       [MP_TAC(ASSUME
         `IMAGE (h:A->B) (group_carrier(unit_group k)) = GINV`) THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_UNIT_GROUP
          (ASSUME `ring_homomorphism (k:A ring,l:B ring) h`)) THEN
        REWRITE_TAC[group_homomorphism] THEN SIMP_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. ring_unit (l:B ring) y
        ==> group_module_norm (galois_group(k:A ring,l) h)
              (zmodule(unit_group l)) (\f x. f x) y =
            h(algebra_norm (k,l) h y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `y:B`]
      ALGEBRA_TRACE_NORM_GALOIS) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[group_module_norm; ZMODULE] THEN
    MATCH_MP_TAC UNIT_GROUP_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
    REWRITE_TAC[ring_automorphism] THEN STRIP_TAC THEN
    ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `NI = IMAGE (h:A->B) (norm_group (k,l) h)` ASSUME_TAC THENL
   [EXPAND_TAC "NI" THEN
    REWRITE_TAC[norm_group; group_image; UNIT_GROUP] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `w:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `algebra_norm (k:A ring,l:B ring) h y` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 SUBST1_TAC
        (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC))) THEN
      EXISTS_TAC `y:B` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(GINV:B->bool) subgroup_of unit_group l` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      try rand(concl th) = `GINV:B->bool` &&
          fst(dest_const(fst(strip_comb(lhand(concl th))))) = "IMAGE"
      with Failure _ -> false)) THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(k:A ring)` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP; CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  ABBREV_TAC `S = subgroup_generated (unit_group(l:B ring)) GINV` THEN
  SUBGOAL_THEN `group_carrier S = (GINV:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism (unit_group(k:A ring),S) (h:A->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP; SUBSET_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group(k:A ring)`; `quotient_group (S:B group) NI`;
                 `right_coset (S:B group) NI o (h:A->B)`]
    FIRST_GROUP_ISOMORPHISM_THEOREM_EXPLICIT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `S:B group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    concl th = `NI = IMAGE (h:A->B) (norm_group (k,l) h)`)) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(unit_group(k:A ring))
        ==> (right_coset (S:B group) NI ((h:A->B) x) = NI <=>
             x IN norm_group (k,l) h)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
      check (fun th -> concl th = `NI normal_subgroup_of (S:B group)`)) THEN
    SUBGOAL_THEN `(h:A->B) x IN group_carrier S` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ASSUME `IMAGE (h:A->B) (group_carrier(unit_group k)) = GINV`) THEN
      UNDISCH_TAC `(x:A) IN group_carrier(unit_group k)` THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN
    MP_TAC(ISPECL [`group_carrier(unit_group(k:A ring))`; `h:A->B`;
                   `norm_group (k:A ring,l:B ring) h`; `NI:B->bool`; `x:A`]
     (SET_RULE
       `!s (f:X->Y) n m x.
          (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
          n SUBSET s /\ x IN s /\ IMAGE f n = m
          ==> (f x IN m <=> x IN n)`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NORM_GROUP_SUBGROUP) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ring_monomorphism; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (unit_group(k:A ring),quotient_group (S:B group) NI)
      (right_coset S NI o (h:A->B)) = norm_group (k,l) h`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_kernel; o_THM] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    ASM_CASES_TAC `x IN group_carrier(unit_group(k:A ring))` THENL
     [ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NORM_GROUP_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      UNDISCH_TAC `~((x:A) IN group_carrier(unit_group k))` THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_image (unit_group(k:A ring),quotient_group (S:B group) NI)
      (right_coset S NI o (h:A->B)) = group_carrier(quotient_group S NI)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    REWRITE_TAC[group_image; IMAGE_o; SIMPLE_IMAGE] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ETA_AX];
    REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[o_THM] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* For a finite Galois extension, the norm of the Galois module of units is  *)
(* the field norm.                                                           *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_NORM_GALOIS_UNIT_GROUP = prove
 (`!(k:A ring) (l:B ring) h y.
        finite_extension (k,l) h /\ galois_extension (k,l) h /\
        ring_unit l y
        ==> group_module_norm (galois_group(k,l) h) (zmodule(unit_group l))
              (\f x. f x) y =
            h(algebra_norm (k,l) h y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `y:B`]
    ALGEBRA_TRACE_NORM_GALOIS) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[group_module_norm; ZMODULE] THEN
  MATCH_MP_TAC UNIT_GROUP_SUM THEN ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
  X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  REWRITE_TAC[ring_automorphism] THEN STRIP_TAC THEN
  ASM_MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE;
                RING_ISOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* Transport along an isomorphism of the top field maps the Galois group     *)
(* into the Galois group (GALOIS_GROUP_TRANSPORT) and is a homeomorphism of  *)
(* the Krull topologies (GALOIS_GROUP_TRANSPORT_HOMEOMORPHISMS); a ring      *)
(* homomorphism is a homomorphism of the unit groups as Z-modules            *)
(* (RING_HOMOMORPHISM_UNIT_GROUP_MODULE).                                    *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_TRANSPORT = prove
 (`!(h:A->B) (h':A->C) (f:B->C) f' k l l' s.
        ring_isomorphisms(l,l') (f,f') /\
        (!x. x IN ring_carrier k ==> h x IN ring_carrier l /\ f(h x) = h' x) /\
        s IN group_carrier(galois_group(k,l) h)
        ==> (\y. if y IN ring_carrier l' then f(s(f' y)) else y) IN
            group_carrier(galois_group(k,l') h')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN `ring_automorphism l' ((f:B->C) o (s:B->B) o (f':C->B))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_automorphism] THEN
    MATCH_MP_TAC RING_ISOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_ISOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[GSYM ring_automorphism] THEN
      ASM_SMT_TAC[ring_isomorphism; RING_ISOMORPHISMS_SYM];
      ASM_MESON_TAC[ring_isomorphism]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RESTRICT_PERMUTES_EQ] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
    REWRITE_TAC[RING_ISOMORPHISM; o_DEF] THEN MESON_TAC[];
    MATCH_MP_TAC RING_AUTOMORPHISM_EQ THEN
    EXISTS_TAC `(f:B->C) o (s:B->B) o (f':C->B)` THEN
    ASM_SIMP_TAC[o_THM];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (is_forall o concl) o
      check (fun th -> free_in `h':A->C` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

let RING_HOMOMORPHISM_UNIT_GROUP_MODULE = prove
 (`!r r' (f:A->B).
        ring_homomorphism(r,r') f
        ==> module_homomorphism integer_ring
             ((unit_group r,\n x. group_zpow (unit_group r) x n),
              (unit_group r',\n x. group_zpow (unit_group r') x n)) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[module_homomorphism] THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW th]));;

let GALOIS_GROUP_TRANSPORT_HOMEOMORPHISMS = prove
 (`!(h:A->B) (h':A->C) (f:B->C) f' k l l'.
        ring_homomorphism(k,l) h /\ ring_isomorphisms(l,l') (f,f') /\
        (!x. x IN ring_carrier k ==> f(h x) = h' x)
        ==> group_isomorphisms (galois_group(k,l) h,galois_group(k,l') h')
             ((\s y. if y IN ring_carrier l' then (f:B->C)(s((f':C->B) y))
               else y),(\t x. if x IN ring_carrier l then
                    (f':C->B)(t((f:B->C) x)) else x)) /\
            continuous_map (krull_topology(k,l) h,krull_topology(k,l') h')
              (\s y. if y IN ring_carrier l' then (f:B->C)(s((f':C->B) y))
               else y) /\
            continuous_map (krull_topology(k,l') h',krull_topology(k,l) h)
              (\t x. if x IN ring_carrier l then (f':C->B)(t((f:B->C) x))
               else x) /\
            (!g x. g IN group_carrier(galois_group(k,l) h) /\ x IN
             ring_carrier l
                   ==> (\s y. if y IN ring_carrier l' then
                        (f:B->C)(s((f':C->B) y)) else y) g (f x) =
                     f(g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN `!s. s IN group_carrier
    (galois_group(k:A ring,l:B ring) (h:A->B)) ==>
    (\s y. if y IN ring_carrier l' then (f:B->C)(s((f':C->B) y)) else y) s
    IN group_carrier (galois_group(k:A ring,l':C ring) (h':A->C))`
    (LABEL_TAC "t1") THENL
   [X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `h':A->C`; `f:B->C`; `f':C->B`; `k:A ring`;
                 `l:B ring`; `l':C ring`; `s:B->B`]
      GALOIS_GROUP_TRANSPORT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. t IN group_carrier
    (galois_group(k:A ring,l':C ring) (h':A->C)) ==>
    (\t x. if x IN ring_carrier l then (f':C->B)(t((f:B->C) x)) else x) t
    IN group_carrier (galois_group(k:A ring,l:B ring) (h:A->B))`
    (LABEL_TAC "t2") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`h':A->C`; `h:A->B`; `f':C->B`; `f:B->C`; `k:A ring`;
                 `l':C ring`; `l:B ring`; `t:C->C`]
      GALOIS_GROUP_TRANSPORT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ONCE_REWRITE_TAC[RING_ISOMORPHISMS_SYM] THEN
            ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) x IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o C MATCH_MP
            (ASSUME `(x:A) IN ring_carrier k`) o
      check (fun th -> can (find_term ((=) `h':A->C`)) (concl th) &&
             is_forall(concl th))) THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s x. s IN group_carrier
    (galois_group(k:A ring,l:B ring) (h:A->B)) /\ x IN ring_carrier l ==>
    s x IN ring_carrier l` (LABEL_TAC "in1") THENL
   [REWRITE_TAC[IN_GALOIS_GROUP] THEN MESON_TAC[PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t y. t IN group_carrier
    (galois_group(k:A ring,l':C ring) (h':A->C)) /\ y IN ring_carrier l'
    ==> t y IN ring_carrier l'` (LABEL_TAC "in2") THENL
   [REWRITE_TAC[IN_GALOIS_GROUP] THEN MESON_TAC[PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!x. x IN ring_carrier l ==> (f:B->C) x IN ring_carrier l') /\
                (!y. y IN ring_carrier l' ==> (f':C->B) y IN ring_carrier
                 l)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!g x. g IN group_carrier
    (galois_group(k:A ring,l:B ring) (h:A->B)) /\ x IN ring_carrier l ==>
    (\s y. if y IN ring_carrier l' then (f:B->C)(s((f':C->B) y)) else y) g
    ((f:B->C) x) = f(g x)`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISMS; GROUP_HOMOMORPHISM; SUBSET;
          FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN REPEAT
    CONJ_TAC THENL
  [(MAP_EVERY X_GEN_TAC [`x:B->B`; `y:B->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
  X_GEN_TAC `z:C` THEN BETA_TAC THEN ASM_CASES_TAC `(z:C) IN ring_carrier
    l'` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(y:B->B) ((f':C->B) z) IN ring_carrier l` ASSUME_TAC THENL
   [USE_THEN "in1" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);
   (X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `z:B` THEN BETA_TAC THEN
  ASM_CASES_TAC `(z:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(x:B->B) IN group_carrier
    (galois_group(k:A ring,l:B ring) (h:A->B))` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; permutes] THEN
  ASM_SMT_TAC[]);
   (X_GEN_TAC `y:C->C` THEN DISCH_TAC THEN CONJ_TAC THENL
   [USE_THEN "t2" (MP_TAC o BETA_RULE o SPEC `y:C->C`) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:C` THEN BETA_TAC THEN
  ASM_CASES_TAC `(z:C) IN ring_carrier l'` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(y:C->C) IN group_carrier
    (galois_group(k:A ring,l':C ring) (h':A->C))` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; permutes] THEN
  ASM_SMT_TAC[]);
   (REWRITE_TAC[krull_topology; CONTINUOUS_MAP_POINTWISE_TOPOLOGY;
          TOPSPACE_POINTWISE_TOPOLOGY] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:B->B` THEN DISCH_TAC THEN USE_THEN "t1"
    (MP_TAC o BETA_RULE o SPEC `z:B->B`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN
  ASM_CASES_TAC `(x:C) IN ring_carrier l'` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `(y:C) IN ring_carrier l'` THENL
     [SUBGOAL_THEN `{z | z IN group_carrier
            (galois_group(k:A ring,l:B ring) (h:A->B)) /\
            (f:B->C)(z((f':C->B) x)) = y} =
                    {z | z IN group_carrier
                     (galois_group(k:A ring,l:B ring) (h:A->B)) /\ z(f' x)
                     = f' y}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:B->B` THEN
        ASM_CASES_TAC `(z:B->B) IN group_carrier
          (galois_group(k:A ring,l:B ring) (h:A->B))` THEN
          ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
        REWRITE_TAC[OPEN_IN_POINTWISE_TOPOLOGY_POINT]];
      SUBGOAL_THEN `{z | z IN group_carrier
              (galois_group(k:A ring,l:B ring) (h:A->B)) /\
              (f:B->C)(z((f':C->B) x)) = y} = {}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_SMT_TAC[];
        REWRITE_TAC[OPEN_IN_EMPTY]]];
    ASM_CASES_TAC `(x:C) = y` THEN
      ASM_REWRITE_TAC[EMPTY_GSPEC; OPEN_IN_EMPTY] THEN
    REWRITE_TAC[SET_RULE `!s:K->bool. {z | z IN s} = s`] THEN
    MESON_TAC[OPEN_IN_TOPSPACE; TOPSPACE_POINTWISE_TOPOLOGY]]);
   (REWRITE_TAC[krull_topology; CONTINUOUS_MAP_POINTWISE_TOPOLOGY;
          TOPSPACE_POINTWISE_TOPOLOGY] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:C->C` THEN DISCH_TAC THEN USE_THEN "t2"
    (MP_TAC o BETA_RULE o SPEC `z:C->C`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `(y:B) IN ring_carrier l` THENL
     [SUBGOAL_THEN `{z | z IN group_carrier
            (galois_group(k:A ring,l':C ring) (h':A->C)) /\
            (f':C->B)(z((f:B->C) x)) = y} =
                    {z | z IN group_carrier
                     (galois_group(k:A ring,l':C ring) (h':A->C)) /\
                     z(f x) = f y}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:C->C` THEN
        ASM_CASES_TAC `(z:C->C) IN group_carrier
          (galois_group(k:A ring,l':C ring) (h':A->C))` THEN
          ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
        REWRITE_TAC[OPEN_IN_POINTWISE_TOPOLOGY_POINT]];
      SUBGOAL_THEN `{z | z IN group_carrier
              (galois_group(k:A ring,l':C ring) (h':A->C)) /\
              (f':C->B)(z((f:B->C) x)) = y} = {}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_SMT_TAC[];
        REWRITE_TAC[OPEN_IN_EMPTY]]];
    ASM_CASES_TAC `(x:B) = y` THEN
      ASM_REWRITE_TAC[EMPTY_GSPEC; OPEN_IN_EMPTY] THEN
    REWRITE_TAC[SET_RULE `!s:K->bool. {z | z IN s} = s`] THEN
    MESON_TAC[OPEN_IN_TOPSPACE; TOPSPACE_POINTWISE_TOPOLOGY]])]);;

(* ------------------------------------------------------------------------- *)
(* Continuous inflation commutes with compatible maps                        *)
(* (GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_INFLATION), and a compatible  *)
(* pair induces a compatible pair on the levels G/U and G'/U' of the         *)
(* invariants (GROUP_QUOTIENT_COMPATIBLE_PAIR).                              *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_INFLATION = prove
 (`!r G (top:K topology) G' (top':L topology) (M:B group#(A->B->B))
     (act:K->B->B)
    (N:C group#(A->C->C)) (act':L->C->C) U U' (p:L->K) (f:B->C) pbar n w.
     profinite_group G top /\ profinite_group G' top' /\
     discrete_group_module r G top M act /\ discrete_group_module r G' top' N
         act' /\
     group_homomorphism(G',G) p /\ continuous_map(top',top) p /\
     module_homomorphism r (M,N) f /\
     (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
            ==> f(act (p g) x) = act' g (f x)) /\
     U normal_subgroup_of G /\ open_in top U /\
     U' normal_subgroup_of G' /\ open_in top' U' /\ IMAGE p U' SUBSET U /\
     group_homomorphism(quotient_group G' U',quotient_group G U) pbar /\
     (!x. x IN group_carrier G' ==> pbar(right_coset G' U' x) = right_coset G
         U (p x)) /\
     w IN group_carrier(FST(group_cohomology (quotient_group G U)
            (subgroup_generated (FST M) (group_invariants (subgroup_generated
                G U) M act),SND M)
            (group_quotient_action act) n))
     ==> group_compatible_cohomology_map (quotient_group G' U')
              (subgroup_generated (FST N) (group_invariants
                  (subgroup_generated G' U') N act'),SND N)
              (group_quotient_action act') n pbar f w IN
         group_carrier(FST(group_cohomology (quotient_group G' U')
              (subgroup_generated (FST N) (group_invariants
                  (subgroup_generated G' U') N act'),SND N)
              (group_quotient_action act') n)) /\
         group_continuous_compatible_cohomology_map G' top' N act' n p f
           (group_continuous_inflation G top U M act n w) =
         group_continuous_inflation G' top' U' N act' n
           (group_compatible_cohomology_map (quotient_group G' U')
              (subgroup_generated (FST N) (group_invariants
                  (subgroup_generated G' U') N act'),SND N)
              (group_quotient_action act') n pbar f w)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `MU = (subgroup_generated (FST(M:B group#(A->B->B)))
                      (group_invariants (subgroup_generated (G:K group) U) M
                          (act:K->B->B)),
                    SND (M:B group#(A->B->B)))` THEN
  ABBREV_TAC `NU = (subgroup_generated (FST(N:C group#(A->C->C)))
                      (group_invariants (subgroup_generated (G':L group) U') N
                          (act':L->C->C)),
                    SND (N:C group#(A->C->C)))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `group_module (r:A ring) (G:K group) (M:B group#(A->B->B))
      (act:K->B->B) /\
                group_module r (G':L group) (N:C group#(A->C->C))
                    (act':L->C->C)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[discrete_group_module]) THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `act:K->B->B`; `U:K->bool`]
    GROUP_QUOTIENT_INFLATION_COMPATIBLE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `N:C group#(A->C->C)`;
      `act':L->C->C`; `U':L->bool`]
    GROUP_QUOTIENT_INFLATION_COMPATIBLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. y IN group_carrier G' ==> (p:L->K) y IN group_carrier G`
      ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G',G) (p:L->K)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(w:((num->K->bool)->B)->bool) IN
                group_carrier(FST(group_cohomology (quotient_group (G:K group)
                    U)
                  (MU:B group#(A->B->B)) (group_quotient_action (act:K->B->B))
                      n))` THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_group (G:K group) U`; `MU:B
      group#(A->B->B)`;
                 `group_quotient_action (act:K->B->B)`; `n:num`]
                     CARRIER_GROUP_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(X_CHOOSE_THEN `c:(num->K->bool)->B`
      STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  (* the discrete compatible map on the quotients *)
  SUBGOAL_THEN `module_homomorphism (r:A ring) (MU:B group#(A->B->B),NU:C
      group#(A->C->C)) (f:B->C) /\
                (!g x. g IN group_carrier(quotient_group (G':L group) U') /\ x
                    IN group_carrier(FST MU)
                       ==> f(group_quotient_action (act:K->B->B)
                           ((pbar:(L->bool)->(K->bool)) g) x) =
                           group_quotient_action (act':L->C->C) g (f x))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
       `act:K->B->B`; `U:K->bool`]
      GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
    MP_TAC(ISPECL [`r:A ring`; `G':L group`; `N:C group#(A->C->C)`;
        `act':L->C->C`; `U':L->bool`]
      GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
    ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    MAP_EVERY EXPAND_TAC ["MU"; "NU"] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier(FST(M:B group#(A->B->B))) /\
          (!g. g IN U ==> (act:K->B->B) g x = x)
          ==> (f:B->C) x IN group_carrier(FST(N:C group#(A->C->C))) /\
              (!g. g IN U' ==> (act':L->C->C) g (f x) = f x)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:B` THEN STRIP_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      X_GEN_TAC `g:L` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:L) IN group_carrier G'` ASSUME_TAC THENL
       [ASM_SMT_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP; SUBGROUP_OF_IMP_SUBSET;
           SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `(p:L->K) g IN U` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC]
          THEN
      TRANS_TAC EQ_TRANS `(f:B->C)((act:K->B->B) ((p:L->K) g) x)` THEN
          CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
           ASM_REWRITE_TAC[];
        AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[FST] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `y:L` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x IN group_carrier(subgroup_generated (FST(M:B
        group#(A->B->B)))
                     (group_invariants (subgroup_generated (G:K group) U) M
                         (act:K->B->B))) /\
                  (f:B->C) x IN group_carrier(subgroup_generated (FST(N:C
                      group#(A->C->C)))
                     (group_invariants (subgroup_generated (G':L group) U') N
                         (act':L->C->C)))`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
    SUBGOAL_THEN `(p:L->K) y IN group_carrier G` ASSUME_TAC THENL
        [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_group G' (U':L->bool)`; `quotient_group
      G (U:K->bool)`;
                 `MU:B group#(A->B->B)`; `group_quotient_action (act:K->B->B)`;
                 `NU:C group#(A->C->C)`; `group_quotient_action (act':L->C->C)`;
                 `pbar:(L->bool)->(K->bool)`; `f:B->C`; `n:num`]
                     GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `c:(num->K->bool)->B` o
      CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `quotient_group G' (U':L->bool)`; `NU:C
       group#(A->C->C)`;
                   `group_quotient_action (act':L->C->C)`; `n:num`]
                       CARRIER_GROUP_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM]
        THEN
    EXISTS_TAC `group_compatible_cochain_map (quotient_group G' U') n
                  (pbar:(L->bool)->(K->bool)) (f:B->C) (c:(num->K->bool)->B)`
                      THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `quotient_group G (U:K->bool)`; `MU:B
        group#(A->B->B)`;
                          `group_quotient_action (act:K->B->B)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `M:B
      group#(A->B->B)`; `act:K->B->B`;
                 `U:K->bool`; `n:num`] GROUP_CONTINUOUS_INFLATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `c:(num->K->bool)->B` o
      CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `top':L topology`; `N:C
      group#(A->C->C)`; `act':L->C->C`;
                 `U':L->bool`; `n:num`] GROUP_CONTINUOUS_INFLATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `group_compatible_cochain_map (quotient_group G'
      U') n
                              (pbar:(L->bool)->(K->bool)) (f:B->C)
                                  (c:(num->K->bool)->B)` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `quotient_group G (U:K->bool)`; `MU:B
        group#(A->B->B)`;
                          `group_quotient_action (act:K->B->B)`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `G':L group`;
      `top':L topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `N:C group#(A->C->C)`;
                     `act':L->C->C`;
                 `p:L->K`; `f:B->C`; `n:num`]
                     GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `RESTRICTION (group_tuples G n)
                              (\t. (c:(num->K->bool)->B) (right_coset G U o
                                  t))` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_CONTINUOUS_INFLATION_COCYCLES THEN EXISTS_TAC `r:A
       ring` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[group_compatible_cochain_map; FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `t:num->L` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(p:L->K) o t IN group_tuples G n /\
                right_coset G' (U':L->bool) o t IN group_tuples
                    (quotient_group G' U') n`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(t:num->L) IN group_tuples G' n` THEN
    ASM_SIMP_TAC[group_tuples; IN_ELIM_THM; o_THM; QUOTIENT_GROUP] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `(t:num->L) i` THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `module r (MU:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  UNDISCH_TAC `(c:(num->K->bool)->B) IN group_cocycles (quotient_group G U)
      (MU:B group#(A->B->B))
                 (group_quotient_action (act:K->B->B)) n` THEN
  REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP IN_GROUP_COCHAINS th]) THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `(t:num->L) IN group_tuples G' n` THEN
  REWRITE_TAC[group_tuples; IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

let GROUP_QUOTIENT_COMPATIBLE_PAIR = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) G' (N:C group#(A->C->C))
     (act':L->C->C) U U' (p:L->K) (f:B->C) pbar.
        group_module r G M act /\ group_module r G' N act' /\
        group_homomorphism(G',G) p /\ module_homomorphism r (M,N) f /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> f(act (p g) x) = act' g (f x)) /\
        U normal_subgroup_of G /\ U' normal_subgroup_of G' /\
        IMAGE p U' SUBSET U /\
        (!x. x IN group_carrier G'
             ==> pbar(right_coset G' U' x) = right_coset G U (p x))
        ==> module_homomorphism r
              ((subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G U) M act),SND M),
               (subgroup_generated (FST N)
                 (group_invariants (subgroup_generated G' U') N act'),SND N))
              f /\
            (!g x. g IN group_carrier(quotient_group G' U') /\
                   x IN group_carrier(subgroup_generated (FST M)
                          (group_invariants (subgroup_generated G U) M act))
                   ==> f(group_quotient_action act (pbar g) x) =
                       group_quotient_action act' g (f x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`]
    GROUP_QUOTIENT_INFLATION_COMPATIBLE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `N:C group#(A->C->C)`;
                 `act':L->C->C`; `U':L->bool`]
    GROUP_QUOTIENT_INFLATION_COMPATIBLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. y IN group_carrier G' ==> (p:L->K) y IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G',G) (p:L->K)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`]
    GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `N:C group#(A->C->C)`;
                 `act':L->C->C`; `U':L->bool`]
    GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:B group#(A->B->B))) /\
        (!g. g IN U ==> (act:K->B->B) g x = x)
        ==> (f:B->C) x IN group_carrier(FST(N:C group#(A->C->C))) /\
            (!g. g IN U' ==> (act':L->C->C) g (f x) = f x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    X_GEN_TAC `g:L` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:L) IN group_carrier G'` ASSUME_TAC THENL
     [ASM_SMT_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP; SUBGROUP_OF_IMP_SUBSET;
                    SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:L->K) g IN U` ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (p:L->K) U' SUBSET U` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(f:B->C)((act:K->B->B) ((p:L->K) g) x)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FST] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC;
           ASSUME `U' normal_subgroup_of (G':L group)`] THEN
  X_GEN_TAC `y:L` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(pbar:(L->bool)->(K->bool)) (right_coset G' U' y) =
    right_coset G U ((p:L->K) y)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:L->K) y IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (CONJ
    (ASSUME `(p:L->K) y IN group_carrier G`)
    (ASSUME `x IN group_carrier(subgroup_generated (FST(M:B group#(A->B->B)))
               (group_invariants (subgroup_generated (G:K group) U) M
                 (act:K->B->B)))`))]) THEN
  SUBGOAL_THEN
   `x IN group_carrier(FST(M:B group#(A->B->B))) /\
    (!g. g IN U ==> (act:K->B->B) g x = x)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th =
      `x IN group_carrier(subgroup_generated (FST(M:B group#(A->B->B)))
              (group_invariants (subgroup_generated (G:K group) U) M
                (act:K->B->B)))`)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:B->C) x IN group_carrier(FST(N:C group#(A->C->C))) /\
    (!g. g IN U' ==> (act':L->C->C) g (f x) = f x)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:B->C) x IN group_carrier(subgroup_generated (FST(N:C group#(A->C->C)))
           (group_invariants (subgroup_generated (G':L group) U') N
              (act':L->C->C)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (CONJ
    (ASSUME `(y:L) IN group_carrier G'`)
    (ASSUME `(f:B->C) x IN
             group_carrier(subgroup_generated (FST(N:C group#(A->C->C)))
               (group_invariants (subgroup_generated (G':L group) U') N
                 (act':L->C->C)))`))]) THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Composites of compatible pairs are compatible pairs                       *)
(* (GROUP_COMPATIBLE_PAIR_COMPOSE), and at a finite Galois level the         *)
(* transport along an isomorphism of the top fields is a compatible pair     *)
(* (GALOIS_UNIT_COMPATIBLE_PAIR), so the induced map of the Galois           *)
(* cohomology of units is a module homomorphism                              *)
(* (GALOIS_UNIT_COHOMOLOGY_TRANSPORT) sending the class of a cocycle to the  *)
(* class of the transported cocycle                                          *)
(* (GALOIS_UNIT_COHOMOLOGY_TRANSPORT_CLASS).                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_COMPATIBLE_PAIR_COMPOSE = prove
 (`!(r:R ring) (G1:K group) (M1:A group#(R->A->A)) act1
    (G2:L group) (M2:B group#(R->B->B)) act2
    (G3:N group) (M3:C group#(R->C->C)) act3
    (p1:L->K) (f1:A->B) (p2:N->L) (f2:B->C).
        group_homomorphism (G2,G1) p1 /\
        module_homomorphism r (M1,M2) f1 /\
        (!g x. g IN group_carrier G2 /\ x IN group_carrier (FST M1)
               ==> f1 (act1 (p1 g) x) = act2 g (f1 x)) /\
        group_homomorphism (G3,G2) p2 /\
        module_homomorphism r (M2,M3) f2 /\
        (!g y. g IN group_carrier G3 /\ y IN group_carrier (FST M2)
               ==> f2 (act2 (p2 g) y) = act3 g (f2 y))
        ==> group_homomorphism (G3,G1) (p1 o p2) /\
            module_homomorphism r (M1,M3) (f2 o f1) /\
            (!g x. g IN group_carrier G3 /\ x IN group_carrier (FST M1)
                   ==> (f2 o f1) (act1 ((p1 o p2) g) x) =
                       act3 g ((f2 o f1) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `G2:L group` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `M2:B group#(R->B->B)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:N`; `x:A`] THEN STRIP_TAC THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `(p2:N->L) g IN group_carrier G2` ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G3:N group,G2:L group) p2` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f1:A->B) x IN group_carrier (FST(M2:B group#(R->B->B)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let GALOIS_UNIT_COMPATIBLE_PAIR = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e.
        galois_extension(k,c) j /\ ring_isomorphisms(c,c') (h,h') /\
        e IN finite_galois_subfields (k,c) j
        ==> group_module integer_ring
              (galois_group(k,subfield_generated c e) j)
              (zmodule(unit_group(subfield_generated c e))) (\f x. f x) /\
            group_module integer_ring
              (galois_group(k,subfield_generated c' (IMAGE h e)) (h o j))
              (zmodule(unit_group(subfield_generated c' (IMAGE h e))))
              (\f x. f x) /\
            group_homomorphism
              (galois_group(k,subfield_generated c' (IMAGE h e)) (h o j),
               galois_group(k,subfield_generated c e) j)
              (\s x. if x IN e then h'(s(h x)) else x) /\
            module_homomorphism integer_ring
              (zmodule(unit_group(subfield_generated c e)),
               zmodule(unit_group(subfield_generated c' (IMAGE h e)))) h /\
            (!g x. g IN group_carrier
                         (galois_group(k,subfield_generated c' (IMAGE h e))
                            (h o j)) /\
                   x IN group_carrier(unit_group(subfield_generated c e))
                   ==> h(if x IN e then h'(g(h x)) else x) = g(h x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `c':C ring`; `j:A->B`; `h:B->C`;
                 `h':C->B`; `e:B->bool`]
    FINITE_GALOIS_SUBFIELDS_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(e:B->bool) subfield_of c /\
                IMAGE (h:B->C) e subfield_of c'` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_FINITE_GALOIS_SUBFIELDS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (c:B ring) e) = e /\
    ring_carrier(subfield_generated (c':C ring) (IMAGE (h:B->C) e)) =
    IMAGE h e`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN
   `ring_isomorphisms (subfield_generated (c:B ring) e,
                       subfield_generated (c':C ring) (IMAGE (h:B->C) e))
                      (h,h')`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC RING_ISOMORPHISMS_BETWEEN_SUBRINGS THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier c` (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,subfield_generated (c:B ring) e) j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS; finite_extension;
                  field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `(h:B->C) o (j:A->B)`; `h:B->C`; `h':C->B`;
                 `k:A ring`; `subfield_generated (c:B ring) e`;
                 `subfield_generated (c':C ring) (IMAGE (h:B->C) e)`]
    GALOIS_GROUP_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_isomorphisms]) THEN
  MP_TAC(ISPECL [`subfield_generated (c:B ring) e`;
                 `subfield_generated (c':C ring) (IMAGE (h:B->C) e)`;
                 `h:B->C`] RING_HOMOMORPHISM_UNIT_GROUP_MODULE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    REWRITE_TAC[GSYM zmodule] THEN DISCH_TAC] THEN
  ASM_REWRITE_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; ZMODULE] THEN
  MAP_EVERY X_GEN_TAC [`g:C->C`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:B) IN e` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:B) IN group_carrier(unit_group(subfield_generated
                    (c:B ring) e))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; ring_unit] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(g:C->C)((h:B->C) y) IN IMAGE h e` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:C->C) IN group_carrier
        (galois_group(k:A ring,subfield_generated (c':C ring)
          (IMAGE (h:B->C) e)) ((h:B->C) o (j:A->B)))` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_IN_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->C)((h:B->C) y) IN ring_carrier c'` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (h:B->C) e subfield_of c'` THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let GALOIS_UNIT_COHOMOLOGY_TRANSPORT = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e n.
        galois_extension(k,c) j /\ ring_isomorphisms(c,c') (h,h') /\
        e IN finite_galois_subfields (k,c) j
        ==> module_homomorphism integer_ring
             (group_cohomology (galois_group(k,subfield_generated c e) j)
                (zmodule(unit_group(subfield_generated c e))) (\f x. f x) n,
              group_cohomology
                (galois_group(k,subfield_generated c' (IMAGE h e)) (h o j))
                (zmodule(unit_group(subfield_generated c' (IMAGE h e))))
                (\f x. f x) n)
             (group_compatible_cohomology_map
                (galois_group(k,subfield_generated c' (IMAGE h e)) (h o j))
                (zmodule(unit_group(subfield_generated c' (IMAGE h e))))
                (\f x. f x) n
                (\s x. if x IN e then h'(s(h x)) else x) h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GALOIS_UNIT_COMPATIBLE_PAIR) THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `galois_group(k:A ring,subfield_generated (c':C ring) (IMAGE (h:B->C) e))
       ((h:B->C) o (j:A->B))`;
    `galois_group(k:A ring,subfield_generated (c:B ring) e) j`;
    `zmodule(unit_group(subfield_generated (c:B ring) e))`;
    `\f:B->B x:B. f x`;
    `zmodule(unit_group(subfield_generated (c':C ring) (IMAGE (h:B->C) e)))`;
    `\f:C->C x:C. f x`;
    `\s x. if x IN e then (h':C->B)(s((h:B->C) x)) else x`;
    `h:B->C`; `n:num`] GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[ZMODULE] THEN SIMP_TAC[]);;

let GALOIS_UNIT_COHOMOLOGY_TRANSPORT_CLASS = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e n f.
        galois_extension(k,c) j /\ ring_isomorphisms(c,c') (h,h') /\
        e IN finite_galois_subfields (k,c) j /\
        f IN group_cocycles (galois_group(k,subfield_generated c e) j)
               (zmodule(unit_group(subfield_generated c e))) (\f x. f x) n
        ==> group_compatible_cochain_map
              (galois_group(k,subfield_generated c' (IMAGE h e)) (h o j)) n
              (\s x. if x IN e then h'(s(h x)) else x) h f IN
            group_cocycles
              (galois_group(k,subfield_generated c' (IMAGE h e)) (h o j))
              (zmodule(unit_group(subfield_generated c' (IMAGE h e))))
              (\f x. f x) n /\
            group_compatible_cohomology_map
              (galois_group(k,subfield_generated c' (IMAGE h e)) (h o j))
              (zmodule(unit_group(subfield_generated c' (IMAGE h e))))
              (\f x. f x) n
              (\s x. if x IN e then h'(s(h x)) else x) h
              (right_coset
                (subgroup_generated
                  (FST(group_cochains (galois_group(k,subfield_generated c e)
                    j)
                         (zmodule(unit_group(subfield_generated c e))) n))
                  (group_cocycles (galois_group(k,subfield_generated c e) j)
                     (zmodule(unit_group(subfield_generated c e)))
                     (\f x. f x) n))
                (group_coboundaries (galois_group(k,subfield_generated c e) j)
                   (zmodule(unit_group(subfield_generated c e)))
                   (\f x. f x) n)
                f) =
            right_coset
              (subgroup_generated
                (FST(group_cochains
                       (galois_group(k,subfield_generated c' (IMAGE h e))
                          (h o j))
                       (zmodule(unit_group(subfield_generated c'
                                             (IMAGE h e)))) n))
                (group_cocycles
                   (galois_group(k,subfield_generated c' (IMAGE h e)) (h o j))
                   (zmodule(unit_group(subfield_generated c' (IMAGE h e))))
                   (\f x. f x) n))
              (group_coboundaries
                 (galois_group(k,subfield_generated c' (IMAGE h e)) (h o j))
                 (zmodule(unit_group(subfield_generated c' (IMAGE h e))))
                 (\f x. f x) n)
              (group_compatible_cochain_map
                 (galois_group(k,subfield_generated c' (IMAGE h e)) (h o j)) n
                 (\s x. if x IN e then h'(s(h x)) else x) h f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `c':C ring`; `j:A->B`; `h:B->C`;
                 `h':C->B`; `e:B->bool`] GALOIS_UNIT_COMPATIBLE_PAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `galois_group(k:A ring,subfield_generated (c':C ring) (IMAGE (h:B->C) e))
       ((h:B->C) o (j:A->B))`;
    `galois_group(k:A ring,subfield_generated (c:B ring) e) j`;
    `zmodule(unit_group(subfield_generated (c:B ring) e))`;
    `\f:B->B x:B. f x`;
    `zmodule(unit_group(subfield_generated (c':C ring) (IMAGE (h:B->C) e)))`;
    `\f:C->C x:C. f x`;
    `\s x. if x IN e then (h':C->B)(s((h:B->C) x)) else x`;
    `h:B->C`; `n:num`; `f:(num->B->B)->B`]
    GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES) THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `galois_group(k:A ring,subfield_generated (c':C ring) (IMAGE (h:B->C) e))
       ((h:B->C) o (j:A->B))`;
    `galois_group(k:A ring,subfield_generated (c:B ring) e) j`;
    `zmodule(unit_group(subfield_generated (c:B ring) e))`;
    `\f:B->B x:B. f x`;
    `zmodule(unit_group(subfield_generated (c':C ring) (IMAGE (h:B->C) e)))`;
    `\f:C->C x:C. f x`;
    `\s x. if x IN e then (h':C->B)(s((h:B->C) x)) else x`;
    `h:B->C`; `n:num`] GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[ZMODULE] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* At a finite Galois level the transport is an isomorphism of Galois groups *)
(* (FINITE_GALOIS_SUBFIELD_TRANSPORT_ISOMORPHISMS), and it preserves norms   *)
(* (ALGEBRA_NORM_TRANSPORT), norm groups (NORM_GROUP_TRANSPORT) and the      *)
(* column sums of 2-cochains (GALOIS_COCYCLE_SUM_TRANSPORT).                 *)
(* ------------------------------------------------------------------------- *)

let FINITE_GALOIS_SUBFIELD_TRANSPORT_ISOMORPHISMS = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e.
        galois_extension(k,c) j /\ ring_isomorphisms(c,c') (h,h') /\
        e IN finite_galois_subfields (k,c) j
        ==> IMAGE h e IN finite_galois_subfields (k,c') (h o j) /\
            ring_carrier(subfield_generated c e) = e /\
            ring_carrier(subfield_generated c' (IMAGE h e)) = IMAGE h e /\
            ring_isomorphisms (subfield_generated c e,
                               subfield_generated c' (IMAGE h e)) (h,h') /\
            group_isomorphisms
             (galois_group(k,subfield_generated c e) j,
              galois_group(k,subfield_generated c' (IMAGE h e)) (h o j))
             ((\s y. if y IN IMAGE h e then h(s(h' y)) else y),
              (\t x. if x IN e then h'(t(h x)) else x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `c':C ring`; `j:A->B`; `h:B->C`;
                 `h':C->B`; `e:B->bool`]
    FINITE_GALOIS_SUBFIELDS_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(e:B->bool) subfield_of c /\
                IMAGE (h:B->C) e subfield_of c'` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_FINITE_GALOIS_SUBFIELDS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (c:B ring) e) = e /\
    ring_carrier(subfield_generated (c':C ring) (IMAGE (h:B->C) e)) =
    IMAGE h e`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN
   `ring_isomorphisms (subfield_generated (c:B ring) e,
                       subfield_generated (c':C ring) (IMAGE (h:B->C) e))
                      (h,h')`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC RING_ISOMORPHISMS_BETWEEN_SUBRINGS THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier c` (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,subfield_generated (c:B ring) e) j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS; finite_extension;
                  field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `(h:B->C) o (j:A->B)`; `h:B->C`; `h':C->B`;
                 `k:A ring`; `subfield_generated (c:B ring) e`;
                 `subfield_generated (c':C ring) (IMAGE (h:B->C) e)`]
    GALOIS_GROUP_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[o_THM]);;

let ALGEBRA_NORM_TRANSPORT = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e y.
        galois_extension(k,c) j /\ ring_isomorphisms(c,c') (h,h') /\
        e IN finite_galois_subfields (k,c) j /\ y IN e
        ==> algebra_norm(k,subfield_generated c' (IMAGE h e)) (h o j) (h y) =
            algebra_norm(k,subfield_generated c e) j y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `c':C ring`; `j:A->B`; `h:B->C`;
                 `h':C->B`; `e:B->bool`]
    FINITE_GALOIS_SUBFIELD_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> concl th =
      `IMAGE (h:B->C) e IN finite_galois_subfields (k:A ring,c') (h o j)`))
        THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> concl th =
      `(e:B->bool) IN finite_galois_subfields (k:A ring,c) j`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms] o
    check (fun th -> concl th = `ring_isomorphisms(c:B ring,c':C ring)
      (h,h')`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms] o
    check (fun th -> concl th = `ring_isomorphisms
      (subfield_generated (c:B ring) e,
       subfield_generated (c':C ring) (IMAGE (h:B->C) e)) (h,h')`)) THEN
  SUBGOAL_THEN `ring_monomorphism(k:A ring,c:B ring) j` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:B->C)((j:A->B)(algebra_norm(k,subfield_generated c' (IMAGE h e))
                         (h o j) (h y))) =
    h(j(algebra_norm(k,subfield_generated c e) j y))`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o AP_TERM `h':C->B`) THEN
    SUBGOAL_THEN `!z. z IN ring_carrier k
                      ==> (h':C->B)(h((j:A->B) z)) = j z`
    (fun th -> SIMP_TAC[th; ALGEBRA_TRACE_NORM_IN_CARRIER]) THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    UNDISCH_TAC `ring_monomorphism(k:A ring,c:B ring) j` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    MESON_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]] THEN
  SUBGOAL_THEN `(h:B->C) y IN IMAGE h e` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(h:B->C) o (j:A->B)`; `k:A ring`;
                 `subfield_generated c' (IMAGE (h:B->C) e)`; `(h:B->C) y`]
    ALGEBRA_TRACE_NORM_GALOIS) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated c (e:B->bool)`;
                 `y:B`] ALGEBRA_TRACE_NORM_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o REWRITE_RULE[o_THM] o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o ISPECL
   [`\s:B->B. s y`;
    `group_carrier(galois_group(k:A ring,subfield_generated c (e:B->bool))
      j)`] o
    MATCH_MP RING_HOMOMORPHISM_PRODUCT o
    check (fun th -> concl th =
      `ring_homomorphism (subfield_generated (c:B ring) e,
                          subfield_generated (c':C ring) (IMAGE (h:B->C) e))
                            h`)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
    ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    X_GEN_TAC `s:B->B` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_IN_IMAGE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISMS_IMP_ISOMORPHISM o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "group_isomorphisms" with Failure _ -> false)) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (SUBST1_TAC o SYM) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`subfield_generated c' (IMAGE (h:B->C) e)`;
                 `\s y. if y IN IMAGE (h:B->C) e then h(s((h':C->B) y)) else
                   y`;
                 `\s:C->C. s((h:B->C) y)`;
                 `group_carrier(galois_group(k:A ring,
                                subfield_generated c (e:B->bool)) j)`]
    RING_PRODUCT_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN
  REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier c` (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]);;

let NORM_GROUP_TRANSPORT = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e.
        galois_extension(k,c) j /\ ring_isomorphisms(c,c') (h,h') /\
        e IN finite_galois_subfields (k,c) j
        ==> norm_group (k,subfield_generated c' (IMAGE h e)) (h o j) =
            norm_group (k,subfield_generated c e) j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `c':C ring`; `j:A->B`; `h:B->C`;
                 `h':C->B`; `e:B->bool`]
    FINITE_GALOIS_SUBFIELD_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(subfield_generated (c:B ring) e) /\
    field(subfield_generated (c':C ring) (IMAGE (h:B->C) e))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS; GALOIS_IMP_FIELD_EXTENSION;
                  field_extension];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms] o
    check (fun th -> concl th = `ring_isomorphisms
      (subfield_generated (c:B ring) e,
       subfield_generated (c':C ring) (IMAGE (h:B->C) e)) (h,h')`)) THEN
  SUBGOAL_THEN
   `(!w. ring_unit (subfield_generated (c:B ring) e) w
         ==> ring_unit (subfield_generated (c':C ring) (IMAGE (h:B->C) e))
                       (h w)) /\
    (!w. ring_unit (subfield_generated (c':C ring) (IMAGE (h:B->C) e)) w
         ==> ring_unit (subfield_generated (c:B ring) e) ((h':C->B) w))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_IN_CARRIER; RING_0];
    ALL_TAC] THEN
  REWRITE_TAC[norm_group; EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:C` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(h':C->B) w` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(w:C) IN ring_carrier(subfield_generated c' (IMAGE (h:B->C) e))`
    ASSUME_TAC THENL [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
    SUBGOAL_THEN `(h':C->B) w IN e` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `c':C ring`; `j:A->B`; `h:B->C`;
                   `h':C->B`; `e:B->bool`; `(h':C->B) w`]
      ALGEBRA_NORM_TRANSPORT) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(h:B->C) w` THEN ASM_SIMP_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ALGEBRA_NORM_TRANSPORT THEN
    EXISTS_TAC `h':C->B` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[ring_unit]]);;

let GALOIS_COCYCLE_SUM_TRANSPORT = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e f s.
        galois_extension(k,c) j /\ ring_isomorphisms(c,c') (h,h') /\
        e IN finite_galois_subfields (k,c) j /\
        f IN group_carrier(FST(group_cochains
               (galois_group(k,subfield_generated c e) j)
               (zmodule(unit_group(subfield_generated c e))) 2)) /\
        s IN group_carrier(galois_group(k,subfield_generated c e) j)
        ==> group_sum (unit_group(subfield_generated c' (IMAGE h e)))
              (group_carrier
                (galois_group(k,subfield_generated c' (IMAGE h e)) (h o j)))
              (\t. group_compatible_cochain_map
                     (galois_group(k,subfield_generated c' (IMAGE h e))
                        (h o j)) 2
                     (\t x. if x IN e then h'(t(h x)) else x) h f
                     (\i. if i = 0 then t
                          else (\y. if y IN IMAGE h e then h(s(h' y))
                                    else y))) =
            h(group_sum (unit_group(subfield_generated c e))
                (group_carrier(galois_group(k,subfield_generated c e) j))
                (\t. f(\i. if i = 0 then t else s)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `c':C ring`; `j:A->B`; `h:B->C`;
                 `h':C->B`; `e:B->bool`]
    FINITE_GALOIS_SUBFIELD_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `ph = \s y. if y IN IMAGE (h:B->C) e then h(s((h':C->B) y)) else
    y` THEN
  ABBREV_TAC `ps = \t x. if x IN e then (h':C->B)(t((h:B->C) x)) else x` THEN
  ABBREV_TAC `G = galois_group(k:A ring,subfield_generated c (e:B->bool)) j`
    THEN
  ABBREV_TAC `G' = galois_group(k:A ring,subfield_generated c'
                     (IMAGE (h:B->C) e)) (h o j)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_isomorphisms] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "group_isomorphisms" with Failure _ -> false)) THEN
  SUBGOAL_THEN
   `(\y. if y IN IMAGE (h:B->C) e then h(s((h':C->B) y)) else y) =
    (ph:(B->B)->C->C) s`
  SUBST1_TAC THENL [EXPAND_TAC "ph" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(ph:(B->B)->C->C) s IN group_carrier G'` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (unit_group(subfield_generated c' (IMAGE (h:B->C) e)))
      (group_carrier G')
      (\t. h((f:(num->B->B)->B)
               (\i. if i = 0 then (ps:(C->C)->B->B) t else s)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    REWRITE_TAC[group_compatible_cochain_map; RESTRICTION] THEN
    ASM_REWRITE_TAC[GROUP_TUPLES_PAIR] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier G' = IMAGE (ph:(B->B)->C->C) (group_carrier G)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `t:C->C` THEN
    EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `(ps:(C->C)->B->B) t` THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE];
      STRIP_TAC THEN ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (unit_group(subfield_generated c' (IMAGE (h:B->C) e)))
      (group_carrier G)
      (\t. h((f:(num->B->B)->B) (\i. if i = 0 then t else s)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(G:(B->B)group))` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group(subfield_generated c (e:B->bool))`;
                 `unit_group(subfield_generated c' (IMAGE (h:B->C) e))`;
                 `h:B->C`; `group_carrier(G:(B->B)group)`;
                 `\t. (f:(num->B->B)->B)(\i. if i = 0 then t else s)`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_UNIT_GROUP; FINITE_RESTRICT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
      ASM_SMT_TAC[ring_isomorphisms];
      X_GEN_TAC `t:B->B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:(B->B)group`;
                     `zmodule(unit_group(subfield_generated c (e:B->bool)))`;
                     `f:(num->B->B)->B`] GROUP_COCHAINS_2_VALUE) THEN
      ASM_SIMP_TAC[ZMODULE]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

(* ------------------------------------------------------------------------- *)
(* The transport along an isomorphism of the top field is a homomorphism of  *)
(* Brauer groups.                                                            *)
(* ------------------------------------------------------------------------- *)

let BRAUER_GROUP_TRANSPORT = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h'.
        galois_extension(k,c) j /\ ring_isomorphisms(c,c') (h,h')
        ==> group_homomorphism
             (brauer_group (k,c) j,brauer_group (k,c') (h o j))
             (group_continuous_compatible_cohomology_map
                (galois_group(k,c') (h o j)) (krull_topology(k,c') (h o j))
                (zmodule(unit_group c')) (\f x. f x) 2
                (\s x. if x IN ring_carrier c then h'(s(h x)) else x) h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(c:B ring) /\ ring_homomorphism(k:A ring,c) j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[galois_extension; normal_extension; algebraic_extension;
                  field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(c:B ring,c':C ring) h` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(c':C ring) /\ IMAGE (h:B->C) (ring_carrier c) = ring_carrier c'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `(c:B ring) isomorphic_ring (c':C ring)` MP_TAC THENL
       [REWRITE_TAC[isomorphic_ring] THEN
        ASM_MESON_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM];
        DISCH_THEN(fun th ->
          ASM_MESON_TAC[MATCH_MP ISOMORPHIC_RING_FIELDNESS th])];
      ASM_MESON_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM;
                    RING_ISOMORPHISM_IMP_EPIMORPHISM; ring_epimorphism]];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(k:A ring,c':C ring) ((h:B->C) o j)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:A->B`; `h:B->C`; `k:A ring`; `c:B ring`; `c':C ring`]
      GALOIS_EXTENSION_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[SUBFIELD_GENERATED_RING_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `(h:B->C) o (j:A->B)`; `h:B->C`; `h':C->B`;
                 `k:A ring`; `c:B ring`; `c':C ring`]
    GALOIS_GROUP_TRANSPORT_HOMEOMORPHISMS) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  REWRITE_TAC[group_isomorphisms] THEN STRIP_TAC THEN
  REWRITE_TAC[brauer_group] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k:A ring,c:B ring) j`;
    `krull_topology(k:A ring,c:B ring) j`;
    `galois_group(k:A ring,c':C ring) ((h:B->C) o j)`;
    `krull_topology(k:A ring,c':C ring) ((h:B->C) o j)`;
    `zmodule(unit_group(c:B ring))`; `\(f:B->B) (x:B). f x`;
    `zmodule(unit_group(c':C ring))`; `\(f:C->C) (x:C). f x`;
    `\s x. if x IN ring_carrier c then (h':C->B)(s((h:B->C) x)) else x`;
    `h:B->C`; `2`] GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION] THEN
    REWRITE_TAC[zmodule; DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_UNIT_GROUP_MODULE] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`g:C->C`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier c` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(g:C->C)((h:B->C) x) IN ring_carrier c'` ASSUME_TAC THENL
     [UNDISCH_TAC `(g:C->C) IN group_carrier(galois_group(k:A ring,c':C ring)
                                               ((h:B->C) o j))` THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
      STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_IN_IMAGE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_isomorphisms] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "ring_isomorphisms" with Failure _ -> false)) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN]]);;
