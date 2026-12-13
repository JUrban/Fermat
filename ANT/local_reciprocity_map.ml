(* ========================================================================= *)
(* The local reciprocity map k^x -> Gal(k^ab/k).                             *)
(*                                                                           *)
(* For a local field k of characteristic zero with algebraic closure c, the  *)
(* Artin maps of the finite abelian extensions e of k in c (local_artin_map, *)
(* ANT/local_reciprocity.ml) are compatible under restriction                *)
(* (LOCAL_ARTIN_MAP_RESTRICTION), so they assemble into                      *)
(* local_reciprocity_map (k,c) j, a homomorphism from k^x to the Galois      *)
(* group of the maximal abelian extension k^ab = maximal_abelian_subfield    *)
(* (Algebra/abelian_extensions.ml): it is the unique homomorphism whose      *)
(* restriction to every finite abelian e is the Artin symbol at e            *)
(* (LOCAL_RECIPROCITY_MAP); the image of x acts on k^ab by a ring            *)
(* automorphism fixing k (LOCAL_RECIPROCITY_MAP_ACTION). A unit is a norm    *)
(* from a finite abelian e iff its image fixes e                             *)
(* (LOCAL_RECIPROCITY_MAP_NORM_GROUP). The image of the map is dense in      *)
(* Gal(k^ab/k) for the Krull topology (LOCAL_RECIPROCITY_MAP_DENSE); its     *)
(* kernel is the group of the units that are norms from every finite abelian *)
(* extension (LOCAL_RECIPROCITY_MAP_KERNEL), which by norm limitation (the   *)
(* norm group of a finite Galois extension is that of its maximal abelian    *)
(* subextension, LOCAL_NORM_LIMITATION) is the group of universal norms      *)
(* (LOCAL_RECIPROCITY_MAP_KERNEL_UNIVERSAL); and on the unramified extension *)
(* of degree d the image of x restricts to Frobenius to the power v(x)       *)
(* (LOCAL_RECIPROCITY_MAP_UNRAMIFIED). For a finite extension k' of k in c   *)
(* and y IN k'^x, the image of y under the map for k', restricted to k^ab,   *)
(* is the image of N_{k'/k}(y) under the map for k                           *)
(* (LOCAL_RECIPROCITY_MAP_NORM). The map does not depend on the algebraic    *)
(* closure: for an isomorphism h : c -> c' of closures, the map for c' is    *)
(* the transport of the map for c along h (LOCAL_RECIPROCITY_MAP_TRANSPORT,  *)
(* from the finite-level LOCAL_ARTIN_MAP_TRANSPORT).                         *)
(* ========================================================================= *)

needs "ANT/local_reciprocity.ml";;
needs "Algebra/abelian_extensions.ml";;

(* ------------------------------------------------------------------------- *)
(* The value of the Artin map at a finite level is a coset of the derived    *)
(* subgroup, determined by any of its elements; at an abelian level it is a  *)
(* single automorphism.                                                      *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ARTIN_MAP_COSET = prove
 (`!(k:A ring) (c:B ring) j e x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\ ring_unit k x
        ==> ?s. s IN group_carrier(galois_group(k,subfield_generated c e) j) /\
                local_artin_map (k,c) j e x =
                right_coset (galois_group(k,subfield_generated c e) j)
                  (derived_subgroup(galois_group(k,subfield_generated c e) j))
                  s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`]
    LOCAL_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT1 o CONJUNCT1 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; ABELIANIZATION] THEN
  MESON_TAC[]);;

let IN_LOCAL_ARTIN_MAP = prove
 (`!(k:A ring) (c:B ring) j e x s.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\ ring_unit k x
        ==> (s IN local_artin_map (k,c) j e x <=>
             s IN group_carrier(galois_group(k,subfield_generated c e) j) /\
             local_artin_map (k,c) j e x =
             right_coset (galois_group(k,subfield_generated c e) j)
               (derived_subgroup(galois_group(k,subfield_generated c e) j))
               s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; `x:A`]
    LOCAL_ARTIN_MAP_COSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->B` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = galois_group(k,subfield_generated c e) (j:A->B)` THEN
  MP_TAC(ISPEC `G:(B->B)group` SUBGROUP_DERIVED_SUBGROUP) THEN DISCH_TAC THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(s:B->B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[RIGHT_COSET; SUBSET;
                    SUBGROUP_OF_IMP_SUBSET];
      ASM_REWRITE_TAC[]] THEN
    CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[RIGHT_COSETS_EQ] THEN
    REWRITE_TAC[DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    EXISTS_TAC `s:B->B` THEN ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
    STRIP_TAC THEN ASM_SIMP_TAC[IN_RIGHT_COSET_SELF] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_RIGHT_COSET_SELF]]);;

let LOCAL_ARTIN_MAP_ABELIAN = prove
 (`!(k:A ring) (c:B ring) j e x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN abelian_galois_subfields (k,c) j /\ ring_unit k x
        ==> ?s. s IN group_carrier(galois_group(k,subfield_generated c e) j) /\
                local_artin_map (k,c) j e x = {s}`,
  REWRITE_TAC[IN_ABELIAN_GALOIS_SUBFIELDS] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; `x:A`]
    LOCAL_ARTIN_MAP_COSET) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `s:B->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o
    GEN_REWRITE_RULE I [GSYM DERIVED_SUBGROUP_EQ_TRIVIAL]) THEN
  ASM_SIMP_TAC[RIGHT_COSET_TRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* Restriction from a larger finite Galois level maps the Artin coset into   *)
(* the Artin coset of the smaller level.                                     *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ARTIN_MAP_RESTRICTION = prove
 (`!(k:A ring) (c:B ring) j e e' x s.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\
        e' IN finite_galois_subfields (k,c) j /\ e SUBSET e' /\
        ring_unit k x /\ s IN local_artin_map (k,c) j e' x
        ==> (\y. if y IN e then s y else y) IN local_artin_map (k,c) j e x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`; `x:A`;
                 `s:B->B`] IN_LOCAL_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`;
                 `e':B->bool`; `x:A`; `s:B->B`] LOCAL_ARTIN_MAP_TOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
  REWRITE_TAC[SUBGROUP_DERIVED_SUBGROUP] THEN
  SUBGOAL_THEN `(e:B->bool) subfield_of c /\ (e':B->bool) subfield_of c /\
                galois_extension(k,subfield_generated c e') (j:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_FINITE_GALOIS_SUBFIELDS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated c (e':B->bool)`;
                 `e:B->bool`] GALOIS_GROUP_RESTRICTION_FINITE_GALOIS) THEN
  ASM_SIMP_TAC[FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED] THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
               SET_RULE `(e:B->bool) SUBSET s ==> s INTER e = e`] THEN
  REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The reciprocity map: the element of Gal(k^ab/k) whose restriction to each *)
(* finite abelian extension e is the Artin symbol at e.                      *)
(* ------------------------------------------------------------------------- *)

let local_reciprocity_map = new_definition
 `local_reciprocity_map (k:A ring,c:B ring) (j:A->B) x =
    @f. f IN group_carrier
              (galois_group(k,subfield_generated c
                               (maximal_abelian_subfield(k,c) j)) j) /\
        !e. e IN abelian_galois_subfields(k,c) j
            ==> (\y. if y IN e then f y else y) IN
                local_artin_map (k,c) j e x`;;
let LOCAL_ARTIN_MAP_IN_GALOIS_GROUP = prove
 (`!(k:A ring) (c:B ring) j e x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\ ring_unit k x
        ==> ~(local_artin_map (k,c) j e x = {}) /\
            local_artin_map (k,c) j e x SUBSET
            group_carrier(galois_group(k,subfield_generated c e) j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LOCAL_ARTIN_MAP_COSET) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `galois_group(k,subfield_generated c e) (j:A->B)`
    SUBGROUP_DERIVED_SUBGROUP) THEN
  ASM_SIMP_TAC[RIGHT_COSET_NONEMPTY; RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET]);;

let LOCAL_RECIPROCITY_MAP_EXISTS = prove
 (`!(k:A ring) (c:B ring) j x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        ring_unit k x
        ==> ?f. f IN group_carrier
                  (galois_group(k,subfield_generated c
                                   (maximal_abelian_subfield(k,c) j)) j) /\
                !e. e IN abelian_galois_subfields(k,c) j
                    ==> (\y. if y IN e then f y else y) IN
                        local_artin_map (k,c) j e x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `galois_extension(k,c) (j:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field(c:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`]
    MAXIMAL_ABELIAN_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = maximal_abelian_subfield(k,c) (j:A->B)` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e. e IN finite_galois_subfields(k,subfield_generated c m) (j:A->B)
        ==> e SUBSET m /\ e subfield_of c /\
            e IN finite_galois_subfields(k,c) j`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e:B->bool) SUBSET m /\ e subfield_of c`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS]) THEN
      ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ];
      ASM_MESON_TAC[FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated c (m:B->bool)`;
                 `\e:B->bool. local_artin_map (k,c) (j:A->B) e x`]
    GALOIS_GROUP_COMPATIBLE_RESTRICTIONS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[galois_extension]; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `e:B->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:B->bool` o check (fun th ->
        can (term_match []
          `!e. e IN finite_galois_subfields(k,l) (j:A->B) ==> P e`)
          (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
                   SET_RULE `(e:B->bool) SUBSET s ==> s INTER e = e`] THEN
      MATCH_MP_TAC LOCAL_ARTIN_MAP_IN_GALOIS_GROUP THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`e:B->bool`; `e':B->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `s:B->B` THEN
    DISCH_TAC THEN MATCH_MP_TAC LOCAL_ARTIN_MAP_RESTRICTION THEN
    EXISTS_TAC `e':B->bool` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:B->B` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:B->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:B->bool` o check (fun th ->
        can (term_match []
          `!e. e IN finite_galois_subfields(k,l) (j:A->B) ==> P e`)
          (concl th) &&
        can (find_term (fun t -> t = `f:B->B`)) (concl th))) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `(e:B->bool) SUBSET m` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[maximal_abelian_subfield] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED] THEN
  ASM_MESON_TAC[IN_ABELIAN_GALOIS_SUBFIELDS]);;

let LOCAL_RECIPROCITY_MAP_UNIQUE = prove
 (`!(k:A ring) (c:B ring) j x f g.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        ring_unit k x /\
        f IN group_carrier
              (galois_group(k,subfield_generated c
                               (maximal_abelian_subfield(k,c) j)) j) /\
        g IN group_carrier
              (galois_group(k,subfield_generated c
                               (maximal_abelian_subfield(k,c) j)) j) /\
        (!e. e IN abelian_galois_subfields(k,c) j
             ==> (\y. if y IN e then f y else y) IN
                 local_artin_map (k,c) j e x) /\
        (!e. e IN abelian_galois_subfields(k,c) j
             ==> (\y. if y IN e then g y else y) IN
                 local_artin_map (k,c) j e x)
        ==> f = g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `galois_extension(k,c) (j:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`]
    MAXIMAL_ABELIAN_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = maximal_abelian_subfield(k,c) (j:A->B)` THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
  ASM_CASES_TAC `(y:B) IN m` THENL
   [SUBGOAL_THEN
     `?e. e IN abelian_galois_subfields(k,c) (j:A->B) /\ (y:B) IN e`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(y:B) IN m` THEN EXPAND_TAC "m" THEN
      REWRITE_TAC[maximal_abelian_subfield; IN_UNIONS] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; `x:A`]
      LOCAL_ARTIN_MAP_ABELIAN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:B->bool` o check (fun th ->
      can (term_match []
        `!e. e IN abelian_galois_subfields(k,c) (j:A->B) ==> P e`)
        (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:B->bool` o check (fun th ->
      can (term_match []
        `!e. e IN abelian_galois_subfields(k,c) (j:A->B) ==> P e`)
        (concl th))) THEN
    ASM_REWRITE_TAC[IN_SING] THEN
    DISCH_THEN(MP_TAC o C AP_THM `y:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o C AP_THM `y:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    SUBGOAL_THEN
     `!z:B->B. z IN group_carrier(galois_group(k,subfield_generated c m)
                                              (j:A->B))
               ==> z y = y`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; permutes] THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]]);;
let LOCAL_RECIPROCITY_MAP_PROPERTY = prove
 (`!(k:A ring) (c:B ring) j x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        ring_unit k x
        ==> local_reciprocity_map (k,c) j x IN
            group_carrier
              (galois_group(k,subfield_generated c
                               (maximal_abelian_subfield(k,c) j)) j) /\
            !e. e IN abelian_galois_subfields(k,c) j
                ==> (\y. if y IN e then local_reciprocity_map (k,c) j x y
                         else y) IN local_artin_map (k,c) j e x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[local_reciprocity_map] THEN
  CONV_TAC SELECT_CONV THEN MATCH_MP_TAC LOCAL_RECIPROCITY_MAP_EXISTS THEN
  ASM_REWRITE_TAC[]);;

let LOCAL_ARTIN_MAP_RESTRICTION_MUL = prove
 (`!(k:A ring) (c:B ring) j e x y f1 f2.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN abelian_galois_subfields(k,c) j /\
        ring_unit k x /\ ring_unit k y /\
        f1 IN group_carrier
              (galois_group(k,subfield_generated c
                               (maximal_abelian_subfield(k,c) j)) j) /\
        f2 IN group_carrier
              (galois_group(k,subfield_generated c
                               (maximal_abelian_subfield(k,c) j)) j) /\
        (\z. if z IN e then f1 z else z) IN local_artin_map (k,c) j e x /\
        (\z. if z IN e then f2 z else z) IN local_artin_map (k,c) j e y
        ==> (\z. if z IN e then (f1 o f2) z else z) IN
            local_artin_map (k,c) j e (ring_mul k x y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `galois_extension(k,c) (j:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`]
    MAXIMAL_ABELIAN_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = maximal_abelian_subfield(k,c) (j:A->B)` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_ABELIAN_GALOIS_SUBFIELDS]) THEN
  SUBGOAL_THEN `(e:B->bool) SUBSET m /\ e subfield_of c` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "m" THEN REWRITE_TAC[maximal_abelian_subfield] THEN
      ASM SET_TAC[];
      ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS]];
    ALL_TAC] THEN
  ABBREV_TAC `G = galois_group(k,subfield_generated c e) (j:A->B)` THEN
  MAP_EVERY (fun (u,v) ->
    MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; u; v]
      IN_LOCAL_ARTIN_MAP)) 
   [`x:A`,`\z:B. if z IN e then f1 z else z`;
    `y:A`,`\z:B. if z IN e then f2 z else z`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`]
    LOCAL_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPECL [`x:A`; `y:A`] o
             MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (el 3 (CONJUNCTS ABELIANIZATION)) o
    rand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(\z:B. if z IN e then (f1 o f2) z else z) =
                group_mul G (\z. if z IN e then f1 z else z)
                            (\z. if z IN e then f2 z else z)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated c (m:B->bool)`;
                   `e:B->bool`] GALOIS_GROUP_RESTRICTION_FINITE_GALOIS) THEN
    ASM_SIMP_TAC[FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_SUBFIELD_GENERATED;
                 SET_RULE `(e:B->bool) SUBSET s ==> s INTER e = e`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
               CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o SPECL [`f1:B->B`; `f2:B->B`] o
               MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[el 3 (CONJUNCTS GALOIS_GROUP)];
    MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    REWRITE_TAC[SUBGROUP_DERIVED_SUBGROUP] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]]);;

let LOCAL_RECIPROCITY_MAP = prove
 (`!(k:A ring) (c:B ring) j.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j
        ==> group_homomorphism
             (unit_group k,
              galois_group(k,subfield_generated c
                               (maximal_abelian_subfield(k,c) j)) j)
             (local_reciprocity_map (k,c) j) /\
            (!e x. e IN abelian_galois_subfields(k,c) j /\ ring_unit k x
                   ==> local_artin_map (k,c) j e x =
                       {\y. if y IN e then local_reciprocity_map (k,c) j x y
                            else y}) /\
            (!f. group_homomorphism
                    (unit_group k,
                     galois_group(k,subfield_generated c
                                      (maximal_abelian_subfield(k,c) j)) j)
                    f /\
                   (!e x. e IN abelian_galois_subfields(k,c) j /\
                          ring_unit k x
                          ==> (\y. if y IN e then f x y else y) IN
                              local_artin_map (k,c) j e x)
                   ==> !x. ring_unit k x
                           ==> f x = local_reciprocity_map (k,c) j x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
              IN_ELIM_THM] THEN
  ASM_SIMP_TAC[LOCAL_RECIPROCITY_MAP_PROPERTY] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  REWRITE_TAC[el 3 (CONJUNCTS GALOIS_GROUP)] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `ring_mul k x y:A`]
    LOCAL_RECIPROCITY_MAP_UNIQUE) THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; LOCAL_RECIPROCITY_MAP_PROPERTY] THEN
    CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group(k,subfield_generated c
                      (maximal_abelian_subfield(k,c) (j:A->B))) j`;
      `local_reciprocity_map (k,c) (j:A->B) x`;
      `local_reciprocity_map (k,c) (j:A->B) y`] GROUP_MUL) THEN
    ASM_SIMP_TAC[LOCAL_RECIPROCITY_MAP_PROPERTY;
                 el 3 (CONJUNCTS GALOIS_GROUP)];
    X_GEN_TAC `e:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC LOCAL_ARTIN_MAP_RESTRICTION_MUL THEN
    ASM_SIMP_TAC[LOCAL_RECIPROCITY_MAP_PROPERTY]];
    MAP_EVERY X_GEN_TAC [`e:B->bool`; `x:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; `x:A`]
    LOCAL_ARTIN_MAP_ABELIAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `x:A`]
    LOCAL_RECIPROCITY_MAP_PROPERTY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `e:B->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    X_GEN_TAC `f:A->B->B` THEN STRIP_TAC THEN X_GEN_TAC `x:A` THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `x:A`]
    LOCAL_RECIPROCITY_MAP_UNIQUE) THEN
  ASM_SIMP_TAC[LOCAL_RECIPROCITY_MAP_PROPERTY] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The image of x acts on k^ab by a ring automorphism fixing k.              *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RECIPROCITY_MAP_ACTION = prove
 (`!(k:A ring) (c:B ring) j x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        ring_unit k x
        ==> (!u. u IN maximal_abelian_subfield(k,c) j
                 ==> local_reciprocity_map (k,c) j x u IN
                     maximal_abelian_subfield(k,c) j) /\
            (!u v. u IN maximal_abelian_subfield(k,c) j /\
                   v IN maximal_abelian_subfield(k,c) j
                   ==> local_reciprocity_map (k,c) j x (ring_mul c u v) =
                       ring_mul c (local_reciprocity_map (k,c) j x u)
                                  (local_reciprocity_map (k,c) j x v)) /\
            (!z. z IN ring_carrier k
                 ==> local_reciprocity_map (k,c) j x (j z) = j z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `galois_extension(k:A ring,c:B ring) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`]
    MAXIMAL_ABELIAN_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `x:A`]
    LOCAL_RECIPROCITY_MAP_PROPERTY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM;
               CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  REWRITE_TAC[ring_automorphism] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[PERMUTES_IN_IMAGE];
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[ring_homomorphism] THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    REWRITE_TAC[SUBFIELD_GENERATED] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The image of k^x is dense in Gal(k^ab/k) for the Krull topology.          *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RECIPROCITY_MAP_DENSE = prove
 (`!(k:A ring) (c:B ring) j.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j
        ==> (pointwise_topology
              (group_carrier
                (galois_group(k,subfield_generated c
                                 (maximal_abelian_subfield(k,c) j)) j)))
            closure_of
            IMAGE (local_reciprocity_map (k,c) j) {x | ring_unit k x} =
            group_carrier
             (galois_group(k,subfield_generated c
                              (maximal_abelian_subfield(k,c) j)) j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `galois_extension(k,c) (j:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`]
    MAXIMAL_ABELIAN_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CLOSURE_OF_POINTWISE_TOPOLOGY o
    lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[LOCAL_RECIPROCITY_MAP_PROPERTY];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `f:B->B` THEN
  EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `b:B->bool` THEN DISCH_TAC THEN
  ABBREV_TAC `m = maximal_abelian_subfield(k,c) (j:A->B)` THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated c (m:B->bool)`;
                 `(b:B->bool) INTER m`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_SIMP_TAC[FINITE_INTER; CARRIER_SUBFIELD_GENERATED_SUBFIELD;
               INTER_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
    FINITE_GALOIS_SUBFIELDS_MAXIMAL_ABELIAN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:B->bool) subfield_of c` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_ABELIAN_GALOIS_SUBFIELDS; IN_FINITE_GALOIS_SUBFIELDS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y:B. if y IN e then f y else y) IN
    group_carrier(galois_group(k,subfield_generated c e) (j:A->B))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated c (m:B->bool)`;
                   `e:B->bool`] GALOIS_GROUP_RESTRICTION_FINITE_GALOIS) THEN
    ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
                 SET_RULE `(e:B->bool) SUBSET s ==> s INTER e = e`] THEN
    REWRITE_TAC[group_epimorphism] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `f:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`]
    LOCAL_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[IN_ABELIAN_GALOIS_SUBFIELDS]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [group_epimorphism] o
             CONJUNCT1) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE o SPEC
   `right_coset (galois_group(k,subfield_generated c e) (j:A->B))
     (derived_subgroup(galois_group(k,subfield_generated c e) j))
     (\y:B. if y IN e then f y else y)`) THEN
  REWRITE_TAC[ABELIANIZATION; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [GSYM EXTENSION] o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `local_artin_map (k,c) (j:A->B) e x`))
        (concl th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`] LOCAL_RECIPROCITY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`e:B->bool`; `x:A`] o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    can (term_match []
      `right_coset G D s = local_artin_map (k,c) (j:A->B) e x`)
      (concl th))) THEN
  SUBGOAL_THEN
   `derived_subgroup(galois_group(k,subfield_generated c e) (j:A->B)) =
    {group_id(galois_group(k,subfield_generated c e) j)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[DERIVED_SUBGROUP_EQ_TRIVIAL] THEN
    ASM_SMT_TAC[IN_ABELIAN_GALOIS_SUBFIELDS];
    ASM_SIMP_TAC[RIGHT_COSET_TRIVIAL]] THEN
  REWRITE_TAC[SET_RULE `{a:B->B} = {b} <=> a = b`] THEN DISCH_TAC THEN
  EXISTS_TAC `local_reciprocity_map (k,c) (j:A->B) x` THEN
  CONJ_TAC THENL [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(y:B) IN m` THENL
   [FIRST_X_ASSUM(MP_TAC o C AP_THM `y:B` o check (fun th ->
      can (term_match [] `(\y:B. if y IN e then f y else y) = g`)
        (concl th))) THEN
    SUBGOAL_THEN `(y:B) IN e` (fun th -> REWRITE_TAC[th]) THEN ASM SET_TAC[];
    SUBGOAL_THEN
     `!z:B->B. z IN group_carrier(galois_group(k,subfield_generated c m)
                                              (j:A->B))
               ==> z y = y`
     (fun th -> ASM_SIMP_TAC[th; LOCAL_RECIPROCITY_MAP_PROPERTY]) THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; permutes] THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `x:A`]
    LOCAL_RECIPROCITY_MAP_PROPERTY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; permutes] THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]);;

(* ------------------------------------------------------------------------- *)
(* At a finite abelian level, a unit is a norm iff its image fixes e.        *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RECIPROCITY_MAP_NORM_GROUP = prove
 (`!(k:A ring) (c:B ring) j e x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN abelian_galois_subfields(k,c) j /\ ring_unit k x
        ==> (x IN norm_group (k,subfield_generated c e) j <=>
             !y. y IN e ==> local_reciprocity_map (k,c) j x y = y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`]
    LOCAL_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_ABELIAN_GALOIS_SUBFIELDS]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM; UNIT_GROUP] THEN
  ASM_REWRITE_TAC[ABELIANIZATION] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`]
    LOCAL_RECIPROCITY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`e:B->bool`; `x:A`] o
             CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `derived_subgroup(galois_group(k,subfield_generated c e) (j:A->B)) =
    {group_id(galois_group(k,subfield_generated c e) j)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[DERIVED_SUBGROUP_EQ_TRIVIAL] THEN
    ASM_MESON_TAC[IN_ABELIAN_GALOIS_SUBFIELDS];
    REWRITE_TAC[GALOIS_GROUP; SET_RULE `{a:B->B} = {b} <=> a = b`] THEN
    REWRITE_TAC[FUN_EQ_THM; I_THM] THEN AP_TERM_TAC THEN ABS_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel: the units that are norms from every finite abelian extension. *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RECIPROCITY_MAP_KERNEL = prove
 (`!(k:A ring) (c:B ring) j.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j
        ==> group_kernel
              (unit_group k,
               galois_group(k,subfield_generated c
                               (maximal_abelian_subfield(k,c) j)) j)
              (local_reciprocity_map (k,c) j) =
            {x | ring_unit k x /\
                 !e. e IN abelian_galois_subfields(k,c) j
                     ==> x IN norm_group (k,subfield_generated c e) j}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM; UNIT_GROUP;
              GALOIS_GROUP] THEN
  X_GEN_TAC `x:A` THEN ASM_CASES_TAC `ring_unit k (x:A)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!e. e IN abelian_galois_subfields(k,c) (j:A->B)
        ==> ((x:A) IN norm_group (k,subfield_generated c e) j <=>
             (\y:B. if y IN e then local_reciprocity_map (k,c) j x y else y) =
             I)`
  (fun th -> SIMP_TAC[th]) THENL
   [X_GEN_TAC `e:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; `x:A`]
      LOCAL_RECIPROCITY_MAP_NORM_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; I_THM] THEN AP_TERM_TAC THEN ABS_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FUN_EQ_THM; I_THM; COND_ID];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `galois_extension(k,c) (j:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`]
    MAXIMAL_ABELIAN_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; I_THM] THEN X_GEN_TAC `y:B` THEN
  ASM_CASES_TAC `(y:B) IN maximal_abelian_subfield(k,c) (j:A->B)` THENL
   [UNDISCH_TAC `(y:B) IN maximal_abelian_subfield(k,c) (j:A->B)` THEN
    REWRITE_TAC[maximal_abelian_subfield; IN_UNIONS] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:B->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:B->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `local_reciprocity_map (k,c) (j:A->B) x`))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `y:B`) THEN
    ASM_REWRITE_TAC[I_THM];
    MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `x:A`]
      LOCAL_RECIPROCITY_MAP_PROPERTY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; permutes] THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]]);;

(* ------------------------------------------------------------------------- *)
(* On the unramified extension of degree d: Frobenius to the power v(x).     *)
(* ------------------------------------------------------------------------- *)

let LOCAL_UNRAMIFIED_EXTENSION_ABELIAN = prove
 (`!(k:A ring) (c:B ring) j d.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        0 < d
        ==> ring_carrier(local_unramified_extension (k,c) j d) IN
            abelian_galois_subfields (k,c) j /\
            ring_carrier(local_unramified_extension (k,c) j d) SUBSET
            maximal_abelian_subfield (k,c) j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `(e:B->bool) IN u /\ m = UNIONS u ==> e IN u /\ e SUBSET m`) THEN
  REWRITE_TAC[maximal_abelian_subfield; IN_ABELIAN_GALOIS_SUBFIELDS] THEN
  ASM_SIMP_TAC[LOCAL_UNRAMIFIED_EXTENSION] THEN
  REWRITE_TAC[local_unramified_extension;
              SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  REWRITE_TAC[GSYM local_unramified_extension] THEN
  MATCH_MP_TAC CYCLIC_IMP_ABELIAN_GROUP THEN REWRITE_TAC[cyclic_group] THEN
  SUBGOAL_THEN `?z:B->B. local_frobenius_lift (k,c) (j:A->B) z`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LOCAL_FROBENIUS_LIFT_EXISTS]; ALL_TAC] THEN
  ASM_SMT_TAC[LOCAL_UNRAMIFIED_EXTENSION_FROBENIUS]);;

let LOCAL_RECIPROCITY_MAP_UNRAMIFIED = prove
 (`!(k:A ring) (c:B ring) j d z x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        0 < d /\ local_frobenius_lift (k,c) j z /\ ring_unit k x
        ==> (\y. if y IN ring_carrier(local_unramified_extension (k,c) j d)
                 then local_reciprocity_map (k,c) j x y else y) =
            group_zpow
              (galois_group(k,local_unramified_extension (k,c) j d) j)
              (\y. if y IN ring_carrier(local_unramified_extension (k,c) j d)
                   then z y else y)
              (local_valuation k x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `d:num`]
    LOCAL_UNRAMIFIED_EXTENSION_ABELIAN) THEN
  ASM_REWRITE_TAC[IN_ABELIAN_GALOIS_SUBFIELDS] THEN
  SUBGOAL_THEN
   `subfield_generated c
     (ring_carrier(local_unramified_extension (k,c) (j:A->B) d)) =
    local_unramified_extension (k,c) j d`
  (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
   [REWRITE_TAC[local_unramified_extension;
                SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`] LOCAL_RECIPROCITY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_carrier(local_unramified_extension (k,c) (j:A->B) d)`; `x:A`] o
   CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_ABELIAN_GALOIS_SUBFIELDS] THEN
  ASM_SIMP_TAC[LOCAL_ARTIN_MAP_UNRAMIFIED] THEN
  SUBGOAL_THEN
   `derived_subgroup
     (galois_group(k,local_unramified_extension (k,c) (j:A->B) d) j) =
    {group_id(galois_group(k,local_unramified_extension (k,c) j d) j)}`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[DERIVED_SUBGROUP_EQ_TRIVIAL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_COSET_TRIVIAL; GROUP_ZPOW;
               LOCAL_UNRAMIFIED_EXTENSION_FROBENIUS] THEN
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Norm limitation: the norm group of a finite Galois extension is that of   *)
(* its maximal abelian subextension; hence the kernel of the reciprocity     *)
(* map is the group of universal norms.                                      *)
(* ------------------------------------------------------------------------- *)

let LOCAL_NORM_LIMITATION = prove
 (`!(k:A ring) (c:B ring) j e.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j
        ==> norm_group (k,subfield_generated c e) j =
            norm_group (k,subfield_generated c
              (fixed_field (subfield_generated c e)
                (derived_subgroup(galois_group(k,subfield_generated c e) j))))
              j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `galois_extension(k,c) (j:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field(c:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
    ABELIAN_GALOIS_SUBFIELDS_FIXED_FIELD_DERIVED) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = galois_group(k,subfield_generated c e) (j:A->B)` THEN
  ABBREV_TAC `D = derived_subgroup(G:(B->B)group)` THEN
  ABBREV_TAC `kd = fixed_field (subfield_generated c e) (D:(B->B)->bool)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(kd:B->bool) IN finite_galois_subfields (k,c) (j:A->B)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_ABELIAN_GALOIS_SUBFIELDS]; ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; t]
      LOCAL_ARTIN_MAP) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2))
   [`e:B->bool`; `kd:B->bool`] THEN
  REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM; UNIT_GROUP;
              ABELIANIZATION] THEN
  X_GEN_TAC `x:A` THEN ASM_CASES_TAC `ring_unit k (x:A)` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM EXTENSION] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; `x:A`]
    LOCAL_ARTIN_MAP_COSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `kd:B->bool`;
                 `e:B->bool`; `x:A`; `s:B->B`] LOCAL_ARTIN_MAP_TOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(D:(B->B)->bool) subgroup_of G` ASSUME_TAC THENL
   [UNDISCH_TAC `derived_subgroup (G:(B->B)group) = D` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[SUBGROUP_DERIVED_SUBGROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN
  SUBGOAL_THEN
   `(\y:B. if y IN kd then s y else y) IN
    group_carrier(galois_group(k,subfield_generated c kd) (j:A->B))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `kd:B->bool`; `x:A`]
      LOCAL_ARTIN_MAP_IN_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
     `(a:B->B) IN s ==> (~(s = {}) /\ s SUBSET t) ==> a IN t`) THEN
    MATCH_MP_TAC LOCAL_ARTIN_MAP_RESTRICTION THEN
    EXISTS_TAC `e:B->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[IN_LOCAL_ARTIN_MAP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; SUBGROUP_DERIVED_SUBGROUP] THEN
  SUBGOAL_THEN
   `derived_subgroup(galois_group(k,subfield_generated c kd) (j:A->B)) =
    {group_id(galois_group(k,subfield_generated c kd) j)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[DERIVED_SUBGROUP_EQ_TRIVIAL] THEN
    ASM_SMT_TAC[IN_ABELIAN_GALOIS_SUBFIELDS];
    ALL_TAC] THEN
  REWRITE_TAC[IN_SING; GALOIS_GROUP] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    can (term_match []
      `group_carrier(galois_group(a:B ring,b:B ring) (I:B->B)) = D`)
      (concl th))) THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `(s:B->B) permutes ring_carrier(subfield_generated c e) /\
    ring_automorphism (subfield_generated c e) s`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `(s:B->B) IN group_carrier G` THEN EXPAND_TAC "G" THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (subfield_generated c e) kd) =
    (kd:B->bool)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN
    SUBGOAL_THEN `(e:B->bool) subfield_of c /\ kd subfield_of c`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; I_THM] THEN MESON_TAC[]);;

let LOCAL_RECIPROCITY_MAP_KERNEL_UNIVERSAL = prove
 (`!(k:A ring) (c:B ring) j.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j
        ==> group_kernel
              (unit_group k,
               galois_group(k,subfield_generated c
                               (maximal_abelian_subfield(k,c) j)) j)
              (local_reciprocity_map (k,c) j) =
            {x | ring_unit k x /\
                 !e. e IN finite_galois_subfields(k,c) j
                     ==> x IN norm_group (k,subfield_generated c e) j}`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LOCAL_RECIPROCITY_MAP_KERNEL] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `ring_unit k (x:A)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `field(c:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION;
                  GALOIS_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `e:B->bool` THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[LOCAL_NORM_LIMITATION] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
      ABELIAN_GALOIS_SUBFIELDS_FIXED_FIELD_DERIVED) THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[IN_ABELIAN_GALOIS_SUBFIELDS]]);;

(* ------------------------------------------------------------------------- *)
(* Norm compatibility: for a finite extension k' of k in c and y IN k'^x,    *)
(* the image of y under the reciprocity map of k', restricted to k^ab, is    *)
(* the image of N_{k'/k}(y) under the reciprocity map of k.                  *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RECIPROCITY_MAP_NORM = prove
 (`!(k:A ring) (c:B ring) j e' y.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e' subfield_of c /\ IMAGE j (ring_carrier k) SUBSET e' /\
        finite_extension(k,subfield_generated c e') j /\
        ring_unit (subfield_generated c e') y
        ==> (\z. if z IN maximal_abelian_subfield(k,c) j
                 then local_reciprocity_map (subfield_generated c e',c) I y z
                 else z) =
            local_reciprocity_map (k,c) j
              (algebra_norm(k,subfield_generated c e') j y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `galois_extension(k,c) (j:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field(c:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`]
    LOCAL_FIELD_INTERMEDIATE_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit k (algebra_norm(k,subfield_generated c e') (j:A->B) y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated c (e':B->bool)`;
                   `y:B`] ALGEBRA_NORM_UNIT) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[finite_extension; field_extension;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                    FINITE_EXTENSION_FREE_BASIS; RING_UNIT_IN_CARRIER];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `x = algebra_norm(k,subfield_generated c e') (j:A->B) y` THEN
  ABBREV_TAC `kk = subfield_generated c (e':B->bool)` THEN
  ABBREV_TAC `sig = local_reciprocity_map (kk,c) I (y:B)` THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:B` THEN
  ASM_CASES_TAC `(z:B) IN maximal_abelian_subfield(k,c) (j:A->B)` THEN
  ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `(z:B) IN maximal_abelian_subfield(k,c) (j:A->B)` THEN
  REWRITE_TAC[maximal_abelian_subfield; IN_UNIONS] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(e:B->bool) IN finite_galois_subfields(k,c) (j:A->B)`
  ASSUME_TAC THENL [ASM_MESON_TAC[IN_ABELIAN_GALOIS_SUBFIELDS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e':B->bool`;
                 `e:B->bool`] FINITE_GALOIS_SUBFIELDS_ENVELOPE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `E:B->bool`;
                 `e':B->bool`; `y:B`] LOCAL_ARTIN_MAP_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_carrier kk = (e':B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "kk" THEN ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:B->B) IN group_carrier(galois_group(k,subfield_generated c E) (j:A->B))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(s:B->B) IN group_carrier(galois_group(kk,subfield_generated c E) I)`
       THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `IMAGE (j:A->B) (ring_carrier k) SUBSET e'` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->B) z = local_reciprocity_map (k:A ring,c) (j:A->B) x z`
  (SUBST1_TAC o SYM) THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`;
                   `E:B->bool`; `x:A`; `s:B->B`]
      LOCAL_ARTIN_MAP_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[IN_LOCAL_ARTIN_MAP]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`] LOCAL_RECIPROCITY_MAP)
      THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`e:B->bool`; `x:A`] o CONJUNCT1 o CONJUNCT2)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_SING] THEN DISCH_THEN(MP_TAC o C AP_THM `z:B`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
    SUBGOAL_THEN `(E:B->bool) IN finite_galois_subfields(kk,c) I` ASSUME_TAC
      THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `E:B->bool`;
                   `e':B->bool`] FINITE_GALOIS_SUBFIELDS_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `kk:B ring`; `c:B ring`; `E:B->bool`]
    ABELIAN_GALOIS_SUBFIELDS_FIXED_FIELD_DERIVED) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `D' = derived_subgroup
                (galois_group(kk,subfield_generated c E) (I:B->B))` THEN
  ABBREV_TAC `kd = fixed_field (subfield_generated c E) (D':(B->B)->bool)` THEN
  STRIP_TAC THEN
    SUBGOAL_THEN
   `group_homomorphism
     (galois_group(kk,subfield_generated c E) I,
      galois_group(k,subfield_generated c e) (j:A->B))
     (\f:B->B w. if w IN e then f w else w)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_carrier(galois_group(kk,subfield_generated c E) I) SUBSET
      group_carrier(galois_group(k,subfield_generated c E) (j:A->B))`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `IMAGE (j:A->B) (ring_carrier k) SUBSET e'` THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated c (E:B->bool)`;
                   `e:B->bool`] GALOIS_GROUP_RESTRICTION_FINITE_GALOIS) THEN
    SUBGOAL_THEN `(e:B->bool) subfield_of c /\ (E:B->bool) subfield_of c`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS]; ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_SUBFIELD_GENERATED;
                 SET_RULE `(e:B->bool) SUBSET s ==> s INTER e = e`] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
               CONJUNCT1) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; el 3 (CONJUNCTS GALOIS_GROUP)] THEN
    UNDISCH_TAC
     `group_carrier(galois_group(kk,subfield_generated c E) I) SUBSET
      group_carrier(galois_group(k,subfield_generated c E) (j:A->B))` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
    SUBGOAL_THEN `(e:B->bool) SUBSET kd` ASSUME_TAC THENL
   [EXPAND_TAC "kd" THEN REWRITE_TAC[SUBSET; fixed_field; IN_ELIM_THM] THEN
    X_GEN_TAC `w:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(E:B->bool) subfield_of c` ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS]; ALL_TAC] THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`galois_group(kk,subfield_generated c E) (I:B->B)`;
      `galois_group(k,subfield_generated c e) (j:A->B)`;
      `\f:B->B w. if w IN e then f w else w`]
      DERIVED_SUBGROUP_SUBSET_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[IN_ABELIAN_GALOIS_SUBFIELDS]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM; GALOIS_GROUP] THEN
    DISCH_THEN(MP_TAC o SPEC `t:B->B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o C AP_THM `w:B` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
    MP_TAC(ISPECL [`kk:B ring`; `c:B ring`; `I:B->B`; `kd:B->bool`;
                 `E:B->bool`; `y:B`; `s:B->B`] LOCAL_ARTIN_MAP_RESTRICTION)
                   THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_LOCAL_ARTIN_MAP; IN_ABELIAN_GALOIS_SUBFIELDS]; ALL_TAC]
     THEN
  MP_TAC(ISPECL [`kk:B ring`; `c:B ring`; `I:B->B`] LOCAL_RECIPROCITY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`kd:B->bool`; `y:B`] o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_SING] THEN DISCH_THEN(MP_TAC o C AP_THM `z:B`) THEN
  SUBGOAL_THEN `(z:B) IN kd` (fun th -> REWRITE_TAC[th]) THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`]
    MAXIMAL_ABELIAN_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `x:A`]
    LOCAL_RECIPROCITY_MAP_PROPERTY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; permutes] THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]]);;

(* ------------------------------------------------------------------------- *)
(* Transport along an isomorphism h : c -> c' of algebraic closures: the     *)
(* Artin symbol of x at a finite Galois e is carried to that at IMAGE h e    *)
(* (LOCAL_ARTIN_MAP_TRANSPORT), and the reciprocity map for c' is the        *)
(* transport of the one for c (LOCAL_RECIPROCITY_MAP_TRANSPORT).             *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ARTIN_MAP_TRANSPORT = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e x s.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        ring_isomorphisms(c,c') (h,h') /\
        e IN finite_galois_subfields (k,c) j /\ ring_unit k x /\
        s IN local_artin_map (k,c) j e x
        ==> (\y. if y IN IMAGE h e then h(s(h' y)) else y) IN
            local_artin_map (k,c') (h o j) (IMAGE h e) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `galois_extension(k:A ring,c:B ring) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_closure(k:A ring,c':C ring) ((h:B->C) o j)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_CLOSURE_TRANSPORT THEN EXISTS_TAC `c:B ring` THEN
    ASM_MESON_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `c':C ring`; `j:A->B`; `h:B->C`;
                 `h':C->B`; `e:B->bool`]
    FINITE_GALOIS_SUBFIELD_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`]
    LOCAL_FUNDAMENTAL_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`integer_ring`;
                 `galois_group(k:A ring,subfield_generated c (e:B->bool)) j`;
                 `zmodule(unit_group(subfield_generated c (e:B->bool)))`;
                 `\f:B->B x:B. f x`; `2`;
                 `local_fundamental_class (k:A ring,c:B ring) j e`]
    GROUP_COHOMOLOGY_CLASS_REPRESENTATIVE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP] THEN
    UNDISCH_TAC `local_fundamental_class (k:A ring,c:B ring) j e IN
      group_carrier(relative_brauer_group (k,subfield_generated c e) j)` THEN
    REWRITE_TAC[relative_brauer_group; galois_unit_cohomology];
    DISCH_THEN(X_CHOOSE_THEN `f:(num->B->B)->B` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC
   `f' = group_compatible_cochain_map
           (galois_group(k:A ring,subfield_generated c' (IMAGE (h:B->C) e))
              (h o j)) 2
           (\s x. if x IN e then (h':C->B)(s(h x)) else x) h
           (f:(num->B->B)->B)` THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `c':C ring`; `j:A->B`; `h:B->C`;
                 `h':C->B`; `e:B->bool`; `2`; `f:(num->B->B)->B`]
    GALOIS_UNIT_COHOMOLOGY_TRANSPORT_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `c':C ring`; `j:A->B`; `h:B->C`;
                 `h':C->B`; `e:B->bool`] LOCAL_FUNDAMENTAL_CLASS_TRANSPORT)
                   THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f':(num->C->C)->C) IN
    local_fundamental_class (k:A ring,c':C ring) ((h:B->C) o j) (IMAGE h e)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `local_fundamental_class (k:A ring,c':C ring)
                          ((h:B->C) o j) (IMAGE h e)`)) THEN
    MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    MP_TAC(ISPECL [`integer_ring`;
      `galois_group(k:A ring,subfield_generated c' (IMAGE (h:B->C) e)) (h o
        j)`;
      `zmodule(unit_group(subfield_generated (c':C ring) (IMAGE (h:B->C) e)))`;
      `\f:C->C x:C. f x`; `2`] SUBMODULE_GROUP_COBOUNDARIES_COCYCLES) THEN
    MP_TAC(ISPECL [`integer_ring`;
      `galois_group(k:A ring,subfield_generated c' (IMAGE (h:B->C) e)) (h o
        j)`;
      `zmodule(unit_group(subfield_generated (c':C ring) (IMAGE (h:B->C) e)))`;
      `\f:C->C x:C. f x`; `2`] SUBGROUP_GROUP_COCYCLES) THEN
    REWRITE_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP] THEN
    SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP;
             CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s IN group_carrier(galois_group(k:A ring,subfield_generated c
    (e:B->bool)) j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_LOCAL_ARTIN_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN `f IN group_carrier(FST(group_cochains
                 (galois_group(k:A ring,subfield_generated c (e:B->bool)) j)
                 (zmodule(unit_group(subfield_generated c e))) 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`;
      `galois_group(k:A ring,subfield_generated c (e:B->bool)) j`;
      `zmodule(unit_group(subfield_generated (c:B ring) e))`;
      `\f:B->B x:B. f x`; `2`] SUBGROUP_GROUP_COCYCLES) THEN
    REWRITE_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`;
      `galois_group(k:A ring,subfield_generated c (e:B->bool)) j`;
      `zmodule(unit_group(subfield_generated (c:B ring) e))`;
      `\f:B->B x:B. f x`; `f:(num->B->B)->B`; `s:B->B`]
    GROUP_COCYCLE_2_SUM_INVARIANT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP] THEN
    MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated c (e:B->bool)`]
    GROUP_INVARIANTS_GALOIS_UNIT_GROUP) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS]; ALL_TAC] THEN
  REWRITE_TAC[GSYM zmodule; ZMODULE] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC o
    REWRITE_RULE[IN_IMAGE; IN_DELETE]) THEN
  SUBGOAL_THEN `ring_unit (k:A ring) x0` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; LOCAL_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`]
    LOCAL_ARTIN_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "epi")
    (CONJUNCTS_THEN2 (LABEL_TAC "ker") (LABEL_TAC "exp"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c':C ring`; `(h:B->C) o (j:A->B)`;
                 `IMAGE (h:B->C) e`] LOCAL_ARTIN_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "epi'")
    (CONJUNCTS_THEN2 (LABEL_TAC "ker'") (LABEL_TAC "exp'"))) THEN
  SUBGOAL_THEN
   `(\y. if y IN IMAGE (h:B->C) e then h(s((h':C->B) y)) else y) IN
    group_carrier(galois_group(k:A ring,subfield_generated c' (IMAGE h e))
                    (h o j))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_isomorphisms] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "group_isomorphisms" with Failure _ -> false)) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `s:B->B` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_artin_map (k,c) j e (x0:A) =
    right_coset (galois_group(k:A ring,subfield_generated (c:B ring) e) j)
      (derived_subgroup (galois_group(k,subfield_generated c e) j)) s`
  ASSUME_TAC THENL
   [USE_THEN "exp" MATCH_MP_TAC THEN EXISTS_TAC `f:(num->B->B)->B` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_artin_map (k,c') ((h:B->C) o j) (IMAGE h e) (x0:A) =
    right_coset (galois_group(k:A ring,subfield_generated c' (IMAGE h e))
                   (h o j))
      (derived_subgroup (galois_group(k,subfield_generated c' (IMAGE h e))
                           (h o j)))
      (\y. if y IN IMAGE (h:B->C) e then h(s((h':C->B) y)) else y)`
  ASSUME_TAC THENL
   [USE_THEN "exp'" MATCH_MP_TAC THEN EXISTS_TAC `f':(num->C->C)->C` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `c':C ring`; `j:A->B`; `h:B->C`;
                   `h':C->B`; `e:B->bool`; `f:(num->B->B)->B`; `s:B->B`]
      GALOIS_COCYCLE_SUM_TRANSPORT) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_artin_map (k,c) j e (x:A) =
    right_coset (galois_group(k:A ring,subfield_generated (c:B ring) e) j)
      (derived_subgroup (galois_group(k,subfield_generated c e) j)) s`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_LOCAL_ARTIN_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `local_artin_map (k,c') ((h:B->C) o j) (IMAGE h e) (x:A) =
    local_artin_map (k,c') (h o j) (IMAGE h e) x0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`unit_group(k:A ring)`;
      `abelianization(galois_group(k:A ring,subfield_generated c'
          (IMAGE (h:B->C) e)) (h o j))`;
      `local_artin_map (k:A ring,c') ((h:B->C) o j) (IMAGE h e)`; `x:A`;
        `x0:A`]
      GROUP_KERNEL_RIGHT_COSET_EQ) THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`;
      `abelianization(galois_group(k:A ring,subfield_generated (c:B ring) e)
          j)`;
      `local_artin_map (k,c) (j:A->B) e`; `x:A`; `x0:A`]
      GROUP_KERNEL_RIGHT_COSET_EQ) THEN
    USE_THEN "epi" (fun th ->
      REWRITE_TAC[MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM th]) THEN
    USE_THEN "epi'" (fun th ->
      REWRITE_TAC[MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM th]) THEN
    USE_THEN "ker" SUBST1_TAC THEN USE_THEN "ker'" SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `c':C ring`; `j:A->B`; `h:B->C`;
                   `h':C->B`; `e:B->bool`] NORM_GROUP_TRANSPORT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c':C ring`; `(h:B->C) o (j:A->B)`;
                 `IMAGE (h:B->C) e`; `x:A`;
                 `\y. if y IN IMAGE (h:B->C) e then h(s((h':C->B) y)) else y`]
    IN_LOCAL_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[]);;

let LOCAL_RECIPROCITY_MAP_TRANSPORT = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        ring_isomorphisms(c,c') (h,h') /\ ring_unit k x
        ==> local_reciprocity_map (k,c') (h o j) x =
            (\y. if y IN maximal_abelian_subfield(k,c') (h o j)
                 then h(local_reciprocity_map (k,c) j x (h' y)) else y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `galois_extension(k:A ring,c:B ring) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(k:A ring,c:B ring) j /\ field(c:B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_closure(k:A ring,c':C ring) ((h:B->C) o j)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_CLOSURE_TRANSPORT THEN EXISTS_TAC `c:B ring` THEN
    ASM_MESON_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `c':C ring`; `j:A->B`; `h:B->C`;
                 `h':C->B`] MAXIMAL_ABELIAN_SUBFIELD_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `m = maximal_abelian_subfield(k:A ring,c:B ring) j` THEN
  ABBREV_TAC `r = local_reciprocity_map (k:A ring,c:B ring) j x` THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`]
    MAXIMAL_ABELIAN_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `x:A`]
    LOCAL_RECIPROCITY_MAP_PROPERTY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:B ring`; `c':C ring`; `h:B->C`; `h':C->B`; `m:B->bool`]
    SUBFIELD_GENERATED_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c':C ring`; `(h:B->C) o (j:A->B)`; `x:A`;
                 `local_reciprocity_map (k:A ring,c':C ring) ((h:B->C) o j) x`;
                 `\y. if y IN IMAGE (h:B->C) m then h((r:B->B)((h':C->B) y))
                      else y`]
    LOCAL_RECIPROCITY_MAP_UNIQUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `c':C ring`; `(h:B->C) o (j:A->B)`; `x:A`]
    LOCAL_RECIPROCITY_MAP_PROPERTY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`j:A->B`; `(h:B->C) o (j:A->B)`; `h:B->C`; `h':C->B`;
                   `k:A ring`; `subfield_generated c (m:B->bool)`;
                   `subfield_generated c' (IMAGE (h:B->C) m)`; `r:B->B`]
      GALOIS_GROUP_TRANSPORT) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `e':C->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `c':C ring`; `j:A->B`; `h:B->C`;
                 `h':C->B`; `e':C->bool`]
    ABELIAN_GALOIS_SUBFIELDS_TRANSPORT_INV) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e = IMAGE (h':C->B) e'` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_ABELIAN_GALOIS_SUBFIELDS] o
    check (fun th -> concl th =
      `(e:B->bool) IN abelian_galois_subfields (k:A ring,c:B ring) j`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> concl th =
      `(e:B->bool) IN finite_galois_subfields (k:A ring,c:B ring) j`)) THEN
  SUBGOAL_THEN `(e:B->bool) SUBSET m` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (term_match [] `!s:B->bool. P s ==> s SUBSET (m:B->bool)`) (concl
        th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `c':C ring`; `j:A->B`; `h:B->C`;
                 `h':C->B`; `e:B->bool`; `x:A`;
                 `\y. if y IN e then (r:B->B) y else y`]
    LOCAL_ARTIN_MAP_TRANSPORT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (term_match [] `!e:B->bool. e IN abelian_galois_subfields
             (k:A ring,c:B ring) j ==> Q e`) (concl th))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:C` THEN
  ASM_CASES_TAC `(y:C) IN IMAGE (h:B->C) e` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC o
    REWRITE_RULE[IN_IMAGE] o check (fun th -> concl th =
      `(y:C) IN IMAGE (h:B->C) e`)) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_isomorphisms] o
    check (fun th -> concl th = `ring_isomorphisms(c:B ring,c':C ring)
      (h,h')`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier c` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(h:B->C) z IN maximal_abelian_subfield (k:A ring,c') (h o j)`
    (fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `IMAGE (h:B->C) m` &&
    rand(concl th) =
      `maximal_abelian_subfield (k:A ring,c':C ring) ((h:B->C) o j)`)) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN ASM SET_TAC[]);;
