(* ========================================================================= *)
(* Local reciprocity for local fields of characteristic zero.                *)
(*                                                                           *)
(* For a finite Galois extension l of a local field k of characteristic      *)
(* zero, the units of l form a class module for Gal(l/k)                     *)
(* (LOCAL_FIELD_CLASS_FORMATION), so the Tate-Nakayama theorem               *)
(* (Algebra/tate_nakayama.ml) and the description of the Tate group in       *)
(* degree 0 (GALOIS_UNIT_TATE_COHOMOLOGY_0_EXPLICIT) give the reciprocity    *)
(* isomorphism Gal(l/k)^ab ~ k^x / N(l^x) for each fundamental class u (an   *)
(* element of order [l:k] of the relative Brauer group): the class of s goes *)
(* to the class of x where h x is the product of the f(t,s) over t, for any  *)
(* cocycle f in u (LOCAL_RECIPROCITY_EXPLICIT; in isomorphism form,          *)
(* LOCAL_RECIPROCITY). The norm index [k^x : N(l^x)] divides [l:k], with     *)
(* equality exactly for abelian extensions (LOCAL_NORM_INDEX_DIVIDES,        *)
(* LOCAL_NORM_INDEX). For the unramified extension of degree d, the          *)
(* reciprocity map of the fundamental class of the Frobenius and a           *)
(* uniformizer t sends the Frobenius to the class of t                       *)
(* (LOCAL_RECIPROCITY_UNRAMIFIED), hence Frob^v(x) to the class of x         *)
(* (LOCAL_RECIPROCITY_UNRAMIFIED_VALUATION).                                 *)
(*                                                                           *)
(* The Artin map. For a finite Galois subfield e of an algebraic closure c   *)
(* of k and l = subfield_generated c e, local_artin_map (k,c) j e is the     *)
(* reciprocity map of the fundamental class in the classical direction: it   *)
(* maps k^x onto Gal(l/k)^ab with kernel N(l^x) and is given by the          *)
(* Tate-Nakayama formula (LOCAL_ARTIN_MAP). For the unramified extension of  *)
(* degree d it sends x to the class of Frob^v(x)                             *)
(* (LOCAL_ARTIN_MAP_UNRAMIFIED). For an intermediate field k' of l/k and y   *)
(* IN k'^x, the Artin symbol of y for l/k' is also that of N_{k'/k}(y) for   *)
(* l/k (LOCAL_ARTIN_MAP_NORM). For finite Galois subfields e SUBSET e', the  *)
(* Artin symbol for l/k of x IN k^x is the restriction to l of its Artin     *)
(* symbol for l'/k (LOCAL_ARTIN_MAP_TOWER; first for cyclic l/k with the     *)
(* character formula, LOCAL_ARTIN_MAP_TOWER_CYCLIC).                         *)
(* ========================================================================= *)

needs "ANT/local_cohomology.ml";;
needs "Algebra/tate_nakayama.ml";;

(* ------------------------------------------------------------------------- *)
(* Local reciprocity. For a finite Galois extension l of a local field k of  *)
(* characteristic zero and any element u of order [l:k] of the relative      *)
(* Brauer group (a fundamental class), Gal(l/k)^ab is isomorphic to k^x /    *)
(* N(l^x) by the map sending the class of s to the class of the x with h x = *)
(* prod_t f(t,s), for any cocycle f in u: the Tate-Nakayama map              *)
(* (Algebra/tate_nakayama.ml) followed by the inverse of the isomorphism of  *)
(* GALOIS_UNIT_TATE_COHOMOLOGY_0_EXPLICIT.                                   *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RECIPROCITY_EXPLICIT = prove
 (`!(k:A ring) (l:B ring) h u.
        local_field k /\ ring_char k = 0 /\
        finite_extension (k,l) h /\ galois_extension (k,l) h /\
        u IN group_carrier(relative_brauer_group (k,l) h) /\
        group_element_order (relative_brauer_group (k,l) h) u =
        extension_degree (k,l) h
        ==> ?theta. group_isomorphism
                   (abelianization(galois_group(k,l) h),
                    quotient_group (unit_group k) (norm_group (k,l) h)) theta /\
                  !f s x. f IN u /\ s IN group_carrier(galois_group(k,l) h) /\
                          ring_unit k x /\
                          group_sum (unit_group l)
                            (group_carrier(galois_group(k,l) h))
                            (\t. f (\i. if i = 0 then t else s)) = h x
                          ==> theta(right_coset (galois_group(k,l) h)
                                    (derived_subgroup(galois_group(k,l) h))
                                    s) =
                              right_coset (unit_group k) (norm_group (k,l) h)
                                x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`;
                 `zmodule(unit_group(l:B ring))`; `\(f:B->B) (x:B). f x`;
                 `u:((num->B->B)->B)->bool`] TATE_NAKAYAMA) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[relative_brauer_group;
                                galois_unit_cohomology]) THEN
    ASM_SIMP_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; FINITE_GALOIS_GROUP] THEN
    X_GEN_TAC `H:(B->B)->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LOCAL_FIELD_SUBGROUP_COHOMOLOGY] THEN
    MATCH_MP_TAC LOCAL_FIELD_CLASS_FORMATION_GENERATOR THEN
    ASM_REWRITE_TAC[relative_brauer_group; galois_unit_cohomology];
    REWRITE_TAC[ZMODULE] THEN
    DISCH_THEN(X_CHOOSE_THEN `theta0:((B->B)->bool)->B->bool`
      STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    GALOIS_UNIT_TATE_COHOMOLOGY_0_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `iota:(A->bool)->B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_isomorphism] o
    check (fun th -> can (find_term ((=) `iota:(A->bool)->B->bool`))
                         (concl th) &&
                     fst(dest_const(fst(strip_comb(concl th)))) =
                     "group_isomorphism")) THEN
  DISCH_THEN(X_CHOOSE_TAC `kappa:(B->bool)->A->bool`) THEN
  EXISTS_TAC
   `(kappa:(B->bool)->A->bool) o (theta0:((B->B)->bool)->B->bool)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `FST(group_tate_cohomology_0 (galois_group(k:A ring,l:B ring) h)
            (zmodule(unit_group l)) (\f x. (f:B->B) x))` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[GROUP_ISOMORPHISMS_IMP_ISOMORPHISM_ALT];
    MAP_EVERY X_GEN_TAC [`f:(num->B->B)->B`; `s:B->B`; `x:A`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[o_THM] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM(MATCH_MP th
      (ASSUME `ring_unit (k:A ring) x`))]) o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `iota:(A->bool)->B->bool`))
                           (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_isomorphisms]) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    SUBGOAL_THEN
     `norm_group (k:A ring,l:B ring) h normal_subgroup_of unit_group k`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
                   NORM_GROUP_SUBGROUP];
      ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]]]);;

let LOCAL_RECIPROCITY = prove
 (`!(k:A ring) (l:B ring) h.
        local_field k /\ ring_char k = 0 /\
        finite_extension (k,l) h /\ galois_extension (k,l) h
        ==> abelianization(galois_group(k,l) h) isomorphic_group
            quotient_group (unit_group k) (norm_group (k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    RELATIVE_BRAUER_GROUP_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [cyclic_group] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u:((num->B->B)->B)->bool` STRIP_ASSUME_TAC)
   ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:((num->B->B)->B)->bool`]
    LOCAL_RECIPROCITY_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`relative_brauer_group (k:A ring,l:B ring) h`;
                   `u:((num->B->B)->B)->bool`]
      FINITE_CYCLIC_GROUP_GENERATOR) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN ASM_SIMP_TAC[];
    REWRITE_TAC[isomorphic_group] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The norm index theorem: for an abelian extension, k^x / N(l^x) has [l:k]  *)
(* elements.                                                                 *)
(* ------------------------------------------------------------------------- *)

let LOCAL_NORM_INDEX = prove
 (`!(k:A ring) (l:B ring) h.
        local_field k /\ ring_char k = 0 /\
        finite_extension (k,l) h /\ galois_extension (k,l) h /\
        abelian_group(galois_group(k,l) h)
        ==> group_carrier(quotient_group (unit_group k) (norm_group (k,l) h))
            HAS_SIZE extension_degree (k,l) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] LOCAL_RECIPROCITY) THEN
  ASM_REWRITE_TAC[abelianization] THEN
  FIRST_ASSUM(SUBST1_TAC o
    GEN_REWRITE_RULE I [GSYM DERIVED_SUBGROUP_EQ_TRIVIAL]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_TRANS o
    CONJ (ONCE_REWRITE_RULE[ISOMORPHIC_GROUP_SYM]
      (ISPEC `galois_group(k:A ring,l:B ring) h` QUOTIENT_GROUP_TRIVIAL))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP CARD_HAS_SIZE_CONG th)]) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_SIMP_TAC[HAS_SIZE; FINITE_GALOIS_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Local reciprocity for the unramified extension L of degree d: the         *)
(* reciprocity map of the fundamental class given by the carry cocycle of    *)
(* the Frobenius and a uniformizer t (LOCAL_UNRAMIFIED_FUNDAMENTAL_CLASS)    *)
(* sends the Frobenius to the class of t.                                    *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RECIPROCITY_UNRAMIFIED = prove
 (`!(k:A ring) (c:B ring) j d z t.
        local_field k /\ ring_char k = 0 /\
        algebraic_closure (k,c) j /\
        0 < d /\
        local_frobenius_lift (k,c) j z /\ local_uniformizer k t
        ==> ?theta. group_isomorphism
                   (abelianization
                     (galois_group(k,local_unramified_extension (k,c) j d) j),
                    quotient_group (unit_group k)
                     (norm_group (k,local_unramified_extension (k,c) j d) j))
                   theta /\
                  (!f s x.
                     f IN group_cohomology_class
                           (galois_group(k,local_unramified_extension (k,c) j d)
                              j)
                           (zmodule(unit_group
                              (local_unramified_extension (k,c) j d)))
                           (\f x. f x) 2
                           (group_carry_cocycle
                             (galois_group
                               (k,local_unramified_extension (k,c) j d) j)
                             (zmodule(unit_group
                                (local_unramified_extension (k,c) j d)))
                             (\x. if x IN ring_carrier
                                            (local_unramified_extension
                                              (k,c) j d)
                                  then z x else x)
                             (j t)) /\
                     s IN group_carrier
                           (galois_group(k,local_unramified_extension (k,c) j d)
                              j) /\
                     ring_unit k x /\
                     group_sum
                       (unit_group(local_unramified_extension (k,c) j d))
                       (group_carrier
                         (galois_group(k,local_unramified_extension (k,c) j d)
                            j))
                       (\g. f (\i. if i = 0 then g else s)) = j x
                     ==> theta(right_coset
                              (galois_group
                                (k,local_unramified_extension (k,c) j d) j)
                              (derived_subgroup
                                (galois_group
                                  (k,local_unramified_extension (k,c) j d) j))
                              s) =
                         right_coset (unit_group k)
                           (norm_group (k,local_unramified_extension (k,c) j d)
                              j) x) /\
                  theta(right_coset
                       (galois_group(k,local_unramified_extension (k,c) j d) j)
                       (derived_subgroup
                         (galois_group(k,local_unramified_extension (k,c) j d)
                            j))
                       (\x. if x IN ring_carrier
                                      (local_unramified_extension (k,c) j d)
                            then z x else x)) =
                  right_coset (unit_group k)
                    (norm_group (k,local_unramified_extension (k,c) j d) j) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_closure] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                         "algebraic_closure" with Failure _ -> false)) THEN
  SUBGOAL_THEN `galois_extension(k:A ring,c:B ring) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_IMP_GALOIS_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `d:num`; `z:B->B`; `t:A`]
    LOCAL_UNRAMIFIED_FUNDAMENTAL_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `d:num`; `t:A`]
    LOCAL_UNRAMIFIED_NORM_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `d:num`]
    LOCAL_UNRAMIFIED_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `d:num`; `z:B->B`]
    LOCAL_UNRAMIFIED_EXTENSION_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `L = local_unramified_extension (k:A ring,c:B ring) j d` THEN
  ABBREV_TAC `s = \x:B. if x IN ring_carrier L then (z:B->B) x else x` THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) = "IN"
                     with Failure _ -> false)) THEN
  SUBGOAL_THEN `subfield_generated (c:B ring) (ring_carrier L) = L`
  SUBST1_TAC THENL
   [EXPAND_TAC "L" THEN
    REWRITE_TAC[local_unramified_extension;
                SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:B ring`; `j:A->B`;
    `group_cohomology_class (galois_group(k:A ring,L:B ring) j)
       (zmodule(unit_group L)) (\f x. (f:B->B) x) 2
       (group_carry_cocycle (galois_group(k,L) j) (zmodule(unit_group L))
          s ((j:A->B) t))`] LOCAL_RECIPROCITY_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `theta:((B->B)->bool)->A->bool`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `theta:((B->B)->bool)->A->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_unit (k:A ring) t` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOCAL_UNIFORMIZER_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm_group (k:A ring,L:B ring) j normal_subgroup_of unit_group k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
                 NORM_GROUP_SUBGROUP];
    ALL_TAC] THEN
  ASM_CASES_TAC `d = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(rator(rator(concl th)))) = "HAS_SIZE"
      with Failure _ -> false)) THEN
    CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A->bool` (fun th ->
      MATCH_MP_TAC(SET_RULE `!b:X. x IN {b} /\ y IN {b} ==> x = y`) THEN
      EXISTS_TAC `a:A->bool` THEN REWRITE_TAC[GSYM th])) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM o
        check (fun th ->
          can (find_term ((=) `theta:((B->B)->bool)->A->bool`)) (concl th) &&
          fst(dest_const(fst(strip_comb(concl th)))) =
          "group_isomorphism")) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[abelianization] THEN
      SIMP_TAC[QUOTIENT_GROUP; NORMAL_SUBGROUP_DERIVED_SUBGROUP] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `s:B->B` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC
     `group_carry_cocycle (galois_group(k:A ring,L:B ring) j)
        (zmodule(unit_group L)) s ((j:A->B) t)` THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[finite_extension; field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(j:A->B) t IN group_invariants (galois_group(k:A ring,L:B ring) j)
                     (zmodule(unit_group L)) (\f x. f x)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `L:B ring`]
        GROUP_INVARIANTS_GALOIS_UNIT_GROUP) THEN
      ASM_REWRITE_TAC[GSYM zmodule] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN EXISTS_TAC `t:A` THEN
      UNDISCH_TAC `ring_unit (k:A ring) t` THEN ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_COHOMOLOGY_CLASS_SELF THEN
      EXISTS_TAC `integer_ring` THEN
      REWRITE_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP] THEN
      MP_TAC(ISPECL [`integer_ring`; `galois_group(k:A ring,L:B ring) j`;
                     `zmodule(unit_group(L:B ring))`; `\(f:B->B) (x:B). f x`;
                     `s:B->B`; `(j:A->B) t`] GROUP_CARRY_COCYCLE) THEN
      ASM_SIMP_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; FINITE_GALOIS_GROUP];
      MP_TAC(ISPECL [`integer_ring`; `galois_group(k:A ring,L:B ring) j`;
                     `zmodule(unit_group(L:B ring))`; `\(f:B->B) (x:B). f x`;
                     `s:B->B`; `(j:A->B) t`] GROUP_SUM_CARRY_COCYCLE) THEN
      ASM_SIMP_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; FINITE_GALOIS_GROUP;
                   ZMODULE] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `L:B ring`]
        GALOIS_EXTENSION_EQ_CARD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The norm index divides the degree, with equality exactly for abelian      *)
(* extensions: [k^x : N(l^x)] = [Gal(l/k) : Gal(l/k)'].                      *)
(* ------------------------------------------------------------------------- *)

let LOCAL_NORM_INDEX_DIVIDES = prove
 (`!(k:A ring) (l:B ring) h.
        local_field k /\ ring_char k = 0 /\
        finite_extension (k,l) h /\ galois_extension (k,l) h
        ==> FINITE(group_carrier
                    (quotient_group (unit_group k) (norm_group (k,l) h))) /\
            CARD(group_carrier
                  (quotient_group (unit_group k) (norm_group (k,l) h)))
            divides extension_degree (k,l) h /\
            (CARD(group_carrier
                   (quotient_group (unit_group k) (norm_group (k,l) h))) =
             extension_degree (k,l) h <=>
             abelian_group(galois_group(k,l) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] LOCAL_RECIPROCITY) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  UNDISCH_TAC `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h))` THEN
  SPEC_TAC(`galois_group(k:A ring,l:B ring) h`,`G:(B->B)group`) THEN
  SPEC_TAC(`quotient_group (unit_group k) (norm_group (k:A ring,l:B ring) h)`,
           `K:(A->bool)group`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(abelianization(G:(B->B)group))) /\
    CARD(group_carrier(abelianization G)) *
    CARD(derived_subgroup G) = CARD(group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[abelianization] THEN
    SIMP_TAC[QUOTIENT_GROUP; NORMAL_SUBGROUP_DERIVED_SUBGROUP] THEN
    ASM_SIMP_TAC[LAGRANGE_THEOREM_RIGHT; SUBGROUP_DERIVED_SUBGROUP] THEN
    REWRITE_TAC[SIMPLE_IMAGE] THEN ASM_SIMP_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(K:(A->bool)group)) /\
    CARD(group_carrier K) = CARD(group_carrier(abelianization(G:(B->B)group)))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM((fun th ->
      MP_TAC(MATCH_MP ISOMORPHIC_GROUP_CARD_EQ th) THEN
      MP_TAC(MATCH_MP ISOMORPHIC_GROUP_FINITENESS th)) o
      check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                       "isomorphic_group")) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[CARD_EQ_CARD];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~(CARD(group_carrier(G:(B->B)group)) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) &&
                       rhs(concl th) =
                       `CARD(group_carrier(G:(B->B)group))`)) THEN
    REWRITE_TAC[divides] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DERIVED_SUBGROUP_EQ_TRIVIAL] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `CARD(derived_subgroup(G:(B->B)group)) = 1` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `!a b n. ~(n = 0) /\ a * b = n ==> (a = n <=> b = 1)`
     (fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]) THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ARITH_RULE `a:num = a * 1`] THEN
    ASM_REWRITE_TAC[EQ_MULT_LCANCEL] THEN MESON_TAC[];
    MP_TAC(ISPEC `G:(B->B)group` SUBGROUP_DERIVED_SUBGROUP) THEN
    DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP IN_SUBGROUP_ID th) THEN
      ASSUME_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET th)) THEN
    SUBGOAL_THEN `FINITE(derived_subgroup(G:(B->B)group))` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    EQ_TAC THENL [ALL_TAC; SIMP_TAC[CARD_SING]] THEN DISCH_TAC THEN
    SUBGOAL_THEN `derived_subgroup(G:(B->B)group) HAS_SIZE 1` MP_TAC THENL
     [ASM_REWRITE_TAC[HAS_SIZE]; ALL_TAC] THEN
    CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The reciprocity symbol of an unramified extension: a homomorphism from    *)
(* Gal(L/k)^ab to k^x / N(L^x) sending the Frobenius to the class of a       *)
(* uniformizer sends Frob^v(x) to the class of x, for every x in k^x; units  *)
(* of the integers are norms (LOCAL_UNRAMIFIED_UNITS_NORMS).                 *)
(* ------------------------------------------------------------------------- *)

let LOCAL_RECIPROCITY_UNRAMIFIED_VALUATION = prove
 (`!(k:A ring) (c:B ring) j d z t theta.
        local_field k /\ ring_char k = 0 /\
        algebraic_closure (k,c) j /\
        0 < d /\ local_frobenius_lift (k,c) j z /\ local_uniformizer k t /\
        group_homomorphism
         (abelianization
           (galois_group(k,local_unramified_extension (k,c) j d) j),
          quotient_group (unit_group k)
           (norm_group (k,local_unramified_extension (k,c) j d) j))
         theta /\
        theta(right_coset
               (galois_group(k,local_unramified_extension (k,c) j d) j)
               (derived_subgroup
                 (galois_group(k,local_unramified_extension (k,c) j d) j))
               (\y. if y IN ring_carrier(local_unramified_extension (k,c) j d)
                    then z y else y)) =
        right_coset (unit_group k)
          (norm_group (k,local_unramified_extension (k,c) j d) j) t
        ==> !x. ring_unit k x
                ==> theta(right_coset
                           (galois_group
                             (k,local_unramified_extension (k,c) j d) j)
                           (derived_subgroup
                             (galois_group
                               (k,local_unramified_extension (k,c) j d) j))
                           (group_zpow
                             (galois_group
                               (k,local_unramified_extension (k,c) j d) j)
                             (\y. if y IN ring_carrier
                                            (local_unramified_extension
                                              (k,c) j d)
                                  then z y else y)
                             (local_valuation k x))) =
                    right_coset (unit_group k)
                      (norm_group (k,local_unramified_extension (k,c) j d) j)
                      x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_closure] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                         "algebraic_closure" with Failure _ -> false)) THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `d:num`; `z:B->B`]
    LOCAL_UNRAMIFIED_EXTENSION_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `d:num`]
    LOCAL_UNRAMIFIED_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`; `x:A`] LOCAL_UNIFORMIZER_FACTORIZATION) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_FIELD_IMP_FIELD) THEN
    UNDISCH_TAC `ring_unit (k:A ring) x` THEN ASM_SIMP_TAC[FIELD_UNIT];
    DISCH_THEN(X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 ASSUME_TAC
      ASSUME_TAC))] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `d:num`; `w:A`]
    LOCAL_UNRAMIFIED_UNITS_NORMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `L = local_unramified_extension (k:A ring,c:B ring) j d` THEN
  ABBREV_TAC `s = \y:B. if y IN ring_carrier L then (z:B->B) y else y` THEN
  ABBREV_TAC `v = local_valuation (k:A ring) x` THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) = "IN"
                     with Failure _ -> false)) THEN
  SUBGOAL_THEN `subfield_generated (c:B ring) (ring_carrier L) = L`
  SUBST1_TAC THENL
   [EXPAND_TAC "L" THEN
    REWRITE_TAC[local_unramified_extension;
                SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `norm_group (k:A ring,L:B ring) j normal_subgroup_of unit_group k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
                 NORM_GROUP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (k:A ring) t /\ ring_unit k w` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[LOCAL_UNIFORMIZER_UNIT]; ALL_TAC] THEN
    UNDISCH_TAC `ring_unit (local_integers (k:A ring)) w` THEN
    REWRITE_TAC[ring_unit; LOCAL_INTEGERS_OPERATIONS] THEN
    REWRITE_TAC[local_integers] THEN
    MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:A) IN group_carrier(unit_group k) /\ w IN group_carrier(unit_group k)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow (unit_group k) (t:A) v IN group_carrier(unit_group k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) o
    check (fun th -> is_eq(concl th) && lhs(concl th) = `x:A`)) THEN
  SUBGOAL_THEN
   `right_coset (unit_group k) (norm_group (k:A ring,L:B ring) j)
      (ring_mul k w (group_zpow (unit_group k) t v)) =
    right_coset (unit_group k) (norm_group (k,L) j)
      (group_zpow (unit_group k) t v)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 UNIT_GROUP)))] THEN
    ASM_SIMP_TAC[GSYM QUOTIENT_GROUP_MUL] THEN
    SUBGOAL_THEN
     `right_coset (unit_group k) (norm_group (k:A ring,L:B ring) j) w =
      group_id(quotient_group (unit_group k) (norm_group (k,L) j))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP_ID; RIGHT_COSET_EQ_SUBGROUP;
                   NORMAL_SUBGROUP_IMP_SUBGROUP];
      MATCH_MP_TAC GROUP_MUL_LID THEN ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `group_zpow (unit_group k) (t:A) v` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM QUOTIENT_GROUP_ZPOW] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    rator(lhs(concl th)) = `theta:((B->B)->bool)->A->bool`)) THEN
  SUBGOAL_THEN
   `right_coset (galois_group(k:A ring,L:B ring) j)
      (derived_subgroup(galois_group(k,L) j))
      (group_zpow (galois_group(k,L) j) s v) =
    group_zpow (abelianization(galois_group(k,L) j))
      (right_coset (galois_group(k,L) j)
         (derived_subgroup(galois_group(k,L) j)) s) v /\
    right_coset (galois_group(k:A ring,L:B ring) j)
      (derived_subgroup(galois_group(k,L) j)) s IN
    group_carrier(abelianization(galois_group(k,L) j))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[abelianization] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ZPOW; NORMAL_SUBGROUP_DERIVED_SUBGROUP] THEN
    SIMP_TAC[QUOTIENT_GROUP; NORMAL_SUBGROUP_DERIVED_SUBGROUP] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW th]) o
    check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                     "group_homomorphism")));;

(* ------------------------------------------------------------------------- *)
(* The Artin map k^x -> Gal(l/k)^ab of a finite Galois subfield of an        *)
(* algebraic closure: the inverse of the reciprocity isomorphism of the      *)
(* fundamental class, composed with the projection to k^x / N(l^x).          *)
(* ------------------------------------------------------------------------- *)

let local_artin_map = new_definition
 `local_artin_map (k:A ring,c:B ring) (j:A->B) (e:B->bool) =
    @phi. group_epimorphism
            (unit_group k,
             abelianization(galois_group(k,subfield_generated c e) j)) phi /\
          group_kernel
            (unit_group k,
             abelianization(galois_group(k,subfield_generated c e) j)) phi =
          norm_group (k,subfield_generated c e) j /\
          !f s x. f IN local_fundamental_class (k,c) j e /\
                  s IN group_carrier
                         (galois_group(k,subfield_generated c e) j) /\
                  ring_unit k x /\
                  group_sum (unit_group(subfield_generated c e))
                    (group_carrier(galois_group(k,subfield_generated c e) j))
                    (\t. f (\i. if i = 0 then t else s)) = j x
                  ==> phi x =
                      right_coset (galois_group(k,subfield_generated c e) j)
                        (derived_subgroup
                          (galois_group(k,subfield_generated c e) j)) s`;;

let LOCAL_ARTIN_MAP = prove
 (`!(k:A ring) (c:B ring) j e.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j
        ==> group_epimorphism
              (unit_group k,
               abelianization(galois_group(k,subfield_generated c e) j))
              (local_artin_map (k,c) j e) /\
            group_kernel
              (unit_group k,
               abelianization(galois_group(k,subfield_generated c e) j))
              (local_artin_map (k,c) j e) =
            norm_group (k,subfield_generated c e) j /\
            !f s x. f IN local_fundamental_class (k,c) j e /\
                    s IN group_carrier
                           (galois_group(k,subfield_generated c e) j) /\
                    ring_unit k x /\
                    group_sum (unit_group(subfield_generated c e))
                      (group_carrier(galois_group(k,subfield_generated c e) j))
                      (\t. f (\i. if i = 0 then t else s)) = j x
                    ==> local_artin_map (k,c) j e x =
                        right_coset (galois_group(k,subfield_generated c e) j)
                          (derived_subgroup
                            (galois_group(k,subfield_generated c e) j)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[local_artin_map] THEN CONV_TAC SELECT_CONV THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_closure] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                         "algebraic_closure" with Failure _ -> false)) THEN
  SUBGOAL_THEN `galois_extension(k:A ring,c:B ring) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_IMP_GALOIS_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`]
    LOCAL_FUNDAMENTAL_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
      `(e:B->bool) IN finite_galois_subfields(k:A ring,c:B ring) j`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `subfield_generated (c:B ring) e`; `j:A->B`;
                 `local_fundamental_class (k:A ring,c:B ring) j e`]
    LOCAL_RECIPROCITY_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l = subfield_generated (c:B ring) e` THEN
  ABBREV_TAC `u = local_fundamental_class (k:A ring,c:B ring) j e` THEN
  ABBREV_TAC `G = galois_group(k:A ring,l:B ring) j` THEN
  ABBREV_TAC `N = norm_group (k:A ring,l:B ring) j` THEN
  DISCH_THEN(X_CHOOSE_THEN `theta:((B->B)->bool)->A->bool`
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[group_isomorphism; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `psi:(A->bool)->((B->B)->bool)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(N:A->bool) normal_subgroup_of unit_group k` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
                 NORM_GROUP_SUBGROUP];
    ALL_TAC] THEN
  EXISTS_TAC `(psi:(A->bool)->((B->B)->bool)) o
              right_coset (unit_group(k:A ring)) N` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_EPIMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_group (unit_group (k:A ring)) N` THEN
    ASM_SIMP_TAC[GROUP_EPIMORPHISM_RIGHT_COSET] THEN
    MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_EPIMORPHISM THEN
    REWRITE_TAC[group_isomorphism] THEN
    EXISTS_TAC `theta:((B->B)->bool)->A->bool` THEN
    ONCE_REWRITE_TAC[GROUP_ISOMORPHISMS_SYM] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
      [SYM(MATCH_MP GROUP_KERNEL_RIGHT_COSET th)]) THEN
    REWRITE_TAC[group_kernel; o_THM] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN group_carrier(unit_group k)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `right_coset (unit_group k) N (x:A) IN
      group_carrier(quotient_group (unit_group k) N)`
    MP_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SPEC_TAC(`right_coset (unit_group k) N (x:A)`,`y:A->bool`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_isomorphisms] o
      check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                           "group_isomorphisms" with Failure _ -> false)) THEN
    SUBGOAL_THEN
     `(theta:((B->B)->bool)->A->bool) (psi(y:A->bool)) = y /\
      theta(group_id(abelianization G)) =
      group_id(quotient_group (unit_group(k:A ring)) N) /\
      psi(group_id(quotient_group (unit_group k) N)) =
      group_id(abelianization G)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EQ_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o AP_TERM `theta:((B->B)->bool)->A->bool` o
        check (fun th ->
          lhs(concl th) = `(psi:(A->bool)->(B->B)->bool) y`)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`f:(num->B->B)->B`; `s:B->B`; `x:A`] o
      check (fun th -> is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_isomorphisms] o
      check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                           "group_isomorphisms" with Failure _ -> false)) THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[ABELIANIZATION; IN_ELIM_THM] THEN
    EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For the unramified extension of degree d, the Artin map sends x to the    *)
(* class of Frob^v(x).                                                       *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ARTIN_MAP_UNRAMIFIED = prove
 (`!(k:A ring) (c:B ring) j d z x.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        0 < d /\ local_frobenius_lift (k,c) j z /\ ring_unit k x
        ==> local_artin_map (k,c) j
              (ring_carrier(local_unramified_extension (k,c) j d)) x =
            right_coset
              (galois_group(k,local_unramified_extension (k,c) j d) j)
              (derived_subgroup
                (galois_group(k,local_unramified_extension (k,c) j d) j))
              (group_zpow
                (galois_group(k,local_unramified_extension (k,c) j d) j)
                (\y. if y IN ring_carrier(local_unramified_extension (k,c) j d)
                     then z y else y)
                (local_valuation k x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_closure] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                         "algebraic_closure" with Failure _ -> false)) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `t:A` o MATCH_MP LOCAL_UNIFORMIZER_EXISTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `d:num`; `z:B->B`; `t:A`]
    LOCAL_FUNDAMENTAL_CLASS_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `d:num`]
    LOCAL_UNRAMIFIED_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `d:num`; `z:B->B`]
    LOCAL_UNRAMIFIED_EXTENSION_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`; `x:A`] LOCAL_UNIFORMIZER_FACTORIZATION) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_FIELD_IMP_FIELD) THEN
    UNDISCH_TAC `ring_unit (k:A ring) x` THEN ASM_SIMP_TAC[FIELD_UNIT];
    DISCH_THEN(X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 ASSUME_TAC
      ASSUME_TAC))] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `d:num`; `w:A`]
    LOCAL_UNRAMIFIED_UNITS_NORMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:B ring`; `j:A->B`;
    `ring_carrier(local_unramified_extension (k:A ring,c:B ring) j d)`]
    LOCAL_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `subfield_generated (c:B ring)
      (ring_carrier(local_unramified_extension (k:A ring,c) j d)) =
    local_unramified_extension (k,c) j d`
  ASSUME_TAC THENL
   [REWRITE_TAC[local_unramified_extension;
                SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> concl th =
     `ring_carrier(local_unramified_extension (k:A ring,c:B ring) j d) IN
      finite_galois_subfields (k,c) j`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `L = local_unramified_extension (k:A ring,c:B ring) j d` THEN
  ABBREV_TAC `s = \y:B. if y IN ring_carrier L then (z:B->B) y else y` THEN
  ABBREV_TAC `art = local_artin_map (k:A ring,c:B ring) j (ring_carrier L)` THEN
  ABBREV_TAC `G = galois_group(k:A ring,L:B ring) j` THEN
  ABBREV_TAC `v = local_valuation (k:A ring) x` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOCAL_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (k:A ring) t /\ ring_unit k w` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[LOCAL_UNIFORMIZER_UNIT]; ALL_TAC] THEN
    UNDISCH_TAC `ring_unit (local_integers (k:A ring)) w` THEN
    REWRITE_TAC[ring_unit; LOCAL_INTEGERS_OPERATIONS] THEN
    REWRITE_TAC[local_integers] THEN
    MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:A) IN group_carrier(unit_group k) /\ w IN group_carrier(unit_group k)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow (unit_group k) (t:A) v IN group_carrier(unit_group k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `L:B ring`] FINITE_GALOIS_GROUP) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `L:B ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `L:B ring`]
    GROUP_MODULE_ZMODULE_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group k,abelianization G)
      (art:A->(B->B)->bool)`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset G (derived_subgroup G) (group_zpow G s v) =
    group_zpow (abelianization G)
      (right_coset G (derived_subgroup G) (s:B->B)) v /\
    right_coset G (derived_subgroup G) (s:B->B) IN
    group_carrier(abelianization G)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[abelianization] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ZPOW; NORMAL_SUBGROUP_DERIVED_SUBGROUP] THEN
    SIMP_TAC[QUOTIENT_GROUP; NORMAL_SUBGROUP_DERIVED_SUBGROUP] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(art:A->(B->B)->bool) w = group_id(abelianization G)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `w IN norm_group (k:A ring,L:B ring) j` THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
      try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_kernel"
      with Failure _ -> false)) THEN
    SIMP_TAC[group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(art:A->(B->B)->bool) t IN group_carrier(abelianization G) /\
    art(group_zpow (unit_group k) t v) IN group_carrier(abelianization G)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (unit_group k,abelianization G)
        (art:A->(B->B)->bool)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group(k:A ring)`; `abelianization(G:(B->B) group)`;
                 `art:A->(B->B)->bool`] GROUP_HOMOMORPHISM_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`t:A`; `v:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 UNIT_GROUP)))] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism] o check (fun th ->
      concl th = `group_homomorphism (unit_group k,abelianization G)
                    (art:A->(B->B)->bool)`)) THEN
  DISCH_THEN(MP_TAC o SPECL
    [`w:A`; `group_zpow (unit_group k) (t:A) v`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ZPOW] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_CASES_TAC `d = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `group_carrier (G:(B->B) group) HAS_SIZE 1` MP_TAC THENL
     [ASM_REWRITE_TAC[HAS_SIZE]; ALL_TAC] THEN
    CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN
    DISCH_THEN(X_CHOOSE_TAC `a:B->B`) THEN
    UNDISCH_TAC
     `(art:A->(B->B)->bool) t IN group_carrier(abelianization G)` THEN
    UNDISCH_TAC
     `right_coset G (derived_subgroup G) (s:B->B) IN
      group_carrier(abelianization G)` THEN
    ASM_REWRITE_TAC[ABELIANIZATION; IN_SING; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:A->B) t IN group_invariants G (zmodule(unit_group L)) (\f x. f x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `L:B ring`]
      GROUP_INVARIANTS_GALOIS_UNIT_GROUP) THEN
    ASM_REWRITE_TAC[GSYM zmodule] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN EXISTS_TAC `t:A` THEN
    UNDISCH_TAC `ring_unit (k:A ring) t` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`group_carry_cocycle G (zmodule(unit_group(L:B ring))) (s:B->B)
       ((j:A->B) t)`; `s:B->B`; `t:A`] o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_COHOMOLOGY_CLASS_SELF THEN
    EXISTS_TAC `integer_ring` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`integer_ring`; `G:(B->B) group`;
                   `zmodule(unit_group(L:B ring))`; `\(f:B->B) (x:B). f x`;
                   `s:B->B`; `(j:A->B) t`] GROUP_CARRY_COCYCLE) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`integer_ring`; `G:(B->B) group`;
                   `zmodule(unit_group(L:B ring))`; `\(f:B->B) (x:B). f x`;
                   `s:B->B`; `(j:A->B) t`] GROUP_SUM_CARRY_COCYCLE) THEN
    ASM_SIMP_TAC[ZMODULE]]);;

(* ------------------------------------------------------------------------- *)
(* The local Artin map and norms: for an intermediate field k' of l/k and    *)
(* y IN k'^x, the Artin symbol [s] of y for l/k' (s IN Gal(l/k')) is also    *)
(* the Artin symbol of N_{k'/k}(y) for l/k.                                  *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ARTIN_MAP_NORM = prove
 (`!(k:A ring) (c:B ring) j e e' y.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\
        e' subfield_of c /\ IMAGE j (ring_carrier k) SUBSET e' /\ e' SUBSET e /\
        ring_unit (subfield_generated c e') y
        ==> ?s. s IN group_carrier
                   (galois_group(subfield_generated c e',subfield_generated c e)
                      I) /\
                local_artin_map (subfield_generated c e',c) I e y =
                right_coset
                  (galois_group(subfield_generated c e',subfield_generated c e)
                     I)
                  (derived_subgroup
                    (galois_group(subfield_generated c e',
                                  subfield_generated c e) I))
                  s /\
                local_artin_map (k,c) j e
                  (algebra_norm(k,subfield_generated c e') j y) =
                right_coset (galois_group(k,subfield_generated c e) j)
                  (derived_subgroup (galois_group(k,subfield_generated c e) j))
                  s`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_closure] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                         "algebraic_closure" with Failure _ -> false)) THEN
  SUBGOAL_THEN `galois_extension(k:A ring,c:B ring) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_IMP_GALOIS_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; `e':B->bool`]
    FINITE_GALOIS_SUBFIELDS_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `subfield_generated (c:B ring) e'`; `j:A->B`]
    LOCAL_FIELD_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `algebraic_closure(subfield_generated (c:B ring) e',c) I`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[algebraic_closure] THEN
    MP_TAC(ISPECL [`j:A->B`; `I:B->B`; `k:A ring`;
                   `subfield_generated (c:B ring) e'`; `c:B ring`]
      ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
    ASM_REWRITE_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[finite_extension; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`]
    LOCAL_ARTIN_MAP) THEN
  MP_TAC(ISPECL [`subfield_generated (c:B ring) e'`; `c:B ring`; `I:B->B`;
                 `e:B->bool`] LOCAL_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; `e':B->bool`]
    LOCAL_FUNDAMENTAL_CLASS_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`]
    LOCAL_FUNDAMENTAL_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS] o
      check (fun th -> concl th = t)))
   [`(e:B->bool) IN finite_galois_subfields(k:A ring,c:B ring) j`;
    `(e:B->bool) IN finite_galois_subfields
       (subfield_generated (c:B ring) e',c) I`] THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated (c:B ring) e') = e' /\
                ring_carrier(subfield_generated (c:B ring) e) = e`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  ABBREV_TAC `l = subfield_generated (c:B ring) e` THEN
  ABBREV_TAC `k' = subfield_generated (c:B ring) e'` THEN
  ABBREV_TAC `G = galois_group(k:A ring,l:B ring) j` THEN
  ABBREV_TAC `H = galois_group(k':B ring,l:B ring) I`) THEN
  (SUBGOAL_THEN
   `?s:B->B. s IN group_carrier H /\
             local_artin_map (k',c) I e y =
             right_coset H (derived_subgroup H) s`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT1 o
      REWRITE_RULE[group_epimorphism; group_homomorphism] o
      check (fun th -> try concl th =
        `group_epimorphism (unit_group k',abelianization H)
           (local_artin_map (k':B ring,c:B ring) I e)`
        with Failure _ -> false)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; ABELIANIZATION] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`;
                 `zmodule(unit_group(l:B ring))`; `\f:B->B x:B. f x`; `2`;
                 `local_fundamental_class (k:A ring,c:B ring) j e`]
    GROUP_COHOMOLOGY_CLASS_REPRESENTATIVE) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP] THEN
    UNDISCH_TAC `local_fundamental_class (k:A ring,c:B ring) j e IN
                 group_carrier (relative_brauer_group (k,l) j)` THEN
    ASM_REWRITE_TAC[relative_brauer_group; galois_unit_cohomology];
    DISCH_THEN(X_CHOOSE_THEN `f:(num->B->B)->B` STRIP_ASSUME_TAC)]) THEN
  (SUBGOAL_THEN `group_homomorphism (H,G) (\s:B->B. s)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["H"; "G"] THEN
    REWRITE_TAC[group_homomorphism; GALOIS_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM; I_THM] THEN
    X_GEN_TAC `t:B->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `IMAGE (j:A->B) (ring_carrier k) SUBSET e'` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `l:B ring`]
    GROUP_MODULE_ZMODULE_UNIT_GROUP) THEN
  MP_TAC(ISPECL [`I:B->B`; `k':B ring`; `l:B ring`]
    GROUP_MODULE_ZMODULE_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC
   `f' = group_compatible_cochain_map H 2 (\s:B->B. s) (\x:B. x) f` THEN
  SUBGOAL_THEN
   `f' IN group_cocycles H (zmodule(unit_group(l:B ring))) (\f:B->B x:B. f x) 2`
  ASSUME_TAC THENL
   [EXPAND_TAC "f'" THEN
    MATCH_MP_TAC GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES THEN
    MAP_EVERY EXISTS_TAC
     [`integer_ring`; `G:(B->B)group`; `zmodule(unit_group(l:B ring))`;
      `\f:B->B x:B. f x`] THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `f' IN local_fundamental_class (k':B ring,c:B ring) I e`
  ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o check
      (fun th -> try rhs(concl th) =
                     `local_fundamental_class (k':B ring,c:B ring) I e`
                 with Failure _ -> false)) THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th -> try lhs(concl th) =
       `local_fundamental_class (k:A ring,c:B ring) j e`
       with Failure _ -> false)) THEN
    MP_TAC(ISPECL [`integer_ring`; `H:(B->B)group`; `G:(B->B)group`;
                   `zmodule(unit_group(l:B ring))`; `\f:B->B x:B. f x`;
                   `zmodule(unit_group(l:B ring))`; `\f:B->B x:B. f x`;
                   `\s:B->B. s`; `\x:B. x`; `2`]
      GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP (CONJUNCT2 th)
      (ASSUME `f IN group_cocycles G (zmodule(unit_group(l:B ring)))
                 (\f:B->B x:B. f x) 2`)]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    MP_TAC(ISPECL [`integer_ring`; `H:(B->B)group`;
                   `zmodule(unit_group(l:B ring))`; `\f:B->B x:B. f x`; `2`]
      SUBMODULE_GROUP_COBOUNDARIES_COCYCLES) THEN
    ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `H:(B->B)group`;
                   `zmodule(unit_group(l:B ring))`; `\f:B->B x:B. f x`; `2`]
      SUBGROUP_GROUP_COCYCLES) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `subfield_generated (l:B ring) e' = k'` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["l"; "k'"] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(l:B ring) /\ field(k':B ring) /\ field(k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension]; ALL_TAC] THEN
  ABBREV_TAC
   `z = group_sum (unit_group(l:B ring)) (group_carrier H)
          (\t. (f:(num->B->B)->B) (\i. if i = 0 then t else s))` THEN
  SUBGOAL_THEN
   `group_sum (unit_group(l:B ring)) (group_carrier H)
      (\t. (f':(num->B->B)->B) (\i. if i = 0 then t else s)) = z`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    X_GEN_TAC `t:B->B` THEN DISCH_TAC THEN EXPAND_TAC "f'" THEN
    REWRITE_TAC[group_compatible_cochain_map; RESTRICTION] THEN
    SUBGOAL_THEN `(\i. if i = 0 then (t:B->B) else s) IN group_tuples H 2`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[group_tuples; IN_ELIM_THM] THEN
      GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN group_invariants H (zmodule(unit_group l))
                         (\f:B->B x:B. f x)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      try rhs(concl th) = `z:B` &&
          can (find_term (fun t -> t = `f':(num->B->B)->B`)) (lhs(concl th))
      with Failure _ -> false)) THEN
    MP_TAC(ISPECL [`integer_ring`; `H:(B->B)group`;
                   `zmodule(unit_group(l:B ring))`; `\f:B->B x:B. f x`;
                   `f':(num->B->B)->B`; `s:B->B`]
      GROUP_COCYCLE_2_SUM_INVARIANT) THEN
    REWRITE_TAC[ZMODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "H" THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (k':B ring) z /\ ring_unit (l:B ring) z`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(z:B) IN group_invariants H (zmodule(unit_group l))
                         (\f:B->B x:B. f x)` THEN
    REWRITE_TAC[group_invariants; IN_ELIM_THM; ZMODULE; UNIT_GROUP] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(z:B) IN e'` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:B->B`; `k':B ring`; `l:B ring`; `e':B->bool`]
        FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IMAGE_I; SUBSET_REFL] THEN EXPAND_TAC "l" THEN
        MATCH_MP_TAC SUBFIELD_OF_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[fixed_field; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k':B ring`; `z:B`] FIELD_UNIT) THEN
    MP_TAC(ISPECL [`l:B ring`; `z:B`] FIELD_UNIT) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["k'"; "l"] THEN
    REWRITE_TAC[SUBFIELD_GENERATED] THEN SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `local_artin_map (k',c) I e z = right_coset H (derived_subgroup H) (s:B->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `f':(num->B->B)->B` THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (unit_group k') (group_inv (unit_group k') z) (y:B) IN
    norm_group (k',l) I`
  MP_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> try rhs(concl th) =
       `norm_group (k':B ring,l:B ring) I` with Failure _ -> false)) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    SUBGOAL_THEN `(z:B) IN group_carrier(unit_group k') /\
                  (y:B) IN group_carrier(unit_group k')`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    FIRST_ASSUM(fun th -> try
      let hom = CONJUNCT1(GEN_REWRITE_RULE I [group_epimorphism] th) in
      if rand(concl hom) = `local_artin_map (k':B ring,c:B ring) I e`
      then ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL hom;
                        MATCH_MP GROUP_HOMOMORPHISM_INV hom; GROUP_INV]
      else NO_TAC with Failure _ -> NO_TAC) THEN
    MATCH_MP_TAC GROUP_MUL_LINV THEN
    REWRITE_TAC[ABELIANIZATION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[norm_group; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN `group_carrier H subgroup_of (G:(B->B)group)` ASSUME_TAC THENL
   [MP_TAC(SPEC `group_carrier (H:(B->B)group)`
      (GEN `h:(B->B)->bool` (ISPECL [`H:(B->B)group`; `G:(B->B)group`;
                                     `\s:B->B. s`]
         SUBGROUP_OF_HOMOMORPHIC_IMAGE))) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; IMAGE_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul (G:(B->B)group) = (o)` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(G:(B->B)group))` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `group_carrier(H:(B->B)group)`]
    EXISTS_LEFT_TRANSVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:(B->B)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(s:B->B) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `group_carrier H subgroup_of (G:(B->B)group)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`;
                 `zmodule(unit_group(l:B ring))`; `\f:B->B x:B. f x`;
                 `f:(num->B->B)->B`; `group_carrier(H:(B->B)group)`;
                 `R:(B->B)->bool`; `s:B->B`]
    GROUP_COCYCLE_2_SUM_TRANSVERSAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ZMODULE] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `l:B ring`; `e':B->bool`;
                 `R:(B->B)->bool`; `z:B`] ALGEBRA_NORM_GALOIS_TRANSVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "l" THEN MATCH_MP_TAC SUBFIELD_OF_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `ring_unit (k':B ring) z` THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN DISCH_TAC]) THEN
  (SUBGOAL_THEN `ring_homomorphism(k:A ring,k':B ring) j` ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN ring_carrier k'
                      ==> (ring_unit k (algebra_norm(k:A ring,k') j x) <=>
                           ring_unit k' x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN MATCH_MP_TAC ALGEBRA_NORM_UNIT THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[FINITE_EXTENSION_FREE_BASIS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_artin_map (k:A ring,c:B ring) j e (algebra_norm(k,k':B ring) j z) =
    right_coset G (derived_subgroup G) (s:B->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `f:(num->B->B)->B` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
        (MATCH_MP RING_UNIT_IN_CARRIER (ASSUME `ring_unit (k':B ring) z`))])
        o check (fun th -> try is_iff(snd(dest_imp(snd(dest_forall(concl th)))))
                 with Failure _ -> false)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC UNIT_GROUP_SUM THEN CONJ_TAC THENL
       [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
      X_GEN_TAC `x:B->B` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:B->B) IN group_carrier G` MP_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `(y:B) = ring_mul k' z (algebra_norm(k',l:B ring) I w)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> try rhs(concl th) =
      `algebra_norm(k':B ring,l:B ring) I w` with Failure _ -> false)) THEN
    REWRITE_TAC[UNIT_GROUP] THEN
    UNDISCH_THEN
     `!x y x' y'. x IN (R:(B->B)->bool) /\ y IN group_carrier(H:(B->B)group) /\
                  x' IN R /\ y' IN group_carrier H /\ x o y = x' o y'
                  ==> x = x' /\ y = y'` (K ALL_TAC) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_LID; RING_INV;
                 RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(k:A ring,k':B ring) j /\
                field_extension(k':B ring,l:B ring) I`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_norm (k:A ring,k':B ring) j
      (ring_mul k' z (algebra_norm(k',l:B ring) I w)) =
    ring_mul k (algebra_norm(k,k') j z) (algebra_norm(k,l) j w)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `k':B ring`; `z:B`;
                   `algebra_norm(k':B ring,l:B ring) I w`]
      ALGEBRA_NORM_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; RING_UNIT_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`j:A->B`; `I:B->B`; `k:A ring`; `k':B ring`; `l:B ring`;
                   `w:B`] ALGEBRA_TRACE_NORM_TOWER) THEN
    UNDISCH_THEN
     `!x y x' y'. x IN (R:(B->B)->bool) /\ y IN group_carrier(H:(B->B)group) /\
                  x' IN R /\ y' IN group_carrier H /\ x o y = x' o y'
                  ==> x = x' /\ y = y'` (K ALL_TAC) THEN
    ASM_SIMP_TAC[I_O_ID; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_artin_map (k:A ring,c:B ring) j e (algebra_norm(k,l) j w) =
    group_id (abelianization G)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> try rhs(concl th) =
       `norm_group (k:A ring,l:B ring) j` with Failure _ -> false)) THEN
    REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `algebra_norm(k:A ring,l:B ring) j w`) THEN
    REWRITE_TAC[norm_group; IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `b ==> (a /\ c <=> b) ==> c`) THEN
    EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> try
    let hom = CONJUNCT1(GEN_REWRITE_RULE I [group_epimorphism] th) in
    if rand(concl hom) = `local_artin_map (k:A ring,c:B ring) j e`
    then MP_TAC(SPECL [`algebra_norm(k:A ring,k':B ring) j z`;
                       `algebra_norm(k:A ring,l:B ring) j w`]
                  (MATCH_MP GROUP_HOMOMORPHISM_MUL hom))
    else NO_TAC with Failure _ -> NO_TAC) THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
        (MATCH_MP RING_UNIT_IN_CARRIER (ASSUME `ring_unit (k':B ring) z`))])
        o check (fun th -> try is_iff(snd(dest_imp(snd(dest_forall(concl th)))))
                 with Failure _ -> false)) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `l:B ring`; `w:B`]
        ALGEBRA_NORM_UNIT) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[finite_extension; field_extension;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                    FINITE_EXTENSION_FREE_BASIS]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL_RID THEN
  REWRITE_TAC[ABELIANIZATION; IN_ELIM_THM] THEN ASM_SMT_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The local Artin map in towers, when the bottom extension l/k is cyclic:   *)
(* for l SUBSET l' finite Galois over k and x IN k^x, if the Artin symbol of *)
(* x for l'/k is [s'] then its Artin symbol for l/k is [s'|_l]. Via the      *)
(* character formula, inflation of fundamental classes                       *)
(* (LOCAL_FUNDAMENTAL_CLASS_INFLATION) and norms (LOCAL_ARTIN_MAP_NORM).     *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ARTIN_MAP_TOWER_CYCLIC = prove
 (`!(k:A ring) (c:B ring) j e e' q x s'.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\
        e' IN finite_galois_subfields (k,c) j /\ e SUBSET e' /\
        q IN group_carrier(galois_group(k,subfield_generated c e) j) /\
        subgroup_generated (galois_group(k,subfield_generated c e) j) {q} =
        galois_group(k,subfield_generated c e) j /\
        ring_unit k x /\
        s' IN group_carrier(galois_group(k,subfield_generated c e') j) /\
        local_artin_map (k,c) j e' x =
        right_coset (galois_group(k,subfield_generated c e') j)
          (derived_subgroup (galois_group(k,subfield_generated c e') j)) s'
        ==> local_artin_map (k,c) j e x =
            right_coset (galois_group(k,subfield_generated c e) j)
              (derived_subgroup (galois_group(k,subfield_generated c e) j))
              (\y. if y IN e then s' y else y)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_closure] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                         "algebraic_closure" with Failure _ -> false)) THEN
  SUBGOAL_THEN `galois_extension(k:A ring,c:B ring) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_IMP_GALOIS_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS] o
      check (fun th -> concl th = t)))
   [`(e:B->bool) IN finite_galois_subfields(k:A ring,c:B ring) j`;
    `(e':B->bool) IN finite_galois_subfields(k:A ring,c:B ring) j`] THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated (c:B ring) e) = e /\
                ring_carrier(subfield_generated (c:B ring) e') = e'`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`; `e:B->bool`]
    FINITE_GALOIS_SUBFIELDS_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated (c:B ring) e'`;
                 `e:B->bool`] GALOIS_GROUP_RESTRICTION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
                 FIELD_SUBFIELD_GENERATED; SUBFIELD_OF_SUBFIELD_GENERATED;
                 SET_RULE `(e:B->bool) SUBSET e' ==> e' INTER e = e`;
                 GALOIS_IMP_NORMAL_EXTENSION] THEN
    ASM_MESON_TAC[SUBSET_TRANS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
               SET_RULE `(e:B->bool) SUBSET e' ==> e' INTER e = e`] THEN
  STRIP_TAC) THEN
  (ABBREV_TAC `G = galois_group(k:A ring,subfield_generated (c:B ring) e) j` THEN
  ABBREV_TAC `G' = galois_group(k:A ring,subfield_generated (c:B ring) e') j` THEN
  ABBREV_TAC `rho = \f x:B. if x IN e then (f:B->B) x else x` THEN
  SUBGOAL_THEN
   `finite_extension(subfield_generated (c:B ring) e,subfield_generated c e') I /\
    galois_extension(subfield_generated (c:B ring) e,subfield_generated c e') I /\
    finite_extension(k:A ring,subfield_generated (c:B ring) e') j /\
    galois_extension(k:A ring,subfield_generated (c:B ring) e') j /\
    finite_extension(k:A ring,subfield_generated (c:B ring) e) j /\
    galois_extension(k:A ring,subfield_generated (c:B ring) e) j`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS] o
      check (fun th -> concl th = `(e':B->bool) IN finite_galois_subfields
                (subfield_generated (c:B ring) e,c) I`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(group_kernel(G',G) (rho:(B->B)->B->B)) =
    extension_degree(subfield_generated (c:B ring) e,subfield_generated c e') I`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`]
    LOCAL_FUNDAMENTAL_CLASS) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`]
    LOCAL_FUNDAMENTAL_CLASS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; `e':B->bool`]
    LOCAL_FUNDAMENTAL_CLASS_INFLATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  (SUBGOAL_THEN `?sg. sg IN group_carrier G' /\ (rho:(B->B)->B->B) sg = q`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [group_epimorphism] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "group_epimorphism" with Failure _ -> false)) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `q:B->B`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `G':(B->B)group`;
                 `zmodule(unit_group(subfield_generated (c:B ring) e'))`;
                 `\f:B->B x:B. f x`; `2`;
                 `local_fundamental_class (k:A ring,c:B ring) j e'`]
    GROUP_COHOMOLOGY_CLASS_REPRESENTATIVE) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "G'" THEN REWRITE_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP] THEN
    UNDISCH_TAC `local_fundamental_class (k:A ring,c:B ring) j e' IN
                 group_carrier (relative_brauer_group (k,subfield_generated c e') j)` THEN
    REWRITE_TAC[relative_brauer_group; galois_unit_cohomology];
    DISCH_THEN(X_CHOOSE_THEN `f':(num->B->B)->B` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `?x0. ring_unit k x0 /\
         group_sum (unit_group(subfield_generated (c:B ring) e')) (group_carrier G')
           (\t. (f':(num->B->B)->B) (\i. if i = 0 then t else sg)) = (j:A->B) x0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `G':(B->B)group`;
                   `zmodule(unit_group(subfield_generated (c:B ring) e'))`;
                   `\f:B->B x:B. f x`; `f':(num->B->B)->B`; `sg:B->B`]
      GROUP_COCYCLE_2_SUM_INVARIANT) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "G'" THEN
      ASM_SIMP_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; FINITE_GALOIS_GROUP] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "G'" THEN REWRITE_TAC[zmodule; FST] THEN
    ASM_SIMP_TAC[GROUP_INVARIANTS_GALOIS_UNIT_GROUP] THEN
    REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN
    SMT_TAC[FIELD_UNIT; ASSUME `field(k:A ring)`];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `local_artin_map (k:A ring,c:B ring) j e' x0 =
    right_coset G' (derived_subgroup G') (sg:B->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "G'" THEN
    MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`]
      LOCAL_ARTIN_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    EXISTS_TAC `f':(num->B->B)->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `G':(B->B)group`;
                 `zmodule(unit_group(subfield_generated (c:B ring) e'))`;
                 `\f:B->B x:B. f x`; `G:(B->B)group`;
                 `rho:(B->B)->B->B`; `q:B->B`; `sg:B->B`; `f':(num->B->B)->B`]
    GROUP_COCYCLE_2_SUM_CHARACTER_CARRY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "G'" THEN
    ASM_SIMP_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; FINITE_GALOIS_GROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ZMODULE] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    try lhs(concl th) = `local_fundamental_class (k:A ring,c:B ring) j e'`
    with Failure _ -> false)) THEN
  DISCH_TAC) THEN
  (SUBGOAL_THEN
   `ring_homomorphism(subfield_generated (c:B ring) e,subfield_generated c e')
      (I:B->B)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `field_extension(subfield_generated (c:B ring) e,subfield_generated c e')
        (I:B->B)`
    MP_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
      SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[I_DEF; GSYM zmodule] o
    MATCH_MP RING_HOMOMORPHISM_UNIT_GROUP_MODULE o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "ring_homomorphism" &&
          rand(concl th) = `I:B->B`
      with Failure _ -> false)) THEN
  MP_TAC(ISPECL [`integer_ring`; `G':(B->B)group`; `G:(B->B)group`;
                 `zmodule(unit_group(subfield_generated (c:B ring) e))`;
                 `\f:B->B x:B. f x`;
                 `zmodule(unit_group(subfield_generated (c:B ring) e'))`;
                 `\f:B->B x:B. f x`; `rho:(B->B)->B->B`; `\x:B. x`; `2`]
    GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL
   [MAP_EVERY EXPAND_TAC ["G"; "G'"; "rho"] THEN
    ASM_REWRITE_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; ZMODULE] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "group_epimorphism"
        with Failure _ -> false)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[group_epimorphism];
      ALL_TAC] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; ring_unit] THEN
    MAP_EVERY X_GEN_TAC [`g:B->B`; `y:B`] THEN STRIP_TAC THEN
    UNDISCH_TAC `(y:B) IN ring_carrier(subfield_generated (c:B ring) e)` THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)]) THEN
  (SUBGOAL_THEN
   `(j:A->B) x0 IN group_invariants G
      (zmodule(unit_group(subfield_generated (c:B ring) e))) (\f:B->B x:B. f x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[zmodule] THEN
    ASM_SIMP_TAC[GROUP_INVARIANTS_GALOIS_UNIT_GROUP] THEN
    REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN EXISTS_TAC `x0:A` THEN
    REWRITE_TAC[] THEN ASM_SMT_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC
   `c0 = group_carry_cocycle G (zmodule(unit_group(subfield_generated (c:B ring) e)))
           (q:B->B) ((j:A->B) x0)` THEN
  SUBGOAL_THEN
   `c0 IN group_cocycles G (zmodule(unit_group(subfield_generated (c:B ring) e)))
            (\f:B->B x:B. f x) 2`
  ASSUME_TAC THENL
   [EXPAND_TAC "c0" THEN
    MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`;
                   `zmodule(unit_group(subfield_generated (c:B ring) e))`;
                   `\f:B->B x:B. f x`; `q:B->B`; `(j:A->B) x0`]
      GROUP_CARRY_COCYCLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "G" THEN
      ASM_SIMP_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; FINITE_GALOIS_GROUP];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_fundamental_class (k:A ring,c:B ring) j e =
    right_coset (subgroup_generated
                  (FST(group_cochains G
                        (zmodule(unit_group(subfield_generated c e))) 2))
                  (group_cocycles G (zmodule(unit_group(subfield_generated c e)))
                     (\f:B->B x:B. f x) 2))
                (group_coboundaries G (zmodule(unit_group(subfield_generated c e)))
                   (\f:B->B x:B. f x) 2) c0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`]
      BRAUER_INFLATION) THEN
    ASM_REWRITE_TAC[group_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `right_coset (subgroup_generated
                  (FST(group_cochains G
                        (zmodule(unit_group(subfield_generated (c:B ring) e))) 2))
                  (group_cocycles G (zmodule(unit_group(subfield_generated c e)))
                     (\f:B->B x:B. f x) 2))
                (group_coboundaries G (zmodule(unit_group(subfield_generated c e)))
                   (\f:B->B x:B. f x) 2) c0 IN
      group_carrier(relative_brauer_group (k:A ring,subfield_generated c e) j)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[relative_brauer_group; galois_unit_cohomology] THEN
      MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`;
                     `zmodule(unit_group(subfield_generated (c:B ring) e))`;
                     `\f:B->B x:B. f x`; `2`] CARRIER_GROUP_COHOMOLOGY) THEN
      ANTS_TAC THENL
       [EXPAND_TAC "G" THEN REWRITE_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `c0:(num->B->B)->B` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; `e':B->bool`; t]
        BRAUER_INFLATION_TRANSITION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)])
     [`local_fundamental_class (k:A ring,c:B ring) j e`;
      `right_coset (subgroup_generated
                  (FST(group_cochains G
                        (zmodule(unit_group(subfield_generated (c:B ring) e))) 2))
                  (group_cocycles G (zmodule(unit_group(subfield_generated c e)))
                     (\f:B->B x:B. f x) 2))
                (group_coboundaries G (zmodule(unit_group(subfield_generated c e)))
                   (\f:B->B x:B. f x) 2) c0`] THEN
    AP_TERM_TAC THEN ASM_REWRITE_TAC[] THEN
    (REWRITE_TAC[relative_brauer_group; galois_unit_cohomology] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
     (ASSUME `c0 IN group_cocycles G (zmodule(unit_group(subfield_generated (c:B ring) e)))
            (\f:B->B x:B. f x) 2`)]) o
    check (fun th -> try is_forall(concl th) &&
      fst(dest_const(fst(strip_comb(lhs(snd(dest_imp(snd(dest_forall(concl th))))))))) =
      "group_compatible_cohomology_map" with Failure _ -> false))) THEN
    (AP_TERM_TAC THEN EXPAND_TAC "c0" THEN
  SUBGOAL_THEN `group_homomorphism(G',G) (rho:(B->B)->B->B)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "group_epimorphism"
      with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[group_epimorphism];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_CARRY_COCYCLE_COMPATIBLE_INDEX] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `t:num->B->B` THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[ZMODULE; UNIT_GROUP; SUBFIELD_GENERATED]);
    ALL_TAC]) THEN
  (SUBGOAL_THEN `group_homomorphism(G',G) (rho:(B->B)->B->B) /\
                FINITE(group_carrier(G:(B->B)group))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "group_epimorphism"
        with Failure _ -> false)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[group_epimorphism];
      EXPAND_TAC "G" THEN ASM_SIMP_TAC[FINITE_GALOIS_GROUP]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`]
    LOCAL_ARTIN_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. ring_unit k y
        ==> ?g. g IN group_carrier G /\
                local_artin_map (k:A ring,c:B ring) j e y =
                right_coset G (derived_subgroup G) g`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_epimorphism] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "group_epimorphism" &&
                       can (find_term (fun t -> try fst(dest_const t) =
                         "local_artin_map" with Failure _ -> false)) (concl th)
                       with Failure _ -> false)) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:A` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; ABELIANIZATION] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `CARD(group_carrier(G:(B->B)group)) = 1` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(group_carrier(G:(B->B)group)) HAS_SIZE 1` MP_TAC THENL
     [ASM_REWRITE_TAC[HAS_SIZE]; CONV_TAC(LAND_CONV HAS_SIZE_CONV)] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:B->B`) THEN
    SUBGOAL_THEN `(rho:(B->B)->B->B) s' IN group_carrier G` MP_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                             "group_homomorphism" &&
                         rand(concl th) = `rho:(B->B)->B->B`
                         with Failure _ -> false)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      UNDISCH_TAC `(g:B->B) IN group_carrier G` THEN ASM_REWRITE_TAC[IN_SING] THEN
      EXPAND_TAC "rho" THEN REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `local_artin_map (k:A ring,c:B ring) j e x0 =
    right_coset G (derived_subgroup G) (q:B->B)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      try let t = concl th in
          is_forall t && length(fst(strip_forall t)) = 3 &&
          can (find_term (fun u -> try fst(dest_const u) = "local_artin_map"
                                   with Failure _ -> false)) t
      with Failure _ -> false)) THEN
    EXISTS_TAC `c0:(num->B->B)->B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`;
                     `zmodule(unit_group(subfield_generated (c:B ring) e))`;
                     `\f:B->B x:B. f x`; `2`; `c0:(num->B->B)->B`]
        GROUP_COHOMOLOGY_CLASS_SELF) THEN
      ASM_REWRITE_TAC[group_cohomology_class] THEN DISCH_THEN MATCH_MP_TAC THEN
      EXPAND_TAC "G" THEN REWRITE_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP];
      EXPAND_TAC "c0" THEN
      MP_TAC(ISPECL [`integer_ring`; `G:(B->B)group`;
                     `zmodule(unit_group(subfield_generated (c:B ring) e))`;
                     `\f:B->B x:B. f x`; `q:B->B`; `(j:A->B) x0`]
        GROUP_SUM_CARRY_COCYCLE) THEN
      ASM_REWRITE_TAC[ZMODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
      EXPAND_TAC "G" THEN
      ASM_SIMP_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; FINITE_GALOIS_GROUP]];
    ALL_TAC]) THEN
  (FIRST_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
    try let t = concl th in
        is_forall t && is_exists(rand(snd(dest_forall t))) &&
        can (find_term (fun u -> try fst(dest_const u) = "local_artin_map"
                                 with Failure _ -> false)) t
    with Failure _ -> false)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `q:B->B`] GROUP_CYCLIC_INDEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `a = group_cyclic_index G (q:B->B) g` THEN
  SUBGOAL_THEN `group_pow G (q:B->B) a = g` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `G:(B->B)group` GROUP_EPIMORPHISM_ABELIANIZATION) THEN
  MP_TAC(ISPEC `G':(B->B)group` GROUP_EPIMORPHISM_ABELIANIZATION) THEN
  REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `?z. ring_unit (subfield_generated (c:B ring) e) z /\
        algebra_norm (k:A ring,subfield_generated c e) j z =
        group_mul (unit_group k) x
         (group_inv (unit_group k) (group_pow (unit_group k) x0 a))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_mul (unit_group k) x
       (group_inv (unit_group k) (group_pow (unit_group k) (x0:A) a)) IN
      group_kernel (unit_group k,abelianization G)
        (local_artin_map (k:A ring,c:B ring) j e)`
    MP_TAC THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[norm_group; IN_ELIM_THM] THEN MESON_TAC[]] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_epimorphism] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "group_epimorphism" &&
                       can (find_term (fun t -> try fst(dest_const t) =
                         "local_artin_map" with Failure _ -> false)) (concl th) &&
                       can (find_term (fun t -> t = `G:(B->B)group`)) (concl th)
                       with Failure _ -> false)) THEN
    SUBGOAL_THEN `(x:A) IN group_carrier(unit_group k) /\
                  x0 IN group_carrier(unit_group k)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                   MATCH_MP GROUP_HOMOMORPHISM_INV th;
                   MATCH_MP GROUP_HOMOMORPHISM_POW th; GROUP_INV; GROUP_POW]) THEN
    SUBGOAL_THEN
     `group_pow (abelianization G)
        (right_coset G (derived_subgroup G) (q:B->B)) a =
      right_coset G (derived_subgroup G) g`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        try lhs(concl th) = `group_pow G (q:B->B) a` with Failure _ -> false)) THEN
      CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW th)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC GROUP_MUL_RINV THEN
    REWRITE_TAC[ABELIANIZATION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`; `e:B->bool`;
                 `z:B`] LOCAL_ARTIN_MAP_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(x:A) IN group_carrier(unit_group k) /\
                x0 IN group_carrier(unit_group k)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_norm (k:A ring,subfield_generated (c:B ring) e) j z IN
    group_carrier(unit_group k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x = group_mul (unit_group k)
          (algebra_norm (k:A ring,subfield_generated (c:B ring) e) j z)
          (group_pow (unit_group k) x0 a)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    try lhs(concl th) =
        `algebra_norm (k:A ring,subfield_generated (c:B ring) e) j z`
    with Failure _ -> false))) THEN
  (SUBGOAL_THEN `(\y:B. if y IN e then s' y else y) = (rho:(B->B)->B->B) s'`
  SUBST1_TAC THENL
   [EXPAND_TAC "rho" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B->B) IN group_carrier G' /\ (rho:(B->B)->B->B) t = group_id G`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try concl th = `(t:B->B) IN group_carrier (galois_group
            (subfield_generated (c:B ring) e,subfield_generated c e') I)`
      with Failure _ -> false)) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_kernel" &&
          rhs(concl th) = `group_carrier (galois_group
            (subfield_generated (c:B ring) e,subfield_generated c e') I)`
      with Failure _ -> false)) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group k,abelianization G')
      (local_artin_map (k:A ring,c:B ring) j e')`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`]
      LOCAL_ARTIN_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[group_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset G' (derived_subgroup G') (s':B->B) =
    right_coset G' (derived_subgroup G') (group_mul G' t (group_pow G' sg a))`
  MP_TAC THENL
   [TRANS_TAC EQ_TRANS `local_artin_map (k:A ring,c:B ring) j e' x` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) o
      check (fun th -> try lhs(concl th) = `x:A` with Failure _ -> false)) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                   MATCH_MP GROUP_HOMOMORPHISM_POW th; GROUP_POW]) THEN
    (FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                                      MATCH_MP GROUP_HOMOMORPHISM_POW th;
                                      GROUP_POW]) o
    check (fun th -> try concl th =
      `group_homomorphism (G',abelianization G')
         (right_coset G' (derived_subgroup (G':(B->B)group)))`
      with Failure _ -> false)));
    ALL_TAC] THEN
  (SUBGOAL_THEN `group_mul G' (t:B->B) (group_pow G' sg a) IN group_carrier G' /\
                (rho:(B->B)->B->B) s' IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> try concl th =
        `group_homomorphism (G',G) (rho:(B->B)->B->B)` with Failure _ -> false)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G':(B->B)group`; `derived_subgroup (G':(B->B)group)`; `s':B->B`;
                 `group_mul G' (t:B->B) (group_pow G' sg a)`] RIGHT_COSET_EQ) THEN
  ASM_REWRITE_TAC[SUBGROUP_DERIVED_SUBGROUP] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`G':(B->B)group`; `G:(B->B)group`; `rho:(B->B)->B->B`]
    DERIVED_SUBGROUP_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC
    `group_div G' (s':B->B) (group_mul G' t (group_pow G' sg a))`) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th;
                                      MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                                      MATCH_MP GROUP_HOMOMORPHISM_POW th;
                                      GROUP_POW; GROUP_MUL]) o
    check (fun th -> try concl th =
      `group_homomorphism (G',G) (rho:(B->B)->B->B)` with Failure _ -> false)) THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_POW] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `derived_subgroup (G:(B->B)group)`; `g:B->B`;
                 `(rho:(B->B)->B->B) s'`] RIGHT_COSET_EQ) THEN
  ASM_REWRITE_TAC[SUBGROUP_DERIVED_SUBGROUP] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `group_div G g ((rho:(B->B)->B->B) s') =
                group_inv G (group_div G (rho s') g)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_div; GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV];
    ASM_SMT_TAC[IN_SUBGROUP_INV; SUBGROUP_DERIVED_SUBGROUP]])));;

(* ------------------------------------------------------------------------- *)
(* The local Artin map in towers: for l SUBSET l' finite Galois over a local *)
(* field k of characteristic 0 and x IN k^x, if the Artin symbol of x for    *)
(* l'/k is [s'] then its Artin symbol for l/k is [s'|_l]. Reduction to the   *)
(* cyclic case over the fixed field of <s>, s the Artin symbol of x for l/k, *)
(* by norms (LOCAL_ARTIN_MAP_NORM).                                          *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ARTIN_MAP_TOWER = prove
 (`!(k:A ring) (c:B ring) j e e' x s'.
        local_field k /\ ring_char k = 0 /\ algebraic_closure (k,c) j /\
        e IN finite_galois_subfields (k,c) j /\
        e' IN finite_galois_subfields (k,c) j /\ e SUBSET e' /\
        ring_unit k x /\
        s' IN group_carrier(galois_group(k,subfield_generated c e') j) /\
        local_artin_map (k,c) j e' x =
        right_coset (galois_group(k,subfield_generated c e') j)
          (derived_subgroup (galois_group(k,subfield_generated c e') j)) s'
        ==> local_artin_map (k,c) j e x =
            right_coset (galois_group(k,subfield_generated c e) j)
              (derived_subgroup (galois_group(k,subfield_generated c e) j))
              (\y. if y IN e then s' y else y)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_closure] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                         "algebraic_closure" with Failure _ -> false)) THEN
  SUBGOAL_THEN `galois_extension(k:A ring,c:B ring) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_IMP_GALOIS_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS] o
      check (fun th -> concl th = t)))
   [`(e:B->bool) IN finite_galois_subfields(k:A ring,c:B ring) j`;
    `(e':B->bool) IN finite_galois_subfields(k:A ring,c:B ring) j`] THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated (c:B ring) e) = e /\
                ring_carrier(subfield_generated (c:B ring) e') = e'`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`; `e:B->bool`]
    FINITE_GALOIS_SUBFIELDS_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated (c:B ring) e'`;
                 `e:B->bool`] GALOIS_GROUP_RESTRICTION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
                 FIELD_SUBFIELD_GENERATED; SUBFIELD_OF_SUBFIELD_GENERATED;
                 SET_RULE `(e:B->bool) SUBSET e' ==> e' INTER e = e`;
                 GALOIS_IMP_NORMAL_EXTENSION] THEN
    ASM_MESON_TAC[SUBSET_TRANS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
               SET_RULE `(e:B->bool) SUBSET e' ==> e' INTER e = e`] THEN
  STRIP_TAC) THEN
  (ABBREV_TAC `G = galois_group(k:A ring,subfield_generated (c:B ring) e) j` THEN
  ABBREV_TAC `G' = galois_group(k:A ring,subfield_generated (c:B ring) e') j` THEN
  ABBREV_TAC `rho = \f x:B. if x IN e then (f:B->B) x else x` THEN
  SUBGOAL_THEN `(\y:B. if y IN e then s' y else y) = (rho:(B->B)->B->B) s'`
  SUBST1_TAC THENL
   [EXPAND_TAC "rho" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism(G',G) (rho:(B->B)->B->B) /\
                FINITE(group_carrier(G:(B->B)group)) /\
                finite_extension(k:A ring,subfield_generated (c:B ring) e) j`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "group_epimorphism"
        with Failure _ -> false)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[group_epimorphism];
      EXPAND_TAC "G" THEN ASM_SIMP_TAC[FINITE_GALOIS_GROUP];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`]
    LOCAL_ARTIN_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?s. s IN group_carrier G /\
        local_artin_map (k:A ring,c:B ring) j e x =
        right_coset G (derived_subgroup G) s`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_epimorphism] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "group_epimorphism" &&
                       can (find_term (fun t -> try fst(dest_const t) =
                         "local_artin_map" with Failure _ -> false)) (concl th)
                       with Failure _ -> false)) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; ABELIANIZATION] THEN
    MESON_TAC[];
    ALL_TAC]) THEN
  (ABBREV_TAC `C = group_carrier(subgroup_generated G {s:B->B})` THEN
  SUBGOAL_THEN `(C:(B->B)->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated (c:B ring) e`;
                 `C:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `eC = fixed_field (subfield_generated (c:B ring) e) C` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(eC:B->bool) SUBSET e` ASSUME_TAC THENL
   [EXPAND_TAC "eC" THEN
    MP_TAC(ISPECL [`subfield_generated (c:B ring) e`; `C:(B->B)->bool`]
      FIXED_FIELD_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(eC:B->bool) subfield_of c` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_SUBFIELD_GENERATED_REV THEN
    EXISTS_TAC `e:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated (c:B ring) e) eC =
    subfield_generated c eC`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
                 SET_RULE `(eC:B->bool) SUBSET e ==> e INTER eC = eC`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_carrier" &&
        rhs(concl th) = `C:(B->B)->bool`
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `kC = subfield_generated (c:B ring) eC`) THEN
  (MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; `eC:B->bool`]
    FINITE_GALOIS_SUBFIELDS_INTERMEDIATE) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`; `eC:B->bool`]
    FINITE_GALOIS_SUBFIELDS_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(eC:B->bool) SUBSET e'` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET_TRANS]; ASM_REWRITE_TAC[]] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `kC:B ring`; `j:A->B`]
    LOCAL_FIELD_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `algebraic_closure(kC:B ring,c) I` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[algebraic_closure] THEN
    MP_TAC(ISPECL [`j:A->B`; `I:B->B`; `k:A ring`; `kC:B ring`; `c:B ring`]
      ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
    EXPAND_TAC "kC" THEN
    ASM_REWRITE_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[finite_extension; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(kC,subfield_generated (c:B ring) e) I =
    subgroup_generated G {s:B->B}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated (c:B ring) e`;
                   `eC:B->bool`] GALOIS_GROUP_INTERMEDIATE_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GROUPS_EQ; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC]) THEN
  (ABBREV_TAC `Hs = subgroup_generated G {s:B->B}` THEN
  SUBGOAL_THEN `(s:B->B) IN group_carrier Hs` ASSUME_TAC THENL
   [EXPAND_TAC "Hs" THEN ASM_SIMP_TAC[SUBGROUP_GENERATED_INC; IN_SING; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `subgroup_generated Hs {s:B->B} = Hs` ASSUME_TAC THENL
   [EXPAND_TAC "Hs" THEN SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(Hs:(B->B)group)` ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLIC_IMP_ABELIAN_GROUP THEN
    REWRITE_TAC[cyclic_group] THEN EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kC:B ring`; `c:B ring`; `I:B->B`; `e:B->bool`]
    LOCAL_ARTIN_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  SUBGOAL_THEN
   `?y. ring_unit kC y /\
        local_artin_map (kC:B ring,c:B ring) I e y =
        right_coset Hs (derived_subgroup Hs) (s:B->B)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [group_epimorphism] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "group_epimorphism" &&
                       can (find_term (fun t -> t = `kC:B ring`)) (concl th)
                       with Failure _ -> false)) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `right_coset Hs (derived_subgroup Hs) (s:B->B)`) THEN
    REWRITE_TAC[ABELIANIZATION; IN_ELIM_THM; UNIT_GROUP] THEN
    MATCH_MP_TAC(TAUT `b /\ (a ==> c) ==> (a <=> b) ==> c`) THEN
    CONJ_TAC THENL [EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[]; MESON_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!u v:B->B. u IN group_carrier Hs /\ v IN group_carrier Hs /\
               right_coset Hs (derived_subgroup Hs) u =
               right_coset Hs (derived_subgroup Hs) v ==> u = v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Hs:(B->B)group`; `derived_subgroup(Hs:(B->B)group)`;
                   `u:B->B`; `v:B->B`] RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[SUBGROUP_DERIVED_SUBGROUP] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[REWRITE_RULE[GSYM DERIVED_SUBGROUP_EQ_TRIVIAL] th]) o
      check (fun th -> concl th = `abelian_group(Hs:(B->B)group)`)) THEN
    REWRITE_TAC[IN_SING] THEN ASM_SIMP_TAC[GROUP_DIV_EQ_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e:B->bool`; `eC:B->bool`;
                 `y:B`] LOCAL_ARTIN_MAP_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`; `eC:B->bool`;
                 `y:B`] LOCAL_ARTIN_MAP_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:B->B` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN `(t1:B->B) = s` SUBST_ALL_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(t1:B->B) IN C` THEN EXPAND_TAC "C" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t2:B->B) IN group_carrier G' /\ (!z:B. z IN eC ==> t2 z = z)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:A->B`; `t2:B->B`; `k:A ring`;
                   `subfield_generated (c:B ring) e'`; `eC:B->bool`]
      IN_GALOIS_GROUP_INTERMEDIATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_EQ] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
                 SET_RULE `(eC:B->bool) SUBSET e' ==> e' INTER eC = eC`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(rho:(B->B)->B->B) t2 IN group_carrier Hs` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      try rhs(concl th) = `Hs:(B->B)group` &&
          fst(dest_const(fst(strip_comb(lhs(concl th))))) = "galois_group"
      with Failure _ -> false)) THEN
    MP_TAC(ISPECL [`j:A->B`; `(rho:(B->B)->B->B) t2`; `k:A ring`;
                   `subfield_generated (c:B ring) e`; `eC:B->bool`]
      IN_GALOIS_GROUP_INTERMEDIATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_EQ] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
                 SET_RULE `(eC:B->bool) SUBSET e ==> e INTER eC = eC`] THEN
    DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
        check (fun th -> try concl th =
          `group_homomorphism (G',G) (rho:(B->B)->B->B)` with Failure _ -> false)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      EXPAND_TAC "rho" THEN REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`kC:B ring`; `c:B ring`; `I:B->B`; `e:B->bool`; `e':B->bool`;
                 `s:B->B`; `y:B`; `t2:B->B`] LOCAL_ARTIN_MAP_TOWER_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(\z:B. if z IN e then t2 z else z) = (rho:(B->B)->B->B) t2`
  SUBST1_TAC THENL [EXPAND_TAC "rho" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(rho:(B->B)->B->B) t2 = s` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `(x:A) IN group_carrier(unit_group k) /\
                algebra_norm (k:A ring,kC:B ring) j y IN group_carrier(unit_group k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `kC:B ring`; `j:A->B`] NORM_GROUP_SUBGROUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; norm_group; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. ring_unit (subfield_generated (c:B ring) e) z /\
        algebra_norm (k:A ring,subfield_generated c e) j z =
        group_mul (unit_group k) x
         (group_inv (unit_group k) (algebra_norm (k,kC) j y))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_mul (unit_group k) x
       (group_inv (unit_group k) (algebra_norm (k:A ring,kC:B ring) j y)) IN
      group_kernel (unit_group k,abelianization G)
        (local_artin_map (k:A ring,c:B ring) j e)`
    MP_TAC THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[norm_group; IN_ELIM_THM] THEN MESON_TAC[]] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_epimorphism] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "group_epimorphism" &&
                       can (find_term (fun t -> try fst(dest_const t) =
                         "local_artin_map" with Failure _ -> false)) (concl th) &&
                       can (find_term (fun t -> t = `G:(B->B)group`)) (concl th)
                       with Failure _ -> false)) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                   MATCH_MP GROUP_HOMOMORPHISM_INV th; GROUP_INV]) THEN
    MATCH_MP_TAC GROUP_MUL_RINV THEN
    REWRITE_TAC[ABELIANIZATION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`; `e:B->bool`;
                 `z:B`] LOCAL_ARTIN_MAP_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t3:B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `algebra_norm (k:A ring,subfield_generated (c:B ring) e) j z IN
    group_carrier(unit_group k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `x = group_mul (unit_group k)
          (algebra_norm (k:A ring,subfield_generated (c:B ring) e) j z)
          (algebra_norm (k,kC) j y)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    try lhs(concl th) =
        `algebra_norm (k:A ring,subfield_generated (c:B ring) e) j z`
    with Failure _ -> false))) THEN
  (SUBGOAL_THEN
   `(t3:B->B) IN group_carrier G' /\ (rho:(B->B)->B->B) t3 = group_id G`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try concl th = `(t3:B->B) IN group_carrier (galois_group
            (subfield_generated (c:B ring) e,subfield_generated c e') I)`
      with Failure _ -> false)) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_kernel" &&
          rhs(concl th) = `group_carrier (galois_group
            (subfield_generated (c:B ring) e,subfield_generated c e') I)`
      with Failure _ -> false)) THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group k,abelianization G')
      (local_artin_map (k:A ring,c:B ring) j e')`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `e':B->bool`]
      LOCAL_ARTIN_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[group_epimorphism];
    ALL_TAC] THEN
  MP_TAC(ISPEC `G:(B->B)group` GROUP_EPIMORPHISM_ABELIANIZATION) THEN
  MP_TAC(ISPEC `G':(B->B)group` GROUP_EPIMORPHISM_ABELIANIZATION) THEN
  REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `right_coset G' (derived_subgroup G') (s':B->B) =
    right_coset G' (derived_subgroup G') (group_mul G' t3 t2)`
  MP_TAC THENL
   [TRANS_TAC EQ_TRANS `local_artin_map (k:A ring,c:B ring) j e' x` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) o
      check (fun th -> try lhs(concl th) = `x:A` with Failure _ -> false)) THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]) o
      check (fun th -> try concl th =
        `group_homomorphism (unit_group k,abelianization G')
           (local_artin_map (k:A ring,c:B ring) j e')`
        with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]) o
      check (fun th -> try concl th =
        `group_homomorphism (G',abelianization G')
           (right_coset G' (derived_subgroup (G':(B->B)group)))`
        with Failure _ -> false));
    ALL_TAC]) THEN
  (SUBGOAL_THEN `group_mul G' (t3:B->B) t2 IN group_carrier G' /\
                (rho:(B->B)->B->B) s' IN group_carrier G /\
                (s:B->B) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> try concl th =
        `group_homomorphism (G',G) (rho:(B->B)->B->B)` with Failure _ -> false)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G':(B->B)group`; `derived_subgroup (G':(B->B)group)`; `s':B->B`;
                 `group_mul G' (t3:B->B) t2`] RIGHT_COSET_EQ) THEN
  ASM_REWRITE_TAC[SUBGROUP_DERIVED_SUBGROUP] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`G':(B->B)group`; `G:(B->B)group`; `rho:(B->B)->B->B`]
    DERIVED_SUBGROUP_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `group_div G' (s':B->B) (group_mul G' t3 t2)`) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th;
                                      MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                                      GROUP_MUL]) o
    check (fun th -> try concl th =
      `group_homomorphism (G',G) (rho:(B->B)->B->B)` with Failure _ -> false)) THEN
  ASM_SIMP_TAC[GROUP_MUL_LID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `derived_subgroup (G:(B->B)group)`; `s:B->B`;
                 `(rho:(B->B)->B->B) s'`] RIGHT_COSET_EQ) THEN
  ASM_REWRITE_TAC[SUBGROUP_DERIVED_SUBGROUP] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `group_div G s ((rho:(B->B)->B->B) s') =
                group_inv G (group_div G (rho s') s)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_div; GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV];
    ASM_SMT_TAC[IN_SUBGROUP_INV; SUBGROUP_DERIVED_SUBGROUP]]));;
