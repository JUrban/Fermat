(* ========================================================================= *)
(* Descent of Hecke characters along a cyclic extension.                     *)
(*                                                                           *)
(* Setting: number fields k and l, a Galois extension h:k->l whose Galois    *)
(* group is cyclic with generator s, and a Hecke character chil of l that is *)
(* invariant under s. D1 (IDELIC_NORM_KERNEL_CYCLIC): an idele z of l whose  *)
(* idelic norm is principal is s(y)/y times a principal idele, since H^1 of  *)
(* the idele classes vanishes (the generic step is                           *)
(* GROUP_MODULE_NORM_KERNEL_CYCLIC); so chil z = 1 (D1',                     *)
(* HECKE_CHARACTER_NORM_KERNEL_CYCLIC). D2                                   *)
(* (HECKE_CHARACTER_NORM_SUBGROUP_FACTOR): chil = chi0 o N for a character   *)
(* chi0 of H = k^x N(I_l) that is 1 on k^x. D3                               *)
(* (IDELIC_NORM_OPEN_NEIGHBOURHOOD): the idelic norm is open at 1, from the  *)
(* local norms of higher units (ADIC_COMPLETION_NORM_HIGHER_UNITS, and       *)
(* ADIC_COMPLETION_UNRAMIFIED_NORM_UNITS at the unramified primes), the      *)
(* finite box (FINITE_IDELIC_NORM_HIGHER_UNITS_BOX), d-th roots at the       *)
(* infinite places (INFINITE_IDELIC_NORM_OPEN_NEIGHBOURHOOD) and open boxes  *)
(* (IDELE_TOPOLOGY_BOX_OPEN). D4 (HECKE_CHARACTER_DESCENT_CYCLIC): chi0      *)
(* extends from H to all ideles of k                                         *)
(* (GROUP_HOMOMORPHISM_COMPLEX_EXTEND_CYCLIC_QUOTIENT: the quotient by H is  *)
(* cyclic), and the extension is continuous by the pullback along the norm   *)
(* (CONTINUOUS_MAP_CHARACTER_OPEN_PULLBACK, with                             *)
(* TOPOLOGICAL_GROUP_COMPLEX_UNITS).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 23 theorems of this file are kept.  *)

needs "FLT/heckechar.ml";;
needs "FLT/ideleclass_fundamental.ml";;
needs "FLT/first_inequality.ml";;
needs "FLT/idelic_reciprocity.ml";;
needs "FLT/sidele_cohomology.ml";;
needs "FLT/adele_galois.ml";;

(* ------------------------------------------------------------------------- *)
(* Section 1. The norm kernel of a cyclic extension (D1, D1').               *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_NORM_KERNEL_CYCLIC = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s P z.
     group_module r G M act /\ group_submodule r G M act P /\
     FINITE(group_carrier G) /\ s IN group_carrier G /\
     subgroup_generated G {s} = G /\
     trivial_group(FST(group_cohomology G (quotient_module M P)
                        (group_quotient_module_action M P act) 1)) /\
     z IN group_carrier(FST M) /\ group_module_norm G M act z IN P
     ==> ?y w. y IN group_carrier(FST M) /\ w IN P /\
               z = group_mul (FST M)
                    (group_mul (FST M) (act s y) (group_inv (FST M) y)) w`,
  let fq = prove
   (`!(N:B group#(A->B->B)) (P:B->bool).
          FST(quotient_module N P) = quotient_group (FST N) P`,
    REWRITE_TAC[FORALL_PAIR_THM; FST; quotient_module]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `P:B->bool`] GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
   [CONJUNCT1 th; CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
  SUBGOAL_THEN `P subgroup_of FST(M:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`] MODULE_IMP_ABELIAN_GROUP) THEN
    REWRITE_TAC[PAIR] THEN ASM_SMT_TAC[group_module];
    ALL_TAC] THEN
  SUBGOAL_THEN `P normal_subgroup_of FST(M:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (FST(quotient_module M P),FST(quotient_module M P))
      (group_module_norm G (quotient_module (M:B group#(A->B->B)) P)
        (group_quotient_module_action M P (act:K->B->B))) SUBSET
    group_image (FST(quotient_module M P),FST(quotient_module M P))
      (\x. group_mul (FST(quotient_module M P))
             (group_quotient_module_action M P act s x)
             (group_inv (FST(quotient_module M P)) x))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `quotient_module (M:B group#(A->B->B)) P`;
                   `group_quotient_module_action (M:B group#(A->B->B)) P
                    (act:K->B->B)`; `s:K`]
       GROUP_AUGMENTATION_SPAN_CYCLIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `quotient_module (M:B group#(A->B->B)) P`;
                   `group_quotient_module_action (M:B group#(A->B->B)) P
                    (act:K->B->B)`]
       TRIVIAL_GROUP_TATE_COHOMOLOGY_MINUS1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `quotient_module (M:B group#(A->B->B)) P`;
                   `group_quotient_module_action (M:B group#(A->B->B)) P
                    (act:K->B->B)`; `s:K`]
       GROUP_COHOMOLOGY_1_TATE_CYCLIC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CHOOSE_THEN(MP_TAC o CONJUNCT1)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (prove
     (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
          module_isomorphism r (M,N) f ==> FST M isomorphic_group FST N`,
      REWRITE_TAC[FORALL_PAIR_THM; FST; module_isomorphism;
                  isomorphic_group] THEN
      MESON_TAC[]))) THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_TRIVIALITY) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; group_kernel; group_image; IN_ELIM_THM; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `right_coset (FST(M:B group#(A->B->B))) P z`) THEN
  SUBGOAL_THEN `group_module_norm G (M:B group#(A->B->B)) (act:K->B->B) z IN
                group_carrier(FST M)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                     `act:K->B->B`; `P:B->bool`]
        GROUP_MODULE_QUOTIENT_MODULE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                     `quotient_module (M:B group#(A->B->B)) P`;
                     `act:K->B->B`;
                     `group_quotient_module_action (M:B group#(A->B->B)) P
                    (act:K->B->B)`;
                     `right_coset (FST(M:B group#(A->B->B))) P`]
        GROUP_MODULE_HOMOMORPHISM_NORM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:B`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[fq] THEN ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `P:B->bool`] GROUP_MODULE_QUOTIENT_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    UNDISCH_TAC `(c:B->bool) IN
                 group_carrier(FST(quotient_module (M:B group#(A->B->B)) P))`
    THEN REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `(act:K->B->B) s y IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_MODULE_ACTION]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `right_coset (FST(M:B group#(A->B->B))) P z`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `P:B->bool`; `s:K`; `y:B`]
    GROUP_QUOTIENT_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[fq] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_INV; QUOTIENT_GROUP_MUL; GROUP_INV] THEN
  SUBGOAL_THEN
   `group_mul (FST M) ((act:K->B->B) s y) (group_inv (FST M) y) IN
    group_carrier(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN DISCH_TAC THEN
  EXISTS_TAC `y:B` THEN
  EXISTS_TAC
   `group_mul (FST(M:B group#(A->B->B)))
     (group_inv (FST M)
       (group_mul (FST M) ((act:K->B->B) s y) (group_inv (FST M) y))) z` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `group_mul (FST(M:B group#(A->B->B)))
       (group_inv (FST M)
         (group_mul (FST M) ((act:K->B->B) s y) (group_inv (FST M) y))) z =
      group_div (FST M) z
       (group_mul (FST M) (act s y) (group_inv (FST M) y))`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[group_div] THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[abelian_group] o
      check (fun th -> concl th = `abelian_group(FST(M:B group#(A->B->B)))`))
    THEN ASM_SIMP_TAC[GROUP_INV];
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]]);;

let IDELIC_NORM_KERNEL_CYCLIC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (s:B->B) z.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\
    s IN group_carrier(galois_group(k,l) h) /\
    (!f. f IN group_carrier(galois_group(k,l) h)
         ==> ?n:int. f = group_zpow (galois_group(k,l) h) s n) /\
    z IN group_carrier(unit_group(adele_ring l)) /\
    idelic_norm (k,l) h z IN principal_ideles k
    ==> ?y w. y IN group_carrier(unit_group(adele_ring l)) /\
              w IN principal_ideles l /\
              z = group_mul (unit_group(adele_ring l))
                   (group_mul (unit_group(adele_ring l))
                     (adele_transport (l,l) s y)
                     (group_inv (unit_group(adele_ring l)) y)) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subgroup_generated (galois_group(k:A ring,l:B ring) h) {s} =
    galois_group(k,l) h` ASSUME_TAC THENL
   [REWRITE_TAC[SUBGROUP_GENERATED_SUPERSET] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIV] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `trivial_group(FST(group_cohomology (galois_group(k:A ring,l:B ring) h)
      (quotient_module
        (unit_group(adele_ring l),
         \n x. group_zpow (unit_group(adele_ring l)) x n)
        (principal_ideles l))
      (group_quotient_module_action
        (unit_group(adele_ring l),
         \n x. group_zpow (unit_group(adele_ring l)) x n)
        (principal_ideles l) (adele_transport (l,l))) 1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      IDELE_CLASS_GROUP_FUNDAMENTAL_CLASS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CHOOSE_THEN(MP_TAC o
      SPEC `group_carrier(galois_group(k:A ring,l:B ring) h)` o
      CONJUNCT2) o CONJUNCT2) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_GENERATED_GROUP_CARRIER] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_norm (galois_group(k:A ring,l:B ring) h)
     (unit_group(adele_ring l),
      \n x. group_zpow (unit_group(adele_ring l)) x n)
     (adele_transport (l,l)) z IN principal_ideles l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `z:((B->complex)->complex)#
                      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
      IDELE_GALOIS_NORM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(z:((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)) IN
        group_carrier(unit_group(adele_ring l))` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC `idelic_norm (k:A ring,l:B ring) h z IN principal_ideles k` THEN
    REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `(h:A->B) a` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_BASECHANGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k:A ring,l:B ring) h`;
    `(unit_group(adele_ring (l:B ring)),
      \n x. group_zpow (unit_group(adele_ring l)) x n)`;
    `adele_transport (l:B ring,l)`; `s:B->B`; `principal_ideles (l:B ring)`;
    `z:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
   GROUP_MODULE_NORM_KERNEL_CYCLIC) THEN
  REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let HECKE_CHARACTER_NORM_KERNEL_CYCLIC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (s:B->B)
   (chil:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex) z.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\
    s IN group_carrier(galois_group(k,l) h) /\
    (!f. f IN group_carrier(galois_group(k,l) h)
         ==> ?n:int. f = group_zpow (galois_group(k,l) h) s n) /\
    hecke_character l chil /\
    (!x. x IN group_carrier(unit_group(adele_ring l))
         ==> chil(adele_transport (l,l) s x) = chil x) /\
    z IN group_carrier(unit_group(adele_ring l)) /\
    idelic_norm (k,l) h z IN principal_ideles k
    ==> chil z = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELIC_NORM_KERNEL_CYCLIC) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  REWRITE_TAC[group_homomorphism; UNIT_GROUP_COMPLEX_RING; SUBSET;
              FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `adele_transport (l,l) (s:B->B) y IN
      group_carrier(unit_group(adele_ring l)) /\
    w IN group_carrier(unit_group(adele_ring l))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        GROUP_MODULE_IDELES) THEN
      ASM_REWRITE_TAC[group_module; module_homomorphism; group_homomorphism;
                      SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      MP_TAC(ISPEC `l:B ring` PRINCIPAL_IDELES_SUBGROUP) THEN
      ASM_REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (unit_group(adele_ring l)) y IN
      group_carrier(unit_group(adele_ring l)) /\
    group_mul (unit_group(adele_ring l)) (adele_transport (l,l) (s:B->B) y)
      (group_inv (unit_group(adele_ring l)) y) IN
      group_carrier(unit_group(adele_ring l))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RINV; COMPLEX_MUL_RID]);;


(* ------------------------------------------------------------------------- *)
(* Section 2. The factorization through H = k^x N(I_l) (D2).                 *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_NORM_SUBGROUP_FACTOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (s:B->B)
   (chil:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex).
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\
    s IN group_carrier(galois_group(k,l) h) /\
    (!f. f IN group_carrier(galois_group(k,l) h)
         ==> ?n:int. f = group_zpow (galois_group(k,l) h) s n) /\
    hecke_character l chil /\
    (!x. x IN group_carrier(unit_group(adele_ring l))
         ==> chil(adele_transport (l,l) s x) = chil x)
    ==> ?chi0. group_homomorphism
                (subgroup_generated (unit_group(adele_ring k))
                  (group_setmul (unit_group(adele_ring k))
                    (principal_ideles k)
                    (IMAGE (idelic_norm (k,l) h)
                           (group_carrier(unit_group(adele_ring l))))),
                 unit_group complex_ring) chi0 /\
               (!x. x IN principal_ideles k ==> chi0 x = Cx(&1)) /\
               (!z. z IN group_carrier(unit_group(adele_ring l))
                    ==> chi0(idelic_norm (k,l) h z) = chil z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  MP_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] (ASSUME
   `group_homomorphism (unit_group(adele_ring l),unit_group complex_ring)
     (chil:((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)`)) THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `adele_ring(k:A ring)` ABELIAN_UNIT_GROUP) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(unit_group(adele_ring l))
        ==> idelic_norm (k:A ring,l:B ring) h z IN
            group_carrier(unit_group(adele_ring k))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (unit_group(adele_ring l),unit_group(adele_ring k))
                         (idelic_norm (k:A ring,l:B ring) h)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN principal_ideles k
        ==> x IN group_carrier(unit_group(adele_ring(k:A ring)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id(unit_group(adele_ring(k:A ring))) IN principal_ideles k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x z1 z2.
      x IN group_carrier(unit_group(adele_ring k)) /\
      z1 IN group_carrier(unit_group(adele_ring l)) /\
      z2 IN group_carrier(unit_group(adele_ring l)) /\
      group_div (unit_group(adele_ring k)) x
        (idelic_norm (k:A ring,l:B ring) h z1) IN principal_ideles k /\
      group_div (unit_group(adele_ring k)) x
        (idelic_norm (k,l) h z2) IN principal_ideles k
      ==> (chil:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)
            z1 = chil z2`
  (LABEL_TAC "wd") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
      `chil:((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`;
      `group_div (unit_group(adele_ring l))
        (z2:((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool)) z1`]
      HECKE_CHARACTER_NORM_KERNEL_CYCLIC) THEN
    ASM_SIMP_TAC[GROUP_DIV] THEN ANTS_TAC THENL
     [MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_DIV (ASSUME
       `group_homomorphism (unit_group(adele_ring l),unit_group(adele_ring k))
                           (idelic_norm (k:A ring,l:B ring) h)`)) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      SUBGOAL_THEN
       `group_div (unit_group(adele_ring k))
         (group_div (unit_group(adele_ring k)) x
           (idelic_norm (k:A ring,l:B ring) h z1))
         (group_div (unit_group(adele_ring k)) x (idelic_norm (k,l) h z2))
        IN principal_ideles k`
      MP_TAC THENL [ASM_SMT_TAC[IN_SUBGROUP_DIV]; ALL_TAC] THEN
      MP_TAC(ISPECL [`unit_group(adele_ring(k:A ring))`;
        `x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `idelic_norm (k:A ring,l:B ring) h z1`;
        `x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `idelic_norm (k:A ring,l:B ring) h z2`] ABELIAN_GROUP_DIV_DIV) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
      ASM_SIMP_TAC[GROUP_DIV_REFL; GROUP_MUL_LID; GROUP_DIV];
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_DIV (ASSUME
       `group_homomorphism (unit_group(adele_ring l),unit_group complex_ring)
         (chil:((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)`)) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 UNIT_GROUP_COMPLEX_RING))] THEN
      ASM_SIMP_TAC[GROUP_DIV_EQ_ID] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `chi0 = \x:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
     (chil:((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)
     (@z. z IN group_carrier(unit_group(adele_ring l)) /\
          group_div (unit_group(adele_ring k)) x
           (idelic_norm (k:A ring,l:B ring) h z) IN principal_ideles k)` THEN
  SUBGOAL_THEN
   `!a z. a IN principal_ideles k /\
          z IN group_carrier(unit_group(adele_ring l))
          ==> (chi0:((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
               (group_mul (unit_group(adele_ring k)) a
                 (idelic_norm (k:A ring,l:B ring) h z)) =
              (chil:((B->complex)->complex)#
                    ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)
               z`
  (LABEL_TAC "key2") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "chi0" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_div (unit_group(adele_ring k))
       (group_mul (unit_group(adele_ring k)) a
         (idelic_norm (k:A ring,l:B ring) h z))
       (idelic_norm (k,l) h z) = a`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_div] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[SELECT_AX]
     `!P (f:((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex) z.
        P z /\ (!z1 z2. P z1 /\ P z2 ==> f z1 = f z2) ==> f((@) P) = f z`) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN REMOVE_THEN "wd" MATCH_MP_TAC THEN
    EXISTS_TAC
     `group_mul (unit_group(adele_ring k)) a
       (idelic_norm (k:A ring,l:B ring) h z)` THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  EXISTS_TAC
   `chi0:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN
  SUBGOAL_THEN
   `group_setmul (unit_group(adele_ring k)) (principal_ideles k)
     (IMAGE (idelic_norm (k:A ring,l:B ring) h)
            (group_carrier(unit_group(adele_ring l))))
    subgroup_of unit_group(adele_ring k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_SETMUL_NORMAL_SUBGROUP_LEFT THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(adele_ring(l:B ring))` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    SUBGOAL_THEN
     `!x. x IN group_setmul (unit_group(adele_ring k)) (principal_ideles k)
                (IMAGE (idelic_norm (k:A ring,l:B ring) h)
                       (group_carrier(unit_group(adele_ring l)))) <=>
          ?a z. a IN principal_ideles k /\
                z IN group_carrier(unit_group(adele_ring l)) /\
                x = group_mul (unit_group(adele_ring k)) a
                     (idelic_norm (k,l) h z)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[group_setmul; IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN
      DISCH_THEN(X_CHOOSE_THEN `a:((A->complex)->complex)#
                                 ((A->bool)->(num->A->bool)#
                                  (num->A->bool)->bool)`
        (X_CHOOSE_THEN `z:((B->complex)->complex)#
                           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
          STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC
       [`x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `y:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `a1:((A->complex)->complex)#
                          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
         (X_CHOOSE_THEN `z1:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
           STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `a2:((A->complex)->complex)#
                          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
         (X_CHOOSE_THEN `z2:((B->complex)->complex)#
                            ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`
           STRIP_ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `group_mul (unit_group(adele_ring k))
         (group_mul (unit_group(adele_ring k)) a1
           (idelic_norm (k:A ring,l:B ring) h z1))
         (group_mul (unit_group(adele_ring k)) a2 (idelic_norm (k,l) h z2)) =
        group_mul (unit_group(adele_ring k))
         (group_mul (unit_group(adele_ring k)) a1 a2)
         (idelic_norm (k,l) h (group_mul (unit_group(adele_ring l)) z1 z2))`
      SUBST1_TAC THENL
       [MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
         `group_homomorphism
           (unit_group(adele_ring l),unit_group(adele_ring k))
           (idelic_norm (k:A ring,l:B ring) h)`)) THEN
        DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
        MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_MUL; GROUP_MUL]];
    X_GEN_TAC `x:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `x = group_mul (unit_group(adele_ring k)) x
           (idelic_norm (k:A ring,l:B ring) h
             (group_id(unit_group(adele_ring l))))`
    SUBST1_TAC THENL
     [MP_TAC(ASSUME
       `group_homomorphism (unit_group(adele_ring l),unit_group(adele_ring k))
                           (idelic_norm (k:A ring,l:B ring) h)`) THEN
      REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ID; UNIT_GROUP_COMPLEX_RING];
    X_GEN_TAC `z:((B->complex)->complex)#
                 ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `idelic_norm (k:A ring,l:B ring) h z =
      group_mul (unit_group(adele_ring k))
        (group_id(unit_group(adele_ring k))) (idelic_norm (k,l) h z)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_LID]; ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Section 3. Local norms of higher units (D3L, D3U).                        *)
(* ------------------------------------------------------------------------- *)

let PRINCIPAL_UNITS_IN_CARRIER = prove
 (`!r (m:A->bool) j u. u IN principal_units r m j ==> u IN ring_carrier r`,
  REWRITE_TAC[principal_units; IN_ELIM_THM] THEN
  MESON_TAC[RING_UNIT_IN_CARRIER]);;

let RING_HOMOMORPHISM_PRINCIPAL_UNITS = prove
 (`!r s (f:A->B) m n j u.
     ring_homomorphism(r,s) f /\ ring_ideal r m /\ ring_ideal s n /\
     IMAGE f m SUBSET n /\ u IN principal_units r m j
     ==> f u IN principal_units s n j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRINCIPAL_UNITS_IN_CARRIER) THEN
  UNDISCH_TAC `(u:A) IN principal_units r m j` THEN
  REWRITE_TAC[principal_units; IN_ELIM_THM] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  SUBGOAL_THEN
   `ring_sub s ((f:A->B) u) (ring_1 s) = f(ring_sub r u (ring_1 r))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`; `m:A->bool`;
                 `n:B->bool`; `j:num`] IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

let ADIC_COMPLETION_RING_HOM_IDEAL_GENERATED_SUBSET = prove
 (`!r s (f:A->B) P Q.
     ring_homomorphism(r,s) f /\ ring_ideal r P /\ ring_ideal s Q /\
     IMAGE f P SUBSET Q
     ==> IMAGE (adic_completion_ring_hom s Q f)
          (ideal_generated (adic_completion_ring r P)
            (IMAGE (adic_completion_ring_map r P) P)) SUBSET
         ideal_generated (adic_completion_ring s Q)
          (IMAGE (adic_completion_ring_map s Q) Q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`; `P:A->bool`; `Q:B->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`;
                 `adic_completion_ring (s:B ring) Q`;
                 `adic_completion_ring_hom s Q (f:A->B)`;
                 `IMAGE (adic_completion_ring_map r P) (P:A->bool)`]
          IDEAL_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN
    DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP] THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    MATCH_MP_TAC(SET_RULE
     `!s t u:C->bool. t SUBSET u ==> s SUBSET t ==> s SUBSET u`)] THEN
  MATCH_MP_TAC IDEAL_GENERATED_MONO THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GSYM IMAGE_o; o_THM] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r /\ (f:A->B) a IN Q`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ASM SET_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `(f:A->B) a` THEN ASM_REWRITE_TAC[]);;

let ADIC_COMPLETION_NORM_HIGHER_UNITS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p Q n.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
    prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
    ==> ?c. !x. x IN higher_units_at (ring_of_integers k) p c
                ==> ?y. y IN higher_units_at (ring_of_integers l) Q n /\
                        algebra_norm
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) p),
                          fraction_ring
                           (adic_completion_ring (ring_of_integers l) Q))
                         (adic_completion_field_hom
                           (ring_of_integers k,ring_of_integers l) h p Q)
                         y = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `Q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_domain(ring_of_integers(k:A ring)) /\
    dedekind_domain(ring_of_integers(l:B ring)) /\
    ~(p = {ring_0(ring_of_integers k)}) /\
    ~(Q = {ring_0(ring_of_integers l)})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `Q:B->bool`; `p:A->bool`;
                 `fraction_ring(adic_completion_ring
                    (ring_of_integers k:A ring) p)`;
                 `fraction_ring(adic_completion_ring
                    (ring_of_integers l:B ring) Q)`;
                 `adic_completion_field_hom
                   (ring_of_integers k:A ring,ring_of_integers l:B ring)
                   h p Q`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[adic_completion_field_hom]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[field_of_fractions]) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `p:A->bool`; `Q:B->bool`]
    ADIC_COMPLETION_RING_HOM_IDEAL_GENERATED_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; PRIME_IMP_RING_IDEAL];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `p:A->bool`; `Q:B->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; PRIME_IMP_RING_IDEAL];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `1 <= extension_degree
          (fraction_ring(adic_completion_ring (ring_of_integers k) p),
           fraction_ring(adic_completion_ring (ring_of_integers l) Q))
          (adic_completion_field_hom
            (ring_of_integers k,ring_of_integers l) (h:A->B) p Q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_RELATIVE_LOCAL_DEGREE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM adic_completion_field_hom] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`; MULT_EQ_0] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (fraction_ring(adic_completion_ring (ring_of_integers k) p),
      fraction_ring(adic_completion_ring (ring_of_integers l) Q))
     (adic_completion_field_hom
       (ring_of_integers k,ring_of_integers l) (h:A->B) p Q)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:A->bool`;
    `extension_degree
      (fraction_ring(adic_completion_ring (ring_of_integers k) p),
       fraction_ring(adic_completion_ring (ring_of_integers l) Q))
      (adic_completion_field_hom
        (ring_of_integers k,ring_of_integers l) (h:A->B) p Q)`]
    NUMBER_FIELD_ADIC_COMPLETION_IDEAL_OF_NUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `e0:num` o MATCH_MP (MESON[]
   `!a r (m:C->bool) e. a = ideal_pow r m e ==> ?e0. a = ideal_pow r m e0`))
  THEN
  ABBREV_TAC
   `d = extension_degree
          (fraction_ring(adic_completion_ring (ring_of_integers k) p),
           fraction_ring(adic_completion_ring (ring_of_integers l) Q))
          (adic_completion_field_hom
            (ring_of_integers k,ring_of_integers l) (h:A->B) p Q)` THEN
  EXISTS_TAC `((n:num) + e0 + 1) + e0` THEN
  X_GEN_TAC `x:(num->A->bool)#(num->A->bool)->bool` THEN
  REWRITE_TAC[higher_units_at; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->A->bool`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers k:A ring) p`;
    `ideal_generated (adic_completion_ring (ring_of_integers k:A ring) p)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p)`;
    `d:num`; `e0:num`; `(n:num) + e0 + 1`; `w:num->A->bool`]
   PRINCIPAL_UNITS_POW_SURJECTIVE) THEN
  ASM_REWRITE_TAC[ARITH_RULE `(e0:num) < n + e0 + 1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->A->bool`
   (CONJUNCTS_THEN2
     (fun th -> ASSUME_TAC th THEN
                ASSUME_TAC(MATCH_MP PRINCIPAL_UNITS_IN_CARRIER th))
     (SUBST_ALL_TAC o SYM))) THEN
  EXISTS_TAC
   `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
     (h:A->B) p Q
     (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a}
       (u:num->A->bool))` THEN
  CONJ_TAC THENL
   [EXISTS_TAC `adic_completion_ring_hom (ring_of_integers l) Q (h:A->B)
                  (u:num->A->bool)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers l:B ring) Q`;
      `ideal_generated (adic_completion_ring (ring_of_integers l:B ring) Q)
        (IMAGE (adic_completion_ring_map (ring_of_integers l) Q) Q)`;
      `n:num`; `(n:num) + e0 + 1`] PRINCIPAL_UNITS_ANTIMONO) THEN
    REWRITE_TAC[ARITH_RULE `(n:num) <= n + e0 + 1`] THEN
    SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_GENERATED] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_PRINCIPAL_UNITS THEN
    MAP_EVERY EXISTS_TAC
     [`adic_completion_ring (ring_of_integers k:A ring) p`;
      `ideal_generated (adic_completion_ring (ring_of_integers k:A ring) p)
        (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p)`] THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p Q`;
    `fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p)`;
    `fraction_ring(adic_completion_ring (ring_of_integers l:B ring) Q)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers k:A ring) p)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a}
       (u:num->A->bool)`]
   ALGEBRA_TRACE_NORM_BASE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `adic_completion_ring (ring_of_integers k:A ring) p` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers k:A ring) p`;
    `fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers k:A ring) p)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a}`]
   RING_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let HIGHER_UNITS_AT_0 = prove
 (`!(r:A ring) P.
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
     ==> higher_units_at r P 0 =
         {y | ring_unit
               (subring_generated (fraction_ring(adic_completion_ring r P))
                 (IMAGE (ring_fractionate (adic_completion_ring r P)
                          {a | ring_regular (adic_completion_ring r P) a})
                        (ring_carrier(adic_completion_ring r P))))
               y}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_UNITS_IMAGE o
    CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[higher_units_at; PRINCIPAL_UNITS_0; UNIT_GROUP]);;

let ADIC_COMPLETION_UNRAMIFIED_NORM_UNITS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p Q x.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\
    prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
    prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
    group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I} /\
    x IN higher_units_at (ring_of_integers k) p 0
    ==> ?y. y IN higher_units_at (ring_of_integers l) Q 0 /\
            algebra_norm
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) Q))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p Q)
             y = x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Q = {ring_0(l:B ring)})` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `p:A->bool`] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dedekind_domain(ring_of_integers(k:A ring)) /\
    dedekind_domain(ring_of_integers(l:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `p:A->bool`]
    HIGHER_UNITS_AT_0) THEN
  MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `Q:B->bool`]
    HIGHER_UNITS_AT_0) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC NUMBER_FIELD_COMPLETION_UNRAMIFIED_NORM THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Section 4. The finite box and the infinite part (D3b, D3a).               *)
(* ------------------------------------------------------------------------- *)

let FINITE_IDELIC_NORM_HIGHER_UNITS_BOX = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (n:(B->bool)->num).
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\
    FINITE {Q | prime_ideal (ring_of_integers l) Q /\
                ~(Q = {ring_0 l}) /\ ~(n Q = 0)}
    ==> ?c:(A->bool)->num.
          FINITE {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\ ~(c P = 0)} /\
          !a. ring_unit (finite_adele_ring (ring_of_integers k)) a /\
              (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                   ==> a P IN higher_units_at (ring_of_integers k) P (c P))
              ==> ?b. ring_unit (finite_adele_ring (ring_of_integers l)) b /\
                      (!Q. prime_ideal (ring_of_integers l) Q /\
                           ~(Q = {ring_0 l})
                           ==> b Q IN
                               higher_units_at (ring_of_integers l) Q
                                (n Q)) /\
                      finite_idelic_norm (k,l) h b = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?Q0:(A->bool)->(B->bool).
      !p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> prime_ideal (ring_of_integers l) (Q0 p) /\
              IMAGE (h:A->B) p SUBSET Q0 p`
  (X_CHOOSE_THEN `Q0:(A->bool)->(B->bool)` (LABEL_TAC "q0")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?cl:(A->bool)->num.
      !p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> !x. x IN higher_units_at (ring_of_integers k) p (cl p)
                  ==> ?y. y IN higher_units_at (ring_of_integers l)
                                ((Q0:(A->bool)->(B->bool)) p) (n(Q0 p)) /\
                          algebra_norm
                           (fraction_ring
                             (adic_completion_ring (ring_of_integers k) p),
                            fraction_ring
                             (adic_completion_ring (ring_of_integers l)
                               (Q0 p)))
                           (adic_completion_field_hom
                             (ring_of_integers k,ring_of_integers l) (h:A->B)
                             p (Q0 p))
                           y = x`
  (X_CHOOSE_THEN `cl:(A->bool)->num` (LABEL_TAC "cl")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    USE_THEN "q0" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `(Q0:(A->bool)->(B->bool)) p`;
                   `(n:(B->bool)->num) ((Q0:(A->bool)->(B->bool)) p)`]
      ADIC_COMPLETION_NORM_HIGHER_UNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] FINITE_RAMIFIED) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ~((Q0:(A->bool)->(B->bool)) p = {ring_0 l}) /\
            {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN Q0 p} =
            p`
  (LABEL_TAC "q0c") THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIMES_ABOVE) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o SPEC `(Q0:(A->bool)->(B->bool)) p` o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `\p:A->bool. if unramified (ring_of_integers k,ring_of_integers l)
                     (h:A->B) p /\
                   (n:(B->bool)->num) ((Q0:(A->bool)->(B->bool)) p) = 0
                then 0 else (cl:(A->bool)->num) p` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
           ~(unramified (ring_of_integers k,ring_of_integers l) (h:A->B) p)}
      UNION
      IMAGE (\Q. {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q})
       {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
            ~((n:(B->bool)->num) Q = 0)}` THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
    GEN_REWRITE_TAC I [SUBSET] THEN X_GEN_TAC `p:A->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNION; IN_IMAGE] THEN
    ASM_CASES_TAC
     `unramified (ring_of_integers k,ring_of_integers l) (h:A->B) p` THEN
    ASM_CASES_TAC `(n:(B->bool)->num) ((Q0:(A->bool)->(B->bool)) p) = 0` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `(Q0:(A->bool)->(B->bool)) p` THEN
    USE_THEN "q0" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "q0c" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ah")) THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ?y. y IN higher_units_at (ring_of_integers l)
                      ((Q0:(A->bool)->(B->bool)) p) (n(Q0 p)) /\
                algebra_norm
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                  fraction_ring(adic_completion_ring (ring_of_integers l)
                                 (Q0 p)))
                 (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) (h:A->B) p (Q0 p))
                 y = a p`
  MP_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    USE_THEN "q0" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "ah" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC
     `unramified (ring_of_integers k,ring_of_integers l) (h:A->B) p` THEN
    ASM_CASES_TAC `(n:(B->bool)->num) ((Q0:(A->bool)->(B->bool)) p) = 0` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `group_carrier(inertia_group(k,l) (h:A->B) (ring_of_integers l)
          ((Q0:(A->bool)->(B->bool)) p)) = {I}`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                       `(Q0:(A->bool)->(B->bool)) p`]
          NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        UNDISCH_TAC
         `unramified (ring_of_integers k,ring_of_integers l) (h:A->B) p` THEN
        REWRITE_TAC[unramified] THEN
        DISCH_THEN(MP_TAC o SPEC `(Q0:(A->bool)->(B->bool)) p`) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC ADIC_COMPLETION_UNRAMIFIED_NORM_UNITS THEN ASM_REWRITE_TAC[];
      USE_THEN "cl" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "cl" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "cl" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN
      `y:(A->bool)->(num->B->bool)#(num->B->bool)->bool` (LABEL_TAC "y") o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])]
  THEN
  ABBREV_TAC
   `cn = \Q:B->bool.
          {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN Q}` THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> prime_ideal (ring_of_integers k) ((cn:(B->bool)->(A->bool)) Q) /\
            ~(cn Q = {ring_0 k}) /\ IMAGE (h:A->B) (cn Q) SUBSET Q`
  (LABEL_TAC "cn") THENL
   [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN EXPAND_TAC "cn" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\
                     ~(Q = {ring_0(ring_of_integers l)})}
     (\Q. if Q = (Q0:(A->bool)->(B->bool)) ((cn:(B->bool)->(A->bool)) Q)
          then (y:(A->bool)->(num->B->bool)#(num->B->bool)->bool) (cn Q)
          else ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers l) Q)))` THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\
                             ~(Q = {ring_0(ring_of_integers l)})}
             (\Q. if Q = (Q0:(A->bool)->(B->bool))
                           ((cn:(B->bool)->(A->bool)) Q)
                  then (y:(A->bool)->(num->B->bool)#(num->B->bool)->bool)
                         (cn Q)
                  else ring_1(fraction_ring
                               (adic_completion_ring (ring_of_integers l) Q)))
             Q IN higher_units_at (ring_of_integers l) Q ((n:(B->bool)->num) Q)`
  (LABEL_TAC "bq") THENL
   [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
      USE_THEN "cn" (MP_TAC o SPEC `Q:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "y" (MP_TAC o SPEC `(cn:(B->bool)->(A->bool)) Q`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`;
                     `(n:(B->bool)->num) Q`] HIGHER_UNITS_AT_SUBGROUP) THEN
      SIMP_TAC[subgroup_of; UNIT_GROUP]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_CARTESIAN_PRODUCT;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `Q:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(Q = {ring_0(l:B ring)})` ASSUME_TAC THENL
       [UNDISCH_TAC `~(Q = {ring_0(ring_of_integers l:B ring)})` THEN
        REWRITE_TAC[RING_OF_INTEGERS];
        ALL_TAC] THEN
      USE_THEN "bq" (MP_TAC o SPEC `Q:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`;
                     `(n:(B->bool)->num) Q`] HIGHER_UNITS_AT_SUBGROUP) THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN SMT_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:(B->bool)->bool` THEN
      REWRITE_TAC[FINITE_EMPTY] THEN GEN_REWRITE_TAC I [SUBSET] THEN
      X_GEN_TAC `Q:B->bool` THEN REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      SUBGOAL_THEN `~(Q = {ring_0(l:B ring)})` ASSUME_TAC THENL
       [UNDISCH_TAC `~(Q = {ring_0(ring_of_integers l:B ring)})` THEN
        REWRITE_TAC[RING_OF_INTEGERS];
        ALL_TAC] THEN
      USE_THEN "bq" (MP_TAC o SPEC `Q:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`; `0:num`;
                     `(n:(B->bool)->num) Q`] HIGHER_UNITS_AT_ANTIMONO) THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`]
        HIGHER_UNITS_AT_0) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; LE_0] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN(K ALL_TAC) THEN
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "bq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "bq" ACCEPT_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `p:A->bool` THEN
  REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC
     `ring_unit (finite_adele_ring (ring_of_integers k))
       (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                EXTENSIONAL; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN `~(p = {ring_0 k:A})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIMES_ABOVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "q0" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "y" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_product
     (fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p))
     {P | prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P}
     (\P. if P = (Q0:(A->bool)->(B->bool)) p
          then algebra_norm
                (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                 fraction_ring(adic_completion_ring (ring_of_integers l)
                                 (Q0 p)))
                (adic_completion_field_hom
                  (ring_of_integers k,ring_of_integers l) h p (Q0 p))
                ((y:(A->bool)->(num->B->bool)#(num->B->bool)->bool) p)
          else ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers k) p)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[RING_PRODUCT_DELTA] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; ALGEBRA_TRACE_NORM_IN_CARRIER]] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `P:B->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "SUBSET"))
        (lhand(snd(dest_forall(concl th)))))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))] THEN
  SUBGOAL_THEN `(cn:(B->bool)->(A->bool)) P = p` ASSUME_TAC THENL
   [EXPAND_TAC "cn" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ALGEBRA_NORM_1 THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let TOPSPACE_INFINITE_ADELE_TOPOLOGY = prove
 (`!(l:B ring). topspace(infinite_adele_topology l) =
                ring_carrier(infinite_adele_ring l)`,
  GEN_TAC THEN REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY] THEN
  MATCH_MP_TAC(SET_RULE
   `(t:((B->complex)->complex)->bool) SUBSET s ==> s INTER t = t`) THEN
  REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN;
              INFINITE_ADELE_RING] THEN
  SET_TAC[]);;

let INFINITE_IDELE_ROOT_OPEN_NEIGHBOURHOOD = prove
 (`!(l:B ring) (d:num) (v:((B->complex)->complex)->bool).
    number_field l /\ open_in (infinite_idele_topology l) v /\
    ring_1(infinite_adele_ring l) IN v
    ==> ?u. open_in (infinite_adele_topology l) u /\
            ring_1(infinite_adele_ring l) IN u /\
            !y. y IN u
                ==> y IN ring_carrier(infinite_adele_ring l) /\
                    (!G. G IN complex_embeddings l ==> &0 < Re(y G)) /\
                    RESTRICTION (complex_embeddings l)
                     (\G. cexp(clog(y G) / Cx(&d))) IN v`,
  let rt2 = prove
   (`!(d:num) z. &0 < Re z
                 ==> cnj(cexp(clog z / Cx(&d))) = cexp(clog(cnj z) / Cx(&d))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[CNJ_CEXP; CNJ_DIV; CNJ_CX] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CNJ_CLOG THEN ASM_REWRITE_TAC[]) in
  let rtc = prove
   (`!d:num. (\z. cexp(clog z / Cx(&d))) continuous_on {z | &0 < Re z}`,
    GEN_TAC THEN
    SUBGOAL_THEN
     `(\z. cexp(clog z / Cx(&(d:num)))) = cexp o (\z. clog z * inv(Cx(&d)))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; complex_div]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_RMUL THEN
    MATCH_MP_TAC CONTINUOUS_ON_CLOG THEN SIMP_TAC[IN_ELIM_THM]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:(B->complex)->complex.
      y IN ring_carrier(infinite_adele_ring l) /\
      (!G. G IN complex_embeddings l ==> &0 < Re(y G))
      ==> RESTRICTION (complex_embeddings l) (\G. cexp(clog(y G) / Cx(&d)))
          IN ring_carrier(infinite_adele_ring l)`
  (LABEL_TAC "car") THENL
   [X_GEN_TAC `y:(B->complex)->complex` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    STRIP_TAC THEN X_GEN_TAC `G:B->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; rt2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `open_in (infinite_adele_topology l)
     {y:(B->complex)->complex | y IN ring_carrier(infinite_adele_ring l) /\
                     !G. G IN complex_embeddings l ==> &0 < Re(y G)}`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{y:(B->complex)->complex | y IN ring_carrier(infinite_adele_ring l) /\
                     !G. G IN complex_embeddings l ==> &0 < Re(y G)} =
      ring_carrier(infinite_adele_ring l) INTER
      cartesian_product (complex_embeddings l) (\G. {z | &0 < Re z})`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_INTER; IN_CARTESIAN_PRODUCT;
                  INFINITE_ADELE_RING; IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[infinite_adele_topology] THEN
    MATCH_MP_TAC OPEN_IN_SUBTOPOLOGY_INTER_OPEN THEN
    REWRITE_TAC[OPEN_IN_CARTESIAN_PRODUCT_GEN; TOPSPACE_EUCLIDEAN] THEN
    DISJ2_TAC THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_COMPLEX_EMBEDDINGS] THEN
    REWRITE_TAC[GSYM OPEN_IN; GSYM real_gt; OPEN_HALFSPACE_RE_GT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map
     (subtopology (infinite_adele_topology l)
       {y:(B->complex)->complex | y IN ring_carrier(infinite_adele_ring l) /\
                     !G. G IN complex_embeddings l ==> &0 < Re(y G)},
      infinite_idele_topology l)
     (\y. RESTRICTION (complex_embeddings l) (\G. cexp(clog(y G) / Cx(&d))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[infinite_idele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER;
                TOPSPACE_INFINITE_ADELE_TOPOLOGY; IN_ELIM_THM;
                RING_UNIT_INFINITE_ADELE_RING] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      X_GEN_TAC `y:(B->complex)->complex` THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [USE_THEN "car" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        SIMP_TAC[RESTRICTION; CEXP_NZ]]] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV)
     [infinite_adele_topology] THEN
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER;
                  TOPSPACE_INFINITE_ADELE_TOPOLOGY; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN USE_THEN "car" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `G:B->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `(\x:(B->complex)->complex. cexp(clog(x G) / Cx(&d))) =
      (\z. cexp(clog z / Cx(&d))) o (\x. x G)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `subtopology euclidean {z:complex | &0 < Re z}` THEN
    REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN; rtc] THEN
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[infinite_adele_topology] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      MP_TAC(ISPECL [`\G:B->complex. (euclidean:(complex)topology)`;
                     `complex_embeddings (l:B ring)`; `G:B->complex`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP OPEN_IN_CONTINUOUS_MAP_PREIMAGE o
    C CONJ (ASSUME `open_in (infinite_idele_topology (l:B ring))
                     (v:((B->complex)->complex)->bool)`)) THEN
  DISCH_THEN(fun th -> EXISTS_TAC(rand(concl th)) THEN ASSUME_TAC th) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] OPEN_IN_TRANS_FULL)) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY; IN_INTER;
                TOPSPACE_INFINITE_ADELE_TOPOLOGY] THEN
    SUBGOAL_THEN
     `RESTRICTION (complex_embeddings l)
       (\G. cexp(clog(ring_1(infinite_adele_ring l) G) / Cx(&d))) =
      ring_1(infinite_adele_ring (l:B ring))`
    SUBST1_TAC THENL
     [REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION; CLOG_1; complex_div; COMPLEX_MUL_LZERO; CEXP_0];
      ASM_REWRITE_TAC[RING_1]] THEN
    REWRITE_TAC[INFINITE_ADELE_RING] THEN
    SIMP_TAC[RESTRICTION; RE_CX; REAL_LT_01];
    REWRITE_TAC[IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY; IN_INTER;
                TOPSPACE_INFINITE_ADELE_TOPOLOGY] THEN
    SIMP_TAC[]]);;

let INFINITE_IDELIC_NORM_OPEN_NEIGHBOURHOOD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:((B->complex)->complex)->bool).
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\
    open_in (infinite_idele_topology l) v /\
    ring_1(infinite_adele_ring l) IN v
    ==> ?w. open_in (infinite_idele_topology k) w /\
            ring_1(infinite_adele_ring k) IN w /\
            w SUBSET IMAGE (infinite_idelic_norm (k,l) h) v`,
  let rt1 = prove
   (`!(d:num) z. ~(d = 0) /\ ~(z = Cx(&0))
                 ==> cexp(clog z / Cx(&d)) pow d = z`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CEXP_N] THEN
    ASM_SIMP_TAC[COMPLEX_DIV_LMUL; CX_INJ; REAL_OF_NUM_EQ; CEXP_CLOG]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?d. ~(d = 0) /\
        !f. f IN complex_embeddings (k:A ring)
            ==> ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),f)
                HAS_SIZE d`
  (X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hs")))
  THENL
   [SUBGOAL_THEN `finite_extension(k:A ring,l:B ring) (h:A->B)` ASSUME_TAC
    THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    EXISTS_TAC `separable_degree(k:A ring,l:B ring) (h:A->B)` THEN
    SUBGOAL_THEN
     `!f. f IN complex_embeddings (k:A ring)
          ==> ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),f)
              HAS_SIZE separable_degree(k,l) h /\
              ~(ring_homomorphism_extensions (k,l,complex_ring) (h,f) = {})`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_SIZE_SEPARABLE_DEGREE;
        MATCH_MP_TAC RING_HOMOMORPHISM_EXTENSIONS_NONEMPTY] THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
                   ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `f0:A->complex`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f0:A->complex`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[HAS_SIZE_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `d:num`; `v:((B->complex)->complex)->bool`]
    INFINITE_IDELE_ROOT_OPEN_NEIGHBOURHOOD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:((B->complex)->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uy"))))
  THEN
  EXISTS_TAC
   `{x | x IN topspace(infinite_idele_topology k) /\
         infinite_adele_transport (k,l) (h:A->B) x IN u}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `infinite_adele_topology (l:B ring)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[infinite_idele_topology] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_INFINITE_ADELE_TRANSPORT THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM; TOPSPACE_INFINITE_IDELE_TOPOLOGY; RING_UNIT_1] THEN
    FIRST_ASSUM(MP_TAC o
      MATCH_MP RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; TOPSPACE_INFINITE_IDELE_TOPOLOGY;
              IN_IMAGE] THEN
  X_GEN_TAC `x:(A->complex)->complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `EXTENSIONAL (complex_embeddings (k:A ring)) (x:(A->complex)->complex) /\
    !f. f IN complex_embeddings k ==> ~(x f = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit (infinite_adele_ring (k:A ring))
                  (x:(A->complex)->complex)` THEN
    SIMP_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
             IN_ELIM_THM; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  USE_THEN "uy" (MP_TAC o SPEC
   `infinite_adele_transport (k,l) (h:A->B) x`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (complex_embeddings l)
     (\G. cexp(clog(infinite_adele_transport (k,l) (h:A->B) x G) /
               Cx(&d)))` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[infinite_idelic_norm; RESTRICTION_UNIQUE] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `f:A->complex` THEN DISCH_TAC THEN
  USE_THEN "hs" (MP_TAC o C MP
   (ASSUME `(f:A->complex) IN complex_embeddings (k:A ring)`) o
   SPEC `f:A->complex`) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `cproduct (ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),f))
             (\G. cexp(clog((x:(A->complex)->complex) f) / Cx(&d)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `G:B->complex` THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(G:B->complex) IN complex_embeddings l /\
      RESTRICTION (ring_carrier k) (G o (h:A->B)) = f`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_REWRITE_TAC[complex_embeddings; IN_ELIM_THM];
        GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `a:A` THEN
        REWRITE_TAC[RESTRICTION; o_THM] THEN COND_CASES_TAC THENL
         [ASM_SIMP_TAC[];
          UNDISCH_TAC `(f:A->complex) IN complex_embeddings k` THEN
          REWRITE_TAC[complex_embeddings; EXTENSIONAL; IN_ELIM_THM] THEN
          ASM_SMT_TAC[]]];
      ASM_REWRITE_TAC[RESTRICTION; infinite_adele_transport]];
    ASM_SIMP_TAC[CPRODUCT_CONST] THEN MATCH_MP_TAC rt1 THEN
    ASM_SIMP_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Section 5. Boxes are open; the idelic norm is open at 1 (D3c, D3).        *)
(* ------------------------------------------------------------------------- *)

let OPEN_IN_HIGHER_UNITS_AT = prove
 (`!(r:A ring) P n.
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
     ==> open_in
          (subtopology (adic_completion_field_topology r P)
            {x | ring_unit (fraction_ring(adic_completion_ring r P)) x})
          (higher_units_at r P n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    ADIC_COMPLETION_FIELD_UNITS_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
  EXISTS_TAC
   `unit_group(fraction_ring(adic_completion_ring (r:A ring) P))` THEN
  EXISTS_TAC
   `{x | ring_unit (fraction_ring(adic_completion_ring (r:A ring) P)) x}
    INTER
    {y | y IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
         (y = ring_1(fraction_ring(adic_completion_ring r P)) \/
          &((n:num) + 1) <=
          dedekind_valuation
           (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
           (ring_fractionate (adic_completion_ring r P)
             {a | ring_regular (adic_completion_ring r P) a})
           (ideal_generated (adic_completion_ring r P)
             (IMAGE (adic_completion_ring_map r P) P))
           (ring_sub (fraction_ring(adic_completion_ring r P))
             (ring_1(fraction_ring(adic_completion_ring r P))) y))}` THEN
  ASM_REWRITE_TAC[HIGHER_UNITS_AT_SUBGROUP] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_SUBTOPOLOGY_INTER_OPEN THEN
    MATCH_MP_TAC ADIC_COMPLETION_FIELD_VALUATION_BALL THEN
    ASM_REWRITE_TAC[RING_1];
    REWRITE_TAC[UNIT_GROUP; IN_INTER; IN_ELIM_THM; RING_UNIT_1; RING_1];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
  X_GEN_TAC `y:(num->A->bool)#(num->A->bool)->bool` THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `n:num`]
      HIGHER_UNITS_AT_SUBGROUP) THEN
    SIMP_TAC[subgroup_of; UNIT_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (r:A ring) P`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `ring_fractionate (adic_completion_ring (r:A ring) P)
      {a | ring_regular (adic_completion_ring r P) a}`;
    `ideal_generated (adic_completion_ring (r:A ring) P)
      (IMAGE (adic_completion_ring_map r P) P)`;
    `(n:num) + 1`] DVR_DEDEKIND_VALUATION_IDEAL_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_sub (fraction_ring(adic_completion_ring (r:A ring) P))
     (ring_1(fraction_ring(adic_completion_ring r P))) y` o
   GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->A->bool`
    (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  SUBGOAL_THEN `(z:num->A->bool) IN ring_carrier(adic_completion_ring r P)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`adic_completion_ring (r:A ring) P`;
      `ideal_pow (adic_completion_ring (r:A ring) P)
        (ideal_generated (adic_completion_ring r P)
          (IMAGE (adic_completion_ring_map r P) P)) ((n:num) + 1)`]
     RING_IDEAL_IMP_SUBSET) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[higher_units_at; IN_IMAGE] THEN
  EXISTS_TAC `ring_sub (adic_completion_ring (r:A ring) P)
               (ring_1(adic_completion_ring r P)) z` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_1; RING_RULE `ring_sub r x (ring_sub r x y) = y:B`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (adic_completion_ring (r:A ring) P)
     (ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) P))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[principal_units; IN_ELIM_THM] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(z:num->A->bool) IN
      ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) P)`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`adic_completion_ring (r:A ring) P`;
        `ideal_generated (adic_completion_ring (r:A ring) P)
          (IMAGE (adic_completion_ring_map r P) P)`;
        `1:num`; `(n:num) + 1`] IDEAL_POW_ANTIMONO) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC RING_IDEAL_IMP_SUBSET THEN ASM_REWRITE_TAC[];
          ARITH_TAC];
        ALL_TAC] THEN
      ASM_SIMP_TAC[IDEAL_POW_1] THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `local_ring(adic_completion_ring (r:A ring) P)`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `DVR(adic_completion_ring (r:A ring) P)`) THEN
      SIMP_TAC[DVR];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) P) =
      {x | x IN ring_carrier(adic_completion_ring (r:A ring) P) /\
           ~ring_unit (adic_completion_ring r P) x}`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`adic_completion_ring (r:A ring) P`;
        `ideal_generated (adic_completion_ring (r:A ring) P)
          (IMAGE (adic_completion_ring_map r P) P)`]
       LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`; `z:num->A->bool`]
      IN_JACOBSON_RADICAL) THEN
    ASM_SIMP_TAC[JACOBSON_RADICAL_LOCAL_RING; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1(adic_completion_ring (r:A ring) P)`) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID];
    ASM_SIMP_TAC[RING_1; RING_RULE
      `ring_sub r (ring_sub r x y) x = ring_neg r y:B`] THEN
    MATCH_MP_TAC IN_RING_IDEAL_NEG THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (r:A ring) P`;
      `ideal_generated (adic_completion_ring (r:A ring) P)
        (IMAGE (adic_completion_ring_map r P) P)`;
      `n:num`; `(n:num) + 1`] IDEAL_POW_ANTIMONO) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_IDEAL_IMP_SUBSET THEN ASM_REWRITE_TAC[];
        ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let IDELE_TOPOLOGY_BOX_OPEN = prove
 (`!(k:A ring) (w:((A->complex)->complex)->bool) (n:(A->bool)->num).
    number_field k /\ open_in (infinite_idele_topology k) w /\
    FINITE {P | prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0 k}) /\ ~(n P = 0)}
    ==> open_in (idele_topology k)
         {x | x IN group_carrier(unit_group(adele_ring k)) /\
              FST x IN w /\
              !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                  ==> SND x P IN higher_units_at (ring_of_integers k) P
                                  (n P)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN (w:((A->complex)->complex)->bool)
        ==> ring_unit (infinite_adele_ring k) a`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    REWRITE_TAC[infinite_idele_topology; TOPSPACE_SUBTOPOLOGY] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(unit_group(adele_ring k)) /\
         FST x IN w /\
         !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> SND x P IN higher_units_at (ring_of_integers k) P
                             ((n:(A->bool)->num) P)} =
    (w:((A->complex)->complex)->bool) CROSS
    cartesian_product
     {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}
     (\P. higher_units_at (ring_of_integers k) P (n P))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; FST; SND;
                IN_CARTESIAN_PRODUCT; UNIT_GROUP; adele_ring;
                RING_UNIT_PROD_RING] THEN
    BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`a:(A->complex)->complex`;
      `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    ASM_CASES_TAC `(a:(A->complex)->complex) IN w` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(TAUT `(q ==> (x <=> y)) ==> (x /\ q <=> y /\ q)`) THEN
    DISCH_TAC THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                IN_ELIM_THM] THEN
    BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ q ==> ((e /\ p) /\ q <=> e)`) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`;
                     `(n:(A->bool)->num) P`] HIGHER_UNITS_AT_SUBGROUP) THEN
      REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
      ASM_SIMP_TAC[HIGHER_UNITS_AT_0; IN_ELIM_THM]];
    ALL_TAC] THEN
  REWRITE_TAC[idele_topology; OPEN_IN_CROSS] THEN
  REPEAT DISJ2_TAC THEN ASM_REWRITE_TAC[finite_idele_topology] THEN
  MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
  REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC OPEN_IN_HIGHER_UNITS_AT THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC
     `prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0(k:A ring)})` THEN
    ASM_REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC HIGHER_UNITS_AT_0 THEN ASM_REWRITE_TAC[]]);;

let IDELIC_NORM_OPEN_NEIGHBOURHOOD = prove
 (`!(k:A ring) (l:B ring) (h:A->B)
   (v:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->bool).
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\
    open_in (idele_topology l) v /\ ring_1(adele_ring l) IN v
    ==> ?u. open_in (idele_topology k) u /\ ring_1(adele_ring k) IN u /\
            u SUBSET IMAGE (idelic_norm (k,l) h) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`;
    `v:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->bool`]
   IDELE_TOPOLOGY_NEIGHBOURHOOD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `wl:((B->complex)->complex)->bool`
   (X_CHOOSE_THEN `nl:(B->bool)->num`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nb")))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `wl:((B->complex)->complex)->bool`]
   INFINITE_IDELIC_NORM_OPEN_NEIGHBOURHOOD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `wk:((A->complex)->complex)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nl:(B->bool)->num`]
    FINITE_IDELIC_NORM_HIGHER_UNITS_BOX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(A->bool)->num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cb"))) THEN
  EXISTS_TAC
   `{x | x IN group_carrier(unit_group(adele_ring (k:A ring))) /\
         FST x IN (wk:((A->complex)->complex)->bool) /\
         !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> SND x P IN higher_units_at (ring_of_integers k) P
                             ((c:(A->bool)->num) P)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IDELE_TOPOLOGY_BOX_OPEN THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM; UNIT_GROUP; adele_ring; PROD_RING;
                RING_UNIT_PROD_RING; RING_UNIT_1; FST; SND] THEN
    ASM_REWRITE_TAC[FINITE_ADELE_RING] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                   `(c:(A->bool)->num) P`] HIGHER_UNITS_AT_SUBGROUP) THEN
    SIMP_TAC[subgroup_of; UNIT_GROUP];
    GEN_REWRITE_TAC I [SUBSET] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC
     [`x1:(A->complex)->complex`;
      `x2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; adele_ring; RING_UNIT_PROD_RING] THEN
    STRIP_TAC THEN
    UNDISCH_TAC
     `(wk:((A->complex)->complex)->bool) SUBSET
      IMAGE (infinite_idelic_norm (k,l) (h:A->B)) wl` THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `x1:(A->complex)->complex`) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:(B->complex)->complex` STRIP_ASSUME_TAC) THEN
    USE_THEN "cb" (MP_TAC o SPEC
      `x2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `b:(B->bool)->(num->B->bool)#(num->B->bool)->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_unit (infinite_adele_ring l) (z:(B->complex)->complex)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`infinite_idele_topology (l:B ring)`;
                     `wl:((B->complex)->complex)->bool`] OPEN_IN_SUBSET) THEN
      ASM_REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY; SUBSET;
                      IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_PAIR_THM; idelic_norm; FST; SND; PAIR_EQ] THEN
    MAP_EVERY EXISTS_TAC
     [`z:(B->complex)->complex`;
      `b:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "nb" MATCH_MP_TAC THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; adele_ring; RING_UNIT_PROD_RING;
                FST; SND] THEN
    ASM_REWRITE_TAC[]]);;

(* For a Galois extension l/k of number fields the image of the idelic norm  *)
(* is open in the ideles of k: it is a subgroup containing an open           *)
(* neighbourhood of 1 (IDELIC_NORM_OPEN_NEIGHBOURHOOD,                       *)
(* OPEN_IN_SUBGROUP_NEIGHBOURHOOD).                                          *)
let IDELIC_NORM_IMAGE_OPEN = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h
        ==> open_in (idele_topology k)
             (IMAGE (idelic_norm (k,l) h)
                    (group_carrier(unit_group(adele_ring l))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `topspace(idele_topology(l:B ring))`]
    IDELIC_NORM_OPEN_NEIGHBOURHOOD) THEN
  ASM_SIMP_TAC[OPEN_IN_TOPSPACE; TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM;
               RING_UNIT_1] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 UNIT_GROUP)] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `u:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
   STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
  MAP_EVERY EXISTS_TAC
   [`unit_group(adele_ring(k:A ring))`;
    `u:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`] THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; CONJUNCT1(CONJUNCT2 UNIT_GROUP)] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `unit_group(adele_ring(l:B ring))` THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IDELIC_NORM; CARRIER_SUBGROUP_OF]);;


(* ------------------------------------------------------------------------- *)
(* Section 6. Extension from H and continuity: the descent (D4a, D4b, D4).   *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_COMPLEX_EXTEND_CYCLIC_QUOTIENT = prove
 (`!(G:A group) (H:A->bool) (chi0:A->complex).
    abelian_group G /\ H subgroup_of G /\
    cyclic_group(quotient_group G H) /\
    group_homomorphism(subgroup_generated G H,unit_group complex_ring) chi0
    ==> ?chi. group_homomorphism(G,unit_group complex_ring) chi /\
              !x. x IN H ==> chi x = chi0 x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(H:A->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  UNDISCH_TAC `cyclic_group(quotient_group G (H:A->bool))` THEN
  REWRITE_TAC[CYCLIC_GROUP] THEN ASM_SIMP_TAC[QUOTIENT_GROUP_CARRIER] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; IMP_CONJ] THEN
  X_GEN_TAC `X:A->bool` THEN
  REWRITE_TAC[group_cosets; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `g:A` THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ZPOW] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G
                ==> ?c. group_div G x (group_zpow G g c) IN H`
  (LABEL_TAC "c1") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `right_coset G H (x:A)` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:int` THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_ZPOW];
    ALL_TAC] THEN
  ABBREV_TAC
   `m = group_element_order (quotient_group G H) (right_coset G H (g:A))` THEN
  SUBGOAL_THEN `!c. group_zpow G (g:A) c IN H <=> &m divides c`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:int` THEN
    MP_TAC(ISPECL [`quotient_group G (H:A->bool)`; `right_coset G H (g:A)`;
                   `c:int`] GROUP_ZPOW_EQ_ID) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP_CARRIER] THEN
      REWRITE_TAC[group_cosets; IN_ELIM_THM] THEN
      ASM_MESON_TAC[];
      ASM_SIMP_TAC[QUOTIENT_GROUP_ZPOW; QUOTIENT_GROUP_ID;
                   RIGHT_COSET_EQ_SUBGROUP; GROUP_ZPOW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x n. x IN H ==> group_zpow G (x:A) n IN H` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`; `x:A`; `n:int`]
      GROUP_ZPOW) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x n. x IN H
          ==> (chi0:A->complex)(group_zpow G x n) =
              group_zpow (unit_group complex_ring) (chi0 x) n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`;
                   `unit_group complex_ring`; `chi0:A->complex`]
           GROUP_HOMOMORPHISM_ZPOW) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((chi0:A->complex)(group_zpow G (g:A) (&m)) = Cx(&0))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 UNIT_GROUP_COMPLEX_RING; SUBSET; FORALL_IN_IMAGE;
                 IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `group_zpow G (g:A) (&m)`) THEN
    ASM_REWRITE_TAC[INT_DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `?w. ~(w = Cx(&0)) /\
                    w pow m = (chi0:A->complex)(group_zpow G (g:A) (&m))`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `m = 0` THENL
     [EXISTS_TAC `Cx(&1)` THEN
      ASM_REWRITE_TAC[complex_pow; GROUP_ZPOW_0; CX_INJ; REAL_OF_NUM_EQ;
                      ARITH_EQ] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBGROUP_GENERATED; UNIT_GROUP_COMPLEX_RING] THEN
      MESON_TAC[];
      MP_TAC(ISPECL [`(chi0:A->complex)(group_zpow G (g:A) (&m))`; `m:num`]
        EXISTS_COMPLEX_ROOT) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[COMPLEX_POW_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. group_zpow G (g:A) c IN H
        ==> (chi0:A->complex)(group_zpow G g c) =
            group_zpow (unit_group complex_ring) w c`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:int` THEN ASM_REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:int` SUBST1_TAC) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_MUL; UNIT_GROUP_COMPLEX_RING; IN_ELIM_THM;
                 INT_DIVIDES_REFL;
                 ISPEC `unit_group complex_ring` (CONJUNCT1 GROUP_ZPOW_POW);
                 UNIT_GROUP_POW; COMPLEX_RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `G:A group`; `\n (x:A). group_zpow G x n`;
    `unit_group complex_ring`;
    `\n (z:complex). group_zpow (unit_group complex_ring) z n`;
    `H:A->bool`; `chi0:A->complex`; `g:A`; `w:complex`]
   MODULE_HOMOMORPHISM_EXTEND_CYCLIC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_INTEGER_RING_ZPOW; ABELIAN_UNIT_GROUP; submodule;
                 module_homomorphism; UNIT_GROUP_COMPLEX_RING; IN_ELIM_THM;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul G H
     (module_span integer_ring (G,(\n (x:A). group_zpow G x n)) {g}) =
    group_carrier G`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[MODULE_SPAN_SING; MODULE_INTEGER_RING_ZPOW; INTEGER_RING] THEN
    REWRITE_TAC[group_setmul; EXTENSION; IN_ELIM_THM; IN_UNIV] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[GROUP_MUL; GROUP_ZPOW; subgroup_of; SUBSET];
      DISCH_TAC THEN USE_THEN "c1" (fun th -> X_CHOOSE_TAC `c:int`
        (MP (SPEC `x:A` th) (ASSUME `(x:A) IN group_carrier G`))) THEN
      MAP_EVERY EXISTS_TAC
       [`group_div G x (group_zpow G (g:A) c)`; `group_zpow G (g:A) c`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_ZPOW;
                   GROUP_MUL_LINV; GROUP_MUL_RID]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; module_homomorphism] THEN
  MESON_TAC[]);;

let TOPOLOGICAL_GROUP_COMPLEX_UNITS = prove
 (`topological_group (unit_group complex_ring)
    (subtopology euclidean {z | ~(z = Cx(&0))})`,
  REWRITE_TAC[topological_group; UNIT_GROUP_COMPLEX_RING;
              TOPSPACE_EUCLIDEAN_SUBTOPOLOGY;
              CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
  REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; SUBSET;
              FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
              FST; SND; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0; DE_MORGAN_THM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
    MESON_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND;
              CONTINUOUS_MAP_IN_SUBTOPOLOGY];
    MP_TAC(ISPECL [`subtopology euclidean {z | ~(z = Cx(&0))}`;
                   `\z:complex. z`] CONTINUOUS_MAP_COMPLEX_INV) THEN
    REWRITE_TAC[ETA_AX; TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID]]);;

let CONTINUOUS_MAP_CHARACTER_OPEN_PULLBACK = prove
 (`!(G1:B group) top1 (G2:A group) top2 (N:B->A) (chi:A->complex)
    (chil:B->complex).
     topological_group G1 top1 /\ topological_group G2 top2 /\
     group_homomorphism(G1,unit_group complex_ring) chil /\
     continuous_map (top1,euclidean) chil /\
     group_homomorphism(G2,unit_group complex_ring) chi /\
     (!z. z IN group_carrier G1 ==> chi(N z) = chil z) /\
     (!w. open_in top1 w /\ group_id G1 IN w
          ==> ?u. open_in top2 u /\ group_id G2 IN u /\
                  u SUBSET IMAGE N w)
     ==> continuous_map (top2,euclidean) chi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map (top1,subtopology euclidean {z | ~(z = Cx(&0))})
                   (chil:B->complex)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    UNDISCH_TAC
     `group_homomorphism(G1,unit_group complex_ring) (chil:B->complex)` THEN
    UNDISCH_TAC `topological_group (G1:B group) top1` THEN
    SIMP_TAC[topological_group; group_homomorphism;
             UNIT_GROUP_COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (top2,subtopology euclidean {z | ~(z = Cx(&0))})
                   (chi:A->complex)`
  MP_TAC THENL [ALL_TAC; SIMP_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY]] THEN
  MP_TAC(ISPECL [`G2:A group`; `unit_group complex_ring`; `top2:A topology`;
                 `subtopology euclidean {z | ~(z = Cx(&0))}`;
                 `chi:A->complex`] CONTINUOUS_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_COMPLEX_UNITS] THEN
  DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `v:complex->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G1:B group`; `unit_group complex_ring`; `top1:B topology`;
                 `subtopology euclidean {z | ~(z = Cx(&0))}`;
                 `chil:B->complex`] CONTINUOUS_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_COMPLEX_UNITS] THEN
  DISCH_THEN(MP_TAC o SPEC `v:complex->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->bool` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC
   `!w. open_in top1 w /\ group_id G1 IN w
        ==> ?u. open_in top2 u /\ group_id G2 IN u /\
                u SUBSET IMAGE (N:B->A) w` THEN
  DISCH_THEN(MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN IMAGE (N:B->A) w` MP_TAC THENL
   [UNDISCH_TAC `(u:A->bool) SUBSET IMAGE (N:B->A) w` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `(y:B) IN group_carrier G1` ASSUME_TAC THENL
   [UNDISCH_TAC `topological_group (G1:B group) top1` THEN
    REWRITE_TAC[topological_group] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    MP_TAC(ISPECL [`top1:B topology`; `w:B->bool`] OPEN_IN_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(chi:A->complex)((N:B->A) y) = chil y` SUBST1_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `IMAGE (chil:B->complex) w SUBSET v` THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let HECKE_CHARACTER_DESCENT_CYCLIC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (s:B->B)
   (chil:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex).
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\
    s IN group_carrier(galois_group(k,l) h) /\
    (!f. f IN group_carrier(galois_group(k,l) h)
         ==> ?n:int. f = group_zpow (galois_group(k,l) h) s n) /\
    hecke_character l chil /\
    (!z. z IN group_carrier(unit_group(adele_ring l))
         ==> chil(adele_transport (l,l) s z) = chil z)
    ==> ?(chi:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
          hecke_character k chi /\
          !z. z IN group_carrier(unit_group(adele_ring l))
              ==> chi(idelic_norm (k,l) h z) = chil z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  MP_TAC(SPEC_ALL HECKE_CHARACTER_NORM_SUBGROUP_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `chi0:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "c0p") (LABEL_TAC "c0n")))) THEN
  SUBGOAL_THEN
   `principal_ideles k subgroup_of unit_group(adele_ring (k:A ring)) /\
    IMAGE (idelic_norm (k,l) (h:A->B))
          (group_carrier(unit_group(adele_ring l))) subgroup_of
    unit_group(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(adele_ring (l:B ring))` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IDELIC_NORM; CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul (unit_group(adele_ring k)) (principal_ideles k)
     (IMAGE (idelic_norm (k,l) (h:A->B))
            (group_carrier(unit_group(adele_ring l)))) subgroup_of
    unit_group(adele_ring k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_SETMUL_NORMAL_SUBGROUP_LEFT THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `principal_ideles k SUBSET
    group_setmul (unit_group(adele_ring k)) (principal_ideles k)
     (IMAGE (idelic_norm (k,l) (h:A->B))
            (group_carrier(unit_group(adele_ring l)))) /\
    IMAGE (idelic_norm (k,l) h) (group_carrier(unit_group(adele_ring l)))
    SUBSET group_setmul (unit_group(adele_ring k)) (principal_ideles k)
     (IMAGE (idelic_norm (k,l) h) (group_carrier(unit_group(adele_ring l))))`
  (CONJUNCTS_THEN2 (LABEL_TAC "pH") (LABEL_TAC "nH")) THENL
   [ASM_SIMP_TAC[GROUP_SETMUL_INC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cyclic_group(quotient_group (unit_group(adele_ring k))
      (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
        (IMAGE (idelic_norm (k,l) (h:A->B))
               (group_carrier(unit_group(adele_ring l))))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_QUOTIENT_CYCLIC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CYCLIC_GROUP] THEN EXISTS_TAC `s:B->B` THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
    X_GEN_TAC `f:B->B` THEN EQ_TAC THENL
     [ASM_SMT_TAC[]; STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring (k:A ring))`;
    `group_setmul (unit_group(adele_ring k)) (principal_ideles k)
      (IMAGE (idelic_norm (k,l) (h:A->B))
             (group_carrier(unit_group(adele_ring l))))`;
    `chi0:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
   GROUP_HOMOMORPHISM_COMPLEX_EXTEND_CYCLIC_QUOTIENT) THEN
  ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC
   `chi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "agr")) THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(unit_group(adele_ring l))
        ==> chi(idelic_norm (k,l) (h:A->B) z) = (chil z:complex)`
  (LABEL_TAC "f4") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "c0n" (fun th -> FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP th)) THEN
    USE_THEN "agr" MATCH_MP_TAC THEN
    USE_THEN "nH" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[hecke_character] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "c0p" (fun th -> FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP th)) THEN
    USE_THEN "agr" MATCH_MP_TAC THEN
    USE_THEN "pH" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`unit_group(adele_ring (l:B ring))`; `idele_topology (l:B ring)`;
      `unit_group(adele_ring (k:A ring))`; `idele_topology (k:A ring)`;
      `idelic_norm (k,l) (h:A->B)`;
      `chi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `chil:((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`]
     CONTINUOUS_MAP_CHARACTER_OPEN_PULLBACK) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES] THEN
    REWRITE_TAC[UNIT_GROUP] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IDELIC_NORM_OPEN_NEIGHBOURHOOD THEN ASM_REWRITE_TAC[]]);;
