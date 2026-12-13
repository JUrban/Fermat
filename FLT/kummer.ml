(* ========================================================================= *)
(* Kummer theory in group cohomology and Hilbert's Theorem 90 (Serre, Local  *)
(* Fields, Chap. X, section 1, Propositions 1 and 2, p. 150, and section 3   *)
(* b), Kummer theory, pp. 154-155; Serre, Galois Cohomology, Chap. II,       *)
(* section 1.2, Proposition 1 and its corollary, pp. 72-73). For a G-module  *)
(* M over r, written multiplicatively as for M = L^x, and n a number,        *)
(* kummer_roots M n is the n-torsion (mu_n for L^x) and kummer_powers M n    *)
(* the n-th powers; 0 -> mu_n -> M -> M^n -> 0 is a short exact sequence of  *)
(* G-modules (KUMMER_SHORT_EXACT_SEQUENCE), of discrete ones when M is       *)
(* discrete (KUMMER_DISCRETE_GROUP_MODULE). If H^1(G,M) is trivial,          *)
(* groupcohomology.ml's long exact sequence makes the connecting map         *)
(* H^0(G,M^n) -> H^1(G,mu_n) onto, with kernel the image of H^0(G,M)         *)
(* (GROUP_COHOMOLOGY_KUMMER), and with H^0 made explicit                     *)
(* (groupcohomology.ml's GROUP_COHOMOLOGY_0_EXPLICIT: its classes are the    *)
(* {\t. x} for x in M^G) this is H^1(G,mu_n) = (M^G meet M^n)/(M^G)^n        *)
(* (GROUP_COHOMOLOGY_1_KUMMER); for a profinite G, a discrete M and trivial  *)
(* H^1_cont(G,M) the same holds for H^1_cont(G,mu_n)                         *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_KUMMER). For a finite extension (k,l) h,   *)
(* with the Galois group acting by evaluation, galois.ml's HILBERT_90 and    *)
(* HILBERT_90_ADDITIVE say that every crossed homomorphism into L^x or into  *)
(* L is principal, so H^1(G,L^x) and H^1(G,L) are trivial                    *)
(* (GROUP_COHOMOLOGY_1_GALOIS_UNIT_GROUP,                                    *)
(* GROUP_COHOMOLOGY_1_GALOIS_ADDITIVE, through groupcohomology.ml's          *)
(* criterion TRIVIAL_GROUP_COHOMOLOGY_1), and H^1(G,mu_n(L)) is the quotient *)
(* of the G-fixed n-th powers of L^x by the n-th powers of G-fixed units     *)
(* (GROUP_COHOMOLOGY_1_GALOIS_KUMMER). For a Galois extension, finite or     *)
(* infinite, the G-fixed units are the nonzero elements of h(k)              *)
(* (GROUP_INVARIANTS_GALOIS_UNIT_GROUP), and with infgalois.ml's Krull       *)
(* topology L^x is a discrete module with H^1_cont(G,L^x) trivial            *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_UNIT_GROUP), so H^1_cont(G,mu_n) is *)
(* (K^x meet L^xn)/K^xn (GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_KUMMER), and   *)
(* K^x/K^xn when every element of K^x has an n-th root in L                  *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_KUMMER_ROOTS), as when K has n      *)
(* distinct n-th roots of unity and L is separably closed                    *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_KUMMER_SEPARABLY_CLOSED). L^x is    *)
(* the Z-module unit_group l with group_zpow (MODULE_INTEGER_RING_ZPOW), and *)
(* L the k-module ring_additive_group l with a acting by multiplication by   *)
(* h a (MODULE_RESTRICT_SCALARS). In degree 2, if x |-> x^n is onto M and    *)
(* H^1_cont(G,M) is trivial, H^2_cont(G,mu_n) -> H^2_cont(G,M) is injective  *)
(* with image the n-torsion (GROUP_CONTINUOUS_COHOMOLOGY_2_KUMMER); this     *)
(* applies to L^x for L algebraically closed                                 *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_2_GALOIS_KUMMER_ALGEBRAICALLY_CLOSED).       *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 26 theorems of this file are kept.  *)

needs "Library/galois.ml";;
needs "Library/ring_groups.ml";;
needs "FLT/contcohomology.ml";;
needs "FLT/infgalois.ml";;

(* ------------------------------------------------------------------------- *)
(* The Kummer sequence. kummer_roots M n and kummer_powers M n are the       *)
(* submodules group_kernel and group_image of x |-> x^n (group_pow, so n x   *)
(* in additive notation), as modules with the scalars of M. Since x |-> x^n  *)
(* is an r-linear endomorphism commuting with the action (abelian M,         *)
(* MODULE_SMUL_POW), both are G-submodules, and with the inclusion and x |-> *)
(* x^n they form a short exact sequence of G-modules                         *)
(* (KUMMER_SHORT_EXACT_SEQUENCE); for a discrete M both are discrete         *)
(* (KUMMER_DISCRETE_GROUP_MODULE). A ring homomorphism k -> l restricts to a *)
(* Z-module map between the n-th roots of unity of the unit groups           *)
(* (MODULE_HOMOMORPHISM_KUMMER_ROOTS_UNIT_GROUP).                            *)
(* ------------------------------------------------------------------------- *)

let kummer_roots = new_definition
 `kummer_roots (M:B group#(A->B->B)) n =
        subgroup_generated (FST M)
         (group_kernel (FST M,FST M) (\x. group_pow (FST M) x n)),
        SND M`;;

let kummer_powers = new_definition
 `kummer_powers (M:B group#(A->B->B)) n =
        subgroup_generated (FST M)
         (group_image (FST M,FST M) (\x. group_pow (FST M) x n)),
        SND M`;;

let KUMMER_SHORT_EXACT_SEQUENCE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act
        ==> group_module r G (kummer_roots M n) act /\
            group_module r G (kummer_powers M n) act /\
            group_module_homomorphism r G (kummer_roots M n,M) (act,act)
             (\x. x) /\
            group_module_homomorphism r G (M,kummer_powers M n) (act,act)
             (\x. group_pow (FST M) x n) /\
            short_exact_module_sequence r
             (kummer_roots M n,M,kummer_powers M n)
             ((\x. x),(\x. group_pow (FST M) x n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  REWRITE_TAC[kummer_roots; kummer_powers] THEN
  ABBREV_TAC `f = \x. group_pow (FST(M:B group#(A->B->B))) x n` THEN
  SUBGOAL_THEN `module_homomorphism r (M:B group#(A->B->B),M) f`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`] MODULE_SMUL_POW) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier G /\
          x IN group_carrier(FST(M:B group#(A->B->B)))
          ==> (f:B->B)((act:K->B->B) g x) = act g (f x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    SUBGOAL_THEN
     `group_homomorphism (FST(M:B group#(A->B->B)),FST M)
                         ((act:K->B->B) g)`
    MP_TAC THENL
     [UNDISCH_TAC `group_module r (G:K group) (M:B group#(A->B->B))
                                (act:K->B->B)` THEN
      REWRITE_TAC[group_module; MODULE_HOMOMORPHISM_GEN] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_submodule r G (M:B group#(A->B->B)) (act:K->B->B)
      (group_kernel (FST M,FST M) f) /\
    group_submodule r G M act (group_image (FST M,FST M) f)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[group_submodule] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`; `f:B->B`]
                  SUBMODULE_GROUP_KERNEL) THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`; `f:B->B`]
                  SUBMODULE_GROUP_IMAGE) THEN
    ASM_REWRITE_TAC[PAIR] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_kernel; group_image; IN_ELIM_THM; IN_IMAGE] THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[];
      EXISTS_TAC `(act:K->B->B) g x'` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`;
                 `group_kernel (FST(M:B group#(A->B->B)),FST M) (f:B->B)`]
                GROUP_MODULE_QUOTIENT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`;
                 `group_image (FST(M:B group#(A->B->B)),FST M) (f:B->B)`]
                GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (M:B group#(A->B->B),
      subgroup_generated (FST M) (group_image (FST M,FST M) f),SND M) f`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
    ASM_REWRITE_TAC[group_image; SUBSET_REFL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_module_homomorphism] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(group_kernel (FST M,FST M) f subgroup_of FST(M:B group#(A->B->B))) /\
    (group_image (FST M,FST M) f subgroup_of FST M)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `module_homomorphism r (M:B group#(A->B->B),M) f` THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
    SIMP_TAC[SUBGROUP_GROUP_KERNEL; SUBGROUP_GROUP_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_EXACTNESS_GEN;
              MODULE_EPIMORPHISM_GEN;
              MODULE_MONOMORPHISM_SUBMODULE_INCLUSION;
              REWRITE_RULE[MODULE_MONOMORPHISM_GEN]
               MODULE_MONOMORPHISM_SUBMODULE_INCLUSION] THEN
  REWRITE_TAC[FST] THEN
  SUBGOAL_THEN
   `group_image (subgroup_generated (FST M) (group_kernel (FST M,FST M) f),
                 FST(M:B group#(A->B->B))) (\x. x) =
    group_kernel (FST M,FST M) f /\
    group_kernel (FST M,subgroup_generated (FST M)
                          (group_image (FST M,FST M) f)) f =
    group_kernel (FST M,FST M) f /\
    group_carrier(subgroup_generated (FST M) (group_image (FST M,FST M) f)) =
    IMAGE f (group_carrier(FST M))`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[group_image; CARRIER_SUBGROUP_GENERATED_SUBGROUP; IMAGE_ID];
    REWRITE_TAC[group_kernel; SUBGROUP_GENERATED];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[group_image]]);;

let KUMMER_DISCRETE_GROUP_MODULE = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n.
        discrete_group_module r G top M act
        ==> discrete_group_module r G top (kummer_roots M n) act /\
            discrete_group_module r G top (kummer_powers M n) act`,
  REWRITE_TAC[discrete_group_module] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `n:num`] KUMMER_SHORT_EXACT_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[kummer_roots; kummer_powers; FST] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

let MODULE_HOMOMORPHISM_KUMMER_ROOTS_UNIT_GROUP = prove
 (`!(k:A ring) (l:B ring) f n.
        ring_homomorphism(k,l) f
        ==> module_homomorphism integer_ring
             (kummer_roots (unit_group k,\j x. group_zpow (unit_group k) x j) n,
              kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) n)
             f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (unit_group k)
      (group_kernel (unit_group k,unit_group k)
         (\x. group_pow (unit_group k) (x:A) n))) =
    group_kernel (unit_group k,unit_group k)
         (\x. group_pow (unit_group k) x n) /\
    group_carrier(subgroup_generated (unit_group l)
      (group_kernel (unit_group l,unit_group l)
         (\x. group_pow (unit_group l) (x:B) n))) =
    group_kernel (unit_group l,unit_group l)
         (\x. group_pow (unit_group l) x n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
    MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_POWERING THEN
    REWRITE_TAC[ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[kummer_roots; module_homomorphism] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> can (term_match [] `group_homomorphism
        (unit_group (k:A ring),unit_group (l:B ring)) f`) (concl th))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW; GROUP_HOMOMORPHISM_ID;
                  group_homomorphism];
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_ZPOW]]);;

(* ------------------------------------------------------------------------- *)
(* Kummer isomorphisms (Serre, Local Fields, Chap. X, section 3 b), p. 155). *)
(* If H^1(G,M) is trivial, the connecting map of the Kummer sequence         *)
(* H^0(G,M^n) -> H^1(G,mu_n) is an epimorphism with kernel the image of      *)
(* H^0(G,M) (GROUP_COHOMOLOGY_KUMMER, from groupcohomology.ml's              *)
(* GROUP_CONNECTING_MAP_EPIMORPHISM and                                      *)
(* GROUP_COHOMOLOGY_LONG_EXACT_SEQUENCE). Any epimorphism from H^0(G,M^n)    *)
(* with that kernel has target isomorphic to (M^G meet M^n)/(M^G)^n          *)
(* (GROUP_COHOMOLOGY_0_KUMMER_QUOTIENT, through groupcohomology.ml's         *)
(* explicit H^0), so H^1(G,mu_n) = (M^G meet M^n)/(M^G)^n                    *)
(* (GROUP_COHOMOLOGY_1_KUMMER). For a profinite G and a discrete M with      *)
(* trivial H^1_cont(G,M), contcohomology.ml's continuous long exact sequence *)
(* and H^0_cont = H^0 (GROUP_CONTINUOUS_COHOMOLOGY_0,                        *)
(* GROUP_CONTINUOUS_COHOMOLOGY_MAP_0) give the same for H^1_cont(G,mu_n)     *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_KUMMER).                                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_0_KUMMER_QUOTIENT = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n (X:C group#(A->C->C)) d.
        group_module r G M act /\ module r X /\
        module_epimorphism r
         (group_cohomology G (kummer_powers M n) act 0,X) d /\
        group_kernel
         (FST(group_cohomology G (kummer_powers M n) act 0),FST X) d =
        group_image
         (FST(group_cohomology G M act 0),
          FST(group_cohomology G (kummer_powers M n) act 0))
         (group_cohomology_map G (kummer_powers M n) act 0
           (\x. group_pow (FST M) x n))
        ==> isomorphic_module r
             (X,
              quotient_module
               (subgroup_generated (FST M)
                 (group_invariants G M act INTER
                  group_image (FST M,FST M) (\x. group_pow (FST M) x n)),
                SND M)
               (IMAGE (\x. group_pow (FST M) x n) (group_invariants G M act)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `n:num`] KUMMER_SHORT_EXACT_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r (M:B group#(A->B->B),M)
      (\x. group_pow (FST M) x n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`] MODULE_SMUL_POW) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (M:B group#(A->B->B))
      (group_invariants G M (act:K->B->B) INTER
       group_image (FST M,FST M) (\x. group_pow (FST M) x n))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_INTER THEN
    ASM_SIMP_TAC[SUBMODULE_GROUP_INVARIANTS] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`;
                   `\x. group_pow (FST(M:B group#(A->B->B))) x n`]
                  SUBMODULE_GROUP_IMAGE) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_image (FST M,FST M) (\x. group_pow (FST M) x n) subgroup_of
    FST(M:B group#(A->B->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GROUP_IMAGE THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_invariants G (kummer_powers M n) (act:K->B->B) =
    group_invariants G (M:B group#(A->B->B)) act INTER
    group_image (FST M,FST M) (\x. group_pow (FST M) x n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[kummer_powers; group_invariants; FST] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `kummer_powers (M:B group#(A->B->B)) n`;
                 `act:K->B->B`] GROUP_COHOMOLOGY_0_EXPLICIT) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] GROUP_COHOMOLOGY_0_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul (FST(kummer_powers (M:B group#(A->B->B)) n)) =
    group_mul (FST M) /\
    SND(kummer_powers M n) = SND M`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[kummer_powers; SUBGROUP_GENERATED]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `f = \x. group_pow (FST(M:B group#(A->B->B))) x n` THEN
  SUBGOAL_THEN
   `group_invariants G M (act:K->B->B) INTER
    group_image (FST M,FST(M:B group#(A->B->B))) f subgroup_of FST M`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `submodule r (M:B group#(A->B->B))
        (group_invariants G M (act:K->B->B) INTER
         group_image (FST M,FST M) f)` THEN
    SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST] THEN MESON_TAC[SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_invariants G M (act:K->B->B)
        ==> (f:B->B) x IN group_invariants G M act INTER
                          group_image (FST M,FST(M:B group#(A->B->B))) f`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN
    UNDISCH_TAC
     `group_module_homomorphism r G
       (M:B group#(A->B->B),kummer_powers M n) (act:K->B->B,act) f` THEN
    UNDISCH_TAC `module_homomorphism r (M:B group#(A->B->B),M) f` THEN
    REWRITE_TAC[group_module_homomorphism; group_invariants; group_image;
                IN_INTER; IN_ELIM_THM; IN_IMAGE] THEN
    REPEAT STRIP_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[];
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_invariants G M (act:K->B->B) INTER
             group_image (FST M,FST(M:B group#(A->B->B))) f
        ==> ((d:(((num->K)->B)->bool)->C)
              {\t:num->K. y} =
             group_id(FST(X:C group#(A->C->C))) <=>
             ?x. x IN group_invariants G M act /\ y = f x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{\t:num->K. (y:B)} IN
      group_carrier(FST(group_cohomology G
        (kummer_powers (M:B group#(A->B->B)) n) (act:K->B->B) 0))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `{\t:num->K. (y:B)} IN
      group_kernel
       (FST(group_cohomology G (kummer_powers (M:B group#(A->B->B)) n)
              (act:K->B->B) 0),
        FST(X:C group#(A->C->C))) d` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[group_image] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `X:((num->K)->B)->bool`
       (CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                     `act:K->B->B`; `kummer_powers (M:B group#(A->B->B)) n`;
                     `act:K->B->B`; `f:B->B`; `x:B`]
                    GROUP_COHOMOLOGY_MAP_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SET_RULE `{a:A} = {b} <=> a = b`; FUN_EQ_THM] THEN
      ASM_SMT_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `{\t:num->K. (x:B)}` THEN
      CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                     `act:K->B->B`; `kummer_powers (M:B group#(A->B->B)) n`;
                     `act:K->B->B`; `f:B->B`; `x:B`]
                    GROUP_COHOMOLOGY_MAP_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:B->B) (group_invariants G M (act:K->B->B)) =
    group_kernel
     (FST(subgroup_generated (FST(M:B group#(A->B->B)))
           (group_invariants G M act INTER group_image (FST M,FST M) f),
          SND M),
      FST(X:C group#(A->C->C)))
     (\y. (d:(((num->K)->B)->bool)->C)
            {\t:num->K. y})`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_kernel; FST] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:B` THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `(y:B) IN group_invariants G M (act:K->B->B) INTER
                 group_image (FST M,FST(M:B group#(A->B->B))) f`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `d:(((num->K)->B)->bool)->C`))
            (concl th))) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_EPIMORPHISM_QUOTIENT THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`;
                   `group_invariants G (M:B group#(A->B->B)) (act:K->B->B)
                    INTER group_image (FST M,FST M) f`]
                  MODULE_SUBMODULE) THEN
    ASM_REWRITE_TAC[PAIR];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `module_epimorphism r
     (group_cohomology G (kummer_powers (M:B group#(A->B->B)) n)
        (act:K->B->B) 0,
      X:C group#(A->C->C))
     (d:(((num->K)->B)->bool)->C)` THEN
  REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `group_cohomology G (kummer_powers (M:B group#(A->B->B)) n)
                  (act:K->B->B) 0` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; FST; SND] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2(CONJUNCT2(CONJUNCT2 SUBGROUP_GENERATED))] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[FST] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE")) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

let GROUP_CONTINUOUS_COHOMOLOGY_1_KUMMER = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n.
        profinite_group G top /\ discrete_group_module r G top M act /\
        trivial_group(FST(group_continuous_cohomology G top M act 1))
        ==> isomorphic_module r
             (group_continuous_cohomology G top (kummer_roots M n) act 1,
              quotient_module
               (subgroup_generated (FST M)
                 (group_invariants G M act INTER
                  group_image (FST M,FST M) (\x. group_pow (FST M) x n)),
                SND M)
               (IMAGE (\x. group_pow (FST M) x n) (group_invariants G M act)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `n:num`]
                KUMMER_DISCRETE_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `n:num`] KUMMER_SHORT_EXACT_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_COHOMOLOGY_0_KUMMER_QUOTIENT THEN
  EXISTS_TAC
   `group_continuous_connecting_map G (top:K topology)
      (kummer_roots (M:B group#(A->B->B)) n,M) (act:K->B->B,act)
      ((\x:B. x),(\x. group_pow (FST M) x n)) 0` THEN
  ASM_SIMP_TAC[MODULE_GROUP_CONTINUOUS_COHOMOLOGY] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `kummer_roots (M:B group#(A->B->B)) n`; `act:K->B->B`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `kummer_powers (M:B group#(A->B->B)) n`; `act:K->B->B`;
                 `\x:B. x`; `\x. group_pow (FST(M:B group#(A->B->B))) x n`]
                GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (MP_TAC o SPEC `0`) (MP_TAC o SPEC `0` o CONJUNCT1))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`]
                GROUP_CONTINUOUS_COHOMOLOGY_0) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `kummer_powers (M:B group#(A->B->B)) n`; `act:K->B->B`]
                GROUP_CONTINUOUS_COHOMOLOGY_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `kummer_powers (M:B group#(A->B->B)) n`; `act:K->B->B`;
                 `\x. group_pow (FST(M:B group#(A->B->B))) x n`]
                GROUP_CONTINUOUS_COHOMOLOGY_MAP_0) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `kummer_powers (M:B group#(A->B->B)) n`; `act:K->B->B`]
                  GROUP_MODULE_ACTION) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; GSYM ONE] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "group_continuous_cohomology_map"))
        (concl th))) THEN
  REWRITE_TAC[group_image] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_kernel] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `y:((num->K)->B)->bool` THEN EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:((num->K)->B)->bool` o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o check (fun th ->
      can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "group_continuous_cohomology_map"))
          (concl th) && not(is_eq(concl th)))) THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GEN_REWRITE_RULE I [trivial_group] th])
  THEN ASM_REWRITE_TAC[IN_SING]);;

(* ------------------------------------------------------------------------- *)
(* Hilbert's Theorem 90 (Serre, Local Fields, Chap. X, section 1,            *)
(* Propositions 1 and 2, p. 150). For a field extension (k,l) h the Galois   *)
(* group acts on L^x, as the Z-module (unit_group l,\j x. group_zpow         *)
(* (unit_group l) x j), and on L, as the k-module (ring_additive_group l,\a. *)
(* ring_mul l (h a)), by evaluation (GROUP_MODULE_GALOIS_UNIT_GROUP,         *)
(* GROUP_MODULE_GALOIS_ADDITIVE). For a finite extension, a crossed          *)
(* homomorphism into L^x is a family c f of nonzero elements with c(f o g) = *)
(* c f * f(c g), which galois.ml's HILBERT_90 writes as f b / b, a principal *)
(* crossed homomorphism (GALOIS_CROSSED_HOMOMORPHISMS_UNIT_GROUP); likewise  *)
(* HILBERT_90_ADDITIVE for L (GALOIS_CROSSED_HOMOMORPHISMS_ADDITIVE). So     *)
(* H^1(G,L^x) and H^1(G,L) are trivial                                       *)
(* (GROUP_COHOMOLOGY_1_GALOIS_UNIT_GROUP,                                    *)
(* GROUP_COHOMOLOGY_1_GALOIS_ADDITIVE, through groupcohomology.ml's          *)
(* TRIVIAL_GROUP_COHOMOLOGY_1), and Kummer theory for a finite extension     *)
(* follows (GROUP_COHOMOLOGY_1_GALOIS_KUMMER, with ring_pow for the n-th     *)
(* powers by UNIT_GROUP_POW).                                                *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_GALOIS_UNIT_GROUP = prove
 (`!(h:A->B) k l.
        group_module integer_ring (galois_group(k,l) h)
         (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x. f x)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!f:B->B. f IN group_carrier(galois_group(k,l) (h:A->B))
             ==> group_homomorphism (unit_group l,unit_group l) f`
  ASSUME_TAC THENL
   [REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN
    MESON_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP;
              RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[group_module; FST] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
    REWRITE_TAC[ABELIAN_UNIT_GROUP];
    REWRITE_TAC[group_action] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:B->B`) THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[GALOIS_GROUP; I_THM];
      REWRITE_TAC[GALOIS_GROUP; o_THM]];
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND; ETA_AX] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:B->B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> SIMP_TAC[th; MATCH_MP GROUP_HOMOMORPHISM_ZPOW th])]);;

let GALOIS_CROSSED_HOMOMORPHISMS_UNIT_GROUP = prove
 (`!(h:A->B) k l.
        finite_extension(k,l) h
        ==> crossed_homomorphisms (galois_group(k,l) h)
             (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x. f x) =
            principal_crossed_homomorphisms (galois_group(k,l) h)
             (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x. f x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[finite_extension; field_extension]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET THEN
    EXISTS_TAC `integer_ring` THEN
    REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP]] THEN
  REWRITE_TAC[SUBSET; crossed_homomorphisms; principal_crossed_homomorphisms;
              IN_ELIM_THM; IN_IMAGE; FST] THEN
  X_GEN_TAC `c:(B->B)->B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `c:(B->B)->B`]
                HILBERT_90) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `!g. g IN group_carrier(galois_group(k,l) (h:A->B))
            ==> (c:(B->B)->B) g IN group_carrier(unit_group l)` THEN
      DISCH_THEN(MP_TAC o SPEC `f:B->B`) THEN
      ASM_SIMP_TAC[FIELD_UNIT_GROUP; IN_DIFF; IN_SING];
      MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`f:B->B`; `g:B->B`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "group_mul"))
            (concl th))) THEN
      ASM_REWRITE_TAC[GALOIS_GROUP; UNIT_GROUP]];
    DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `b:B` THEN
  ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `f:B->B` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[ring_div] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_EXTENSIONAL]) THEN ASM_SIMP_TAC[]);;

let GROUP_COHOMOLOGY_1_GALOIS_UNIT_GROUP = prove
 (`!(h:A->B) k l.
        finite_extension(k,l) h
        ==> trivial_group(FST(group_cohomology (galois_group(k,l) h)
                              (unit_group l,\j x. group_zpow (unit_group l) x j)
                              (\f x. f x) 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k,l) (h:A->B)`;
                 `(unit_group l,\j x. group_zpow (unit_group l) x j):
                  B group#(int->B->B)`; `\f x. (f:B->B) x`]
                TRIVIAL_GROUP_COHOMOLOGY_1) THEN
  ASM_SIMP_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP;
               GALOIS_CROSSED_HOMOMORPHISMS_UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Infinite Galois extensions (Serre, Galois Cohomology, Chap. II,           *)
(* section 1.2, Proposition 1 and its corollary, pp. 72-73). With            *)
(* infgalois.ml's Krull topology, the pointwise topology, L^x is a discrete  *)
(* module (DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP), and for a profinite G   *)
(* and a discrete M, H^1_cont(G,M) is trivial exactly when every continuous  *)
(* crossed homomorphism is principal                                         *)
(* (TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_1). For a Galois extension, a        *)
(* continuous crossed homomorphism c into L^x is constant on the cosets of   *)
(* an open normal subgroup (contcohomology.ml's                              *)
(* PROFINITE_GROUP_LOCALLY_CONSTANT_UNIFORM), which contains Gal(L/E) for a  *)
(* finite Galois subextension E; then c takes values in E and factors        *)
(* through the restriction onto Gal(E/K), and galois.ml's HILBERT_90 for E   *)
(* makes it principal (GALOIS_CONTINUOUS_CROSSED_HOMOMORPHISMS_UNIT_GROUP).  *)
(* So H^1_cont(G,L^x) is trivial                                             *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_UNIT_GROUP) and the continuous      *)
(* Kummer isomorphism applies (GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_KUMMER). *)
(* The G-fixed units are the nonzero elements of h(k)                        *)
(* (GROUP_INVARIANTS_GALOIS_UNIT_GROUP, by galois.ml's                       *)
(* FIXED_FIELD_GALOIS_GROUP), so if every element of K^x is an n-th power in *)
(* L then H^1_cont(G,mu_n) = K^x/K^xn                                        *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_KUMMER_ROOTS). If K has n distinct  *)
(* n-th roots of unity, the characteristic does not divide n                 *)
(* (ROOTS_OF_UNITY_HAS_SIZE_IMP_CHAR), so X^n - c is separable for c nonzero *)
(* (POLY_SEPARABLE_VAR_POW_SUB_CONST, by an explicit Bezout identity with    *)
(* its derivative), and a separably closed L, one in which every separable   *)
(* polynomial of positive degree has a root, contains n-th roots of all of   *)
(* K^x (KUMMER_ROOTS_SEPARABLY_CLOSED): Kummer theory for the absolute       *)
(* Galois group                                                              *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_KUMMER_SEPARABLY_CLOSED).           *)
(* ------------------------------------------------------------------------- *)

let DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP = prove
 (`!(h:A->B) k l.
        discrete_group_module integer_ring (galois_group(k,l) h)
         (krull_topology(k,l) h)
         (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x. f x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[discrete_group_module; GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[group_stabilizer; krull_topology] THEN
  MP_TAC(ISPECL [`group_carrier(galois_group(k,l) (h:A->B))`; `{x:B}`]
                OPEN_IN_POINTWISE_STABILIZER) THEN
  REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2]);;

let GALOIS_CONTINUOUS_CROSSED_HOMOMORPHISMS_UNIT_GROUP = prove
 (`!(h:A->B) k l.
        galois_extension(k,l) h
        ==> continuous_crossed_homomorphisms (galois_group(k,l) h)
             (krull_topology(k,l) h)
             (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x. f x) =
            principal_crossed_homomorphisms (galois_group(k,l) h)
             (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x. f x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(k,l) h) (krull_topology(k,l) (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group])
  THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS THEN
    EXISTS_TAC `integer_ring` THEN
    ASM_REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP]] THEN
  ASM_SIMP_TAC[SUBSET; IN_CONTINUOUS_CROSSED_HOMOMORPHISMS] THEN
  X_GEN_TAC `c:(B->B)->B` THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; FST; UNIT_GROUP;
              (CONJUNCT2 o CONJUNCT2 o CONJUNCT2) GALOIS_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "val") (LABEL_TAC "coc")))
   ASSUME_TAC) THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k,l) (h:A->B)`;
                 `krull_topology(k,l) (h:A->B)`;
                 `(unit_group l,\j x. group_zpow (unit_group l) x j):
                  B group#(int->B->B)`; `c:(B->B)->B`]
                PROFINITE_GROUP_LOCALLY_CONSTANT_UNIFORM) THEN
  ASM_REWRITE_TAC[FST; UNIT_GROUP; IN_ELIM_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
    REWRITE_TAC[ABELIAN_UNIT_GROUP];
    DISCH_THEN(X_CHOOSE_THEN `u:(B->B)->bool` STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `u:(B->B)->bool`]
                OPEN_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`]
                FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e:B->bool`]
                GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(subfield_generated l e,l) I) SUBSET
    (u:(B->B)->bool)`
  ASSUME_TAC THENL
   [TRANS_TAC SUBSET_TRANS
     `{f | f IN group_carrier(galois_group(k,l) (h:A->B)) /\
           !x. x IN s ==> f x = x}` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; IN_GALOIS_GROUP_INTERMEDIATE] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B)) ==> IMAGE f e = e`
  (LABEL_TAC "im") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `f:B->B`; `k:A ring`; `l:B ring`; `e:B->bool`]
                  GALOIS_GROUP_IMAGE_NORMAL_INTERMEDIATE) THEN
    ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g. f IN group_carrier(galois_group(k,l) (h:A->B)) /\
          g IN group_carrier(galois_group(k,l) h) /\
          (\x. if x IN e then f x else x) = (\x. if x IN e then g x else x)
          ==> (c:(B->B)->B) g = c f`
  (LABEL_TAC "K1") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "right_coset")) (concl th))) THEN
    ASM_REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
    EXISTS_TAC `(g:B->B) o inverse (f:B->B)` THEN
    REWRITE_TAC[(CONJUNCT2 o CONJUNCT2 o CONJUNCT2) GALOIS_GROUP] THEN
    SUBGOAL_THEN `(f:B->B) permutes ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_PERMUTES]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_SMT_TAC[PERMUTES_INVERSES];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      is_binary "SUBSET" (concl th) &&
      rand(concl th) = `u:(B->B)->bool`)) THEN
    ASM_SIMP_TAC[IN_GALOIS_GROUP_INTERMEDIATE] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `g:B->B`;
                     `group_inv (galois_group(k,l) (h:A->B)) f`]
                    GROUP_MUL) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN
      REWRITE_TAC[(CONJUNCT1 o CONJUNCT2 o CONJUNCT2) GALOIS_GROUP;
                  (CONJUNCT2 o CONJUNCT2 o CONJUNCT2) GALOIS_GROUP];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      SUBGOAL_THEN `?z:B. z IN e /\ (f:B->B) z = y` STRIP_ASSUME_TAC THENL
       [USE_THEN "im" (MP_TAC o SPEC `f:B->B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        ASM SET_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      ASM_SIMP_TAC[MATCH_MP PERMUTES_INVERSES
        (ASSUME `(f:B->B) permutes ring_carrier l`)] THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `z:B` o check (fun th ->
        is_eq(concl th) && is_abs(lhs(concl th)))) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:(B->B)->B) I = ring_1 l` ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[GROUP_RID_UNIQUE; UNIT_GROUP]
     `group_mul (unit_group l) (x:B) x = x /\ x IN group_carrier(unit_group l)
      ==> x = ring_1 l`) THEN
    CONJ_TAC THENL
     [USE_THEN "coc" (MP_TAC o SPECL [`I:B->B`; `I:B->B`]) THEN
      REWRITE_TAC[GALOIS_GROUP_I; I_O_ID; I_THM; UNIT_GROUP] THEN
      MESON_TAC[];
      USE_THEN "val" (MP_TAC o SPEC `I:B->B`) THEN
      REWRITE_TAC[GALOIS_GROUP_I; UNIT_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> (c:(B->B)->B) f IN ring_carrier l /\ ~(c f = ring_0 l)`
  (LABEL_TAC "nz") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "val" (fun th -> MP_TAC(MATCH_MP th
     (ASSUME `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`))) THEN
    SIMP_TAC[FIELD_UNIT; ASSUME `field(l:B ring)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> (c:(B->B)->B) f IN e`
  (LABEL_TAC "K2") THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e:B->bool`]
                  FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_FIXED_FIELD] THEN CONJ_TAC THENL
     [USE_THEN "nz" (MP_TAC o SPEC `f:B->B`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `t:B->B`; `k:A ring`; `l:B ring`; `e:B->bool`]
                  IN_GALOIS_GROUP_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:B->B) o (f:B->B) IN
                  group_carrier(galois_group(k,l) (h:A->B))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `t:B->B`; `f:B->B`]
                    GROUP_MUL) THEN
      ASM_REWRITE_TAC[(CONJUNCT2 o CONJUNCT2 o CONJUNCT2) GALOIS_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:(B->B)->B) t = ring_1 l` ASSUME_TAC THENL
     [UNDISCH_TAC `(c:(B->B)->B) I = ring_1 l` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "K1" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[GALOIS_GROUP_I; I_THM; FUN_EQ_THM] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:(B->B)->B) (t o f) = c f` ASSUME_TAC THENL
     [USE_THEN "K1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
      X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      USE_THEN "im" (MP_TAC o SPEC `f:B->B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "coc" (MP_TAC o SPECL [`t:B->B`; `f:B->B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `(t:B->B) ((c:(B->B)->B) f) IN ring_carrier l` MP_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN
      ASM_SIMP_TAC[];
      SIMP_TAC[RING_MUL_LID] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?lft. !t. t IN group_carrier(galois_group(k,subfield_generated l e)
                                   (h:A->B))
               ==> lft t IN group_carrier(galois_group(k,l) h) /\
                   (\x. if x IN e then lft t x else x) = t`
  (X_CHOOSE_THEN `lft:(B->B)->(B->B)` (LABEL_TAC "lft")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `t:B->B` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `IMAGE (\(f:B->B) x. if x IN e then f x else x)
            (group_carrier(galois_group(k,l) (h:A->B))) =
      group_carrier(galois_group(k,subfield_generated l e) h)` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `t:B->B`) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `subfield_generated l (e:B->bool)`;
    `\t:B->B. (c:(B->B)->B) ((lft:(B->B)->(B->B)) t)`] HILBERT_90) THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `t:B->B` THEN DISCH_TAC THEN
      USE_THEN "lft" (MP_TAC o SPEC `t:B->B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "K2" (MP_TAC o SPEC `(lft:(B->B)->(B->B)) t`) THEN
      USE_THEN "nz" (MP_TAC o SPEC `(lft:(B->B)->(B->B)) t`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`t1:B->B`; `t2:B->B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t1:B->B) o (t2:B->B) IN
                  group_carrier(galois_group(k,subfield_generated l e)
                                 (h:A->B))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`galois_group(k,subfield_generated l e) (h:A->B)`;
                     `t1:B->B`; `t2:B->B`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[(CONJUNCT2 o CONJUNCT2 o CONJUNCT2) GALOIS_GROUP];
      ALL_TAC] THEN
    USE_THEN "lft" (MP_TAC o SPEC `t1:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (ASSUME_TAC o GSYM o REWRITE_RULE[FUN_EQ_THM])) THEN
    USE_THEN "lft" (MP_TAC o SPEC `t2:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (ASSUME_TAC o GSYM o REWRITE_RULE[FUN_EQ_THM])) THEN
    USE_THEN "lft" (MP_TAC o SPEC `(t1:B->B) o (t2:B->B)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(lft:(B->B)->(B->B)) t1 o lft t2 IN
      group_carrier(galois_group(k,l) (h:A->B))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`;
                     `(lft:(B->B)->(B->B)) t1`; `(lft:(B->B)->(B->B)) t2`]
                    GROUP_MUL) THEN
      ASM_REWRITE_TAC[(CONJUNCT2 o CONJUNCT2 o CONJUNCT2) GALOIS_GROUP];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(c:(B->B)->B) ((lft:(B->B)->(B->B)) t1 o lft t2)` THEN
    CONJ_TAC THENL
     [USE_THEN "K1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `x:B` THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(lft:(B->B)->(B->B)) t2 x IN e`
       (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "im" (MP_TAC o SPEC `(lft:(B->B)->(B->B)) t2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN ASM SET_TAC[];
      USE_THEN "coc" (MP_TAC o SPECL
        [`(lft:(B->B)->(B->B)) t1`; `(lft:(B->B)->(B->B)) t2`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(c:(B->B)->B) ((lft:(B->B)->(B->B)) t2) IN e`
       (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "K2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)] THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE; FST] THEN
  EXISTS_TAC `b:B` THEN
  SUBGOAL_THEN `(b:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `f:B->B` THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `(c:(B->B)->B) IN
                 EXTENSIONAL(group_carrier(galois_group(k,l) (h:A->B)))` THEN
    REWRITE_TAC[IN_EXTENSIONAL] THEN ASM_SMT_TAC[]] THEN
  SUBGOAL_THEN
   `(\x. if x IN e then (f:B->B) x else x) IN
    group_carrier(galois_group(k,subfield_generated l e) (h:A->B))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "lft" (MP_TAC o SPEC `(\x. if x IN e then (f:B->B) x else x)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(c:(B->B)->B) f =
    c ((lft:(B->B)->(B->B)) (\x. if x IN e then f x else x))`
  SUBST1_TAC THENL
   [USE_THEN "K1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(\x. if x IN e then (f:B->B) x else x)` o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "ring_div")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `field(subfield_generated l (e:B->bool)) /\
    b IN ring_carrier(subfield_generated l e)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; RING_INV_SUBFIELD_GENERATED;
               CONJUNCT2 SUBFIELD_GENERATED]);;

let GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_UNIT_GROUP = prove
 (`!(h:A->B) k l.
        galois_extension(k,l) h
        ==> trivial_group
             (FST(group_continuous_cohomology (galois_group(k,l) h)
                   (krull_topology(k,l) h)
                   (unit_group l,\j x. group_zpow (unit_group l) x j)
                   (\f x. f x) 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k,l) (h:A->B)`;
                 `krull_topology(k,l) (h:A->B)`;
                 `(unit_group l,\j x. group_zpow (unit_group l) x j):
                  B group#(int->B->B)`; `\f x. (f:B->B) x`]
                TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_1) THEN
  ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION;
               DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP;
               GALOIS_CONTINUOUS_CROSSED_HOMOMORPHISMS_UNIT_GROUP]);;

let GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_KUMMER = prove
 (`!(h:A->B) k l n.
        galois_extension(k,l) h
        ==> isomorphic_module integer_ring
             (group_continuous_cohomology (galois_group(k,l) h)
               (krull_topology(k,l) h)
               (kummer_roots (unit_group l,\j x. group_zpow
                              (unit_group l) x j) n)
               (\f x. f x) 1,
              quotient_module
               (subgroup_generated (unit_group l)
                 (group_invariants (galois_group(k,l) h)
                    (unit_group l,\j x. group_zpow (unit_group l) x j)
                    (\f x. f x) INTER
                  group_image (unit_group l,unit_group l)
                   (\x. ring_pow l x n)),
                \j x. group_zpow (unit_group l) x j)
               (IMAGE (\x. ring_pow l x n)
                 (group_invariants (galois_group(k,l) h)
                    (unit_group l,\j x. group_zpow (unit_group l) x j)
                    (\f x. f x))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k,l) (h:A->B)`;
                 `krull_topology(k,l) (h:A->B)`;
                 `(unit_group l,\j x. group_zpow (unit_group l) x j):
                  B group#(int->B->B)`;
                 `\f x. (f:B->B) x`; `n:num`]
                GROUP_CONTINUOUS_COHOMOLOGY_1_KUMMER) THEN
  ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION;
               DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP;
               GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_UNIT_GROUP;
               FST; SND; UNIT_GROUP_POW]);;

let GROUP_INVARIANTS_GALOIS_UNIT_GROUP = prove
 (`!(h:A->B) k l.
        galois_extension(k,l) h
        ==> group_invariants (galois_group(k,l) h)
              (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x. f x) =
            IMAGE h (ring_carrier k DELETE ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
                FIXED_FIELD_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[EXTENSION; IN_FIXED_FIELD; IN_IMAGE] THEN DISCH_TAC THEN
  REWRITE_TAC[group_invariants; FST; UNIT_GROUP; IN_ELIM_THM; IN_IMAGE;
              IN_DELETE] THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN X_GEN_TAC `y:B` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN
  SUBGOAL_THEN `(h:A->B)(ring_0 k) = ring_0 l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_0]);;

let GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_KUMMER_ROOTS = prove
 (`!(h:A->B) k l n.
        galois_extension(k,l) h /\ ~(n = 0) /\
        (!a. a IN ring_carrier k /\ ~(a = ring_0 k)
             ==> ?b. b IN ring_carrier l /\ ring_pow l b n = h a)
        ==> isomorphic_module integer_ring
             (group_continuous_cohomology (galois_group(k,l) h)
               (krull_topology(k,l) h)
               (kummer_roots (unit_group l,\j x. group_zpow
                              (unit_group l) x j) n)
               (\f x. f x) 1,
              quotient_module
               (subgroup_generated (unit_group l)
                  (IMAGE h (ring_carrier k DELETE ring_0 k)),
                \j x. group_zpow (unit_group l) x j)
               (IMAGE (\x. ring_pow l x n)
                  (IMAGE h (ring_carrier k DELETE ring_0 k))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`]
                GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_KUMMER) THEN
  ASM_SIMP_TAC[GROUP_INVARIANTS_GALOIS_UNIT_GROUP] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier k DELETE ring_0 k) INTER
    group_image (unit_group l,unit_group l) (\x. ring_pow l x n) =
    IMAGE h (ring_carrier k DELETE ring_0 k)`
  (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[SET_RULE `(s:B->bool) INTER t = s <=> s SUBSET t`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DELETE; group_image; IN_IMAGE] THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `ring_pow l (ring_0 l) n = (h:A->B) a` THEN
  ASM_REWRITE_TAC[RING_POW_ZERO] THEN
  ASM_SMT_TAC[ring_monomorphism; RING_HOMOMORPHISM_0; RING_0]);;

(* ------------------------------------------------------------------------- *)
(* Kummer theory in degree 2 (Serre, Local Fields, Chap. X, section 4).      *)
(* The map x |-> x^n, a G-module endomorphism, induces the n-th power on     *)
(* H^n_cont (contcohomology.ml's GROUP_MODULE_HOMOMORPHISM_POW and           *)
(* GROUP_CONTINUOUS_COHOMOLOGY_MAP_POW). If x |-> x^n is onto M then         *)
(* kummer_powers M n = M (KUMMER_POWERS_DIVISIBLE), and when also            *)
(* H^1_cont(G,M) is trivial the long exact sequence of the Kummer sequence   *)
(* makes H^2_cont(G,mu_n) -> H^2_cont(G,M) injective with image the          *)
(* n-torsion of H^2_cont(G,M) (GROUP_CONTINUOUS_COHOMOLOGY_2_KUMMER). By     *)
(* Hilbert 90 this holds for H^2_cont(G,mu_n(L)) -> H^2_cont(G,L^x) for a    *)
(* Galois extension in which every element of L^x is an n-th power           *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_2_GALOIS_KUMMER), in particular for L        *)
(* algebraically closed                                                      *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_2_GALOIS_KUMMER_ALGEBRAICALLY_CLOSED). Over  *)
(* an algebraically closed L every class of H^2_cont(Gal(L/k),mu_n) is       *)
(* killed by n (GALOIS_KUMMER_ROOTS_COHOMOLOGY_2_POW).                       *)
(* ------------------------------------------------------------------------- *)

let KUMMER_POWERS_DIVISIBLE = prove
 (`!(M:B group#(A->B->B)) n.
        (!y. y IN group_carrier(FST M)
             ==> ?x. x IN group_carrier(FST M) /\ group_pow (FST M) x n = y)
        ==> kummer_powers M n = M`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[kummer_powers; group_image] THEN
  SUBGOAL_THEN
   `IMAGE (\x. group_pow (FST(M:B group#(A->B->B))) x n)
          (group_carrier(FST M)) = group_carrier(FST M)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[GROUP_POW];
    REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; PAIR]]);;

let GROUP_CONTINUOUS_COHOMOLOGY_2_KUMMER = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n.
        profinite_group G top /\ discrete_group_module r G top M act /\
        trivial_group(FST(group_continuous_cohomology G top M act 1)) /\
        (!y. y IN group_carrier(FST M)
             ==> ?x. x IN group_carrier(FST M) /\ group_pow (FST M) x n = y)
        ==> module_monomorphism r
             (group_continuous_cohomology G top (kummer_roots M n) act 2,
              group_continuous_cohomology G top M act 2)
             (group_continuous_cohomology_map G top M act 2 (\x. x)) /\
            IMAGE (group_continuous_cohomology_map G top M act 2 (\x. x))
                  (group_carrier(FST(group_continuous_cohomology G top
                                       (kummer_roots M n) act 2))) =
            {y | y IN group_carrier
                        (FST(group_continuous_cohomology G top M act 2)) /\
                 group_pow (FST(group_continuous_cohomology G top M act 2))
                   y n =
                 group_id(FST(group_continuous_cohomology G top M act 2))}`,
  let mentions s tm =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s)) tm in
  let head s tm =
    try fst(dest_const(fst(strip_comb tm))) = s with Failure _ -> false in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `n:num`] KUMMER_SHORT_EXACT_SEQUENCE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `n:num`]
                KUMMER_DISCRETE_GROUP_MODULE) THEN
  ASM_SIMP_TAC[KUMMER_POWERS_DIVISIBLE] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `kummer_roots (M:B group#(A->B->B)) n`; `act:K->B->B`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `\x:B. x`; `\x. group_pow (FST(M:B group#(A->B->B))) x n`]
                GROUP_CONTINUOUS_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `SUC 1`)
    (MP_TAC o SPEC `1` o CONJUNCT1 o CONJUNCT2)) THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN; ARITH_RULE `SUC 1 = 2`] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_KERNEL_GEN] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:((num->K)->B)->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:((num->K)->B)->bool` o
      GEN_REWRITE_RULE I [EXTENSION] o check (fun th ->
        is_eq(concl th) &&
        mentions "group_continuous_connecting_map" (lhs(concl th)))) THEN
    ASM_REWRITE_TAC[group_image; group_kernel; IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:((num->K)->B)->bool` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `trivial_group(FST(group_continuous_cohomology G (top:K topology)
        (M:B group#(A->B->B)) (act:K->B->B) 1))` THEN
    REWRITE_TAC[trivial_group] THEN DISCH_THEN(fun th ->
      UNDISCH_TAC `(z:((num->K)->B)->bool) IN group_carrier(FST
        (group_continuous_cohomology G (top:K topology)
          (M:B group#(A->B->B)) (act:K->B->B) 1))` THEN
      REWRITE_TAC[th; IN_SING]) THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
                  MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> head "module_homomorphism" (concl th) &&
        mentions "group_continuous_connecting_map" (concl th))) THEN
    ASM_SIMP_TAC[group_homomorphism];
    FIRST_X_ASSUM(SUBST1_TAC o REWRITE_RULE[group_image] o check (fun th ->
      is_eq(concl th) && head "group_image" (lhs(concl th)) &&
      not(mentions "group_continuous_connecting_map" (lhs(concl th))))) THEN
    REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `y:((num->K)->B)->bool` THEN
    ASM_CASES_TAC
     `(y:((num->K)->B)->bool) IN
      group_carrier(FST(group_continuous_cohomology G (top:K topology)
        (M:B group#(A->B->B)) (act:K->B->B) 2))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `2`; `n:num`;
                   `y:((num->K)->B)->bool`]
                  GROUP_CONTINUOUS_COHOMOLOGY_MAP_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let GROUP_CONTINUOUS_COHOMOLOGY_2_GALOIS_KUMMER = prove
 (`!(h:A->B) k l n.
        galois_extension(k,l) h /\ ~(n = 0) /\
        (!y. y IN ring_carrier l /\ ~(y = ring_0 l)
             ==> ?x. x IN ring_carrier l /\ ring_pow l x n = y)
        ==> module_monomorphism integer_ring
             (group_continuous_cohomology (galois_group(k,l) h)
               (krull_topology(k,l) h)
               (kummer_roots (unit_group l,\j x. group_zpow
                              (unit_group l) x j) n)
               (\f x. f x) 2,
              group_continuous_cohomology (galois_group(k,l) h)
               (krull_topology(k,l) h)
               (unit_group l,\j x. group_zpow (unit_group l) x j)
               (\f x. f x) 2)
             (group_continuous_cohomology_map (galois_group(k,l) h)
               (krull_topology(k,l) h)
               (unit_group l,\j x. group_zpow (unit_group l) x j)
               (\f x. f x) 2 (\x. x)) /\
            IMAGE (group_continuous_cohomology_map (galois_group(k,l) h)
                    (krull_topology(k,l) h)
                    (unit_group l,\j x. group_zpow (unit_group l) x j)
                    (\f x. f x) 2 (\x. x))
                  (group_carrier(FST(group_continuous_cohomology
                    (galois_group(k,l) h) (krull_topology(k,l) h)
                    (kummer_roots (unit_group l,\j x. group_zpow
                                   (unit_group l) x j) n)
                    (\f x. f x) 2))) =
            {y | y IN group_carrier(FST(group_continuous_cohomology
                        (galois_group(k,l) h) (krull_topology(k,l) h)
                        (unit_group l,\j x. group_zpow (unit_group l) x j)
                        (\f x. f x) 2)) /\
                 group_pow (FST(group_continuous_cohomology
                        (galois_group(k,l) h) (krull_topology(k,l) h)
                        (unit_group l,\j x. group_zpow (unit_group l) x j)
                        (\f x. f x) 2)) y n =
                 group_id(FST(group_continuous_cohomology
                        (galois_group(k,l) h) (krull_topology(k,l) h)
                        (unit_group l,\j x. group_zpow (unit_group l) x j)
                        (\f x. f x) 2))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_2_KUMMER THEN
  ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION;
               DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP;
               GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_UNIT_GROUP] THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  ASM_SIMP_TAC[UNIT_GROUP; UNIT_GROUP_POW; IN_ELIM_THM; FIELD_UNIT] THEN
  X_GEN_TAC `y:B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `ring_pow l x n = (y:B)` THEN
  ASM_SIMP_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[]);;

let GROUP_CONTINUOUS_COHOMOLOGY_2_GALOIS_KUMMER_ALGEBRAICALLY_CLOSED = prove
 (`!(h:A->B) k l n.
        galois_extension(k,l) h /\ algebraically_closed_field l /\ ~(n = 0)
        ==> module_monomorphism integer_ring
             (group_continuous_cohomology (galois_group(k,l) h)
               (krull_topology(k,l) h)
               (kummer_roots (unit_group l,\j x. group_zpow
                              (unit_group l) x j) n)
               (\f x. f x) 2,
              group_continuous_cohomology (galois_group(k,l) h)
               (krull_topology(k,l) h)
               (unit_group l,\j x. group_zpow (unit_group l) x j)
               (\f x. f x) 2)
             (group_continuous_cohomology_map (galois_group(k,l) h)
               (krull_topology(k,l) h)
               (unit_group l,\j x. group_zpow (unit_group l) x j)
               (\f x. f x) 2 (\x. x)) /\
            IMAGE (group_continuous_cohomology_map (galois_group(k,l) h)
                    (krull_topology(k,l) h)
                    (unit_group l,\j x. group_zpow (unit_group l) x j)
                    (\f x. f x) 2 (\x. x))
                  (group_carrier(FST(group_continuous_cohomology
                    (galois_group(k,l) h) (krull_topology(k,l) h)
                    (kummer_roots (unit_group l,\j x. group_zpow
                                   (unit_group l) x j) n)
                    (\f x. f x) 2))) =
            {y | y IN group_carrier(FST(group_continuous_cohomology
                        (galois_group(k,l) h) (krull_topology(k,l) h)
                        (unit_group l,\j x. group_zpow (unit_group l) x j)
                        (\f x. f x) 2)) /\
                 group_pow (FST(group_continuous_cohomology
                        (galois_group(k,l) h) (krull_topology(k,l) h)
                        (unit_group l,\j x. group_zpow (unit_group l) x j)
                        (\f x. f x) 2)) y n =
                 group_id(FST(group_continuous_cohomology
                        (galois_group(k,l) h) (krull_topology(k,l) h)
                        (unit_group l,\j x. group_zpow (unit_group l) x j)
                        (\f x. f x) 2))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_2_GALOIS_KUMMER THEN
  ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT]);;

let GALOIS_KUMMER_ROOTS_COHOMOLOGY_2_POW = prove
 (`!(h:A->B) k l n x.
     galois_extension(k,l) h /\ algebraically_closed_field l /\ ~(n = 0) /\
     x IN group_carrier(FST(group_continuous_cohomology (galois_group(k,l) h)
                            (krull_topology(k,l) h)
            (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) n)
              (\f x. f x) 2))
     ==> group_pow (FST(group_continuous_cohomology (galois_group(k,l) h)
                        (krull_topology(k,l) h)
            (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) n)
              (\f x. f x) 2)) x n =
         group_id (FST(group_continuous_cohomology (galois_group(k,l) h)
                       (krull_topology(k,l) h)
            (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) n)
              (\f x. f x) 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_2_GALOIS_KUMMER_ALGEBRAICALLY_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
             (MP_TAC o MATCH_MP MODULE_MONOMORPHISM_IMP_GROUP_MONOMORPHISM)
                             (LABEL_TAC "IM")) THEN
  REWRITE_TAC[group_monomorphism] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[GROUP_ID] THEN ASM_SIMP_TAC[GROUP_POW] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_HOMOMORPHISM_OF_ID th]) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]) THEN
  SUBGOAL_THEN
   `group_continuous_cohomology_map (galois_group(k,l) h)
    (krull_topology(k,l) h)
      (unit_group (l:B ring),\j x. group_zpow (unit_group l) x j) (\f x. f x) 2
        (\x. x) (x:((num->B->B)->B)->bool) IN
    IMAGE (group_continuous_cohomology_map (galois_group(k,l) (h:A->B))
           (krull_topology(k,l) h)
      (unit_group l,\j x. group_zpow (unit_group l) x j) (\f x. f x) 2 (\x. x))
      (group_carrier(FST(group_continuous_cohomology (galois_group(k,l) h)
                         (krull_topology(k,l) h)
            (kummer_roots (unit_group l,\j x. group_zpow (unit_group l) x j) n)
              (\f x. f x) 2)))`
  MP_TAC THENL [MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
                ALL_TAC] THEN
  USE_THEN "IM" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]);;
