(* ========================================================================= *)
(* The ribbon-graph layer and the component-group vocabulary that it uses:   *)
(* integer functions on the edges, the width pairing, and the two component  *)
(* groups as Z-modules.                                                      *)
(*                                                                           *)
(* Representation: the edges and the vertices are sets E:K->bool and         *)
(* V:L->bool, with FINITE hypotheses. The integer functions on the edges are *)
(* free_module integer_ring E, whose elements are the functions K->int that  *)
(* are EXTENSIONAL on E; submodules, duals and quotients are submodule,      *)
(* dual_module and quotient_module (Library/modules.ml). Degeneracy data are *)
(* a triple (a,b,w) with degeneracy_data E V (a,b,w) (widths w e >= 1). An   *)
(* integer matrix indexed by E is a function M:K->K->int, applied by         *)
(* int_matrix_apply E M; a family indexed by the primes is a function on     *)
(* num, used at primes only.                                                 *)
(*                                                                           *)
(* Constants: int_matrix_apply, character_lattice, width_pairing,            *)
(* character_component_group, degeneracy_data, degeneracy_pushforward,       *)
(* ribbon_kernel, ribbon_gram, ribbon_component_group, ribbon_hecke_data and *)
(* ribbon_matching.                                                          *)
(*                                                                           *)
(* Main results: the character lattice and the ribbon kernel are submodules  *)
(* (SUBMODULE_CHARACTER_LATTICE, SUBMODULE_RIBBON_KERNEL), the ribbon kernel *)
(* lies in the character lattice (RIBBON_KERNEL_SUBSET_CHARACTER_LATTICE)    *)
(* since pushforward keeps the sum (ISUM_DEGENERACY_PUSHFORWARD); the width  *)
(* pairing is symmetric and bilinear (WIDTH_PAIRING_SYM,                     *)
(* MODULE_HOMOMORPHISM_WIDTH_PAIRING); the Gram maps are module              *)
(* homomorphisms into the duals with submodules as images                    *)
(* (MODULE_HOMOMORPHISM_WIDTH_PAIRING_DUAL,                                  *)
(* SUBMODULE_WIDTH_PAIRING_DUAL_IMAGE), so both component groups are         *)
(* Z-modules (MODULE_CHARACTER_COMPONENT_GROUP,                              *)
(* MODULE_RIBBON_COMPONENT_GROUP); pushforwards and integer matrices act     *)
(* linearly, and the Hecke matrices preserve the ribbon kernel               *)
(* (RIBBON_HECKE_DATA_KERNEL_STABLE).                                        *)
(*                                                                           *)
(* The quotient map onto the component group, character_component_proj, a    *)
(* module epimorphism (MODULE_EPIMORPHISM_CHARACTER_COMPONENT_PROJ).         *)
(*                                                                           *)
(* The character lattice is free of rank CARD E - 1                          *)
(* (CHARACTER_LATTICE_FREE_AND_FINRANK_EQ) by the restriction                *)
(* isomorphism MODULE_ISOMORPHISM_CHARACTER_LATTICE_RESTRICTION, and for     *)
(* pairwise coprime widths the class of x |-> w s0 * x s0 generates the      *)
(* component group (CHARACTER_COMPONENT_GROUP_GENERATED_COORD). The rank     *)
(* uses Library/pidmodules.ml (needs line below).                            *)
(*                                                                           *)
(* When every width is 1, 2 or 3, with at most one point of width 2 and at   *)
(* most one of width 3, the component group is cyclic                        *)
(* (CYCLIC_CHARACTER_COMPONENT_GROUP_OF_WIDTHS), by                          *)
(* CHARACTER_COMPONENT_GROUP_GENERATED_COORD; and when every width is        *)
(* positive it is finite (FINITE_CHARACTER_COMPONENT_GROUP), with no         *)
(* Kirchhoff count.                                                          *)
(*                                                                           *)
(* When every width is 1, 2 or 3, with at most one point of width 2 and at   *)
(* most one of width 3, and the widths satisfy the mass formula sum of 1/w   *)
(* = (p - 1)/12, the Kirchhoff count (the sum over the points of the         *)
(* product of the other widths) is (p - 1) DIV gcd(p - 1,12)                 *)
(* (KIRCHHOFF_COUNT_EQ_EISENSTEIN_NUMERATOR_OF_MASS_FORMULA).                *)
(*                                                                           *)
(* Uses: Library/modules.ml and Library/isum.ml.                             *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 33 theorems of this file are kept.  *)

needs "Library/modules.ml";;
needs "Library/pidmodules.ml";;
needs "Library/isum.ml";;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas: the free Z-module on a set and sums.                      *)
(* ------------------------------------------------------------------------- *)

(* The components of free_module integer_ring E.                             *)
let FREE_MODULE_INTEGER_RING = prove
 (`!(E:K->bool).
        group_carrier(FST(free_module integer_ring E)) =
          {x | EXTENSIONAL E x /\ FINITE {i | i IN E /\ ~(x i = &0)}} /\
        group_id(FST(free_module integer_ring E)) = RESTRICTION E (\i. &0) /\
        group_inv(FST(free_module integer_ring E)) =
          (\x. RESTRICTION E (\i. --(x i))) /\
        group_mul(FST(free_module integer_ring E)) =
          (\x y. RESTRICTION E (\i. x i + y i)) /\
        SND(free_module integer_ring E) =
          (\a x. RESTRICTION E (\i. a * x i))`,
  REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
              INTEGER_RING; IN_CARTESIAN_PRODUCT; IN_UNIV]);;

(* On a finite set every extensional function is in the free module.         *)
let IN_FREE_MODULE_INTEGER_RING = prove
 (`!(E:K->bool) x.
        FINITE E
        ==> (x IN group_carrier(FST(free_module integer_ring E)) <=>
             EXTENSIONAL E x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FREE_MODULE_INTEGER_RING; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[FINITE_RESTRICT]);;

(* The submodule generated by a submodule N of the free module: carrier N,   *)
(* with the operations of the free module.                                   *)
let SUBMODULE_GENERATED_FREE_MODULE_INTEGER_RING = prove
 (`!(E:K->bool) N.
        submodule integer_ring (free_module integer_ring E) N
        ==> group_carrier(FST(submodule_generated integer_ring
                               (free_module integer_ring E) N)) = N /\
            group_mul(FST(submodule_generated integer_ring
                               (free_module integer_ring E) N)) =
            group_mul(FST(free_module integer_ring E)) /\
            SND(submodule_generated integer_ring (free_module integer_ring E)
                               N) =
            SND(free_module integer_ring E)`,
  SIMP_TAC[CARRIER_SUBMODULE_GENERATED; MODULE_FREE_MODULE; SUBMODULE_GENERATED;
           MODULE_SPAN_EQ_SELF]);;

(* The sum over E is Z-linear.                                               *)
let MODULE_HOMOMORPHISM_ISUM = prove
 (`!(E:K->bool).
        FINITE E
        ==> module_homomorphism integer_ring
             (free_module integer_ring E,ring_module integer_ring) (isum E)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
              RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
              FREE_MODULE_INTEGER_RING; INTEGER_RING; SUBSET; IN_UNIV] THEN
  ASM_SIMP_TAC[ISUM_RESTRICTION; ISUM_0; ISUM_NEG; ISUM_ADD; ISUM_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* The constants.                                                            *)
(* ------------------------------------------------------------------------- *)

(* The character lattice: the edge functions with sum 0.                    *)
let character_lattice = new_definition
 `character_lattice (E:K->bool) =
        {x | x IN group_carrier(FST(free_module integer_ring E)) /\
             isum E x = &0}`;;

(* The width pairing: (x,y) |-> sum over E of w e * x e * y e.               *)
let width_pairing = new_definition
 `width_pairing (E:K->bool) (w:K->num) (x:K->int) (y:K->int) =
        isum E (\e. &(w e) * x e * y e)`;;

(* The component group: the dual of the character lattice modulo the image   *)
(* of the Gram map, x |-> width_pairing w x restricted to the character      *)
(* lattice.                                                                  *)
let character_component_group = new_definition
 `character_component_group (E:K->bool) (w:K->num) =
        quotient_module
         (dual_module integer_ring
           (submodule_generated integer_ring (free_module integer_ring E)
              (character_lattice E)))
         {RESTRICTION (character_lattice E) (\y. width_pairing E w x y) |x|
          x IN character_lattice E}`;;

(* ------------------------------------------------------------------------- *)
(* The width pairing and the Gram maps.                                      *)
(* ------------------------------------------------------------------------- *)

let WIDTH_PAIRING_SYM = prove
 (`!(E:K->bool) w x y. width_pairing E w x y = width_pairing E w y x`,
  REWRITE_TAC[width_pairing] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* The width pairing is linear in its first argument (a                      *)
(* bilinear map).                                                            *)
let MODULE_HOMOMORPHISM_WIDTH_PAIRING = prove
 (`!(E:K->bool) w y.
        FINITE E
        ==> module_homomorphism integer_ring
             (free_module integer_ring E,ring_module integer_ring)
             (\x. width_pairing E w x y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
              RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
              FREE_MODULE_INTEGER_RING; INTEGER_RING; SUBSET; IN_UNIV] THEN
  REWRITE_TAC[width_pairing] THEN REPEAT STRIP_TAC THEN
  TRY(MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `isum E (\e:K. &0)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[RESTRICTION_DEFINED] THEN
        INT_ARITH_TAC;
        REWRITE_TAC[ISUM_0]] THEN NO_TAC) THEN
  ASM_SIMP_TAC[GSYM ISUM_NEG; GSYM ISUM_ADD; GSYM ISUM_LMUL] THEN
  MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[RESTRICTION_DEFINED] THEN
  INT_ARITH_TAC);;

(* and in its second.                                                        *)
let MODULE_HOMOMORPHISM_WIDTH_PAIRING_RIGHT = prove
 (`!(E:K->bool) w x.
        FINITE E
        ==> module_homomorphism integer_ring
             (free_module integer_ring E,ring_module integer_ring)
             (\y. width_pairing E w x y)`,
  ONCE_REWRITE_TAC[WIDTH_PAIRING_SYM] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_WIDTH_PAIRING]);;

(* For a submodule N, x |-> (y |-> width_pairing E w x y on N) is a module   *)
(* homomorphism from N into its dual.                                        *)
let MODULE_HOMOMORPHISM_WIDTH_PAIRING_DUAL = prove
 (`!(E:K->bool) w N.
        FINITE E /\ submodule integer_ring (free_module integer_ring E) N
        ==> module_homomorphism integer_ring
             (submodule_generated integer_ring (free_module integer_ring E) N,
              dual_module integer_ring
               (submodule_generated integer_ring (free_module integer_ring E)
                  N))
             (\x. RESTRICTION N (\y. width_pairing E w x y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module integer_ring (submodule_generated integer_ring
                           (free_module integer_ring (E:K->bool)) N)`
  ASSUME_TAC THENL
   [SIMP_TAC[MODULE_SUBMODULE_GENERATED; MODULE_FREE_MODULE]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    SUBMODULE_GENERATED_FREE_MODULE_INTEGER_RING) THEN
  UNDISCH_TAC
   `submodule integer_ring (free_module integer_ring (E:K->bool)) N` THEN
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of; SUBSET] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; INTEGER_RING; IN_UNIV] THEN
  MP_TAC(ISPECL [`E:K->bool`; `w:K->num`]
    MODULE_HOMOMORPHISM_WIDTH_PAIRING) THEN
  MP_TAC(ISPECL [`E:K->bool`; `w:K->num`]
    MODULE_HOMOMORPHISM_WIDTH_PAIRING_RIGHT) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
                  RING_MODULE_FST_SND; RING_ADDITIVE_GROUP; INTEGER_RING] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION_DEFINED; IN_UNIV;
               INTEGER_RING]);;

(* Its image is a submodule of the dual.                                     *)
let SUBMODULE_WIDTH_PAIRING_DUAL_IMAGE = prove
 (`!(E:K->bool) w N.
        FINITE E /\ submodule integer_ring (free_module integer_ring E) N
        ==> submodule integer_ring
             (dual_module integer_ring
               (submodule_generated integer_ring (free_module integer_ring E)
                  N))
             (IMAGE (\x. RESTRICTION N (\y. width_pairing E w x y)) N)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP SUBMODULE_GENERATED_FREE_MODULE_INTEGER_RING) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
    [GSYM(CONJUNCT1 th)]) THEN
  MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `submodule_generated integer_ring
                (free_module integer_ring (E:K->bool)) N` THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_WIDTH_PAIRING_DUAL; MODULE_DUAL_MODULE;
               MODULE_SUBMODULE_GENERATED; MODULE_FREE_MODULE] THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `FST(submodule_generated integer_ring
          (free_module integer_ring (E:K->bool)) N)`;
    `SND(submodule_generated integer_ring
          (free_module integer_ring (E:K->bool)) N)`] SUBMODULE_CARRIER) THEN
  SIMP_TAC[PAIR; MODULE_SUBMODULE_GENERATED; MODULE_FREE_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* The character lattice and its component group.                            *)
(* ------------------------------------------------------------------------- *)

let IN_CHARACTER_LATTICE = prove
 (`!(E:K->bool) x.
        x IN character_lattice E <=>
        x IN group_carrier(FST(free_module integer_ring E)) /\ isum E x = &0`,
  REWRITE_TAC[character_lattice; IN_ELIM_THM]);;

(* The character lattice is a submodule.                                     *)
let SUBMODULE_CHARACTER_LATTICE = prove
 (`!(E:K->bool).
        FINITE E
        ==> submodule integer_ring (free_module integer_ring E)
                      (character_lattice E)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `FST(free_module integer_ring (E:K->bool))`;
                 `SND(free_module integer_ring (E:K->bool))`;
                 `ring_additive_group integer_ring`; `ring_mul integer_ring`;
                 `isum (E:K->bool)`; `{ring_0 integer_ring}`]
         SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
  REWRITE_TAC[PAIR; GSYM ring_module] THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_RING_MODULE;
               MODULE_HOMOMORPHISM_ISUM] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `ring_additive_group integer_ring`;
                   `ring_mul integer_ring`] SUBMODULE_TRIVIAL) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_CHARACTER_LATTICE; IN_ELIM_THM; IN_SING;
                INTEGER_RING]]);;

let CHARACTER_LATTICE_SUBMODULE_GENERATED = prove
 (`!(E:K->bool).
        FINITE E
        ==> group_carrier(FST(submodule_generated integer_ring
                               (free_module integer_ring E)
                               (character_lattice E))) =
            character_lattice E /\
            group_mul(FST(submodule_generated integer_ring
                               (free_module integer_ring E)
                               (character_lattice E))) =
            group_mul(FST(free_module integer_ring E)) /\
            SND(submodule_generated integer_ring (free_module integer_ring E)
                               (character_lattice E)) =
            SND(free_module integer_ring E)`,
  SIMP_TAC[CARRIER_SUBMODULE_GENERATED; MODULE_FREE_MODULE; SUBMODULE_GENERATED;
           MODULE_SPAN_EQ_SELF; SUBMODULE_CHARACTER_LATTICE]);;

(* The quotient map from the dual of the character lattice onto              *)
(* character_component_group E w, the right coset map of the image of the    *)
(* Gram map.                                                                 *)
let character_component_proj = new_definition
 `character_component_proj (E:K->bool) (w:K->num) =
        right_coset
         (FST(dual_module integer_ring
               (submodule_generated integer_ring (free_module integer_ring E)
                  (character_lattice E))))
         {RESTRICTION (character_lattice E) (\y. width_pairing E w x y) |x|
          x IN character_lattice E}`;;

(* The quotient map onto the component group is a module epimorphism.        *)
let MODULE_EPIMORPHISM_CHARACTER_COMPONENT_PROJ = prove
 (`!(E:K->bool) (w:K->num).
        FINITE E
        ==> module_epimorphism integer_ring
             (dual_module integer_ring
               (submodule_generated integer_ring (free_module integer_ring E)
                  (character_lattice E)),
              character_component_group E w)
             (character_component_proj E w)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[character_component_group; character_component_proj] THEN
  MATCH_MP_TAC(prove
   (`!r (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n
        ==> module_epimorphism r (M,quotient_module M n)
                               (right_coset (FST M) n)`,
    REWRITE_TAC[FORALL_PAIR_THM; MODULE_EPIMORPHISM_RIGHT_COSET])) THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_SUBMODULE_GENERATED;
               MODULE_FREE_MODULE; SIMPLE_IMAGE] THEN
  MATCH_MP_TAC SUBMODULE_WIDTH_PAIRING_DUAL_IMAGE THEN
  ASM_SIMP_TAC[SUBMODULE_CHARACTER_LATTICE]);;

(* The restriction to E DELETE e0 (e0 IN E) is an isomorphism of the         *)
(* character lattice onto the free module on E DELETE e0: the value at e0    *)
(* of a lattice element is minus the sum of the others.                      *)
let MODULE_ISOMORPHISM_CHARACTER_LATTICE_RESTRICTION = prove
 (`!(E:K->bool) e0.
        FINITE E /\ e0 IN E
        ==> module_isomorphism integer_ring
             (submodule_generated integer_ring (free_module integer_ring E)
                (character_lattice E),
              free_module integer_ring (E DELETE e0))
             (RESTRICTION (E DELETE e0))`,
  let ext = prove
   (`!s (f:A->B). EXTENSIONAL s f <=> !x. ~(x IN s) ==> f x = ARB`,
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM IN] THEN
    REWRITE_TAC[IN_EXTENSIONAL])
  and rie = REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL
  and mi = prove
   (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
          module_isomorphism r (M,N) f <=>
          module_homomorphism r (M,N) f /\ group_isomorphism (FST M,FST N) f`,
    REWRITE_TAC[FORALL_PAIR_THM; module_isomorphism]) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_CHARACTER_LATTICE) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP
    SUBMODULE_GENERATED_FREE_MODULE_INTEGER_RING) THEN
  ASM_REWRITE_TAC[mi; MODULE_HOMOMORPHISM_GEN; GROUP_ISOMORPHISM;
                  GROUP_HOMOMORPHISM; FREE_MODULE_INTEGER_RING;
                  INTEGER_RING; IN_UNIV] THEN
  REWRITE_TAC[IN_CHARACTER_LATTICE; FREE_MODULE_INTEGER_RING;
              IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [(REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; rie] THEN
     REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
     EXISTS_TAC `E:K->bool` THEN
     ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; IN_DELETE]);
    (REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
     X_GEN_TAC `i:K` THEN REWRITE_TAC[RESTRICTION; IN_DELETE] THEN
     ASM_CASES_TAC `(i:K) IN E` THEN ASM_REWRITE_TAC[] THEN
     ASM_CASES_TAC `i:K = e0` THEN ASM_REWRITE_TAC[]);
    (REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
     X_GEN_TAC `i:K` THEN REWRITE_TAC[RESTRICTION; IN_DELETE] THEN
     ASM_CASES_TAC `(i:K) IN E` THEN ASM_REWRITE_TAC[] THEN
     ASM_CASES_TAC `i:K = e0` THEN ASM_REWRITE_TAC[]);
    (REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; rie] THEN
     REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
     EXISTS_TAC `E:K->bool` THEN
     ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; IN_DELETE]);
    (REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
     X_GEN_TAC `i:K` THEN REWRITE_TAC[RESTRICTION; IN_DELETE] THEN
     ASM_CASES_TAC `(i:K) IN E` THEN ASM_REWRITE_TAC[] THEN
     ASM_CASES_TAC `i:K = e0` THEN ASM_REWRITE_TAC[]);
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_CHARACTER_LATTICE;
                       FREE_MODULE_INTEGER_RING] THEN
    X_GEN_TAC `y:K->int` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:K->int` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[rie] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `E:K->bool` THEN ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; IN_DELETE];
      STRIP_TAC THEN
      EXISTS_TAC `RESTRICTION E (\i. if i = e0 then --(isum (E DELETE e0) y)
                                     else (y:K->int) i)` THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_DELETE] THEN
        X_GEN_TAC `i:K` THEN
        UNDISCH_TAC `EXTENSIONAL (E DELETE e0) (y:K->int)` THEN
        REWRITE_TAC[ext; IN_DELETE] THEN DISCH_THEN(MP_TAC o SPEC `i:K`) THEN
        ASM_CASES_TAC `(i:K) IN E` THEN ASM_CASES_TAC `i:K = e0` THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[rie];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `E:K->bool` THEN
        ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
        REWRITE_TAC[ISUM_RESTRICTION] THEN
        MP_TAC(ISPECL [`\i:K. if i = e0 then --isum (E DELETE e0) y
                              else (y:K->int) i`; `E:K->bool`; `e0:K`]
                 ISUM_DELETE) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `isum (E DELETE e0) (\i:K. if i = e0
                       then --isum (E DELETE e0) y else (y:K->int) i) =
                      isum (E DELETE e0) y` SUBST1_TAC THENL
         [MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[IN_DELETE]; INT_ARITH_TAC]]];
    REPEAT GEN_TAC THEN REWRITE_TAC[ext] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!i:K. i IN E DELETE e0 ==> (x:K->int) i = y i`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `i:K`) THEN ASM_REWRITE_TAC[RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN `isum (E DELETE e0) x = isum (E DELETE e0) (y:K->int)` MP_TAC
    THENL [MATCH_MP_TAC ISUM_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`x:K->int`; `E:K->bool`; `e0:K`] ISUM_DELETE) THEN
    MP_TAC(ISPECL [`y:K->int`; `E:K->bool`; `e0:K`] ISUM_DELETE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
    ASM_CASES_TAC `i:K = e0` THENL
     [UNDISCH_TAC `isum (E DELETE e0) x = isum (E DELETE e0) (y:K->int)` THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ASM_CASES_TAC `(i:K) IN E` THEN ASM_SMT_TAC[IN_DELETE]]]);;

(* The component group is finite when every width is positive.               *)
(* With N = w e * u e a common multiple of the widths and k = N * (sum of    *)
(* the u e), every character is congruent, modulo the image of the Gram map, *)
(* to an integer combination of the coordinates with coefficients in [0,k):  *)
(* no Kirchhoff count.                                                       *)
let FINITE_CHARACTER_COMPONENT_GROUP = prove
 (`!(E:K->bool) (w:K->num).
        FINITE E /\ (!x. x IN E ==> 0 < w x)
        ==> FINITE(group_carrier(FST(character_component_group E w)))`,
  let epi = prove
   (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_epimorphism r (M,N) f
        ==> IMAGE f (group_carrier(FST M)) = group_carrier(FST N)`,
    REWRITE_TAC[FORALL_PAIR_THM; module_epimorphism; group_epimorphism;
                FST] THEN
    MESON_TAC[])
  and ext0 = prove
   (`!x:K->int. EXTENSIONAL {} x <=> x = (\y. ARB)`,
    GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM IN] THEN
    REWRITE_TAC[EXTENSIONAL_EMPTY; IN_SING])
  and r0 = prove
   (`!f:K->int. RESTRICTION {} f = (\y. ARB)`,
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; NOT_IN_EMPTY]) in
  let lz = prove
   (`!y:K->int. y IN character_lattice {} <=> y = (\y. ARB)`,
    SIMP_TAC[IN_CHARACTER_LATTICE; IN_FREE_MODULE_INTEGER_RING; FINITE_EMPTY;
             ext0; ISUM_CLAUSES])
  and fnu = prove
   (`!(w:K->num) E.
          FINITE E /\ (!x. x IN E ==> 0 < w x)
          ==> ?N u. 0 < N /\ !e. e IN E ==> w e * u e = N`,
    GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`1`; `\e:K. 1`] THEN
      REWRITE_TAC[NOT_IN_EMPTY; ARITH];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `s:K->bool`] THEN
    REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `u:K->num`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`N * (w:K->num) a`; `\e:K. if e = a then N else (u:K->num) e * w a`] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[LT_MULT]; ALL_TAC] THEN
    X_GEN_TAC `e:K` THEN ASM_CASES_TAC `e:K = a` THEN ASM_REWRITE_TAC[] THENL
     [MESON_TAC[MULT_SYM];
      DISCH_TAC THEN ASM_SIMP_TAC[MULT_ASSOC]])
  and fkill = prove
   (`!(E:K->bool) (w:K->num) (N:num) (u:K->num) (q:K->int).
          FINITE E /\ (!e. e IN E ==> w e * u e = N)
          ==> ?x. x IN character_lattice E /\
                  !y. y IN character_lattice E
                      ==> width_pairing E w x y =
                          &N * isum E (\e. &(u e)) * isum E (\e. q e * y e)`,
    REPEAT STRIP_TAC THEN
    EXISTS_TAC `RESTRICTION E (\e:K. &((u:K->num) e) *
                  (isum E (\e. &(u e)) * (q:K->int) e -
                   isum E (\e. &(u e) * q e)))` THEN
    ASM_SIMP_TAC[IN_CHARACTER_LATTICE; IN_FREE_MODULE_INTEGER_RING;
                 REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; ISUM_RESTRICTION;
                 width_pairing] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `isum E (\e:K. isum E (\e. &((u:K->num) e)) *
                    (&(u e) * (q:K->int) e) -
                    isum E (\e. &(u e) * q e) * &(u e))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
        INT_ARITH_TAC;
        ASM_SIMP_TAC[ISUM_SUB; ISUM_LMUL; ISUM_RMUL] THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    X_GEN_TAC `y:K->int` THEN STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `isum E (\e:K. (&N * isum E (\e. &((u:K->num) e))) *
                   ((q:K->int) e * (y:K->int) e) -
                   (&N * isum E (\e. &(u e) * q e)) * y e)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      SUBGOAL_THEN `&(N:num):int = &((w:K->num) i) * &((u:K->num) i)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ]; INT_ARITH_TAC];
      ASM_SIMP_TAC[ISUM_SUB; ISUM_LMUL] THEN INT_ARITH_TAC])
  and fdec = prove
   (`!(E:K->bool) s0 ph.
       FINITE E /\ s0 IN E /\
       ph IN group_carrier(FST(dual_module integer_ring
         (submodule_generated integer_ring (free_module integer_ring E)
            (character_lattice E))))
       ==> ?c. !x. x IN character_lattice E ==> ph x = isum E (\e. c e * x e)`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `S = submodule_generated integer_ring (free_module integer_ring
      E)
                      (character_lattice (E:K->bool))` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `module integer_ring
      (S:(K->int)group#(int->(K->int)->K->int))`
    ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN SIMP_TAC[MODULE_SUBMODULE_GENERATED;
       MODULE_FREE_MODULE];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_carrier(FST(S:(K->int)group#(int->(K->int)->K->int))) =
                  character_lattice E` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN
      ASM_MESON_TAC[SUBMODULE_GENERATED_FREE_MODULE_INTEGER_RING;
                    SUBMODULE_CHARACTER_LATTICE];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (free_in `ph:(K->int)->int` o concl)) THEN
    ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`E:K->bool`; `s0:K`]
      MODULE_ISOMORPHISM_CHARACTER_LATTICE_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `S:(K->int)group#(int->(K->int)->K->int)`;
                   `free_module integer_ring ((E:K->bool) DELETE s0)`;
                   `RESTRICTION ((E:K->bool) DELETE s0):(K->int)->K->int`]
           MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:(K->int)->K->int` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!x. x IN character_lattice E
          ==> ph x = isum ((E:K->bool) DELETE s0)
               (\i. x i * ((ph:(K->int)->int) o (g:(K->int)->K->int))
                           (free_module_basis integer_ring (E DELETE s0) i))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:K->int` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`integer_ring`; `(E:K->bool) DELETE s0`;
                     `ring_additive_group integer_ring`; `ring_mul
                       integer_ring`;
                     `(ph:(K->int)->int) o (g:(K->int)->K->int)`;
                     `RESTRICTION ((E:K->bool) DELETE s0) (x:K->int)`]
             MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION) THEN
      REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC(INST_TYPE [`:K->int`,`:C`] MODULE_HOMOMORPHISM_COMPOSE)
           THEN
          EXISTS_TAC `S:(K->int)group#(int->(K->int)->K->int)` THEN
          ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
          FIRST_X_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
            check (fun th -> free_in `RESTRICTION ((E:K->bool) DELETE
              s0):(K->int)->K->int` (concl th) &&
                             not (is_forall (concl th)))) THEN
          ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                          FORALL_IN_IMAGE] THEN
          ASM_MESON_TAC[]];
        ASM_SIMP_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; FINITE_DELETE;
                     INTEGER_RING_SUM; INTEGER_RING] THEN
        MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[RESTRICTION; o_THM]];
      ALL_TAC] THEN
    EXISTS_TAC `\i:K. if i = s0 then &0 else
       ((ph:(K->int)->int) o (g:(K->int)->K->int))
         (free_module_basis integer_ring ((E:K->bool) DELETE s0) i)` THEN
    X_GEN_TAC `x:K->int` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:K->int`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`\e:K. (if e = s0 then &0 else
       ((ph:(K->int)->int) o (g:(K->int)->K->int))
         (free_module_basis integer_ring ((E:K->bool) DELETE s0) e)) *
       (x:K->int) e`; `(E:K->bool) DELETE s0`; `E:K->bool`] ISUM_SUPERSET) THEN
    ANTS_TAC THENL
     [SIMP_TAC[DELETE_SUBSET; IN_DELETE] THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[INT_MUL_LZERO] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[IN_DELETE; INT_MUL_SYM])
  and fproj = prove
   (`!(E:K->bool) (w:K->num) ph1 ph2 x0.
       FINITE E /\
       ph1 IN group_carrier(FST(dual_module integer_ring
         (submodule_generated integer_ring (free_module integer_ring E)
            (character_lattice E)))) /\
       ph2 IN group_carrier(FST(dual_module integer_ring
         (submodule_generated integer_ring (free_module integer_ring E)
            (character_lattice E)))) /\
       x0 IN character_lattice E /\
       (!y. y IN character_lattice E
            ==> ph1 y - ph2 y = width_pairing E w x0 y)
       ==> character_component_proj E w ph1 = character_component_proj E w ph2`,
    let smsub = prove
     (`!r (M:B group#(A->B->B)) s. submodule r M s ==> s subgroup_of FST M`,
      REWRITE_TAC[FORALL_PAIR_THM; FST; SUBMODULE_IMP_SUBGROUP]) in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `module integer_ring (submodule_generated integer_ring
       (free_module integer_ring E) (character_lattice (E:K->bool)))`
    ASSUME_TAC THENL
     [SIMP_TAC[MODULE_SUBMODULE_GENERATED; MODULE_FREE_MODULE]; ALL_TAC] THEN
    SUBGOAL_THEN `group_carrier(FST(submodule_generated integer_ring
       (free_module integer_ring E) (character_lattice (E:K->bool)))) =
       character_lattice E` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_GENERATED_FREE_MODULE_INTEGER_RING;
                    SUBMODULE_CHARACTER_LATTICE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`E:K->bool`; `w:K->num`; `character_lattice(E:K->bool)`]
      SUBMODULE_WIDTH_PAIRING_DUAL_IMAGE) THEN
    ASM_SIMP_TAC[SUBMODULE_CHARACTER_LATTICE] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP smsub) THEN
    REWRITE_TAC[character_component_proj; SIMPLE_IMAGE] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; IN_IMAGE] THEN
    EXISTS_TAC `x0:K->int` THEN ASM_REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `y:K->int` THEN COND_CASES_TAC THENL
     [MP_TAC(ISPECL [`FST(dual_module integer_ring
         (submodule_generated integer_ring (free_module integer_ring E)
            (character_lattice (E:K->bool))))`;
          `ph2:(K->int)->int`] GROUP_MUL_RINV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `y:K->int`) THEN
      ASM_SIMP_TAC[group_div; DUAL_MODULE_APPLY; INTEGER_RING] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:K->int`) THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      SUBGOAL_THEN `group_div (FST(dual_module integer_ring
         (submodule_generated integer_ring (free_module integer_ring E)
            (character_lattice (E:K->bool))))) ph1 ph2 IN
          group_carrier(FST(dual_module integer_ring
         (submodule_generated integer_ring (free_module integer_ring E)
            (character_lattice (E:K->bool)))))` MP_TAC THENL
       [ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
      ASM_SIMP_TAC[IN_DUAL_MODULE; EXTENSIONAL; IN_ELIM_THM] THEN
      ASM_MESON_TAC[]])
  and fphi = prove
   (`!(E:K->bool) (c:K->int).
       FINITE E
       ==> RESTRICTION (character_lattice E) (\x. isum E (\e. c e * x e)) IN
           group_carrier(FST(dual_module integer_ring
             (submodule_generated integer_ring (free_module integer_ring E)
                (character_lattice E))))`,
    let lmem = prove
     (`!(E:K->bool) x. FINITE E
         ==> (x IN character_lattice E <=> EXTENSIONAL E x /\ isum E x = &0)`,
      SIMP_TAC[IN_CHARACTER_LATTICE; IN_FREE_MODULE_INTEGER_RING])
    and isr = prove
     (`!s (h:K->int). isum s (RESTRICTION s h) = isum s h`,
      REPEAT GEN_TAC THEN MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[RESTRICTION])
    and ext = REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `module integer_ring (submodule_generated integer_ring
       (free_module integer_ring E) (character_lattice (E:K->bool)))`
    ASSUME_TAC THENL
     [SIMP_TAC[MODULE_SUBMODULE_GENERATED; MODULE_FREE_MODULE]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_DUAL_MODULE; CHARACTER_LATTICE_SUBMODULE_GENERATED] THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; INTEGER_RING; IN_UNIV;
                FREE_MODULE_INTEGER_RING] THEN
    ASM_SIMP_TAC[lmem; RESTRICTION; isr; ext; ISUM_ADD; ISUM_LMUL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[INT_ADD_LID; INT_MUL_RZERO] THEN
    ASM_SIMP_TAC[GSYM ISUM_ADD; GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC) in
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `E:K->bool = {}` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`{}:K->bool`; `w:K->num`]
      MODULE_EPIMORPHISM_CHARACTER_COMPONENT_PROJ) THEN
    REWRITE_TAC[FINITE_EMPTY] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP epi) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{character_component_proj ({}:K->bool) w
      (RESTRICTION (character_lattice {}) (\x. isum {} (\e:K. &0 * x e)))}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; FORALL_IN_IMAGE; IN_SING] THEN
    X_GEN_TAC `ph:(K->int)->int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x y. x IN character_lattice {} /\ y IN character_lattice {}
                        ==> (ph:(K->int)->int)
                              (RESTRICTION {} (\i:K. x i + y i)) =
                            ph x + ph y` MP_TAC THENL
     [UNDISCH_TAC `(ph:(K->int)->int) IN group_carrier(FST(dual_module
        integer_ring (submodule_generated integer_ring
        (free_module integer_ring {}) (character_lattice ({}:K->bool)))))` THEN
      SIMP_TAC[IN_DUAL_MODULE; MODULE_SUBMODULE_GENERATED; MODULE_FREE_MODULE;
               CHARACTER_LATTICE_SUBMODULE_GENERATED; FINITE_EMPTY;
               FREE_MODULE_INTEGER_RING; INTEGER_RING] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`(\y. ARB):K->int`; `(\y. ARB):K->int`]) THEN
    REWRITE_TAC[lz; r0] THEN DISCH_TAC THEN
    MATCH_MP_TAC fproj THEN EXISTS_TAC `(\y. ARB):K->int` THEN
    MP_TAC(ISPECL [`{}:K->bool`; `\e:K. &0:int`] fphi) THEN
    REWRITE_TAC[FINITE_EMPTY] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[FINITE_EMPTY; lz; width_pairing; ISUM_CLAUSES; RESTRICTION;
                    FORALL_UNWIND_THM2] THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `s0:K` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  MP_TAC(ISPECL [`w:K->num`; `E:K->bool`] fnu) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `u:K->num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `0 < (u:K->num) s0` ASSUME_TAC THENL
   [REWRITE_TAC[LT_NZ] THEN DISCH_TAC THEN
    UNDISCH_TAC `!e. e IN E ==> (w:K->num) e * u e = N` THEN
    DISCH_THEN(MP_TAC o SPEC `s0:K`) THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    UNDISCH_TAC `0 < N` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < &N * isum E (\e:K. &((u:K->num) e))` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_LT_MUL THEN ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN
    MP_TAC(ISPECL [`\e:K. (&((u:K->num) e):int)`; `E:K->bool`; `s0:K`]
      ISUM_DELETE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INT_ARITH
      `&0:int < a /\ &0 <= b ==> b = c - a ==> &0 < c`) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN MATCH_MP_TAC ISUM_POS_LE THEN
    SIMP_TAC[INT_POS];
    ALL_TAC] THEN
  ABBREV_TAC `k = &N * isum E (\e:K. &((u:K->num) e))` THEN
  SUBGOAL_THEN `~(k:int = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `&0:int < k` THEN INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`E:K->bool`; `w:K->num`]
    MODULE_EPIMORPHISM_CHARACTER_COMPONENT_PROJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP epi) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\c. character_component_proj E w
     (RESTRICTION (character_lattice E) (\x. isum E (\e:K. c e * x e))))
     {c:K->int | (!e. e IN E ==> c e IN {x:int | &0 <= x /\ x < k}) /\
                 (!e. ~(e IN E) ==> c e = &0)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_FUNSPACE THEN
    ASM_REWRITE_TAC[FINITE_INT_SEG];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `ph:(K->int)->int` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`E:K->bool`; `s0:K`; `ph:(K->int)->int`] fdec) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:K->int`) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC `\e:K. if e IN E then (c:K->int) e rem k else &0` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    X_GEN_TAC `e:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(SPECL [`(c:K->int) e`; `k:int`] INT_DIVISION) THEN
    ASM_SIMP_TAC[INT_ARITH `&0:int < k ==> abs k = k`]] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC fproj THEN
  MP_TAC(ISPECL [`E:K->bool`; `w:K->num`; `N:num`; `u:K->num`;
                 `\e:K. (c:K->int) e div k`] fkill) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:K->int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x0:K->int` THEN ASM_SIMP_TAC[fphi] THEN
  X_GEN_TAC `y:K->int` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; INT_MUL_ASSOC] THEN
  ASM_SIMP_TAC[GSYM ISUM_SUB; GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
  X_GEN_TAC `e:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`(c:K->int) e`; `k:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  CONV_TAC INT_RING);;
