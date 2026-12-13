(* ========================================================================= *)
(* THE COMPONENT GROUP OF A SET OF CROSSINGS WITH WIDTHS DOES NOT DEPEND ON  *)
(* THE NAMES OF THE CROSSINGS.                                               *)
(*                                                                           *)
(* character_component_group E w (FLT/ribbon.ml) is the dual of the          *)
(* character lattice of the index set E modulo the image of the Gram map of  *)
(* the width pairing. For a bijection b of E onto a second index set E'      *)
(* that carries the widths (w' (b e) = w e) the two component groups are     *)
(* isomorphic. Nothing is special to modular curves; no theorem has a        *)
(* hypothesis beyond its stated antecedents. The empty index set is          *)
(* allowed (both groups are then trivial).                                   *)
(*                                                                           *)
(* THE THEOREMS. Write b^* x = RESTRICTION E (\e. x (b e)) for the pull      *)
(* back of a function on E' to E.                                            *)
(*  MODULE_HOMOMORPHISM_FREE_MODULE_REINDEX: for b one to one from E into    *)
(*     E', b^* is a module homomorphism free_module r E' -> free_module r E  *)
(*     (any ring r, any index sets).                                         *)
(*  MODULE_ISOMORPHISM_FREE_MODULE_REINDEX: for b one to one from E onto     *)
(*     E' it is a module isomorphism.                                        *)
(*  MODULE_ISOMORPHISM_DUAL_MODULE_TRANSPOSE: the transpose w |-> w o f of   *)
(*     a module isomorphism f: M -> N is a module isomorphism of the dual    *)
(*     of N onto the dual of M (the explicit form of DUAL_MODULE_ISOMORPHIC  *)
(*     of Library/vectorspaces.ml).                                          *)
(*  CHARACTER_LATTICE_REINDEX: b^* maps the character lattice of E' onto     *)
(*     that of E; MODULE_ISOMORPHISM_CHARACTER_LATTICE_REINDEX: it is an     *)
(*     isomorphism of the two lattices as modules.                           *)
(*  WIDTH_PAIRING_REINDEX: the width pairing of E at (b^* x,b^* z) is that   *)
(*     of E' at (x,z).                                                       *)
(*  CHARACTER_COMPONENT_GROUP_REINDEX: the two component groups are          *)
(*     isomorphic modules over the integers.                                 *)
(*  CHARACTER_COMPONENT_GROUP_TRANSPORT: there is a group isomorphism of     *)
(*     the one onto the other.                                               *)
(*                                                                           *)
(* The proof of the main theorem: the transpose of b^* on the lattices is    *)
(* an isomorphism of the duals that carries the image of the Gram map of E   *)
(* onto that of E', and an isomorphism of modules that carries a submodule   *)
(* onto a submodule induces one of the quotients (ISOMORPHIC_QUOTIENT_       *)
(* MODULE_ISOMORPHISM of Library/modules.ml).                                *)
(*                                                                           *)
(* The one needs line is read as in a fresh load of that file. The text is   *)
(* priority-robust (num on top, then real, then int); the interface and      *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_component_transport_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ribbon.ml";;
type_invention_error := true;;

let mg_component_transport_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* Free modules under a change of the index set, and the transpose of an     *)
(* isomorphism.                                                              *)
(* ========================================================================= *)

let MODULE_HOMOMORPHISM_FREE_MODULE_REINDEX = prove
 (`!(r:A ring) (E:K->bool) (E':L->bool) b.
        (!e. e IN E ==> b e IN E') /\
        (!e e'. e IN E /\ e' IN E /\ b e = b e' ==> e = e')
        ==> module_homomorphism r (free_module r E',free_module r E)
              (\x. RESTRICTION E (\e. x(b e)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
              FREE_MODULE_OPERATIONS; CARRIER_FREE_MODULE; SUBSET;
              FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:L->A` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{e:K | e IN E /\
               (b:K->L) e IN {i | i IN E' /\ ~((x:L->A) i = ring_0 r)}}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `j:K` THEN
        ASM_CASES_TAC `(j:K) IN E` THEN ASM_SIMP_TAC[RESTRICTION]]];
    REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION];
    REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION]]);;

let MODULE_ISOMORPHISM_FREE_MODULE_REINDEX = prove
 (`!(r:A ring) (E:K->bool) (E':L->bool) b.
        (!e. e IN E ==> b e IN E') /\
        (!e e'. e IN E /\ e' IN E /\ b e = b e' ==> e = e') /\
        (!y. y IN E' ==> ?e. e IN E /\ b e = y)
        ==> module_isomorphism r (free_module r E',free_module r E)
              (\x. RESTRICTION E (\e. x(b e)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `c:L->K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!e:K. e IN E ==> (c:L->K) ((b:K->L) e) = e` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) (E':L->bool)`;
    `free_module (r:A ring) (E:K->bool)`;
    `\x:L->A. RESTRICTION E (\e:K. x((b:K->L) e))`;
    `\z:K->A. RESTRICTION E' (\y:L. z((c:L->K) y))`]
    MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `E:K->bool`; `E':L->bool`; `b:K->L`]
      MODULE_HOMOMORPHISM_FREE_MODULE_REINDEX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL [`r:A ring`; `E':L->bool`; `E:K->bool`; `c:L->K`]
      MODULE_HOMOMORPHISM_FREE_MODULE_REINDEX) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN ACCEPT_TAC];
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:L->A` THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_UNIQUE] THEN ASM_SIMP_TAC[RESTRICTION];
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
    X_GEN_TAC `z:K->A` THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_UNIQUE] THEN ASM_SIMP_TAC[RESTRICTION]]);;

(* The transpose of a module isomorphism is an isomorphism of the duals,     *)
(* with the transpose of the inverse as its inverse.                         *)
let MODULE_ISOMORPHISM_DUAL_MODULE_TRANSPOSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\ module_isomorphism r (M,N) f
        ==> module_isomorphism r (dual_module r N,dual_module r M)
              (\w. RESTRICTION (group_carrier(FST M)) (\x. w(f x)))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`] THEN
  REWRITE_TAC[FST] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                 `e':A->C->C`; `f:B->C`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring)
      ((G:B group,e:A->B->B),(H:C group,e':A->C->C)) (f:B->C) /\
    module_homomorphism r ((H,e'),(G,e)) (g:C->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (f:B->C) x IN group_carrier (H:C group)) /\
    (!y. y IN group_carrier H ==> (g:C->B) y IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; GROUP_HOMOMORPHISM;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(H:C group,e':A->C->C)`;
                 `(G:B group,e:A->B->B)`; `g:C->B`]
    MODULE_HOMOMORPHISM_DUAL_MODULE_TRANSPOSE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `(H:C group,e':A->C->C)`; `f:B->C`]
    MODULE_HOMOMORPHISM_DUAL_MODULE_TRANSPOSE) THEN
  ASM_REWRITE_TAC[FST] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `dual_module r (G:B group,e:A->B->B)`;
    `dual_module r (H:C group,e':A->C->C)`;
    `\u:B->A. RESTRICTION (group_carrier H) (\y. u((g:C->B) y))`;
    `\w:C->A. RESTRICTION (group_carrier G) (\x. w((f:B->C) x))`]
    MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`] DUAL_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(H:C group,e':A->C->C)`] DUAL_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_EXTENSIONAL] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[]);;

(* ========================================================================= *)
(* The character lattice and the width pairing under a bijection of the      *)
(* index sets.                                                               *)
(* ========================================================================= *)

let CHARACTER_LATTICE_REINDEX = prove
 (`!(E:K->bool) (E':L->bool) b.
        (!e. e IN E ==> b e IN E') /\
        (!e e'. e IN E /\ e' IN E /\ b e = b e' ==> e = e') /\
        (!y. y IN E' ==> ?e. e IN E /\ b e = y)
        ==> IMAGE (\x. RESTRICTION E (\e. x(b e))) (character_lattice E') =
            character_lattice E`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:L->int. isum E (RESTRICTION E (\e:K. x((b:K->L) e))) = isum E' x`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ISUM_RESTRICTION] THEN
    SUBGOAL_THEN `E':L->bool = IMAGE (b:K->L) E` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ISUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `E:K->bool`; `E':L->bool`; `b:K->L`]
    MODULE_ISOMORPHISM_FREE_MODULE_REINDEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(MP_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[character_lattice] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `z:K->int` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:L->int` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `x:L->int` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x:L->int` STRIP_ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `x:L->int` THEN ASM_REWRITE_TAC[]]);;

let MODULE_ISOMORPHISM_CHARACTER_LATTICE_REINDEX = prove
 (`!(E:K->bool) (E':L->bool) b.
        FINITE E /\ (!e. e IN E ==> b e IN E') /\
        (!e e'. e IN E /\ e' IN E /\ b e = b e' ==> e = e') /\
        (!y. y IN E' ==> ?e. e IN E /\ b e = y)
        ==> module_isomorphism integer_ring
             (submodule_generated integer_ring (free_module integer_ring E')
                (character_lattice E'),
              submodule_generated integer_ring (free_module integer_ring E)
                (character_lattice E))
             (\x. RESTRICTION E (\e. x(b e)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(E':L->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `E':L->bool = IMAGE (b:K->L) E` SUBST1_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[FINITE_IMAGE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBMODULE_GENERATED_OF_SUBMODULE; MODULE_FREE_MODULE;
               SUBMODULE_CHARACTER_LATTICE] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_BETWEEN_SUBMODULES THEN
  ASM_SIMP_TAC[PAIR; SUBMODULE_CHARACTER_LATTICE] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `E:K->bool`; `E':L->bool`; `b:K->L`]
      MODULE_ISOMORPHISM_FREE_MODULE_REINDEX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL [`E:K->bool`; `E':L->bool`; `b:K->L`]
      CHARACTER_LATTICE_REINDEX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

let WIDTH_PAIRING_REINDEX = prove
 (`!(E:K->bool) (E':L->bool) b wd wd' x z.
        (!e. e IN E ==> b e IN E') /\
        (!e e'. e IN E /\ e' IN E /\ b e = b e' ==> e = e') /\
        (!y. y IN E' ==> ?e. e IN E /\ b e = y) /\
        (!e. e IN E ==> wd' (b e) = wd e)
        ==> width_pairing E wd (RESTRICTION E (\e. x(b e)))
                               (RESTRICTION E (\e. z(b e))) =
            width_pairing E' wd' x z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[width_pairing] THEN
  SUBGOAL_THEN `E':L->bool = IMAGE (b:K->L) E` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[o_THM] THEN
  X_GEN_TAC `e:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]);;

(* ========================================================================= *)
(* THE COMPONENT GROUP UNDER A BIJECTION OF THE INDEX SETS THAT CARRIES THE  *)
(* WIDTHS.                                                                   *)
(* ========================================================================= *)

let CHARACTER_COMPONENT_GROUP_REINDEX = prove
 (`!(E:K->bool) (E':L->bool) b wd wd'.
        FINITE E /\ (!e. e IN E ==> b e IN E') /\
        (!e e'. e IN E /\ e' IN E /\ b e = b e' ==> e = e') /\
        (!y. y IN E' ==> ?e. e IN E /\ b e = y) /\
        (!e. e IN E ==> wd' (b e) = wd e)
        ==> isomorphic_module integer_ring
             (character_component_group E wd,
              character_component_group E' wd')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(E':L->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `E':L->bool = IMAGE (b:K->L) E` SUBST1_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[FINITE_IMAGE]];
    ALL_TAC] THEN
  ABBREV_TAC `P = \x:L->int. RESTRICTION E (\e:K. x((b:K->L) e))` THEN
  SUBGOAL_THEN
   `module_isomorphism integer_ring
     (submodule_generated integer_ring (free_module integer_ring (E':L->bool))
        (character_lattice E'),
      submodule_generated integer_ring (free_module integer_ring (E:K->bool))
        (character_lattice E)) (P:(L->int)->(K->int)) /\
    IMAGE P (character_lattice E') = character_lattice E /\
    (!x z. width_pairing E wd (P x) (P z) = width_pairing E' wd' x z)`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "img")
     (LABEL_TAC "wp"))) THENL
   [EXPAND_TAC "P" THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`E:K->bool`; `E':L->bool`; `b:K->L`]
        MODULE_ISOMORPHISM_CHARACTER_LATTICE_REINDEX) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      MP_TAC(ISPECL [`E:K->bool`; `E':L->bool`; `b:K->L`]
        CHARACTER_LATTICE_REINDEX) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      REPEAT GEN_TAC THEN
      MP_TAC(ISPECL [`E:K->bool`; `E':L->bool`; `b:K->L`; `wd:K->num`;
                     `wd':L->num`; `x:L->int`; `z:L->int`]
        WIDTH_PAIRING_REINDEX) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `submodule_generated integer_ring (free_module integer_ring (E':L->bool))
        (character_lattice E')`;
    `submodule_generated integer_ring (free_module integer_ring (E:K->bool))
        (character_lattice E)`;
    `P:(L->int)->(K->int)`]
   MODULE_ISOMORPHISM_DUAL_MODULE_TRANSPOSE) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE_GENERATED; MODULE_FREE_MODULE;
               CHARACTER_LATTICE_SUBMODULE_GENERATED] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `dual_module integer_ring
      (submodule_generated integer_ring (free_module integer_ring (E:K->bool))
        (character_lattice E))`;
    `dual_module integer_ring
      (submodule_generated integer_ring
        (free_module integer_ring (E':L->bool)) (character_lattice E'))`;
    `\w:(K->int)->int. RESTRICTION (character_lattice (E':L->bool))
                         (\x. w((P:(L->int)->(K->int)) x))`;
    `IMAGE (\x:K->int. RESTRICTION (character_lattice (E:K->bool))
                         (\y. width_pairing E wd x y))
           (character_lattice E)`]
   ISOMORPHIC_QUOTIENT_MODULE_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_SUBMODULE_GENERATED;
                 MODULE_FREE_MODULE; SUBMODULE_WIDTH_PAIRING_DUAL_IMAGE;
                 SUBMODULE_CHARACTER_LATTICE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\w:(K->int)->int. RESTRICTION (character_lattice (E':L->bool))
                               (\x. w((P:(L->int)->(K->int)) x)))
          (IMAGE (\x:K->int. RESTRICTION (character_lattice (E:K->bool))
                               (\y. width_pairing E wd x y))
                 (character_lattice E)) =
    IMAGE (\x:L->int. RESTRICTION (character_lattice (E':L->bool))
                        (\y. width_pairing E' wd' x y))
          (character_lattice E')`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN
    USE_THEN "img" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `x:L->int` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `z:L->int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(P:(L->int)->(K->int)) z IN character_lattice E`
    ASSUME_TAC THENL
     [USE_THEN "img" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RESTRICTION_DEFINED]];
    REWRITE_TAC[character_component_group; SIMPLE_IMAGE]]);;

let CHARACTER_COMPONENT_GROUP_TRANSPORT = prove
 (`!(E:K->bool) (E':L->bool) b wd wd'.
        FINITE E /\ (!e. e IN E ==> b e IN E') /\
        (!e e'. e IN E /\ e' IN E /\ b e = b e' ==> e = e') /\
        (!y. y IN E' ==> ?e. e IN E /\ b e = y) /\
        (!e. e IN E ==> wd' (b e) = wd e)
        ==> ?io. group_isomorphism (FST(character_component_group E wd),
                                    FST(character_component_group E' wd')) io`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP CHARACTER_COMPONENT_GROUP_REINDEX) THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM]);;

the_interface := mg_component_transport_saved_interface;;
type_invention_error := mg_component_transport_saved_tie;;
