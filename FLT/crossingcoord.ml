(* ========================================================================= *)
(* Surjectivity onto the component group from the crossing coordinates. For  *)
(* a finite edge set E and widths w, the coordinate functional of s IN E on  *)
(* the character lattice is RESTRICTION (character_lattice E) (\y. y s);     *)
(* every dual functional is an integer combination of them                   *)
(* (CHARACTER_LATTICE_DUAL_EQ_DOT), so their classes generate                *)
(* character_component_group E w                                             *)
(* (CHARACTER_COMPONENT_GROUP_GENERATED_CROSSING), and a group homomorphism  *)
(* into the component group that hits every such class is onto.              *)
(*                                                                           *)
(* General lemmas: CHARACTER_LATTICE_DUAL_EQ_DOT,                            *)
(* CHARACTER_COMPONENT_GROUP_GENERATED_CROSSING. No new definitions,         *)
(* overloads or infixes; no numeral priority is pinned.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

needs "Library/modules.ml";;
needs "Library/pidmodules.ml";;
needs "Library/isum.ml";;
needs "FLT/ribbon.ml";;
needs "FLT/x0mqcompgroup.ml";;

(* Every functional on the character lattice is an integer combination of    *)
(* the coordinate functionals: ph = RESTRICTION (character_lattice E) (\y.   *)
(* isum E (\s. c s * y s)) for some c (the dual step of the proof of the     *)
(* main statement below).                                                    *)
let CHARACTER_LATTICE_DUAL_EQ_DOT = prove
 (`!(E:K->bool) ph.
        FINITE E /\
        ph IN group_carrier(FST(dual_module integer_ring
          (submodule_generated integer_ring (free_module integer_ring E)
             (character_lattice E))))
        ==> ?c. ph = RESTRICTION (character_lattice E)
                       (\y. isum E (\s. c s * y s))`,
  let ext = prove
   (`!s (f:A->B). EXTENSIONAL s f <=> !x. ~(x IN s) ==> f x = ARB`,
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM IN] THEN
    REWRITE_TAC[IN_EXTENSIONAL]) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC `S = submodule_generated integer_ring (free_module integer_ring E)
                    (character_lattice (E:K->bool))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module integer_ring (S:(K->int)group#(int->(K->int)->K->int))`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    SIMP_TAC[MODULE_SUBMODULE_GENERATED; MODULE_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(FST(S:(K->int)group#(int->(K->int)->K->int))) =
                character_lattice E /\
                SND S = SND(free_module integer_ring (E:K->bool))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    ASM_MESON_TAC[SUBMODULE_GENERATED_FREE_MODULE_INTEGER_RING;
                  SUBMODULE_CHARACTER_LATTICE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in `ph:(K->int)->int` o concl)) THEN
  ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_CASES_TAC `E:K->bool = {}` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN EXISTS_TAC `\s:K. &0:int` THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `y:K->int` THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[ISUM_CLAUSES] THEN
      UNDISCH_TAC `module_homomorphism integer_ring
        (S:(K->int)group#(int->(K->int)->K->int),ring_module integer_ring)
        (ph:(K->int)->int)` THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
      DISCH_THEN(MP_TAC o SPECL [`&0:int`; `y:K->int`] o CONJUNCT2) THEN
      ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV; RING_MODULE_FST_SND;
                      FREE_MODULE_INTEGER_RING] THEN
      SUBGOAL_THEN `RESTRICTION {} (\i:K. &0 * (y:K->int) i) = y`
      SUBST1_TAC THENL
       [UNDISCH_TAC `(y:K->int) IN character_lattice {}` THEN
        REWRITE_TAC[IN_CHARACTER_LATTICE; FREE_MODULE_INTEGER_RING;
                    IN_ELIM_THM; ext] THEN
        ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[FUN_EQ_THM; RESTRICTION; NOT_IN_EMPTY];
        INT_ARITH_TAC];
      UNDISCH_TAC `(ph:(K->int)->int) IN
                   EXTENSIONAL (character_lattice ({}:K->bool))` THEN
      REWRITE_TAC[IN_EXTENSIONAL] THEN ASM_MESON_TAC[]];
    FIRST_X_ASSUM(X_CHOOSE_TAC `s0:K` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY])
    THEN
    EXISTS_TAC `\s. (ph:(K->int)->int)
                     (RESTRICTION E (\t. (if t = s then &1 else &0:int) -
                                         (if t = s0 then &1 else &0)))` THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `y:K->int` THEN
    COND_CASES_TAC THENL
     [MP_TAC(ISPECL [`E:K->bool`; `s0:K`; `ph:(K->int)->int`]
        CHARACTER_LATTICE_DUAL_AS_DOT) THEN
      ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `y:K->int`) THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(ph:(K->int)->int) IN
                   EXTENSIONAL (character_lattice (E:K->bool))` THEN
      REWRITE_TAC[IN_EXTENSIONAL] THEN ASM_MESON_TAC[]]]);;
