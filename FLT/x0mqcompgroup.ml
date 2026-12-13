(* ========================================================================== *)
(* Lemmas for the appendix component group of the resolved special fibre of  *)
(* X_0(Mq), over the plain data of FLT/x0mqtable.ml and FLT/x0mqalpha.ml     *)
(* and the character lattice of FLT/ribbon.ml.                               *)
(* General lemmas: CHARACTER_LATTICE_DUAL_DOT,                               *)
(* CHARACTER_LATTICE_DIFFCHAR_RESTRICTION (a top-level copy of the local let *)
(* dc of FLT/ribbon_gramdet.ml), CHARACTER_LATTICE_DUAL_AS_DOT,              *)
(* CHARACTER_COMPONENT_PROJ_EQ_ID.                                           *)
(* ========================================================================== *)

needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/isum.ml";;
needs "Library/modules.ml";;
needs "Library/pidmodules.ml";;
needs "FLT/ribbon.ml";;

let x0mqcompgroup_saved_interface = !the_interface;;
prioritize_num();;

let CHARACTER_LATTICE_DUAL_DOT = prove
 (`!(E:K->bool) (c:K->int).
        FINITE E
        ==> RESTRICTION (character_lattice E) (\y. isum E (\s. c s * y s)) IN
            group_carrier(FST(dual_module integer_ring
              (submodule_generated integer_ring (free_module integer_ring E)
                 (character_lattice E))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module integer_ring
     (submodule_generated integer_ring (free_module integer_ring (E:K->bool))
        (character_lattice E))`
  ASSUME_TAC THENL
   [SIMP_TAC[MODULE_SUBMODULE_GENERATED; MODULE_FREE_MODULE]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_DUAL_MODULE; CHARACTER_LATTICE_SUBMODULE_GENERATED] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_CHARACTER_LATTICE) THEN
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of; SUBSET] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_DEFINED; INTEGER_RING;
               IN_UNIV] THEN
  REWRITE_TAC[FREE_MODULE_INTEGER_RING] THEN
  ASM_SIMP_TAC[GSYM ISUM_ADD; GSYM ISUM_LMUL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ISUM_EQ THEN
  SIMP_TAC[RESTRICTION_DEFINED] THEN INT_ARITH_TAC);;

let CHARACTER_LATTICE_DIFFCHAR_RESTRICTION = prove
 (`!(E:K->bool) s0 y.
        FINITE E /\ s0 IN E /\ y IN E /\ ~(y = s0)
        ==> RESTRICTION E (\x. (if x = y then &1 else &0) -
                               (if x = s0 then &1 else &0)) IN
            character_lattice E /\
            RESTRICTION (E DELETE s0)
             (RESTRICTION E (\x. (if x = y then &1 else &0) -
                                 (if x = s0 then &1 else &0))) =
            free_module_basis integer_ring (E DELETE s0) y`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[IN_CHARACTER_LATTICE] THEN
    ASM_SIMP_TAC[IN_FREE_MODULE_INTEGER_RING;
                 REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    TRANS_TAC EQ_TRANS
     `isum E (\x. (if x = y then &1 else &0) -
                  (if x = (s0:K) then &1 else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[RESTRICTION];
      ASM_SIMP_TAC[ISUM_SUB; ISUM_DELTA] THEN INT_ARITH_TAC];
    REWRITE_TAC[free_module_basis; FUN_EQ_THM; RESTRICTION; IN_DELETE;
                INTEGER_RING] THEN
    X_GEN_TAC `x:K` THEN
    MAP_EVERY ASM_CASES_TAC [`x:K = y`; `x:K = s0`; `(x:K) IN E`] THEN
    ASM_REWRITE_TAC[] THEN TRY INT_ARITH_TAC THEN ASM_MESON_TAC[]]);;

let CHARACTER_LATTICE_DUAL_AS_DOT = prove
 (`!(E:K->bool) s0 ph.
        FINITE E /\ s0 IN E /\
        ph IN group_carrier(FST(dual_module integer_ring
          (submodule_generated integer_ring (free_module integer_ring E)
             (character_lattice E))))
        ==> !x. x IN character_lattice E
                ==> ph x =
                    isum E (\s. ph(RESTRICTION E
                                    (\t. (if t = s then &1 else &0) -
                                         (if t = s0 then &1 else &0))) *
                                x s)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `S = submodule_generated integer_ring (free_module integer_ring E)
                    (character_lattice (E:K->bool))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module integer_ring (S:(K->int)group#(int->(K->int)->K->int))`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    SIMP_TAC[MODULE_SUBMODULE_GENERATED; MODULE_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(S:(K->int)group#(int->(K->int)->K->int))) =
    character_lattice E /\
    SND S = SND(free_module integer_ring E)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    ASM_MESON_TAC[SUBMODULE_GENERATED_FREE_MODULE_INTEGER_RING;
                  SUBMODULE_CHARACTER_LATTICE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in `ph:(K->int)->int` o concl)) THEN
  ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`E:K->bool`; `s0:K`]
    MODULE_ISOMORPHISM_CHARACTER_LATTICE_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `FST(S:(K->int)group#(int->(K->int)->K->int))`;
    `SND(S:(K->int)group#(int->(K->int)->K->int))`;
    `FST(free_module integer_ring ((E:K->bool) DELETE s0))`;
    `SND(free_module integer_ring ((E:K->bool) DELETE s0))`;
    `RESTRICTION ((E:K->bool) DELETE s0):(K->int)->(K->int)`]
   MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(K->int)->(K->int)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_homomorphism integer_ring
     (free_module integer_ring ((E:K->bool) DELETE s0),ring_module integer_ring)
     ((ph:(K->int)->int) o (g:(K->int)->(K->int)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `S:(K->int)group#(int->(K->int)->K->int)` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  X_GEN_TAC `x:K->int` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(ph:(K->int)->int) x =
    (ph o (g:(K->int)->(K->int))) (RESTRICTION (E DELETE s0) x)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `(E:K->bool) DELETE s0`;
    `FST(ring_module integer_ring)`; `SND(ring_module integer_ring)`;
    `(ph:(K->int)->int) o (g:(K->int)->(K->int))`;
    `RESTRICTION ((E:K->bool) DELETE s0) (x:K->int)`]
   MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN ANTS_TAC THENL
   [REWRITE_TAC[FREE_MODULE_INTEGER_RING; IN_ELIM_THM;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    MATCH_MP_TAC FINITE_RESTRICT THEN ASM_SIMP_TAC[FINITE_DELETE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_MODULE_FST_SND; GROUP_SUM_RING_ADDITIVE_GROUP;
               INTEGER_RING_SUM; FINITE_DELETE; INTEGER_RING; o_THM] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `isum (E DELETE s0)
     (\s. (ph:(K->int)->int)
           (RESTRICTION E (\t. (if t = s then &1 else &0) -
                               (if t = s0 then &1 else &0))) * x s)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `s:K` THEN REWRITE_TAC[IN_DELETE] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`E:K->bool`; `s0:K`; `s:K`]
      CHARACTER_LATTICE_DIFFCHAR_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[RESTRICTION; IN_DELETE] THEN REWRITE_TAC[INT_MUL_SYM];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISUM_SUPERSET THEN
  REWRITE_TAC[DELETE_SUBSET; IN_DELETE;
              TAUT `a /\ ~(a /\ ~b) <=> a /\ b`] THEN
  X_GEN_TAC `s:K` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_SUB_REFL; INT_ENTIRE] THEN DISJ1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&0:int`; `x:K->int`] o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> free_in `ph:(K->int)->int` (concl th) &&
                     not (free_in `g:(K->int)->(K->int)` (concl th)))) THEN
  ASM_REWRITE_TAC[FREE_MODULE_INTEGER_RING; RING_MODULE_FST_SND;
                  INTEGER_RING; IN_UNIV; INT_MUL_LZERO]);;

let CHARACTER_COMPONENT_PROJ_EQ_ID = prove
 (`!(E:K->bool) w ph.
        FINITE E /\
        ph IN group_carrier(FST(dual_module integer_ring
          (submodule_generated integer_ring (free_module integer_ring E)
             (character_lattice E))))
        ==> (character_component_proj E w ph =
             group_id(FST(character_component_group E w)) <=>
             ph IN {RESTRICTION (character_lattice E)
                     (\y. width_pairing E w x y) |x|
                    x IN character_lattice E})`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `M = dual_module integer_ring
         (submodule_generated integer_ring (free_module integer_ring E)
            (character_lattice (E:K->bool)))` THEN
  SUBGOAL_THEN
   `{RESTRICTION (character_lattice E) (\y. width_pairing (E:K->bool) w x y)
     |x| x IN character_lattice E} subgroup_of
    FST(M:((K->int)->int)group#(int->((K->int)->int)->(K->int)->int))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`E:K->bool`; `w:K->num`; `character_lattice(E:K->bool)`]
      SUBMODULE_WIDTH_PAIRING_DUAL_IMAGE) THEN
    ASM_SIMP_TAC[SUBMODULE_CHARACTER_LATTICE; GSYM SIMPLE_IMAGE] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP (REWRITE_RULE[PAIR] (ISPECL
     [`integer_ring`;
      `FST(M:((K->int)->int)group#
              (int->((K->int)->int)->(K->int)->int))`;
      `SND(M:((K->int)->int)group#
              (int->((K->int)->int)->(K->int)->int))`]
      SUBMODULE_IMP_SUBGROUP)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{RESTRICTION (character_lattice E) (\y. width_pairing (E:K->bool) w x y)
     |x| x IN character_lattice E} normal_subgroup_of
    FST(M:((K->int)->int)group#(int->((K->int)->int)->(K->int)->int))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[ABELIAN_GROUP_NORMAL_SUBGROUP]
     `abelian_group (G:B group) /\ (n:B->bool) subgroup_of G
      ==> n normal_subgroup_of G`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `module integer_ring
       (M:((K->int)->int)group#(int->((K->int)->int)->(K->int)->int))`
    MP_TAC THENL
     [EXPAND_TAC "M" THEN
      SIMP_TAC[MODULE_DUAL_MODULE; MODULE_SUBMODULE_GENERATED;
               MODULE_FREE_MODULE];
      DISCH_THEN(ACCEPT_TAC o MATCH_MP (REWRITE_RULE[PAIR] (ISPECL
       [`integer_ring`;
        `FST(M:((K->int)->int)group#
                (int->((K->int)->int)->(K->int)->int))`;
        `SND(M:((K->int)->int)group#
                (int->((K->int)->int)->(K->int)->int))`]
        MODULE_IMP_ABELIAN_GROUP)))];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[character_component_proj; character_component_group;
                  QUOTIENT_MODULE_ALT] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ID; RIGHT_COSET_EQ_SUBGROUP]);;

the_interface := x0mqcompgroup_saved_interface;;
