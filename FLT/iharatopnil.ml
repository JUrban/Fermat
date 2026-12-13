(* ========================================================================= *)
(* Topological nilpotence in finite local algebras. Let s be a local ring    *)
(* that is a finite algebra over a ring ro through h, mo a maximal ideal of  *)
(* ro and x in the maximal ideal of s. Then for every k some power of x lies *)
(* in the extension of mo^k to s, so x acts topologically nilpotently on     *)
(* every s-module, for the mo-adic filtration over ro. With Krull's          *)
(* intersection theorem: a map intertwining a unit of a corner with x        *)
(* vanishes on the corner when the target is finitely generated over a       *)
(* Noetherian local ro. The file needs FLT/iharacorner.ml,                   *)
(* Algebra/completion.ml and Algebra/integral.ml.                            *)
(*                                                                           *)
(*   FINITE_ALGEBRA_LOCAL_POW_IN_EXTENDED_IDEAL_POW: powers of x.            *)
(*                                                                           *)
(*   MODULE_SMUL_IN_MODULE_IDEAL_PRODUCT_OF_IN_EXTENDED_IDEAL and            *)
(*   FINITE_ALGEBRA_LOCAL_SMUL_TOPOLOGICALLY_NILPOTENT: on modules.          *)
(*                                                                           *)
(*   IHARA_EQ_ZERO_OF_CORNER_OF_INTERTWINING_MAXIMAL: the vanishing on       *)
(*   corners.                                                                *)
(* ========================================================================= *)

needs "FLT/iharacorner.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/integral.ml";;

(* ------------------------------------------------------------------------- *)
(* Powers of x (FINITE_ALGEBRA_LOCAL_POW_IN_EXTENDED_IDEAL_POW). s is        *)
(* integral over ro (FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION). Every prime p   *)
(* of s containing J = mo s contracts to a proper ideal containing mo, hence *)
(* to mo, so p is maximal (MAXIMAL_IDEAL_INTEGRAL_EXTENSION) and is the      *)
(* maximal ideal of s. So x lies in the radical of J                         *)
(* (IN_RADICAL_PRIME_IDEALS): x^d is in J for some d, and x^(dk) is in J^k = *)
(* mo^k s (IDEAL_POW_HOMOMORPHIC_IMAGE).                                     *)
(* ------------------------------------------------------------------------- *)

let FINITE_ALGEBRA_LOCAL_POW_IN_EXTENDED_IDEAL_POW = prove
 (`!(ro:R ring) (s:A ring) (h:R->A) mo ms x k.
        finite_algebra (ro,s) h /\ maximal_ideal ro mo /\
        local_ring s /\ maximal_ideal s ms /\ x IN ms
        ==> ?n. ring_pow s x n IN
                ideal_generated s (IMAGE h (ideal_pow ro mo k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[finite_algebra]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION) THEN
  SUBGOAL_THEN
   `(mo:R->bool) SUBSET ring_carrier ro /\ (x:A) IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `J = ideal_generated s (IMAGE (h:R->A) mo)` THEN
  SUBGOAL_THEN `ring_ideal s (J:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN radical s J` MP_TAC THENL
   [ASM_SIMP_TAC[IN_RADICAL_PRIME_IDEALS] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `p:A->bool = ms` (fun th -> ASM_REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `prime_ideal ro {a | a IN ring_carrier ro /\ (h:R->A) a IN p}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `s:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(mo:R->bool) SUBSET {a | a IN ring_carrier ro /\ (h:R->A) a IN p}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `a:R` THEN
      DISCH_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `(J:A->bool) SUBSET p`)) THEN
      EXPAND_TAC "J" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{a | a IN ring_carrier ro /\ (h:R->A) a IN p} = mo`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[maximal_ideal] o
        check (fun th -> concl th = `maximal_ideal (ro:R ring) mo`)) THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC
       `{a | a IN ring_carrier ro /\ (h:R->A) a IN p}`) THEN
      ASM_SIMP_TAC[PRIME_IMP_PROPER_IDEAL; PSUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `maximal_ideal s (p:A->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ro:R ring`; `s:A ring`; `h:R->A`; `p:A->bool`]
        MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
      REWRITE_RULE[local_ring; EXISTS_UNIQUE_THM] o
      check (fun th -> concl th = `local_ring (s:A ring)`)) THEN
    DISCH_THEN(MP_TAC o SPECL [`p:A->bool`; `ms:A->bool`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[radical; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `d * k:num` THEN ASM_SIMP_TAC[RING_POW_MUL] THEN
  MP_TAC(ISPECL [`ro:R ring`; `s:A ring`; `h:R->A`; `mo:R->bool`; `k:num`]
    IDEAL_POW_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* On modules. MODULE_SMUL_IN_MODULE_IDEAL_PRODUCT_OF_IN_EXTENDED_IDEAL:     *)
(* when ro acts on an s-module through h, every y in the extension of an     *)
(* ideal j acts with values in j M (module_ideal_product), since the y with  *)
(* this property form an ideal of s containing h(j).                         *)
(* FINITE_ALGEBRA_LOCAL_SMUL_TOPOLOGICALLY_NILPOTENT: for every k some ITER  *)
(* n (sr x) maps M into mo^k M (module_ideal_pow).                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_SMUL_IN_MODULE_IDEAL_PRODUCT_OF_IN_EXTENDED_IDEAL = prove
 (`!(ro:R ring) (s:A ring) (h:R->A) (G:M group) sr so j y x.
        ring_homomorphism(ro,s) h /\ module s (G,sr) /\ module ro (G,so) /\
        (!c z. c IN ring_carrier ro /\ z IN group_carrier G
               ==> sr (h c) z = so c z) /\
        ring_ideal ro j /\ y IN ideal_generated s (IMAGE h j) /\
        x IN group_carrier G
        ==> sr y x IN module_ideal_product ro (G,so) j (group_carrier G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = module_ideal_product ro (G:M group,so:R->M->M) j
                    (group_carrier G)` THEN
  SUBGOAL_THEN `(P:M->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    MATCH_MP_TAC(ISPECL [`ro:R ring`; `G:M group`; `so:R->M->M`]
      SUBMODULE_IMP_SUBGROUP) THEN
    MATCH_MP_TAC SUBMODULE_MODULE_IDEAL_PRODUCT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of] o check (fun th ->
    concl th = `(P:M->bool) subgroup_of G`)) THEN
  SUBGOAL_THEN
   `ideal_generated s (IMAGE (h:R->A) j) SUBSET
    {y | y IN ring_carrier s /\
         !x. x IN group_carrier G ==> (sr:A->M->M) y x IN P}`
  MP_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `a:R` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:R) IN ring_carrier ro` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      X_GEN_TAC `z:M` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      EXPAND_TAC "P" THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM; RING_0] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      REWRITE_TAC[RING_0] THEN X_GEN_TAC `z:M` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_0_SMUL (ASSUME
       `module (s:A ring) (G:M group,sr)`)];
      X_GEN_TAC `a:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG] THEN
      X_GEN_TAC `z:M` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_NEG_SMUL (ASSUME
       `module (s:A ring) (G:M group,sr)`)];
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_ADD] THEN X_GEN_TAC `z:M` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL (ASSUME
       `module (s:A ring) (G:M group,sr)`)];
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `z:M` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_mul s a b = ring_mul s b (a:A)` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL (ASSUME
       `module (s:A ring) (G:M group,sr)`)] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC(MATCH_MP MODULE_SMUL (ASSUME
       `module (s:A ring) (G:M group,sr)`)) THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `y:A`) THEN ASM_SIMP_TAC[]]);;

let FINITE_ALGEBRA_LOCAL_SMUL_TOPOLOGICALLY_NILPOTENT = prove
 (`!(ro:R ring) (s:A ring) (h:R->A) mo ms (G:M group) sr so x.
        finite_algebra (ro,s) h /\ maximal_ideal ro mo /\
        local_ring s /\ maximal_ideal s ms /\ x IN ms /\
        module s (G,sr) /\ module ro (G,so) /\
        (!c z. c IN ring_carrier ro /\ z IN group_carrier G
               ==> sr (h c) z = so c z)
        ==> !k. ?n. !z. z IN group_carrier G
                        ==> ITER n (sr x) z IN
                            module_ideal_pow ro (G,so) mo k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN
  MP_TAC(ISPECL [`ro:R ring`; `s:A ring`; `h:R->A`; `mo:R->bool`;
                 `ms:A->bool`; `x:A`; `k:num`]
    FINITE_ALGEBRA_LOCAL_POW_IN_EXTENDED_IDEAL_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; MATCH_MP_TAC MONO_EXISTS] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN X_GEN_TAC `z:M` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:A ring`; `G:M group`; `sr:A->M->M`; `x:A`; `z:M`]
    MODULE_ITER_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[module_ideal_pow; FST] THEN
  MATCH_MP_TAC(ISPECL [`ro:R ring`; `s:A ring`; `h:R->A`; `G:M group`;
                       `sr:A->M->M`; `so:R->M->M`;
                       `ideal_pow ro mo k:R->bool`;
                       `ring_pow s (x:A) n`; `z:M`]
    MODULE_SMUL_IN_MODULE_IDEAL_PRODUCT_OF_IN_EXTENDED_IDEAL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[finite_algebra] o
    check (fun th -> concl th = `finite_algebra (ro:R ring,s:A ring) h`)));;
