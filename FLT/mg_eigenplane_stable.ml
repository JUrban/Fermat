(* ========================================================================= *)
(* The lattice of the eigenplane of a newform over a discrete valuation ring *)
(* O is stable: the O-module lt of the z in O (x) T (T the Tate module of    *)
(* J_0(M) at p) that go into the eigenplane over the fraction field of O is  *)
(* a submodule, saturated at p, stable under the Galois group and the Hecke  *)
(* operators, which act on it with the eigenvalues of the newform, and a     *)
(* Frobenius element has on it the trace and the determinant that it has on  *)
(* the plane.                                                                *)
(*                                                                           *)
(* 1. A semilinear map th over a ring homomorphism h that carries a finite   *)
(*    basis to a basis carries the trace and the determinant of an           *)
(*    endomorphism to those of an endomorphism that it intertwines           *)
(*    (MODULE_TRACE_DET_SEMILINEAR_MATCHED_BASES).                           *)
(* 2. Such a map over a monomorphism into a field is injective               *)
(*    (MODULE_SEMILINEAR_MATCHED_BASES_INJECTIVE).                           *)
(* 3. The preimage of a subspace W under a semilinear map th, when a finite  *)
(*    basis of it goes to a basis of W: a saturated submodule; a pair of     *)
(*    endomorphisms that th intertwines and that keeps W keeps the preimage, *)
(*    acts on it by a scalar when it does so on W, and has the same trace    *)
(*    and determinant on both (MODULE_SEMILINEAR_LATTICE).                   *)
(* 4. The lattice of the eigenplane (MG_EIGENPLANE_LATTICE_STABLE): the map  *)
(*    theta and the basis d of MG_EIGENPLANE_LATTICE with the laws of the    *)
(*    lattice.                                                               *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs; the    *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/moduletracedet.ml";;
needs "FLT/mg_eigenplane_lattice.ml";;

let mg_eigenplane_stable_saved_interface = !the_interface;;
let mg_eigenplane_stable_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* A type abbreviation for this file only (removed at the end): the elements *)
(* of a base change to a ring on C of a module on B over a ring on A.        *)

new_type_abbrev("mgs_t",`:(C#B->A)->bool`);;

(* ------------------------------------------------------------------------- *)
(* 1. Trace and determinant under a semilinear map.                          *)
(* ------------------------------------------------------------------------- *)

let MODULE_TRACE_DET_SEMILINEAR_MATCHED_BASES = prove
 (`!(r:A ring) (k:C ring) (h:A->C) (G:B group) (e:A->B->B)
    (H:D group) (f:C->D->D) (th:B->D) b fm gm.
        ring_homomorphism (r,k) h /\
        module r (G,e) /\ module k (H,f) /\
        module_homomorphism r ((G,e),(H,\a. f (h a))) th /\
        FINITE b /\ module_basis r (G,e) b /\
        module_basis k (H,f) (IMAGE th b) /\
        (!x y. x IN b /\ y IN b /\ th x = th y ==> x = y) /\
        module_homomorphism r ((G,e),(G,e)) fm /\
        module_homomorphism k ((H,f),(H,f)) gm /\
        (!x. x IN group_carrier G ==> gm (th x) = th (fm x))
        ==> module_trace k (H,f) gm = h (module_trace r (G,e) fm) /\
            module_det k (H,f) gm = h (module_det r (G,e) fm) /\
            module_trace r (G,e) fm IN ring_carrier r /\
            module_det r (G,e) fm IN ring_carrier r`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "hom mg mh thh fb bg bh inj fmh gmh int" THEN
  USE_THEN "bg" (LABEL_TAC "bsub" o MATCH_MP MODULE_BASIS_SUBSET) THEN
  USE_THEN "bg" (LABEL_TAC "span" o CONJUNCT2 o
    GEN_REWRITE_RULE I [module_basis]) THEN
  USE_THEN "mh" (LABEL_TAC "abh" o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  USE_THEN "hom" (fun hom -> USE_THEN "mh" (fun mh ->
    LABEL_TAC "mr" (MATCH_MP MODULE_RESTRICT_SCALARS (CONJ hom mh)))) THEN
  USE_THEN "inj" (X_CHOOSE_THEN `ti:D->B` (LABEL_TAC "ti") o
    GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `fm:B->B`; `b:B->bool`]
    MODULE_ENDOMORPHISM_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->B->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "ac") (LABEL_TAC "am"))) THEN
  (* The matrix of gm in the basis IMAGE th b is the image of that of fm. *)
  SUBGOAL_THEN
   `(!y z. y IN IMAGE (th:B->D) b /\ z IN IMAGE th b
           ==> (h:A->C) ((a:B->B->A) ((ti:D->B) y) (ti z)) IN
               ring_carrier k) /\
    (!y. y IN IMAGE (th:B->D) b
         ==> (gm:D->D) y =
             group_sum H (IMAGE th b)
              (\z. (f:C->D->D)
                    ((h:A->C) ((a:B->B->A) ((ti:D->B) y) (ti z))) z))`
  (CONJUNCTS_THEN2 (LABEL_TAC "ac'") (LABEL_TAC "am'")) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      USE_THEN "ti" (fun ti -> REWRITE_TAC
       [MATCH_MP ti (ASSUME `(y:B) IN b`);
        MATCH_MP ti (ASSUME `(z:B) IN b`)]) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN
      USE_THEN "hom" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ac" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
       [USE_THEN "bsub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "int" (fun th -> REWRITE_TAC
       [MATCH_MP th (ASSUME `(y:B) IN group_carrier G`)]) THEN
      USE_THEN "am" (fun th -> REWRITE_TAC
       [MATCH_MP th (ASSUME `(y:B) IN b`)]) THEN
      MP_TAC(ISPECL
       [`r:A ring`; `G:B group`; `e:A->B->B`; `H:D group`;
        `\a:A. (f:C->D->D) ((h:A->C) a)`; `th:B->D`; `b:B->bool`;
        `(a:B->B->A) y`] MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
        USE_THEN "ac" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN
      USE_THEN "ti" (fun ti -> REWRITE_TAC
       [MATCH_MP ti (ASSUME `(y:B) IN b`);
        MATCH_MP ti (ASSUME `(z:B) IN b`)])];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `fm:B->B`; `b:B->bool`;
                 `a:B->B->A`] MODULE_TRACE_BASIS) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `fm:B->B`; `b:B->bool`;
                 `a:B->B->A`] MODULE_DET_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_SUM; RING_DET] THEN
  MP_TAC(ISPECL
   [`k:C ring`; `(H:D group,f:C->D->D)`; `gm:D->D`; `IMAGE (th:B->D) b`;
    `\u v. (h:A->C) ((a:B->B->A) ((ti:D->B) u) (ti v))`]
   MODULE_TRACE_BASIS) THEN
  MP_TAC(ISPECL
   [`k:C ring`; `(H:D group,f:C->D->D)`; `gm:D->D`; `IMAGE (th:B->D) b`;
    `\u v. (h:A->C) ((a:B->B->A) ((ti:D->B) u) (ti v))`]
   MODULE_DET_BASIS) THEN
  REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "hom" (fun hom -> MP_TAC(ISPECL
     [`\y:B. (a:B->B->A) y y`; `b:B->bool`]
     (MATCH_MP RING_HOMOMORPHISM_SUM hom))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "ac" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    USE_THEN "ti" (fun ti -> REWRITE_TAC
     [MATCH_MP ti (ASSUME `(y:B) IN b`)]);
    W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_REINDEX o lhand o snd) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:C ring`; `h:A->C`; `b:B->bool`; `a:B->B->A`]
     RING_DET_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_DET_EQ THEN
    MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "ti" (fun ti -> REWRITE_TAC
     [MATCH_MP ti (ASSUME `(y:B) IN b`);
      MATCH_MP ti (ASSUME `(z:B) IN b`)])]);;

(* ------------------------------------------------------------------------- *)
(* 2. A semilinear map with matched bases is injective.                      *)
(* The linear map psi of the base change to k with psi (1 (x) x) = th x is   *)
(* an isomorphism, and x -> 1 (x) x is injective.                            *)
(* ------------------------------------------------------------------------- *)

let MODULE_SEMILINEAR_MATCHED_BASES_INJECTIVE = prove
 (`!(r:A ring) (k:C ring) (h:A->C) (G:B group) (e:A->B->B)
    (H:D group) (f:C->D->D) (th:B->D) b.
        ring_monomorphism (r,k) h /\ field k /\
        module r (G,e) /\ module k (H,f) /\
        module_homomorphism r ((G,e),(H,\a. f (h a))) th /\
        FINITE b /\ module_basis r (G,e) b /\
        module_basis k (H,f) (IMAGE th b) /\
        (!x y. x IN b /\ y IN b /\ th x = th y ==> x = y)
        ==> !x y. x IN group_carrier G /\ y IN group_carrier G /\
                  th x = th y
                  ==> x = y`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "mono fk mg mh thh fb bg bh inj" THEN
  USE_THEN "mono" (LABEL_TAC "hom" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC
   `t1 = module_tensor r
          (algebra_module (r:A ring,k:C ring) h,(G:B group,e:A->B->B))
          (ring_1 k)` THEN
  ABBREV_TAC
   `BM = base_change_module (r:A ring,k:C ring) h (G:B group,e:A->B->B)` THEN
  SUBGOAL_THEN `module k (BM:mgs_t group#(C->mgs_t->mgs_t))`
  (LABEL_TAC "mb") THENL
   [EXPAND_TAC "BM" THEN MATCH_MP_TAC MODULE_BASE_CHANGE_MODULE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `H:D group`; `f:C->D->D`; `th:B->D`] BASE_CHANGE_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:mgs_t->D`
   (CONJUNCTS_THEN2 (LABEL_TAC "ph") (LABEL_TAC "pt" o CONJUNCT1))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`; `b:B->bool`]
   MODULE_BASIS_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "bb" o CONJUNCT1) THEN
  USE_THEN "bg" (LABEL_TAC "bsub" o REWRITE_RULE[SUBSET] o
    MATCH_MP MODULE_BASIS_SUBSET) THEN
  SUBGOAL_THEN
   `module_isomorphism k (BM,((H:D group),(f:C->D->D))) (psi:mgs_t->D)`
  (LABEL_TAC "iso") THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_MATCHED_BASIS THEN
    EXISTS_TAC `IMAGE (t1:B->mgs_t) b` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN USE_THEN "fb" ACCEPT_TAC;
      SUBGOAL_THEN
       `IMAGE (psi:mgs_t->D) (IMAGE (t1:B->mgs_t) b) = IMAGE (th:B->D) b`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC(SET_RULE
         `(!x:A. x IN s ==> (f:A->B) x = u x) ==> IMAGE f s = IMAGE u s`) THEN
        REWRITE_TAC[o_THM] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        USE_THEN "pt" MATCH_MP_TAC THEN USE_THEN "bsub" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "bh" ACCEPT_TAC];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN group_carrier G /\ (y:B) IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN USE_THEN "bsub" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "pt" (fun pt -> REWRITE_TAC
       [MATCH_MP pt (ASSUME `(x:B) IN group_carrier G`);
        MATCH_MP pt (ASSUME `(y:B) IN group_carrier G`)]) THEN
      DISCH_TAC THEN AP_TERM_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:C ring`; `BM:mgs_t group#(C->mgs_t->mgs_t)`;
    `(H:D group,f:C->D->D)`; `psi:mgs_t->D`]
   MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi:D->mgs_t`
   (CONJUNCTS_THEN2 (LABEL_TAC "ci")
     (CONJUNCTS_THEN2 (LABEL_TAC "cp") (LABEL_TAC "pc")))) THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier G
          ==> (t1:B->mgs_t) x IN
              group_carrier(FST(BM:mgs_t group#(C->mgs_t->mgs_t)))`
  (LABEL_TAC "t1in") THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `k:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
     MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    REWRITE_TAC[FST];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  MATCH_MP_TAC BASE_CHANGE_MODULE_UNIT_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `k:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `b:B->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `(chi:D->mgs_t) ((psi:mgs_t->D) ((t1:B->mgs_t) x))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "cp" MATCH_MP_TAC THEN
    USE_THEN "t1in" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(chi:D->mgs_t) ((psi:mgs_t->D) ((t1:B->mgs_t) y))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN
    USE_THEN "pt" (fun pt -> REWRITE_TAC
     [MATCH_MP pt (ASSUME `(x:B) IN group_carrier G`);
      MATCH_MP pt (ASSUME `(y:B) IN group_carrier G`)]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "cp" MATCH_MP_TAC THEN
    USE_THEN "t1in" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* 3. The preimage of a subspace under a semilinear map with matched         *)
(* bases.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_SEMILINEAR_LATTICE = prove
 (`!(r:A ring) (k:C ring) (h:A->C) (G:B group) (e:A->B->B)
    (H:D group) (f:C->D->D) (th:B->D) W d.
        ring_monomorphism (r,k) h /\ field k /\
        module r (G,e) /\ module k (H,f) /\
        module_homomorphism r ((G,e),(H,\a. f (h a))) th /\
        submodule k (H,f) W /\ FINITE d /\
        module_basis r
         (subgroup_generated G {x | x IN group_carrier G /\ th x IN W},e) d /\
        module_basis k (subgroup_generated H W,f) (IMAGE th d) /\
        (!x y. x IN d /\ y IN d /\ th x = th y ==> x = y)
        ==> submodule r (G,e) {x | x IN group_carrier G /\ th x IN W} /\
            (!c x. c IN ring_carrier r /\ ~(c = ring_0 r) /\
                   x IN group_carrier G /\ th (e c x) IN W
                   ==> th x IN W) /\
            (!fo fk c.
                module_homomorphism r ((G,e),(G,e)) fo /\
                (!x. x IN group_carrier G ==> fk (th x) = th (fo x)) /\
                c IN ring_carrier r /\
                (!w. w IN W ==> fk w = f (h c) w)
                ==> !x. x IN group_carrier G /\ th x IN W
                        ==> fo x = e c x) /\
            (!fo fk.
                module_homomorphism r ((G,e),(G,e)) fo /\
                module_homomorphism k ((H,f),(H,f)) fk /\
                (!x. x IN group_carrier G ==> fk (th x) = th (fo x)) /\
                (!w. w IN W ==> fk w IN W)
                ==> (!x. x IN group_carrier G /\ th x IN W
                         ==> th (fo x) IN W) /\
                    (!t. t IN ring_carrier r
                         ==> (module_trace r
                               (subgroup_generated G
                                 {x | x IN group_carrier G /\ th x IN W},e)
                               fo = t <=>
                              module_trace k (subgroup_generated H W,f) fk =
                              h t)) /\
                    (!t. t IN ring_carrier r
                         ==> (module_det r
                               (subgroup_generated G
                                 {x | x IN group_carrier G /\ th x IN W},e)
                               fo = t <=>
                              module_det k (subgroup_generated H W,f) fk =
                              h t)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "mono fld mg mh thh sw fd bl bw inj" THEN
  USE_THEN "mono" (LABEL_TAC "hom" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "hom" (fun hom -> USE_THEN "mh" (fun mh ->
    LABEL_TAC "mr" (MATCH_MP MODULE_RESTRICT_SCALARS (CONJ hom mh)))) THEN
  USE_THEN "hom" (fun hom -> USE_THEN "sw" (fun sw ->
    LABEL_TAC "swr" (MATCH_MP SUBMODULE_RESTRICT_SCALARS (CONJ hom sw)))) THEN
  ABBREV_TAC `L = {x:B | x IN group_carrier G /\ (th:B->D) x IN W}` THEN
  SUBGOAL_THEN `submodule r ((G:B group),(e:A->B->B)) L` (LABEL_TAC "sl")
  THENL
   [EXPAND_TAC "L" THEN
    MATCH_MP_TAC(ISPECL
     [`r:A ring`; `G:B group`; `e:A->B->B`; `H:D group`;
      `\a:A. (f:C->D->D) ((h:A->C) a)`; `th:B->D`; `W:D->bool`]
     SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN L ==> x IN group_carrier G /\ (th:B->D) x IN W) /\
    (!x:B. x IN group_carrier G /\ (th:B->D) x IN W ==> x IN L)`
  (CONJUNCTS_THEN2 (LABEL_TAC "inl1") (LABEL_TAC "inl2")) THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  USE_THEN "sl" (LABEL_TAC "lsg" o CONJUNCT1 o
    GEN_REWRITE_RULE I [submodule]) THEN
  USE_THEN "sw" (LABEL_TAC "wsg" o CONJUNCT1 o
    GEN_REWRITE_RULE I [submodule]) THEN
  USE_THEN "lsg" (LABEL_TAC "cl" o
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  USE_THEN "wsg" (LABEL_TAC "cwd" o
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  USE_THEN "mg" (fun mg -> USE_THEN "sl" (fun sl ->
    LABEL_TAC "ml" (MATCH_MP MODULE_SUBMODULE (CONJ mg sl)))) THEN
  USE_THEN "mh" (fun mh -> USE_THEN "sw" (fun sw ->
    LABEL_TAC "mw" (MATCH_MP MODULE_SUBMODULE (CONJ mh sw)))) THEN
  USE_THEN "thh" (LABEL_TAC "thc" o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  (* th maps the module on L into the module on W, injectively. *)
  SUBGOAL_THEN
   `module_homomorphism r
     ((subgroup_generated (G:B group) L,(e:A->B->B)),
      (subgroup_generated (H:D group) W,(\a. (f:C->D->D) ((h:A->C) a))))
     (th:B->D)`
  (LABEL_TAC "thl") THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`;
      `(H:D group,(\a:A. (f:C->D->D) ((h:A->C) a)))`; `L:B->bool`;
      `th:B->D`] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `(subgroup_generated (G:B group) L,e:A->B->B)`;
      `(H:D group,(\a:A. (f:C->D->D) ((h:A->C) a)))`; `W:D->bool`;
      `th:B->D`] MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    ASM_REWRITE_TAC[FST; SND; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "inl1" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME `(x:B) IN L`)]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:C ring`; `h:A->C`; `subgroup_generated (G:B group) L`;
    `e:A->B->B`; `subgroup_generated (H:D group) W`; `f:C->D->D`;
    `th:B->D`; `d:B->bool`] MODULE_SEMILINEAR_MATCHED_BASES_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tinj") THEN
  USE_THEN "sl" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [(* Saturation: h c is a unit of the field k. *)
    MAP_EVERY X_GEN_TAC [`c:A`; `x:B`] THEN INTRO_TAC "cc cz xg xw" THEN
    USE_THEN "thc" (fun thc -> USE_THEN "xg" (fun xg ->
      LABEL_TAC "tx" (MATCH_MP thc xg))) THEN
    SUBGOAL_THEN `(h:A->C) c IN ring_carrier k /\ ~(h c = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
        USE_THEN "mono" (fun mono -> USE_THEN "cc" (fun cc ->
          REWRITE_TAC[MATCH_MP RING_MONOMORPHISM_EQ_0 (CONJ mono cc)])) THEN
        USE_THEN "cz" ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(th:B->D) x =
      (f:C->D->D) (ring_inv k ((h:A->C) c)) (f (h c) (th x))`
    SUBST1_TAC THENL
     [USE_THEN "mh" (fun mh -> ASM_SIMP_TAC
       [GSYM(MATCH_MP MODULE_MUL_SMUL mh); RING_INV; FIELD_MUL_LINV;
        MATCH_MP MODULE_1_SMUL mh]);
      ALL_TAC] THEN
    USE_THEN "sw" (MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [submodule]) THEN
    ASM_SIMP_TAC[RING_INV] THEN
    USE_THEN "thh" (fun thh -> MP_TAC(SPECL [`c:A`; `x:B`]
      (MATCH_MP MODULE_HOMOMORPHISM_SMUL thh))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "xw" ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* A pair that acts on W by a scalar. *)
    MAP_EVERY X_GEN_TAC [`fo:B->B`; `fk:D->D`; `c:A`] THEN
    INTRO_TAC "foh int cc sc" THEN
    X_GEN_TAC `x:B` THEN INTRO_TAC "xg xw" THEN
    USE_THEN "thh" (fun thh -> MP_TAC(SPECL [`c:A`; `x:B`]
      (MATCH_MP MODULE_HOMOMORPHISM_SMUL thh))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tsm") THEN
    SUBGOAL_THEN `(fk:D->D) ((th:B->D) x) = th ((e:A->B->B) c x)`
    (LABEL_TAC "eq") THENL
     [USE_THEN "tsm" SUBST1_TAC THEN USE_THEN "sc" MATCH_MP_TAC THEN
      USE_THEN "xw" ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) c x IN L` (LABEL_TAC "el") THENL
     [USE_THEN "sl" (MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [submodule]) THEN
      USE_THEN "cc" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "inl2" MATCH_MP_TAC THEN
      USE_THEN "xg" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "xw" ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "tinj" MATCH_MP_TAC THEN
    USE_THEN "int" (fun int -> USE_THEN "xg" (fun xg ->
      REWRITE_TAC[GSYM(MATCH_MP int xg)])) THEN
    USE_THEN "eq" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "el" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "inl2" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "foh" (MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "xg" ACCEPT_TAC;
      USE_THEN "int" (fun int -> USE_THEN "xg" (fun xg ->
        REWRITE_TAC[GSYM(MATCH_MP int xg)])) THEN
      USE_THEN "eq" SUBST1_TAC THEN
      USE_THEN "inl1" (fun th -> USE_THEN "el" (fun el ->
        REWRITE_TAC[MATCH_MP th el]))];
    ALL_TAC] THEN
  (* A pair of endomorphisms that th intertwines and that keeps W. *)
  MAP_EVERY X_GEN_TAC [`fo:B->B`; `fk:D->D`] THEN
  INTRO_TAC "foh fkh int stab" THEN
  SUBGOAL_THEN `!x:B. x IN L ==> (fo:B->B) x IN L` (LABEL_TAC "fol") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "inl1" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:B) IN L`))) THEN
    USE_THEN "inl2" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "foh" (MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "int" (fun int -> REWRITE_TAC
       [GSYM(MATCH_MP int (ASSUME `(x:B) IN group_carrier G`))]) THEN
      USE_THEN "stab" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN INTRO_TAC "xg xw" THEN
    USE_THEN "int" (fun int -> USE_THEN "xg" (fun xg ->
      REWRITE_TAC[GSYM(MATCH_MP int xg)])) THEN
    USE_THEN "stab" MATCH_MP_TAC THEN USE_THEN "xw" ACCEPT_TAC;
    ALL_TAC] THEN
  (* Trace and determinant: section 1 on the modules of L and W. *)
  SUBGOAL_THEN
   `module_homomorphism r
     ((subgroup_generated (G:B group) L,(e:A->B->B)),
      (subgroup_generated G L,e)) (fo:B->B) /\
    module_homomorphism k
     ((subgroup_generated (H:D group) W,(f:C->D->D)),
      (subgroup_generated H W,f)) (fk:D->D) /\
    (!x:B. x IN L ==> (fk:D->D) ((th:B->D) x) = th ((fo:B->B) x))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`;
        `L:B->bool`; `fo:B->B`] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`; `(subgroup_generated (G:B group) L,e:A->B->B)`;
        `(G:B group,e:A->B->B)`; `L:B->bool`; `fo:B->B`]
       MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      ASM_REWRITE_TAC[FST; SND; SUBSET; FORALL_IN_IMAGE];
      MP_TAC(ISPECL
       [`k:C ring`; `(H:D group,f:C->D->D)`; `(H:D group,f:C->D->D)`;
        `W:D->bool`; `fk:D->D`] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:C ring`; `(subgroup_generated (H:D group) W,f:C->D->D)`;
        `(H:D group,f:C->D->D)`; `W:D->bool`; `fk:D->D`]
       MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      ASM_REWRITE_TAC[FST; SND; SUBSET; FORALL_IN_IMAGE];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN USE_THEN "int" MATCH_MP_TAC THEN
      USE_THEN "inl1" (fun th -> REWRITE_TAC
       [MATCH_MP th (ASSUME `(x:B) IN L`)])];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:C ring`; `h:A->C`; `subgroup_generated (G:B group) L`;
    `e:A->B->B`; `subgroup_generated (H:D group) W`; `f:C->D->D`;
    `th:B->D`; `d:B->bool`; `fo:B->B`; `fk:D->D`]
   MODULE_TRACE_DET_SEMILINEAR_MATCHED_BASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "tc") (LABEL_TAC "dc")))) THEN
  USE_THEN "mono" (LABEL_TAC "hinj" o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  CONJ_TAC THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    DISCH_TAC THEN USE_THEN "hinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    DISCH_TAC THEN USE_THEN "hinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* 4. The lattice of the eigenplane of a newform is stable.                  *)
(* ------------------------------------------------------------------------- *)

(* The elements of J_0(M) over a field on Q, and of the base changes of its  *)
(* Tate module to rings on B and on C.                                       *)

new_type_abbrev("mgs_jz",
 `:((((1->num)->Q)#((1->num)->Q)->bool)->bool)frag->bool`);;
new_type_abbrev("mgs_oz",`:(B#(num->mgs_jz)->num->int->bool)->bool`);;
new_type_abbrev("mgs_kz",`:(C#(num->mgs_jz)->num->int->bool)->bool`);;

(* Two tactics of the proof. In the goal the facts "bcm" (an endomorphism u  *)
(* of the Tate module gives the base change maps fo, fk and their            *)
(* intertwining by theta), "pairs" and "scal" (the last two clauses of       *)
(* MODULE_SEMILINEAR_LATTICE at theta) are at hand. The first takes u (mu)   *)
(* and the stability of the plane under fk (stab) and labels the laws of the *)
(* pair; the second takes u, a scalar c and tactics for "c is in the ring"   *)
(* and "fk is c on the plane" and passes on "fo is c on the lattice".        *)

let mg_stable_pair_tac lab (stab:thm) (mu:thm) : tactic =
  USE_THEN "bcm" (fun bcm -> USE_THEN "pairs" (fun pairs ->
    let b3 = MATCH_MP bcm mu in
    let ho = CONJUNCT1 b3 and hk = CONJUNCT1(CONJUNCT2 b3)
    and hint = CONJUNCT2(CONJUNCT2 b3) in
    let fo = rand(concl ho) and fk = rand(concl hk) in
    let res =
      MP (SPECL [fo; fk] pairs) (CONJ ho (CONJ hk (CONJ hint stab))) in
    LABEL_TAC (lab ^ "o") ho THEN
    LABEL_TAC (lab ^ "s") (CONJUNCT1 res) THEN
    LABEL_TAC (lab ^ "t") (CONJUNCT1(CONJUNCT2 res)) THEN
    LABEL_TAC (lab ^ "d") (CONJUNCT2(CONJUNCT2 res))));;

let mg_stable_scal_tac (mu:thm) (c:term) (tac_c:tactic) (tac_sc:tactic)
                       (ttac:thm_tactic) : tactic =
  USE_THEN "bcm" (fun bcm -> USE_THEN "scal" (fun scal ->
    let b3 = MATCH_MP bcm mu in
    let ho = CONJUNCT1 b3 and hint = CONJUNCT2(CONJUNCT2 b3) in
    let fo = rand(concl ho)
    and fk = rand(concl(CONJUNCT1(CONJUNCT2 b3))) in
    let inst = SPECL [fo; fk; c] scal in
    let cjs = conjuncts(lhand(concl inst)) in
    SUBGOAL_THEN (el 2 cjs) (LABEL_TAC "cth") THENL [tac_c; ALL_TAC] THEN
    SUBGOAL_THEN (el 3 cjs) (LABEL_TAC "sc") THENL [tac_sc; ALL_TAC] THEN
    USE_THEN "cth" (fun cth -> USE_THEN "sc" (fun sc ->
      ttac (MP inst (CONJ ho (CONJ hint (CONJ cth sc))))))));;

let MG_EIGENPLANE_LATTICE_STABLE = prove
 (`!(k:Q ring) (h:real->Q) (O:B ring) M (fm:complex->complex) p sp
    (iota:complex->B) (i0:(num->int->bool)->B) (fK:C ring) (emb:B->C).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ newform M 2 fm /\ qcoefficient (&1) fm 1 = Cx(&1) /\
     prime p /\ FINITE sp /\
     DVR O /\ ring_char O = 0 /\ field_of_fractions (O,fK) emb /\
     ring_homomorphism (padic_integer_ring p,O) i0 /\
     ring_homomorphism
      (subring_generated complex_ring
         {qcoefficient (&1) fm q | prime q /\ ~(q divides M) /\ ~(q IN sp)},O)
             iota
     ==> let tm = (tate_module (jzero k h M) p,
                   tate_module_smul (jzero k h M) p)
         and zp = padic_integer_ring p in
         let go = base_change_module (zp,O) i0 tm
         and bc = base_change_module (zp,fK) (\a. emb (i0 a)) tm
         and galo = \sg. base_change_map (zp,O) i0 (tm,tm)
                      (\x (n:num). IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg))) (x n))
         and heko = \t. base_change_map (zp,O) i0 (tm,tm)
                      (\x (n:num). hecke_module_bar k h M t (x n))
         and hekk = \t. base_change_map (zp,fK) (\a. emb (i0 a)) (tm,tm)
                      (\x (n:num). hecke_module_bar k h M t (x n)) in
         let wl = {w | w IN group_carrier(FST bc) /\
                       !l. prime l /\ ~(l divides M) /\ ~(l IN sp)
                           ==> hekk (hecke_gen l) w =
                               SND bc (emb (iota (qcoefficient (&1) fm l))) w}
                                   in
         ?th d.
           module_homomorphism O (go,(FST bc,(\c. SND bc (emb c)))) th /\
           (!c x. c IN ring_carrier O /\
                  x IN group_carrier(tate_module (jzero k h M) p)
                  ==> th (module_tensor zp (algebra_module (zp,O) i0,tm)
                            c x) =
                      module_tensor zp
                       (algebra_module (zp,fK) (\a. emb (i0 a)),tm)
                       (emb c) x) /\
           d HAS_SIZE 2 /\
           module_basis fK (subgroup_generated (FST bc) wl,SND bc)
            (IMAGE th d) /\
           (!x y. x IN d /\ y IN d /\ th x = th y ==> x = y) /\
           (let lo = {z | z IN group_carrier(FST go) /\ th z IN wl} in
            let lm = (subgroup_generated (FST go) lo,SND go) in
            module_basis O lm d /\
            submodule O go lo /\
            (!z n. z IN group_carrier(FST go) /\
                   SND go (ring_of_num O (p EXP n)) z IN lo
                   ==> z IN lo) /\
            (!sg z. sg IN group_carrier(galois_group (rational_field,k) h) /\
                    z IN lo
                    ==> galo sg z IN lo) /\
            (!l z. prime l /\ ~(l divides M) /\ ~(l IN sp) /\ z IN lo
                   ==> heko (hecke_gen l) z =
                       SND go (iota (qcoefficient (&1) fm l)) z) /\
            (!q. prime q /\ q divides M
                 ==> ?a:int.
                       (a = &0 \/ a = &1 \/ a = -- &1) /\
                       qcoefficient (&1) fm q = Cx(real_of_int a) /\
                       !z. z IN lo
                           ==> heko (hecke_gen q) z =
                               SND go (ring_of_int O a) z) /\
            (!l v m sg.
                prime l /\ ~(l divides M) /\ ~(l IN sp) /\ ~(l = p) /\
                valuation_lies_over k (v,m) l /\
                is_frobenius_at (rational_field,k) h (v,m) l sg
                ==> module_trace O lm (galo sg) =
                    iota (qcoefficient (&1) fm l)) /\
            (!q v m sg.
                prime q /\ ~(q = p) /\
                valuation_lies_over k (v,m) q /\
                is_frobenius_at (rational_field,k) h (v,m) q sg
                ==> module_det O lm (galo sg) = ring_of_num O q))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "acf alg mz nf a1 pl fps dvr ch fof hi hio" THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  USE_THEN "fof" (STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `ring_char (fK:C ring) = 0` (LABEL_TAC "chk") THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    USE_THEN "ch" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (padic_integer_ring p,fK)
      (\a. (emb:B->C) ((i0:(num->int->bool)->B) a)) /\
    ring_homomorphism
     (subring_generated complex_ring
        {qcoefficient (&1) fm q | prime q /\ ~(q divides M) /\ ~(q IN sp)},fK)
     (\z. (emb:B->C) ((iota:complex->B) z))`
  (DESTRUCT_TAC "hj hph") THENL
   [CONJ_TAC THENL
     [USE_THEN "hi" (fun hi -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_COMPOSE
        (CONJ hi (ASSUME `ring_homomorphism (O:B ring,fK:C ring) emb`))));
      USE_THEN "hio" (fun hi -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_COMPOSE
        (CONJ hi (ASSUME `ring_homomorphism (O:B ring,fK:C ring) emb`))))]
    THEN REWRITE_TAC[o_DEF] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (k:Q ring) /\ ring_homomorphism (rational_field,k) (h:real->Q)`
  (DESTRUCT_TAC "fld hom") THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
      USE_THEN "acf" ACCEPT_TAC;
      USE_THEN "alg" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [algebraic_extension]) THEN
      REWRITE_TAC[field_extension] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
        CONJUNCT2 o CONJUNCT2)];
    ALL_TAC] THEN
  USE_THEN "fld" (fun fld -> LABEL_TAC "mhk" (ISPECL [`h:real->Q`; `M:num`]
    (MATCH_MP MODULE_HECKE_MODULE_BAR fld))) THEN
  USE_THEN "mhk" (LABEL_TAC "ab" o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  USE_THEN "ab" (fun ab -> USE_THEN "pl" (fun pl ->
    LABEL_TAC "mt" (MATCH_MP MODULE_PADIC_TATE_MODULE (CONJ ab pl)))) THEN
  USE_THEN "hi" (fun hi -> USE_THEN "mt" (fun mt ->
    LABEL_TAC "mgo" (MATCH_MP MODULE_BASE_CHANGE_MODULE (CONJ hi mt)))) THEN
  USE_THEN "hj" (fun hj -> USE_THEN "mt" (fun mt ->
    LABEL_TAC "mbc" (MATCH_MP MODULE_BASE_CHANGE_MODULE (CONJ hj mt)))) THEN
  (* The map theta with the basis d, and the plane over the fraction field. *)
  MP_TAC(ISPECL
   [`k:Q ring`; `h:real->Q`; `O:B ring`; `M:num`; `fm:complex->complex`;
    `p:num`; `sp:num->bool`; `iota:complex->B`; `i0:(num->int->bool)->B`;
    `fK:C ring`; `emb:B->C`] MG_EIGENPLANE_LATTICE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:mgs_oz->mgs_kz`
   (X_CHOOSE_THEN `d:mgs_oz->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "tho") (CONJUNCTS_THEN2 (LABEL_TAC "tht")
   (CONJUNCTS_THEN2 (LABEL_TAC "ds") (CONJUNCTS_THEN2 (LABEL_TAC "dl")
   (CONJUNCTS_THEN2 (LABEL_TAC "dw") (LABEL_TAC "dinj")))))))) THEN
  USE_THEN "ds" (LABEL_TAC "fd" o CONJUNCT1 o REWRITE_RULE[HAS_SIZE]) THEN
  MP_TAC(ISPECL
   [`k:Q ring`; `h:real->Q`; `M:num`; `fm:complex->complex`; `p:num`;
    `sp:num->bool`; `fK:C ring`;
    `\a. (emb:B->C) ((i0:(num->int->bool)->B) a)`;
    `\z. (emb:B->C) ((iota:complex->B) z)`]
   MG_EIGENPLANE_TATE_MODULE_JZERO_FIELD) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2
     (LABEL_TAC "gst" o
      GEN_REWRITE_RULE BINDER_CONV [RIGHT_FORALL_IMP_THM] o
      GEN_REWRITE_RULE (BINDER_CONV o BINDER_CONV) [IMP_CONJ])
   (CONJUNCTS_THEN2 (LABEL_TAC "tr") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "det") (LABEL_TAC "uq"))))))) THEN
  MAP_EVERY EXISTS_TAC [`th:mgs_oz->mgs_kz`; `d:mgs_oz->bool`] THEN
  ABBREV_TAC `tg = tate_module (jzero (k:Q ring) (h:real->Q) M) p` THEN
  ABBREV_TAC `sm = tate_module_smul (jzero (k:Q ring) (h:real->Q) M) p` THEN
  ABBREV_TAC
   `go = base_change_module (padic_integer_ring p,(O:B ring))
          (i0:(num->int->bool)->B)
          (tg:(num->mgs_jz)group,
           sm:(num->int->bool)->(num->mgs_jz)->num->mgs_jz)` THEN
  ABBREV_TAC
   `bc = base_change_module (padic_integer_ring p,(fK:C ring))
          (\a. (emb:B->C) ((i0:(num->int->bool)->B) a))
          (tg:(num->mgs_jz)group,
           sm:(num->int->bool)->(num->mgs_jz)->num->mgs_jz)` THEN
  USE_THEN "sub" (fun sub ->
    let t = rand(concl sub) in
    ABBREV_TAC(mk_eq(mk_var("wl",type_of t),t))) THEN
  (* The lattice lemma at theta. *)
  MP_TAC(ISPECL
   [`O:B ring`; `fK:C ring`; `emb:B->C`;
    `FST(go:mgs_oz group#(B->mgs_oz->mgs_oz))`;
    `SND(go:mgs_oz group#(B->mgs_oz->mgs_oz))`;
    `FST(bc:mgs_kz group#(C->mgs_kz->mgs_kz))`;
    `SND(bc:mgs_kz group#(C->mgs_kz->mgs_kz))`;
    `th:mgs_oz->mgs_kz`; `wl:mgs_kz->bool`; `d:mgs_oz->bool`]
   MODULE_SEMILINEAR_LATTICE) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "slo") (CONJUNCTS_THEN2
   (LABEL_TAC "sat") (CONJUNCTS_THEN2 (LABEL_TAC "scal")
     (LABEL_TAC "pairs")))) THEN
  USE_THEN "tho" (LABEL_TAC "thg" o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  ABBREV_TAC
   `lo = {z:mgs_oz | z IN group_carrier(FST(go:mgs_oz group#
                                           (B->mgs_oz->mgs_oz))) /\
                     (th:mgs_oz->mgs_kz) z IN wl}` THEN
  SUBGOAL_THEN
   `!z:mgs_oz. z IN lo <=>
               z IN group_carrier(FST(go:mgs_oz group#(B->mgs_oz->mgs_oz))) /\
               (th:mgs_oz->mgs_kz) z IN wl`
  (LABEL_TAC "inlo") THENL
   [EXPAND_TAC "lo" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  (* An endomorphism u of the Tate module: its base changes and theta. *)
  SUBGOAL_THEN
   `!u. module_homomorphism (padic_integer_ring p)
         ((tg:(num->mgs_jz)group,
           sm:(num->int->bool)->(num->mgs_jz)->num->mgs_jz),(tg,sm)) u
        ==> module_homomorphism O (go,go)
             (base_change_map (padic_integer_ring p,(O:B ring))
               (i0:(num->int->bool)->B) ((tg,sm),(tg,sm)) u) /\
            module_homomorphism fK (bc,bc)
             (base_change_map (padic_integer_ring p,(fK:C ring))
               (\a. (emb:B->C) (i0 a)) ((tg,sm),(tg,sm)) u) /\
            (!z. z IN group_carrier(FST(go:mgs_oz group#(B->mgs_oz->mgs_oz)))
                 ==> base_change_map (padic_integer_ring p,fK)
                       (\a. emb (i0 a)) ((tg,sm),(tg,sm)) u
                       ((th:mgs_oz->mgs_kz) z) =
                     th (base_change_map (padic_integer_ring p,O) i0
                          ((tg,sm),(tg,sm)) u z))`
  (LABEL_TAC "bcm") THENL
   [X_GEN_TAC `u:(num->mgs_jz)->num->mgs_jz` THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`padic_integer_ring p`; `O:B ring`; `i0:(num->int->bool)->B`;
        `tg:(num->mgs_jz)group`;
        `sm:(num->int->bool)->(num->mgs_jz)->num->mgs_jz`;
        `tg:(num->mgs_jz)group`;
        `sm:(num->int->bool)->(num->mgs_jz)->num->mgs_jz`;
        `u:(num->mgs_jz)->num->mgs_jz`] BASE_CHANGE_MAP) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(ISPECL
       [`padic_integer_ring p`; `fK:C ring`;
        `\a. (emb:B->C) ((i0:(num->int->bool)->B) a)`;
        `tg:(num->mgs_jz)group`;
        `sm:(num->int->bool)->(num->mgs_jz)->num->mgs_jz`;
        `tg:(num->mgs_jz)group`;
        `sm:(num->int->bool)->(num->mgs_jz)->num->mgs_jz`;
        `u:(num->mgs_jz)->num->mgs_jz`] BASE_CHANGE_MAP) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(ISPECL
       [`padic_integer_ring p`; `padic_integer_ring p`; `O:B ring`;
        `fK:C ring`; `i0:(num->int->bool)->B`;
        `\a. (emb:B->C) ((i0:(num->int->bool)->B) a)`;
        `\a:num->int->bool. a`; `emb:B->C`;
        `(tg:(num->mgs_jz)group,
          sm:(num->int->bool)->(num->mgs_jz)->num->mgs_jz)`;
        `(tg:(num->mgs_jz)group,
          sm:(num->int->bool)->(num->mgs_jz)->num->mgs_jz)`;
        `\x:num->mgs_jz. x`; `th:mgs_oz->mgs_kz`;
        `u:(num->mgs_jz)->num->mgs_jz`; `u:(num->mgs_jz)->num->mgs_jz`]
       BASE_CHANGE_SEMILINEAR_MAP_INTERTWINE) THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID; MODULE_HOMOMORPHISM_ID; ETA_AX;
                      FST; SND]];
    ALL_TAC] THEN
  (* The Galois group and the Hecke algebra act on the Tate module. *)
  SUBGOAL_THEN
   `(!sg. sg IN group_carrier(galois_group (rational_field,(k:Q ring))
                                           (h:real->Q))
          ==> module_homomorphism (padic_integer_ring p)
               ((tg:(num->mgs_jz)group,
                 sm:(num->int->bool)->(num->mgs_jz)->num->mgs_jz),(tg,sm))
               (\(x:num->mgs_jz) (n:num).
                    IMAGE (frag_extend (frag_of o
                      IMAGE (laurent_coeffmap (k,k) sg))) (x n))) /\
    (!t. t IN ring_carrier hecke_alg
         ==> module_homomorphism (padic_integer_ring p)
               ((tg:(num->mgs_jz)group,
                 sm:(num->int->bool)->(num->mgs_jz)->num->mgs_jz),(tg,sm))
               (\(x:num->mgs_jz) (n:num).
                    hecke_module_bar (k:Q ring) (h:real->Q) M t (x n)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "galT") (LABEL_TAC "hekT")) THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `sg:Q->Q` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`jzero (k:Q ring) (h:real->Q) M`; `p:num`;
        `IMAGE (frag_extend (frag_of o
           IMAGE (laurent_coeffmap (k:Q ring,k) sg)))`]
       TATE_MODULE_COMPONENTWISE_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [MATCH_MP_TAC GALOIS_GROUP_JZERO_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
        SIMP_TAC[]];
      X_GEN_TAC `t:(num->num)->int` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`jzero (k:Q ring) (h:real->Q) M`; `p:num`;
        `hecke_module_bar (k:Q ring) (h:real->Q) M t`]
       TATE_MODULE_COMPONENTWISE_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [MP_TAC(ISPECL
         [`hecke_alg`; `jzero (k:Q ring) (h:real->Q) M`;
          `hecke_module_bar (k:Q ring) (h:real->Q) M`;
          `t:(num->num)->int`] MODULE_HOMOMORPHISM_SCALAR) THEN
        ASM_REWRITE_TAC[module_homomorphism] THEN SIMP_TAC[];
        SIMP_TAC[]]];
    ALL_TAC] THEN
  (* A Frobenius element is in the Galois group; iota (a_l) is in O. *)
  SUBGOAL_THEN
   `!l v m sg. is_frobenius_at (rational_field,k) (h:real->Q) (v,m) l sg
               ==> sg IN group_carrier(galois_group (rational_field,k) h)`
  (LABEL_TAC "frg") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[is_frobenius_at; decomposition_group] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN SPEC_TAC(`sg:Q->Q`,`sg:Q->Q`) THEN
    REWRITE_TAC[GSYM SUBSET; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l divides M) /\ ~(l IN sp)
        ==> (iota:complex->B) (qcoefficient (&1) fm l) IN ring_carrier O`
  (LABEL_TAC "ioc") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "hio" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_ELIM_THM] THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* Saturation at p. *)
    MAP_EVERY X_GEN_TAC [`z:mgs_oz`; `n:num`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "sat" MATCH_MP_TAC THEN
    EXISTS_TAC `ring_of_num (O:B ring) (p EXP n)` THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    USE_THEN "ch" (fun th ->
      REWRITE_TAC[REWRITE_RULE[RING_CHAR_EQ_0] th]) THEN
    ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ];
    (* The Galois group. *)
    MAP_EVERY X_GEN_TAC [`sg:Q->Q`; `z:mgs_oz`] THEN STRIP_TAC THEN
    USE_THEN "galT" (fun galT -> USE_THEN "gst" (fun gst ->
      FIRST_ASSUM(fun sgth ->
        mg_stable_pair_tac "g" (MATCH_MP gst sgth) (MATCH_MP galT sgth))))
    THEN CONJ_TAC THENL
     [USE_THEN "go" (MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "gs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* The Hecke operators at the good primes. *)
    MAP_EVERY X_GEN_TAC [`l:num`; `z:mgs_oz`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `hecke_gen l IN ring_carrier hecke_alg` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "hekT" (fun hekT ->
      mg_stable_scal_tac
       (MATCH_MP hekT (ASSUME `hecke_gen l IN ring_carrier hecke_alg`))
       `(iota:complex->B) (qcoefficient (&1) fm l)`
       (USE_THEN "ioc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[])
       (EXPAND_TAC "wl" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `w:mgs_kz` THEN
        DISCH_THEN(MP_TAC o SPEC `l:num` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[])
       MATCH_MP_TAC) THEN
    ASM_REWRITE_TAC[];
    (* The Hecke operators at the primes of the level. *)
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    USE_THEN "uq" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:int` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "usc"))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `hecke_gen q IN ring_carrier hecke_alg` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "hekT" (fun hekT ->
      mg_stable_scal_tac
       (MATCH_MP hekT (ASSUME `hecke_gen q IN ring_carrier hecke_alg`))
       `ring_of_int (O:B ring) a`
       (REWRITE_TAC[RING_OF_INT])
       (REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
          (ASSUME `ring_homomorphism (O:B ring,fK:C ring) emb`)] THEN
        USE_THEN "usc" ACCEPT_TAC)
       ACCEPT_TAC);
    (* The trace of a Frobenius element. *)
    MAP_EVERY X_GEN_TAC [`l:num`; `v:Q->bool`; `m:Q->bool`; `sg:Q->Q`] THEN
    STRIP_TAC THEN
    USE_THEN "frg" (fun frg -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP frg)) THEN
    USE_THEN "galT" (fun galT -> USE_THEN "gst" (fun gst ->
      FIRST_ASSUM(fun sgth ->
        mg_stable_pair_tac "g" (MATCH_MP gst sgth) (MATCH_MP galT sgth))))
    THEN USE_THEN "ioc" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun cth -> USE_THEN "gt" (fun gt ->
      REWRITE_TAC[MATCH_MP gt cth])) THEN
    USE_THEN "tr" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:Q->bool`; `m:Q->bool`] THEN ASM_REWRITE_TAC[];
    (* The determinant of a Frobenius element. *)
    MAP_EVERY X_GEN_TAC [`q:num`; `v:Q->bool`; `m:Q->bool`; `sg:Q->Q`] THEN
    STRIP_TAC THEN
    USE_THEN "frg" (fun frg -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP frg)) THEN
    USE_THEN "galT" (fun galT -> USE_THEN "gst" (fun gst ->
      FIRST_ASSUM(fun sgth ->
        mg_stable_pair_tac "g" (MATCH_MP gst sgth) (MATCH_MP galT sgth))))
    THEN USE_THEN "gd" (fun gd -> REWRITE_TAC
     [MATCH_MP gd (ISPECL [`O:B ring`; `q:num`] RING_OF_NUM)]) THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (ASSUME `ring_homomorphism (O:B ring,fK:C ring) emb`)] THEN
    USE_THEN "det" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:Q->bool`; `m:Q->bool`] THEN ASM_REWRITE_TAC[]]);;

do_list remove_type_abbrev ["mgs_t"; "mgs_jz"; "mgs_oz"; "mgs_kz"];;
the_interface := mg_eigenplane_stable_saved_interface;;
type_invention_error := mg_eigenplane_stable_saved_tie;;
