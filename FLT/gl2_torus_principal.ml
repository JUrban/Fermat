(* ========================================================================= *)
(* Modules of GL2 of a finite prime field with a vector fixed by the         *)
(* unipotent matrices: the lattice of functions on the projective line and   *)
(* its reduction.                                                            *)
(*                                                                           *)
(* Continuation of FLT/gl2_torus_spherical.ml. G = GL2(F_q), q prime,        *)
(* M an irreducible module over an algebraically closed field k of           *)
(* characteristic 0 on which the scalar matrices act trivially, with a       *)
(* spherical pair (v, lam): the vectors fixed by the diagonal matrices are   *)
(* the line k v, lam is a linear form invariant under the diagonal matrices  *)
(* with lam(v) = 1. Here M has a nonzero vector fixed by all (1 t; 0 1).     *)
(*                                                                           *)
(*   - General lemmas: independence under restriction of scalars; a family   *)
(*     of vectors dual to a family of linear forms is a basis, of the space  *)
(*     and of the lattice of the vectors where the forms take values in a    *)
(*     subring, and gives the trace (MODULE_DUAL_FAMILY_LATTICE); the        *)
(*     reduction of such a lattice into a module of functions                *)
(*     (GROUP_FUNCTION_LATTICE_REDUCTION); the transport of a reduction      *)
(*     along an isomorphism of the target (GROUP_LATTICE_REDUCTION_TARGET),  *)
(*     in particular onto the quotient by the zero submodule.                *)
(*   - The vector v0 fixed by the unipotent matrices on which the diagonal   *)
(*     matrices act by a character chm(a)/chm(d), chm not trivial; the       *)
(*     linear form ell with ell(v0) = 1 that transforms by the same          *)
(*     character under the upper triangular matrices; the map J from M to    *)
(*     the functions on the lines, J(y)(L) = ell(r^-1 y) for a matrix r of   *)
(*     determinant 1 that carries the line of (1,0) to L.                    *)
(*   - If chm^2 is not trivial the vectors r v0 are a basis dual to the      *)
(*     values of J, and the trace of diag(a,1), a <> 1, is chm(a) +          *)
(*     1/chm(a). If chm^2 is trivial the values of J(y) have sum 0 and the   *)
(*     vectors (q/(q+1)) (r v0 - v0) are dual to the values at the lines     *)
(*     other than the line of (1,0).                                         *)
(*   - GL2_PRINCIPAL_SPHERICAL_REDUCTION: the lattice of the y with J(y)     *)
(*     integral reduces into the functions on the lines over the residue     *)
(*     field, equivariantly up to the reduction of chm of the determinant.   *)
(*                                                                           *)
(* The file sets the numeral priority to num and type_invention_error on for *)
(* its text, and restores both at the end.                                   *)
(* ========================================================================= *)

needs "FLT/gl2_torus_spherical.ml";;

let gl2_torus_principal_saved_interface = !the_interface;;
let gl2_torus_principal_saved_invention = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Independence over a field implies independence over a subring.            *)
(* ------------------------------------------------------------------------- *)

let MODULE_INDEPENDENT_RESTRICT_SCALARS = prove
 (`!(b:B ring) (k:A ring) (iota:B->A) (M:C group#(A->C->C)) s.
        ring_monomorphism (b,k) iota /\ module_independent k M s
        ==> module_independent b (restrict_scalars iota M) s`,
  REWRITE_TAC[FORALL_PAIR_THM; RESTRICT_SCALARS_PAIR] THEN
  MAP_EVERY X_GEN_TAC
   [`b:B ring`; `k:A ring`; `iota:B->A`; `vg:C group`; `sm:A->C->C`;
    `s:C->bool`] THEN
  REWRITE_TAC[module_independent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kind"))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MAP_EVERY X_GEN_TAC [`t:C->bool`; `c:C->B`] THEN STRIP_TAC THEN
  REMOVE_THEN "kind"
   (MP_TAC o SPECL [`t:C->bool`; `\x:C. (iota:B->A) (c x)`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:C` THEN
  ASM_CASES_TAC `(x:C) IN t` THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* A dual family. Let ph i (i in ys) be linear forms on a vector space M     *)
(* over k and yv i (i in a finite subset ix of ys) vectors with ph i (yv j)  *)
(* = 1 for i = j and 0 otherwise (i, j in ix), such that a vector on which   *)
(* all ph i, i in ix, vanish is 0. Then y = SUM ph i (y) yv i for all y, the *)
(* yv i are a basis of M; and if iota : b -> k is a monomorphism and all     *)
(* ph i (yv j), i in ys, lie in iota(b), then the yv i are a basis over b of *)
(* the lattice of the y with ph i (y) in iota(b) for all i in ys.            *)
(* ------------------------------------------------------------------------- *)

let MODULE_DUAL_FAMILY_LATTICE = prove
 (`!(b:B ring) (iota:B->A) (k:A ring) (M:C group#(A->C->C))
    (ys:P->bool) (ix:P->bool) (ph:P->C->A) (yv:P->C) la.
        field k /\ ring_monomorphism (b,k) iota /\ module k M /\
        FINITE ix /\ ix SUBSET ys /\
        (!i. i IN ys ==> module_homomorphism k (M,ring_module k) (ph i)) /\
        (!i. i IN ix ==> yv i IN group_carrier(FST M)) /\
        (!i j. i IN ix /\ j IN ix
               ==> ph i (yv j) = if i = j then ring_1 k else ring_0 k) /\
        (!i j. i IN ys /\ j IN ix
               ==> ?z. z IN ring_carrier b /\ iota z = ph i (yv j)) /\
        (!y. y IN group_carrier(FST M) /\
             (!i. i IN ix ==> ph i y = ring_0 k)
             ==> y = group_id(FST M)) /\
        la = {y | y IN group_carrier(FST M) /\
                  !i. i IN ys
                      ==> ?z. z IN ring_carrier b /\ iota z = ph i y}
        ==> FINITE(IMAGE yv ix) /\
            (!i j. i IN ix /\ j IN ix /\ yv i = yv j ==> i = j) /\
            (!y. y IN group_carrier(FST M)
                 ==> y = group_sum (FST M) ix (\i. SND M (ph i y) (yv i))) /\
            module_basis k M (IMAGE yv ix) /\
            submodule b (restrict_scalars iota M) la /\
            module_basis b
              (subgroup_generated (FST M) la,SND(restrict_scalars iota M))
              (IMAGE yv ix)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; RESTRICT_SCALARS_PAIR] THEN
  MAP_EVERY X_GEN_TAC
   [`b:B ring`; `iota:B->A`; `k:A ring`; `vg:C group`; `sm:A->C->C`;
    `ys:P->bool`; `ix:P->bool`; `ph:P->C->A`; `yv:P->C`; `la:C->bool`] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 9 then LABEL_TAC "det" (gl2ts_guard th)
      else if i = 10 then
        LABEL_TAC "lain" (REWRITE_RULE[EXTENSION; IN_ELIM_THM] th)
      else if i >= 5 then
        LABEL_TAC (el (i - 5) ["phom"; "yin"; "dual"; "val"]) th
      else ASSUME_TAC th) (zip (0--10) (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `!i:P. i IN ix ==> i IN ys` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module b (vg:C group,(\a. (sm:A->C->C) ((iota:B->A) a)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN ys
        ==> (!x. x IN group_carrier vg
                 ==> (ph:P->C->A) i x IN ring_carrier k) /\
            ph i (group_id vg) = ring_0 k /\
            (!x. x IN group_carrier vg
                 ==> ph i (group_inv vg x) = ring_neg k (ph i x)) /\
            (!x y. x IN group_carrier vg /\ y IN group_carrier vg
                   ==> ph i (group_mul vg x y) =
                       ring_add k (ph i x) (ph i y)) /\
            (!a x. a IN ring_carrier k /\ x IN group_carrier vg
                   ==> ph i ((sm:A->C->C) a x) = ring_mul k a (ph i x))`
  (LABEL_TAC "phf") THENL
   [X_GEN_TAC `i:P` THEN DISCH_TAC THEN
    gl2ts_inst "phom" [`i:P`] (ASM_REWRITE_TAC[]) THEN
    REWRITE_TAC[module_homomorphism; ring_module] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
             RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN ring_carrier b ==> (iota:B->A) z IN ring_carrier k) /\
    iota(ring_0 b) = ring_0 k /\ iota(ring_1 b) = ring_1 k /\
    (!z. z IN ring_carrier b ==> iota(ring_neg b z) = ring_neg k (iota z)) /\
    (!z z'. z IN ring_carrier b /\ z' IN ring_carrier b
            ==> iota(ring_add b z z') = ring_add k (iota z) (iota z')) /\
    (!z z'. z IN ring_carrier b /\ z' IN ring_carrier b
            ==> iota(ring_mul b z z') = ring_mul k (iota z) (iota z'))`
  STRIP_ASSUME_TAC THENL
   [(let ih = ASSUME `ring_homomorphism (b,k) (iota:B->A)` in
     REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 ih;
                 MATCH_MP RING_HOMOMORPHISM_1 ih;
                 MATCH_MP RING_HOMOMORPHISM_NEG ih;
                 MATCH_MP RING_HOMOMORPHISM_ADD ih;
                 MATCH_MP RING_HOMOMORPHISM_MUL ih]) THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `b:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j:P. i IN ix /\ j IN ix /\ (yv:P->C) i = yv j ==> i = j`
  (LABEL_TAC "yinj" o gl2ts_guard) THENL
   [MAP_EVERY X_GEN_TAC [`i:P`; `j:P`] THEN STRIP_TAC THEN
    REMOVE_THEN "dual" (fun th ->
      MP_TAC(SPECL [`i:P`; `j:P`] th) THEN
      MP_TAC(SPECL [`i:P`; `i:P`] th)) THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `i:P = j` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier vg
        ==> y = group_sum vg ix (\i:P. (sm:A->C->C) (ph i y) (yv i))`
  (LABEL_TAC "exp") THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!j. j IN ix
          ==> (ph:P->C->A) j
                (group_sum vg ix (\i:P. (sm:A->C->C) (ph i y) (yv i))) =
              ph j y`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:P` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `(vg:C group,sm:A->C->C)`; `ring_module (k:A ring)`;
        `(ph:P->C->A) j`; `ix:P->bool`; `\i:P. (ph:P->C->A) i y`;
        `yv:P->C`] MODULE_HOMOMORPHISM_GROUP_SUM_FAMILY) THEN
      REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[MODULE_RING_MODULE]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[ring_module; FST; SND] THEN
      ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum k ix
         (\i:P. if i = j then (ph:P->C->A) j y else ring_0 k)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:P` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
        ASM_CASES_TAC `i:P = j` THEN
        ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
        ASM_SIMP_TAC[RING_SUM_DELTA]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`vg:C group`; `y:C`;
      `group_sum vg ix (\i:P. (sm:A->C->C) ((ph:P->C->A) i y) (yv i))`]
     GROUP_DIV_EQ_ID) THEN
    REWRITE_TAC[GROUP_SUM] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "det" (MATCH_MP_TAC o gl2ts_plain) THEN
    ASM_SIMP_TAC[GROUP_DIV; GROUP_SUM] THEN
    X_GEN_TAC `j:P` THEN DISCH_TAC THEN REWRITE_TAC[group_div] THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_SUM; RING_ADD_RNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (yv:P->C) ix SUBSET group_carrier vg` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_basis k (vg:C group,sm:A->C->C) (IMAGE (yv:P->C) ix)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[module_basis; module_independent] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`t:C->bool`; `c:C->A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (LABEL_TAC "tsub" o REWRITE_RULE[SUBSET; IN_IMAGE])
       (CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "csum")))) THEN
      SUBGOAL_THEN `!x:C. x IN t ==> x IN group_carrier vg` ASSUME_TAC THENL
       [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
        gl2ts_inst "tsub" [`x:C`] (ASM_REWRITE_TAC[]) THEN
        DISCH_THEN(X_CHOOSE_THEN `j:P`
         (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      gl2ts_inst "tsub" [`x:C`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(X_CHOOSE_THEN `j:P`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
      USE_THEN "csum" (MP_TAC o AP_TERM `(ph:P->C->A) j`) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `(vg:C group,sm:A->C->C)`; `ring_module (k:A ring)`;
        `(ph:P->C->A) j`; `t:C->bool`; `c:C->A`; `\x:C. x`]
       MODULE_HOMOMORPHISM_GROUP_SUM_FAMILY) THEN
      REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[MODULE_RING_MODULE]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[ring_module; FST; SND] THEN
      ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
      SUBGOAL_THEN
       `ring_sum k t (\i:C. ring_mul k (c i) ((ph:P->C->A) j i)) =
        ring_sum k t (\i:C. if i = yv j then c (yv j) else ring_0 k)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:C` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        gl2ts_inst "tsub" [`w:C`] (ASM_REWRITE_TAC[]) THEN
        DISCH_THEN(X_CHOOSE_THEN `i:P`
         (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
        ASM_SIMP_TAC[] THEN ASM_CASES_TAC `j:P = i` THEN
        ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        USE_THEN "yinj" (MP_TAC o SPECL [`i:P`; `j:P`] o gl2ts_plain) THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
        ASM_SIMP_TAC[RING_SUM_DELTA]];
      MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      USE_THEN "exp" (fun th -> GEN_REWRITE_TAC LAND_CONV
       [MATCH_MP th (ASSUME `(y:C) IN group_carrier vg`)]) THEN
      MATCH_MP_TAC IN_SUBGROUP_SUM THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL [`k:A ring`; `vg:C group`; `sm:A->C->C`]
          SUBMODULE_IMP_SUBGROUP) THEN
        MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `i:P` THEN REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`k:A ring`; `vg:C group`; `sm:A->C->C`]
        MODULE_SPAN_CLOSED) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule b (vg:C group,(\a. (sm:A->C->C) ((iota:B->A) a))) la`
  ASSUME_TAC THENL
   [REWRITE_TAC[submodule; subgroup_of; SUBSET] THEN
    USE_THEN "lain" (fun th -> REWRITE_TAC[th; GROUP_ID]) THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      X_GEN_TAC `i:P` THEN DISCH_TAC THEN
      EXISTS_TAC `ring_0 b:B` THEN ASM_SIMP_TAC[RING_0];
      X_GEN_TAC `x:C` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx")) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN X_GEN_TAC `i:P` THEN DISCH_TAC THEN
      gl2ts_inst "hx" [`i:P`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_neg b z:B` THEN ASM_SIMP_TAC[RING_NEG];
      MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx"))
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hy"))) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN X_GEN_TAC `i:P` THEN DISCH_TAC THEN
      gl2ts_inst "hx" [`i:P`]
       (gl2ts_inst "hy" [`i:P`] (ASM_REWRITE_TAC[])) THEN
      DISCH_THEN(X_CHOOSE_THEN `z':B` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_add b z z':B` THEN ASM_SIMP_TAC[RING_ADD];
      MAP_EVERY X_GEN_TAC [`a:B`; `x:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx"))) THEN
      SUBGOAL_THEN `(iota:B->A) a IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(MATCH_MP MODULE_SMUL
         (ASSUME `module k (vg:C group,sm:A->C->C)`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `i:P` THEN DISCH_TAC THEN
      gl2ts_inst "hx" [`i:P`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_mul b a z:B` THEN ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (yv:P->C) ix SUBSET la` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `j:P` THEN DISCH_TAC THEN
    USE_THEN "lain" (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_basis b
     (subgroup_generated vg la,(\a. (sm:A->C->C) ((iota:B->A) a)))
     (IMAGE (yv:P->C) ix)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`b:B ring`; `vg:C group`; `\a. (sm:A->C->C) ((iota:B->A) a)`;
      `la:C->bool`; `IMAGE (yv:P->C) ix`] MODULE_BASIS_SUBMODULE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[RESTRICT_SCALARS_PAIR] (ISPECL
       [`b:B ring`; `k:A ring`; `iota:B->A`; `(vg:C group,sm:A->C->C)`;
        `IMAGE (yv:P->C) ix`] MODULE_INDEPENDENT_RESTRICT_SCALARS)) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `module_basis k (vg:C group,sm:A->C->C) (IMAGE (yv:P->C) ix)` THEN
      SIMP_TAC[module_basis];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE
       `(s:C->bool) SUBSET t ==> u INTER s SUBSET t`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:C` THEN
    USE_THEN "lain" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hy")) THEN
    USE_THEN "exp" (fun th -> GEN_REWRITE_TAC LAND_CONV
     [MATCH_MP th (ASSUME `(y:C) IN group_carrier vg`)]) THEN
    MATCH_MP_TAC IN_SUBGROUP_SUM THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`b:B ring`; `vg:C group`; `\a. (sm:A->C->C) ((iota:B->A) a)`]
       SUBMODULE_IMP_SUBGROUP) THEN
      MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:P` THEN REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    gl2ts_inst "hy" [`i:P`] (ASM_SIMP_TAC[]) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    MP_TAC(ISPECL
     [`b:B ring`; `vg:C group`; `\a. (sm:A->C->C) ((iota:B->A) a)`]
     MODULE_SPAN_CLOSED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`IMAGE (yv:P->C) ix`; `z:B`; `(yv:P->C) i`] o el 4 o CONJUNCTS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
    USE_THEN "yinj" (ACCEPT_TAC o gl2ts_plain);
    USE_THEN "exp" ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The trace of an endomorphism in terms of a basis yv i and the linear      *)
(* forms ph i that give the coordinates: the sum of the ph i (f (yv i)).     *)
(* ------------------------------------------------------------------------- *)

let MODULE_TRACE_COORDINATE_FORMS = prove
 (`!(k:A ring) (M:C group#(A->C->C)) (ix:P->bool) (ph:P->C->A) (yv:P->C) f.
        module k M /\ FINITE ix /\
        (!i. i IN ix ==> yv i IN group_carrier(FST M)) /\
        (!i j. i IN ix /\ j IN ix /\ yv i = yv j ==> i = j) /\
        module_basis k M (IMAGE yv ix) /\
        (!i x. i IN ix /\ x IN group_carrier(FST M)
               ==> ph i x IN ring_carrier k) /\
        (!y. y IN group_carrier(FST M)
             ==> y = group_sum (FST M) ix (\i. SND M (ph i y) (yv i))) /\
        module_homomorphism k (M,M) f
        ==> module_trace k M f = ring_sum k ix (\i. ph i (f (yv i)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `vg:C group`; `sm:A->C->C`; `ix:P->bool`; `ph:P->C->A`;
    `yv:P->C`; `f:C->C`] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 3 then LABEL_TAC "yinj" (gl2ts_guard th)
      else if i = 6 then LABEL_TAC "exp" th
      else ASSUME_TAC th) (zip (0--7) (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `!j. j IN ix ==> (@j':P. j' IN ix /\ (yv:P->C) j' = yv j) = j`
  (LABEL_TAC "sel") THENL
   [X_GEN_TAC `j:P` THEN DISCH_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `j':P` THEN REWRITE_TAC[] THEN EQ_TAC THENL
     [STRIP_TAC THEN USE_THEN "yinj" (MATCH_MP_TAC o gl2ts_plain) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier vg ==> (f:C->C) x IN group_carrier vg`
  (LABEL_TAC "fcar") THENL
   [UNDISCH_TAC
     `module_homomorphism k ((vg:C group,sm:A->C->C),(vg,sm)) (f:C->C)` THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(vg:C group,sm:A->C->C)`; `f:C->C`; `IMAGE (yv:P->C) ix`;
    `\(y:C) (z:C). (ph:P->C->A) (@j. j IN ix /\ (yv:P->C) j = z)
                                ((f:C->C) y)`]
   MODULE_TRACE_BASIS) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:P` THEN DISCH_TAC THEN X_GEN_TAC `j:P` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `i:P` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`vg:C group`; `yv:P->C`;
        `\z:C. (sm:A->C->C)
                ((ph:P->C->A) (@j. j IN ix /\ (yv:P->C) j = z)
                              ((f:C->C) (yv (i:P)))) z`;
        `ix:P->bool`] GROUP_SUM_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "yinj" (ACCEPT_TAC o gl2ts_plain);
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF] THEN
      TRANS_TAC EQ_TRANS
       `group_sum vg ix
         (\j:P. (sm:A->C->C) ((ph:P->C->A) j ((f:C->C) (yv (i:P))))
                             (yv j))` THEN
      CONJ_TAC THENL
       [USE_THEN "exp" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:P` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN ASM_SIMP_TAC[]]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `yv:P->C`;
    `\y:C. (ph:P->C->A) (@j. j IN ix /\ (yv:P->C) j = y) ((f:C->C) y)`;
    `ix:P->bool`] RING_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [USE_THEN "yinj" (ACCEPT_TAC o gl2ts_plain); DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `i:P` THEN DISCH_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A reduction onto vm gives one onto vm' along an equivariant linear map h  *)
(* of vm onto vm' with trivial kernel.                                       *)
(* ------------------------------------------------------------------------- *)

let GROUP_LATTICE_REDUCTION_TARGET = prove
 (`!(b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K) (G:L group)
    (M:C group#(A->C->C)) (act:L->C->C) (vm:D group#(K->D->D)) (ra:L->D->D)
    (vm':E group#(K->E->E)) (ra':L->E->E) (h:D->E).
        ring_homomorphism (b,kf) pl /\
        group_lattice_reduction b iota k kf pl G M act vm ra /\
        group_module kf G vm' ra' /\
        group_module_homomorphism kf G (vm,vm') (ra,ra') h /\
        IMAGE h (group_carrier(FST vm)) = group_carrier(FST vm') /\
        (!x. x IN group_carrier(FST vm) /\ h x = group_id(FST vm')
             ==> x = group_id(FST vm))
        ==> group_lattice_reduction b iota k kf pl G M act vm' ra'`,
  REWRITE_TAC[FORALL_PAIR_THM; group_lattice_reduction; FST; SND;
              RESTRICT_SCALARS_PAIR] THEN
  MAP_EVERY X_GEN_TAC
   [`b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`;
    `G:L group`; `vg:C group`; `sm:A->C->C`; `act:L->C->C`;
    `wg:D group`; `wm:K->D->D`; `ra:L->D->D`; `xg:E group`; `xm:K->E->E`;
    `ra':L->E->E`; `h:D->E`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "hhom") (LABEL_TAC "heq") o
      REWRITE_RULE[group_module_homomorphism; FST])
     (CONJUNCTS_THEN2 (LABEL_TAC "him")
       (LABEL_TAC "hker" o gl2ts_guard)))))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`la:C->bool`; `bs:C->bool`; `u:C->D`] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i >= 6 then
        LABEL_TAC (el (i - 6) ["uhom"; "uim"; "usm"; "ueq"; "uker"]) th
      else ASSUME_TAC th) (zip (0--10) (CONJUNCTS th))) THEN
  USE_THEN "hhom" (STRIP_ASSUME_TAC o REWRITE_RULE
   [module_homomorphism; group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `!d. d IN ring_carrier b ==> (pl:B->K) d IN ring_carrier kf`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `b:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN la ==> (u:C->D) y IN group_carrier wg`
  (LABEL_TAC "ucar") THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    USE_THEN "uim" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`la:C->bool`; `bs:C->bool`; `\y:C. (h:D->E) ((u:C->D) y)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `wg:D group` THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    USE_THEN "him" (SUBST1_TAC o SYM) THEN
    USE_THEN "uim" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM IMAGE_o; o_DEF];
    MAP_EVERY X_GEN_TAC [`d:B`; `y:C`] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`s:L`; `y:C`] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    USE_THEN "uker" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(y:C) IN la`))]) THEN
    EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "hker" (MATCH_MP_TAC o gl2ts_plain) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of a lattice of functions. Let ph i (i in a finite set ys)  *)
(* be linear forms on M that separate the vectors, la the lattice of the y   *)
(* with all ph i (y) in iota(b), and suppose that ph i (s y) =               *)
(* iota(c) ph (af s i) (y) with c in b and pl(c) = chq(s), where pl : b ->   *)
(* kf is onto with kernel generated by pu, and that la has a finite basis    *)
(* over b that is a basis of M. Then y |-> (i |-> pl(ph i (y))) is a         *)
(* reduction of la onto a submodule sa of the functions on ys with values in *)
(* kf, equivariant for the action f |-> (i |-> f (af s i)) twisted by chq.   *)
(* ------------------------------------------------------------------------- *)

let GROUP_FUNCTION_LATTICE_REDUCTION = prove
 (`!(b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K) (G:L group)
    (M:C group#(A->C->C)) (act:L->C->C) (ys:P->bool) (ph:P->C->A)
    (pa:L->(P->K)->(P->K)) (af:L->P->P) (chq:L->K) pu la.
        field k /\ ring_monomorphism (b,k) iota /\ field kf /\
        ring_epimorphism (b,kf) pl /\
        pu IN ring_carrier b /\ ~(pu = ring_0 b) /\
        (!d. d IN ring_carrier b
             ==> (pl d = ring_0 kf <=>
                  ?z. z IN ring_carrier b /\ d = ring_mul b pu z)) /\
        group_module k G M act /\ FINITE ys /\
        (!i. i IN ys ==> module_homomorphism k (M,ring_module k) (ph i)) /\
        (!y. y IN group_carrier(FST M) /\
             (!i. i IN ys ==> ph i y = ring_0 k)
             ==> y = group_id(FST M)) /\
        la = {y | y IN group_carrier(FST M) /\
                  !i. i IN ys
                      ==> ?z. z IN ring_carrier b /\ iota z = ph i y} /\
        submodule b (restrict_scalars iota M) la /\
        (?bl. FINITE bl /\
              module_basis b
               (subgroup_generated (FST M) la,SND(restrict_scalars iota M))
               bl /\
              module_basis k M bl) /\
        group_module kf G (product_module ys (\i:P. ring_module kf)) pa /\
        (!s f. s IN group_carrier G /\
               f IN group_carrier
                     (FST(product_module ys (\i:P. ring_module kf)))
               ==> pa s f = RESTRICTION ys (\i. f (af s i))) /\
        (!s i. s IN group_carrier G /\ i IN ys ==> af s i IN ys) /\
        group_homomorphism (G,unit_group kf) chq /\
        (!s i. s IN group_carrier G /\ i IN ys
               ==> ?c. c IN ring_carrier b /\ pl c = chq s /\
                       !y. y IN group_carrier(FST M)
                           ==> ph i (act s y) =
                               ring_mul k (iota c) (ph (af s i) y))
        ==> ?sa. group_submodule kf G
                   (product_module ys (\i:P. ring_module kf)) pa sa /\
                 group_lattice_reduction b iota k kf pl G M act
                   (subgroup_generated
                     (FST(product_module ys (\i:P. ring_module kf))) sa,
                    SND(product_module ys (\i:P. ring_module kf)))
                   (\s f. SND(product_module ys (\i:P. ring_module kf))
                             (chq s) (pa s f))`,
  let kp = `product_module (ys:P->bool) (\i:P. ring_module (kf:K ring))` in
  let kpg = mk_icomb(`FST:A#B->A`,kp) and kps = mk_icomb(`SND:A#B->B`,kp) in
  let lfd = prove
   (`!(k:A ring) x y z.
        field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        z IN ring_carrier k /\ ~(x = ring_0 k) /\ y = ring_mul k x z
        ==> ring_mul k (ring_inv k x) y = z`,
    FIELD_TAC)
  and lun = prove
   (`!(r:A ring) c x.
        ring_unit r c /\ x IN ring_carrier r
        ==> ring_mul r (ring_inv r c) (ring_mul r c x) = x`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_LID])
  and kpmod = prove
   (`module (kf:K ring) (product_module (ys:P->bool) (\i:P. ring_module kf))`,
    SIMP_TAC[MODULE_PRODUCT_MODULE; MODULE_RING_MODULE]) in
  let kprule th =
    REWRITE_RULE[PAIR; kpmod] (ISPECL [`kf:K ring`; kpg; kps] th) in
  let wit y i z =
    USE_THEN "law" (MP_TAC o SPECL [y; i]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN z STRIP_ASSUME_TAC) THEN
    USE_THEN "uval" (MP_TAC o SPECL [y; i; z]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; RESTRICT_SCALARS_PAIR] THEN
  MAP_EVERY X_GEN_TAC
   [`b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`;
    `G:L group`; `vg:C group`; `sm:A->C->C`; `act:L->C->C`; `ys:P->bool`;
    `ph:P->C->A`; `pa:L->(P->K)->(P->K)`; `af:L->P->P`; `chq:L->K`;
    `pu:B`; `la:C->bool`] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 10 then LABEL_TAC "det" (gl2ts_guard th)
      else if i = 11 then
        LABEL_TAC "lain" (REWRITE_RULE[EXTENSION; IN_ELIM_THM] th)
      else if i = 6 then LABEL_TAC "ker" th
      else if i = 9 then LABEL_TAC "phom" th
      else if i = 13 then X_CHOOSE_THEN `bl:C->bool` STRIP_ASSUME_TAC th
      else if i >= 15 then
        LABEL_TAC (el (i - 15) ["paf"; "afin"; "chom"; "coc"]) th
      else ASSUME_TAC th) (zip (0--18) (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (G:L group) (vg:C group,sm:A->C->C) (act:L->C->C)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "clo" o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `(!z. z IN ring_carrier b ==> (iota:B->A) z IN ring_carrier k) /\
    (!z z'. z IN ring_carrier b /\ z' IN ring_carrier b
            ==> iota(ring_add b z z') = ring_add k (iota z) (iota z')) /\
    (!z z'. z IN ring_carrier b /\ z' IN ring_carrier b
            ==> iota(ring_mul b z z') = ring_mul k (iota z) (iota z'))`
  STRIP_ASSUME_TAC THENL
   [(let ih = ASSUME `ring_homomorphism (b,k) (iota:B->A)` in
     REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_ADD ih;
                 MATCH_MP RING_HOMOMORPHISM_MUL ih]) THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `b:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN ring_carrier b ==> (pl:B->K) z IN ring_carrier kf) /\
    pl(ring_0 b) = ring_0 kf /\ pl(ring_1 b) = ring_1 kf /\
    (!z z'. z IN ring_carrier b /\ z' IN ring_carrier b
            ==> pl(ring_add b z z') = ring_add kf (pl z) (pl z')) /\
    (!z z'. z IN ring_carrier b /\ z' IN ring_carrier b
            ==> pl(ring_mul b z z') = ring_mul kf (pl z) (pl z'))`
  STRIP_ASSUME_TAC THENL
   [(let ih = ASSUME `ring_homomorphism (b,kf) (pl:B->K)` in
     REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 ih;
                 MATCH_MP RING_HOMOMORPHISM_1 ih;
                 MATCH_MP RING_HOMOMORPHISM_ADD ih;
                 MATCH_MP RING_HOMOMORPHISM_MUL ih]) THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `b:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN ys
        ==> (!x. x IN group_carrier vg
                 ==> (ph:P->C->A) i x IN ring_carrier k) /\
            (!x y. x IN group_carrier vg /\ y IN group_carrier vg
                   ==> ph i (group_mul vg x y) =
                       ring_add k (ph i x) (ph i y)) /\
            (!a x. a IN ring_carrier k /\ x IN group_carrier vg
                   ==> ph i ((sm:A->C->C) a x) = ring_mul k a (ph i x))`
  (LABEL_TAC "phf") THENL
   [X_GEN_TAC `i:P` THEN DISCH_TAC THEN
    gl2ts_inst "phom" [`i:P`] (ASM_REWRITE_TAC[]) THEN
    REWRITE_TAC[module_homomorphism; ring_module] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
             RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN la ==> y IN group_carrier vg) /\
    (!y i. y IN la /\ i IN ys
           ==> ?z. z IN ring_carrier b /\
                   (iota:B->A) z = (ph:P->C->A) i y) /\
    (!y. y IN group_carrier vg /\
         (!i. i IN ys
              ==> ?z. z IN ring_carrier b /\
                      (iota:B->A) z = (ph:P->C->A) i y)
         ==> y IN la)`
  (CONJUNCTS_THEN2 (LABEL_TAC "lasub")
    (CONJUNCTS_THEN2 (LABEL_TAC "law") (LABEL_TAC "lai"))) THENL
   [USE_THEN "lain" (fun th -> REWRITE_TAC[th]) THEN SMT_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "lain" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(la:C->bool) subgroup_of vg /\
    (!x y. x IN la /\ y IN la ==> group_mul vg x y IN la) /\
    (!d y. d IN ring_carrier b /\ y IN la
           ==> (sm:A->C->C) ((iota:B->A) d) y IN la)`
  (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "lamul") (LABEL_TAC "lasm"))) THENL
   [UNDISCH_TAC
     `submodule b (vg:C group,(\a. (sm:A->C->C) ((iota:B->A) a))) la` THEN
    REWRITE_TAC[submodule; subgroup_of] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated vg (la:C->bool)) = la`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?u0:C->P->K.
        (!y. EXTENSIONAL ys (u0 y)) /\
        (!y i z. y IN la /\ i IN ys /\ z IN ring_carrier b /\
                 (iota:B->A) z = (ph:P->C->A) i y
                 ==> u0 y i = (pl:B->K) z)`
  (X_CHOOSE_THEN `u0:C->P->K`
    (CONJUNCTS_THEN2 (LABEL_TAC "uext") (LABEL_TAC "uval"))) THENL
   [UNDISCH_TAC `ring_monomorphism (b,k) (iota:B->A)` THEN
    REWRITE_TAC[ring_monomorphism; INJECTIVE_ON_LEFT_INVERSE] THEN
    DISCH_THEN(X_CHOOSE_TAC `r:A->B` o CONJUNCT2) THEN
    EXISTS_TAC
     `\y:C. RESTRICTION ys (\i:P. (pl:B->K) (r ((ph:P->C->A) i y)))` THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier kf
         ==> ?d. d IN ring_carrier b /\ (pl:B->K) d = a) /\
    (!s. s IN group_carrier G ==> ring_unit kf ((chq:L->K) s)) /\
    (!s. s IN group_carrier G ==> (chq:L->K) s IN ring_carrier kf)`
  (CONJUNCTS_THEN2 (LABEL_TAC "plsur")
    (CONJUNCTS_THEN2 (LABEL_TAC "chu") (LABEL_TAC "chc"))) THENL
   [MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `ring_epimorphism (b,kf) (pl:B->K)` THEN
      REWRITE_TAC[ring_epimorphism; EXTENSION; IN_IMAGE] THEN
      MESON_TAC[];
      USE_THEN "chom" MP_TAC THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      SIMP_TAC[];
      MESON_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module kf (G:L group)
      (product_module ys (\i:P. ring_module kf))
      (pa:L->(P->K)->(P->K))`)) THEN
  DISCH_THEN(LABEL_TAC "paclo" o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!y. y IN la
        ==> (u0:C->P->K) y IN
            group_carrier(FST(product_module ys (\i:P. ring_module kf)))`
  (LABEL_TAC "ukp") THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[PERMUTATION_MODULE_CARRIER] THEN
    X_GEN_TAC `i:P` THEN DISCH_TAC THEN
    wit `y:C` `i:P` `z:B` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y i. y IN la /\ i IN ys ==> (u0:C->P->K) y i IN ring_carrier kf`
  (LABEL_TAC "uvk") THENL
   [MAP_EVERY X_GEN_TAC [`y:C`; `i:P`] THEN STRIP_TAC THEN
    wit `y:C` `i:P` `z:B` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN la /\ y IN la
          ==> (u0:C->P->K) (group_mul vg x y) =
              group_mul (FST(product_module ys (\i:P. ring_module kf)))
                        (u0 x) (u0 y)`
  (LABEL_TAC "uadd") THENL
   [MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul vg (x:C) y IN la` ASSUME_TAC THENL
     [USE_THEN "lamul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`ys:P->bool`; `kf:K ring`]
      PERMUTATION_MODULE_EQ) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN X_GEN_TAC `i:P` THEN DISCH_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    wit `x:C` `i:P` `z1:B` THEN wit `y:C` `i:P` `z2:B` THEN
    USE_THEN "uval" (MP_TAC o SPECL
     [`group_mul vg (x:C) y`; `i:P`; `ring_add b z1 z2:B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d y. d IN ring_carrier b /\ y IN la
          ==> (u0:C->P->K) ((sm:A->C->C) ((iota:B->A) d) y) =
              SND(product_module ys (\i:P. ring_module kf))
                 ((pl:B->K) d) (u0 y)`
  (LABEL_TAC "usml") THENL
   [MAP_EVERY X_GEN_TAC [`d:B`; `y:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(sm:A->C->C) ((iota:B->A) d) y IN la` ASSUME_TAC THENL
     [USE_THEN "lasm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`ys:P->bool`; `kf:K ring`]
      PERMUTATION_MODULE_EQ) THEN
    ASM_SIMP_TAC[kprule MODULE_SMUL] THEN
    X_GEN_TAC `i:P` THEN DISCH_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    wit `y:C` `i:P` `z:B` THEN
    USE_THEN "uval" (MP_TAC o SPECL
     [`(sm:A->C->C) ((iota:B->A) d) y`; `i:P`; `ring_mul b d z:B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s y. s IN group_carrier G /\ y IN la ==> (act:L->C->C) s y IN la`
  (LABEL_TAC "lact") THENL
   [MAP_EVERY X_GEN_TAC [`s:L`; `y:C`] THEN STRIP_TAC THEN
    USE_THEN "lai" MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `i:P` THEN DISCH_TAC THEN
    USE_THEN "coc" (MP_TAC o SPECL [`s:L`; `i:P`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `y:C`)))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(af:L->P->P) s i IN ys` ASSUME_TAC THENL
     [USE_THEN "afin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "law" (MP_TAC o SPECL [`y:C`; `(af:L->P->P) s i`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul b c z:B` THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s y i. s IN group_carrier G /\ y IN la /\ i IN ys
            ==> (u0:C->P->K) ((act:L->C->C) s y) i =
                ring_mul kf (chq s) (u0 y ((af:L->P->P) s i))`
  (LABEL_TAC "ueqp") THENL
   [MAP_EVERY X_GEN_TAC [`s:L`; `y:C`; `i:P`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(act:L->C->C) s y IN la /\ (af:L->P->P) s i IN ys`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "lact" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "afin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "coc" (MP_TAC o SPECL [`s:L`; `i:P`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `y:C`)))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    wit `y:C` `(af:L->P->P) s i` `z:B` THEN
    USE_THEN "uval" (MP_TAC o SPECL
     [`(act:L->C->C) s y`; `i:P`; `ring_mul b c z:B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated vg la,
      FST(product_module ys (\i:P. ring_module kf))) (u0:C->P->K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_submodule kf (G:L group)
     (product_module ys (\i:P. ring_module kf))
     (pa:L->(P->K)->(P->K)) (IMAGE (u0:C->P->K) la)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_submodule; SUBMODULE_GEN] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `subgroup_generated vg (la:C->bool)` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `subgroup_generated vg (la:C->bool)`
        CARRIER_SUBGROUP_OF) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `a:K` THEN DISCH_TAC THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      USE_THEN "plsur" (MP_TAC o SPEC `a:K`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
      USE_THEN "usml" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
       (CONJ (ASSUME `(d:B) IN ring_carrier b`)
             (ASSUME `(y:C) IN la`)))]) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "lasm" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `s:L` THEN DISCH_TAC THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      USE_THEN "plsur" (MP_TAC o SPEC `ring_inv kf ((chq:L->K) s)`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `(act:L->C->C) s y IN la /\
        (sm:A->C->C) ((iota:B->A) e) (act s y) IN la`
      STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
         [USE_THEN "lact" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          DISCH_TAC THEN USE_THEN "lasm" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(pa:L->(P->K)->(P->K)) s ((u0:C->P->K) y) =
        u0 ((sm:A->C->C) ((iota:B->A) e) ((act:L->C->C) s y))`
      SUBST1_TAC THENL
       [ALL_TAC; MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC(ISPECL [`ys:P->bool`; `kf:K ring`]
        PERMUTATION_MODULE_EQ) THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `i:P` THEN DISCH_TAC THEN
      USE_THEN "usml" (fun th -> REWRITE_TAC[MATCH_MP th
       (CONJ (ASSUME `(e:B) IN ring_carrier b`)
             (ASSUME `(act:L->C->C) s y IN la`))]) THEN
      REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC lun THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (u0:C->P->K) la` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE (u0:C->P->K) la subgroup_of
    FST(product_module ys (\i:P. ring_module kf)) /\
    (la:C->bool) SUBSET group_carrier vg`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP);
      UNDISCH_TAC `(la:C->bool) subgroup_of vg` THEN
      SIMP_TAC[subgroup_of]];
    ALL_TAC] THEN
  REWRITE_TAC[group_lattice_reduction; FST; SND; RESTRICT_SCALARS_PAIR] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`kf:K ring`; `G:L group`; kp; `pa:L->(P->K)->(P->K)`;
      `IMAGE (u0:C->P->K) la`] GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`kf:K ring`; `G:L group`;
      mk_pair(mk_comb(mk_comb
        (`subgroup_generated:(P->K)group->((P->K)->bool)->(P->K)group`,
         kpg),`IMAGE (u0:C->P->K) la`),kps);
      `pa:L->(P->K)->(P->K)`; `chq:L->K`] GROUP_MODULE_CHARACTER_TWIST) THEN
    ASM_REWRITE_TAC[SND];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`la:C->bool`; `bl:C->bool`; `u0:C->P->K`] THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`s:L`; `y:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(act:L->C->C) s y IN la` ASSUME_TAC THENL
     [USE_THEN "lact" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`ys:P->bool`; `kf:K ring`]
      PERMUTATION_MODULE_EQ) THEN
    ASM_SIMP_TAC[kprule MODULE_SMUL] THEN
    X_GEN_TAC `i:P` THEN DISCH_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS] THEN
    ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN EQ_TAC THENL
     [DISCH_THEN(LABEL_TAC "uz") THEN
      SUBGOAL_THEN
       `~((iota:B->A) pu = ring_0 k) /\ iota pu IN ring_carrier k /\
        ring_inv k (iota pu) IN ring_carrier k /\
        (pl:B->K) pu = ring_0 kf /\ (y:C) IN group_carrier vg`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_INV] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`b:B ring`; `k:A ring`; `iota:B->A`; `pu:B`]
            RING_MONOMORPHISM_EQ_0) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          ASM_REWRITE_TAC[];
          USE_THEN "ker" (fun th -> ASM_SIMP_TAC[th]) THEN
          EXISTS_TAC `ring_1 b:B` THEN ASM_SIMP_TAC[RING_1; RING_MUL_RID]];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`pu:B`; `(sm:A->C->C) (ring_inv k ((iota:B->A) pu)) y`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "lai" MATCH_MP_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC(MATCH_MP MODULE_SMUL
           (ASSUME `module k (vg:C group,sm:A->C->C)`)) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        X_GEN_TAC `i:P` THEN DISCH_TAC THEN
        wit `y:C` `i:P` `z:B` THEN
        USE_THEN "uz" (MP_TAC o C AP_THM `i:P`) THEN
        REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS] THEN
        ASM_SIMP_TAC[RESTRICTION] THEN
        DISCH_THEN(X_CHOOSE_THEN `w:B`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zw"))) THEN
        EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `(ph:P->C->A) i y = ring_mul k ((iota:B->A) pu) (iota (w:B))`
        ASSUME_TAC THENL
         [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
           (fun th -> is_eq(concl th) &&
                      lhand(concl th) = `(iota:B->A) z`)) THEN
          USE_THEN "zw" SUBST1_TAC THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC lfd THEN
        ASM_SIMP_TAC[RING_MUL];
        CONV_TAC SYM_CONV THEN
        TRANS_TAC EQ_TRANS
         `(sm:A->C->C)
           (ring_mul k ((iota:B->A) pu) (ring_inv k (iota pu))) y` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL
           (ASSUME `module k (vg:C group,sm:A->C->C)`)) THEN
          ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[RING_MUL_RINV; FIELD_UNIT] THEN
          MATCH_MP_TAC(MATCH_MP MODULE_1_SMUL
           (ASSUME `module k (vg:C group,sm:A->C->C)`)) THEN
          ASM_REWRITE_TAC[]]];
      DISCH_THEN(X_CHOOSE_THEN `d:B` (X_CHOOSE_THEN `z:C`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
      ASM_SIMP_TAC[kprule MODULE_0_SMUL]]]);;

(* ------------------------------------------------------------------------- *)
(* A reduction onto a module N, equivariant for an action twisted by a       *)
(* character, is one onto the quotient of N by the zero submodule.           *)
(* ------------------------------------------------------------------------- *)

let GROUP_LATTICE_REDUCTION_QUOTIENT_ZERO = prove
 (`!(b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K) (G:L group)
    (M:C group#(A->C->C)) (act:L->C->C) (N:D group#(K->D->D)) (pa:L->D->D)
    (chq:L->K).
        ring_homomorphism (b,kf) pl /\
        group_module kf G N pa /\
        group_homomorphism (G,unit_group kf) chq /\
        group_lattice_reduction b iota k kf pl G M act N
          (\s y. SND N (chq s) (pa s y))
        ==> group_lattice_reduction b iota k kf pl G M act
              (quotient_module N {group_id(FST N)})
              (\s y. SND(quotient_module N {group_id(FST N)}) (chq s)
                        (group_quotient_module_action N {group_id(FST N)}
                           pa s y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `G:L group`; `N:D group#(K->D->D)`; `pa:L->D->D`]
   GROUP_SUBMODULE_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `G:L group`; `N:D group#(K->D->D)`; `pa:L->D->D`;
    `{group_id(FST(N:D group#(K->D->D)))}`]
   GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    LABEL_TAC "qcar" (CONJUNCT1(CONJUNCT2 th)) THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  REWRITE_TAC[group_module_homomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hhom") (LABEL_TAC "heq")) THEN
  USE_THEN "hhom" (STRIP_ASSUME_TAC o REWRITE_RULE
   [MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
    FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `(!s. s IN group_carrier G ==> (chq:L->K) s IN ring_carrier kf) /\
    (!s x. s IN group_carrier G /\
           x IN group_carrier(FST(N:D group#(K->D->D)))
           ==> (pa:L->D->D) s x IN group_carrier(FST N))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism (G:L group,unit_group kf) (chq:L->K)` THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      MESON_TAC[RING_UNIT_IN_CARRIER];
      MP_TAC(gl2ts_action (ASSUME
       `group_module kf (G:L group) (N:D group#(K->D->D))
                     (pa:L->D->D)`)) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `G:L group`;
    `quotient_module (N:D group#(K->D->D)) {group_id(FST N)}`;
    `group_quotient_module_action (N:D group#(K->D->D))
       {group_id(FST N)} (pa:L->D->D)`; `chq:L->K`]
   GROUP_MODULE_CHARACTER_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`;
    `G:L group`; `M:C group#(A->C->C)`; `act:L->C->C`;
    `N:D group#(K->D->D)`;
    `\(s:L) (y:D). SND (N:D group#(K->D->D)) ((chq:L->K) s)
                       ((pa:L->D->D) s y)`;
    `quotient_module (N:D group#(K->D->D)) {group_id(FST N)}`;
    `\(s:L) (y:D->bool).
        SND(quotient_module (N:D group#(K->D->D)) {group_id(FST N)})
           ((chq:L->K) s)
           (group_quotient_module_action N {group_id(FST N)}
              (pa:L->D->D) s y)`;
    `right_coset (FST(N:D group#(K->D->D))) {group_id(FST N)}`]
   GROUP_LATTICE_REDUCTION_TARGET) THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:L`; `x:D`] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SIMPLE_IMAGE; ETA_AX];
    X_GEN_TAC `x:D` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`FST(N:D group#(K->D->D))`; `x:D`]
      RIGHT_COSET_TRIVIAL) THEN
    MP_TAC(ISPECL
     [`FST(N:D group#(K->D->D))`; `group_id(FST(N:D group#(K->D->D)))`]
     RIGHT_COSET_TRIVIAL) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN DISCH_THEN SUBST1_TAC THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two forms of the multiplicativity of an action, and a property of         *)
(* irreducible modules: a linear form that does not vanish identically       *)
(* separates the vectors, in the sense that a vector y with ph(g y) = 0 for  *)
(* all g is 0.                                                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_ACTION_MUL_EQ = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (act:K->B->B) gm h gm' h' x.
        group_module r G M act /\
        gm IN group_carrier G /\ h IN group_carrier G /\
        gm' IN group_carrier G /\ h' IN group_carrier G /\
        x IN group_carrier(FST M) /\
        group_mul G gm h = group_mul G gm' h'
        ==> act gm (act h x) = act gm' (act h' x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o el 3 o CONJUNCTS o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`gm:K`; `h:K`; `x:B`] th) THEN
    MP_TAC(SPECL [`gm':K`; `h':K`; `x:B`] th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let GROUP_MODULE_ACTION_MUL_EQ1 = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (act:K->B->B) gm h gm' x.
        group_module r G M act /\
        gm IN group_carrier G /\ h IN group_carrier G /\
        x IN group_carrier(FST M) /\ group_mul G gm h = gm'
        ==> act gm (act h x) = act gm' x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o el 3 o CONJUNCTS o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(MP_TAC o SPECL [`gm:K`; `h:K`; `x:B`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let IRREDUCIBLE_GROUP_MODULE_FORM_SEPARATES = prove
 (`!(k:A ring) (G:L group) (M:C group#(A->C->C)) act ph x0 y.
        irreducible_group_module k G M act /\
        module_homomorphism k (M,ring_module k) ph /\
        x0 IN group_carrier(FST M) /\ ~(ph x0 = ring_0 k) /\
        y IN group_carrier(FST M) /\
        (!gm. gm IN group_carrier G ==> ph (act gm y) = ring_0 k)
        ==> y = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `G:L group`; `vg:C group`; `sm:A->C->C`; `act:L->C->C`;
    `ph:C->A`; `x0:C`; `y:C`] THEN
  REWRITE_TAC[irreducible_group_module; FST] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "irr"))) STRIP_ASSUME_TAC) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (G:L group) (vg:C group,sm:A->C->C) (act:L->C->C)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "clo")
   (CONJUNCTS_THEN2 (LABEL_TAC "aid") (CONJUNCTS_THEN2 (LABEL_TAC "amul")
   (CONJUNCTS_THEN2 (LABEL_TAC "aadd") (CONJUNCTS_THEN2 (LABEL_TAC "ainv")
   (CONJUNCTS_THEN2 (LABEL_TAC "azero") (LABEL_TAC "asmul")))))))) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier vg ==> (ph:C->A) x IN ring_carrier k) /\
    ph(group_id vg) = ring_0 k /\
    (!x. x IN group_carrier vg
         ==> ph(group_inv vg x) = ring_neg k (ph x)) /\
    (!x y. x IN group_carrier vg /\ y IN group_carrier vg
           ==> ph(group_mul vg x y) = ring_add k (ph x) (ph y)) /\
    (!a x. a IN ring_carrier k /\ x IN group_carrier vg
           ==> ph((sm:A->C->C) a x) = ring_mul k a (ph x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism k ((vg:C group,sm:A->C->C),ring_module k)
                          (ph:C->A)` THEN
    REWRITE_TAC[module_homomorphism; ring_module] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
             RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  REMOVE_THEN "irr" (MP_TAC o SPEC
   `{x | x IN group_carrier vg /\
         !gm. gm IN group_carrier G
             ==> (ph:C->A) ((act:L->C->C) gm x) = ring_0 k}`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[group_submodule; submodule; subgroup_of; SUBSET;
                IN_ELIM_THM; GROUP_ID] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[GROUP_INV; RING_NEG_0];
      ASM_SIMP_TAC[GROUP_MUL; RING_ADD_LZERO; RING_0];
      ASM_SIMP_TAC[RING_MUL_RZERO; MATCH_MP MODULE_SMUL
       (ASSUME `module k (vg:C group,sm:A->C->C)`)];
      MAP_EVERY X_GEN_TAC [`h:L`; `x:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx"))) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `gm:L` THEN DISCH_TAC THEN
      REMOVE_THEN "amul" (MP_TAC o SPECL [`gm:L`; `h:L`; `x:C`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "hx" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (MP_TAC o SPEC `y:C`) (MP_TAC o SPEC `x0:C`))
  THENL
   [ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `group_id G:L`) THEN
    ASM_SIMP_TAC[GROUP_ID]]);;

(* ========================================================================= *)
(* THE VECTOR v0. If M has a nonzero vector fixed by the unipotent matrices  *)
(* (1 t; 0 1), it has one, v0, on which the upper triangular matrices act by *)
(* a character: (a t; 0 d) v0 = chm(a/d) v0, chm a character of the units of *)
(* f. (The fixed vectors of the unipotent matrices are stable under the      *)
(* matrices (a 0; 0 1); an irreducible submodule for this commutative group  *)
(* is a line.)                                                               *)
(* ========================================================================= *)

let GL2_UNIPOTENT_FIXED_EIGENVECTOR = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act bs.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field f /\ FINITE(ring_carrier f) /\
        group_module k (general_linear_group f) M act /\
        FINITE bs /\ module_basis k M bs /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        (?y. y IN group_carrier(FST M) /\ ~(y = group_id(FST M)) /\
             !t. t IN ring_carrier f
                 ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) y =
                     y)
        ==> ?v0 chm.
              v0 IN group_carrier(FST M) /\ ~(v0 = group_id(FST M)) /\
              (!a. ring_unit f a ==> chm a IN ring_carrier k) /\
              chm (ring_1 f) = ring_1 k /\
              (!a a'. ring_unit f a /\ ring_unit f a'
                      ==> chm (ring_mul f a a') =
                          ring_mul k (chm a) (chm a')) /\
              (!a t d. ring_unit f a /\ t IN ring_carrier f /\ ring_unit f d
                       ==> act (ring_mat2 a t (ring_0 f) d) v0 =
                           SND M (chm (ring_div f a d)) v0)`,
  let lm1 = prove
   (`!(f:D ring) a t.
        field f /\ a IN ring_carrier f /\ ~(a = ring_0 f) /\
        t IN ring_carrier f
        ==> ring_matrix_mul f
              (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f))
              (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f)) =
            ring_matrix_mul f
              (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f))
              (ring_mat2 (ring_1 f) (ring_div f t a) (ring_0 f) (ring_1 f))`,
    REPEAT STRIP_TAC THEN RING_MAT2_NORM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN FIELD_TAC)
  and lm3 = prove
   (`!(f:D ring) c s.
        field f /\ c IN ring_carrier f /\ ~(c = ring_0 f) /\
        s IN ring_carrier f
        ==> ring_matrix_mul f
              (ring_mat2 c (ring_0 f) (ring_0 f) (ring_1 f))
              (ring_mat2 (ring_1 f) (ring_div f s c) (ring_0 f) (ring_1 f)) =
            ring_mat2 c s (ring_0 f) (ring_1 f)`,
    REPEAT STRIP_TAC THEN RING_MAT2_NORM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN FIELD_TAC)
  and lm4 = prove
   (`!(f:D ring) a t d.
        field f /\ a IN ring_carrier f /\ t IN ring_carrier f /\
        d IN ring_carrier f /\ ~(d = ring_0 f)
        ==> ring_matrix_mul f
              (ring_mat2 d (ring_0 f) (ring_0 f) d)
              (ring_mat2 (ring_div f a d) (ring_div f t d) (ring_0 f)
                         (ring_1 f)) =
            ring_mat2 a t (ring_0 f) d`,
    REPEAT STRIP_TAC THEN RING_MAT2_NORM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN FIELD_TAC)
  and lu = prove
   (`!(f:D ring) a d.
        field f /\ ring_unit f a /\ ring_unit f d
        ==> ring_unit f (ring_div f a d) /\ a IN ring_carrier f /\
            d IN ring_carrier f /\ ~(d = ring_0 f) /\
            ring_div f a d IN ring_carrier f /\
            ~(ring_div f a d = ring_0 f)`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0]) in
  let gt = `general_linear_group (f:D ring):(D^2^2)group`
  and da =
   `\a:D. (act:D^2^2->C->C) (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f))`
  and mulc = CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `f:D ring`; `vg:C group`; `sm:A->C->C`; `act:D^2^2->C->C`;
    `bs:C->bool`] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast(butlast ths)) THEN
    LABEL_TAC "centre" (last(butlast ths)) THEN
    X_CHOOSE_THEN `y0:C` STRIP_ASSUME_TAC (last ths)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (vg:C group,sm:A->C->C)
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "clo")
   (CONJUNCTS_THEN2 (LABEL_TAC "aid") (CONJUNCTS_THEN2 (LABEL_TAC "amul")
   (CONJUNCTS_THEN2 (LABEL_TAC "aadd") (CONJUNCTS_THEN2 (LABEL_TAC "ainv")
   (CONJUNCTS_THEN2 (LABEL_TAC "azero") (LABEL_TAC "asmul")))))))) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier f
         ==> ring_mat2 (ring_1 f) x (ring_0 f) (ring_1 f) IN
             group_carrier(general_linear_group (f:D ring))) /\
    (!a. ring_unit f a
         ==> ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f) IN
             group_carrier(general_linear_group (f:D ring)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "uin") (LABEL_TAC "din")) THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_UNIT_1; RING_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `uf = {x | x IN group_carrier vg /\
              !t. t IN ring_carrier f
                  ==> (act:D^2^2->C->C)
                        (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x =
                      x}` THEN
  SUBGOAL_THEN
   `(!x. x IN uf ==> x IN group_carrier vg) /\
    (!x t. x IN uf /\ t IN ring_carrier f
           ==> (act:D^2^2->C->C)
                 (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x = x) /\
    (!x. x IN group_carrier vg /\
         (!t. t IN ring_carrier f
              ==> (act:D^2^2->C->C)
                    (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x = x)
         ==> x IN uf)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ufsub")
    (CONJUNCTS_THEN2 (LABEL_TAC "uffix") (LABEL_TAC "ufi"))) THENL
   [EXPAND_TAC "uf" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule k (vg:C group,sm:A->C->C) uf` ASSUME_TAC THENL
   [REWRITE_TAC[submodule; subgroup_of; SUBSET] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      USE_THEN "ufi" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_ID];
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      USE_THEN "ufi" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
      MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
      USE_THEN "ufi" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
      MAP_EVERY X_GEN_TAC [`a:A`; `x:C`] THEN STRIP_TAC THEN
      USE_THEN "ufi" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_SMUL
       (ASSUME `module k (vg:C group,sm:A->C->C)`)]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_submodule k (unit_group f) (vg:C group,sm:A->C->C)
     (\a:D. (act:D^2^2->C->C)
              (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f))) uf`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_submodule; UNIT_GROUP; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:D`; `x:C`] THEN STRIP_TAC THEN
    USE_THEN "ufi" MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `t:D` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
     [MATCH_MP FIELD_UNIT (ASSUME `field(f:D ring)`)]) THEN
    TRANS_TAC EQ_TRANS
     `(act:D^2^2->C->C) (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f))
        (act (ring_mat2 (ring_1 f) (ring_div f t a) (ring_0 f) (ring_1 f))
             x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`k:A ring`; gt; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`]
       GROUP_MODULE_ACTION_MUL_EQ) THEN
      ASM_SIMP_TAC[FST; RING_DIV; mulc] THEN
      MATCH_MP_TAC lm1 THEN ASM_REWRITE_TAC[];
      AP_TERM_TAC THEN USE_THEN "uffix" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_DIV]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`]
   GL2_DIAGONAL_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `unit_group (f:D ring)`; `(vg:C group,sm:A->C->C)`; da;
    `uf:C->bool`] GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module k (subgroup_generated vg uf,(sm:A->C->C)) /\
    (uf:C->bool) subgroup_of vg`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_module]);
      MATCH_MP_TAC(ISPECL [`k:A ring`; `vg:C group`; `sm:A->C->C`]
        SUBMODULE_IMP_SUBGROUP) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated vg (uf:C->bool)) = uf`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k (subgroup_generated vg uf,(sm:A->C->C))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `module_span k (vg:C group,sm:A->C->C) uf = uf`
    ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(vg:C group,sm:A->C->C)`; `uf:C->bool`]
      FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD) THEN
    ASM_REWRITE_TAC[submodule_generated] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITELY_GENERATED_MODULE_FINITE_BASIS] THEN
    EXISTS_TAC `bs:C->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~trivial_group(subgroup_generated vg (uf:C->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[TRIVIAL_GROUP_SUBGROUP_GENERATED_EQ; SUBSET; IN_INTER;
                IN_SING] THEN
    DISCH_THEN(MP_TAC o SPEC `y0:C`) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ufi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(unit_group (f:D ring))) /\
    ~(ring_of_num k (CARD(group_carrier(unit_group (f:D ring)))):A =
      ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[UNIT_GROUP] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `ring_carrier (f:D ring)` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
      DISCH_TAC THEN UNDISCH_TAC `ring_char(k:A ring) = 0` THEN
      REWRITE_TAC[RING_CHAR_EQ_0] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `unit_group (f:D ring)`;
    `(subgroup_generated vg (uf:C->bool),sm:A->C->C)`; da]
   IRREDUCIBLE_GROUP_SUBMODULE_EXISTS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `tm:C->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `submodule k (subgroup_generated vg uf,(sm:A->C->C)) tm`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_submodule]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(tm:C->bool) subgroup_of subgroup_generated vg uf`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `subgroup_generated vg (uf:C->bool)`; `sm:A->C->C`]
     SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (subgroup_generated vg uf)
                                     (tm:C->bool)) = tm /\
    tm SUBSET uf /\ group_id vg IN tm`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      UNDISCH_TAC `(tm:C->bool) subgroup_of subgroup_generated vg uf` THEN
      ASM_SIMP_TAC[subgroup_of; CONJUNCT2 SUBGROUP_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (subgroup_generated (subgroup_generated vg uf) tm,(sm:A->C->C))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `module_span k (subgroup_generated vg uf,(sm:A->C->C)) tm = tm`
    ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(subgroup_generated vg (uf:C->bool),sm:A->C->C)`;
      `tm:C->bool`] FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD) THEN
    ASM_REWRITE_TAC[submodule_generated];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `unit_group (f:D ring)`;
    `(subgroup_generated (subgroup_generated vg uf) (tm:C->bool),
      sm:A->C->C)`; da]
   ABELIAN_GROUP_IRREDUCIBLE_MODULE_CHARACTER) THEN
  ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP; FST; SND; UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `chm:D->A` (CONJUNCTS_THEN2 (LABEL_TAC "chc")
   (CONJUNCTS_THEN2 (LABEL_TAC "ch1") (CONJUNCTS_THEN2 (LABEL_TAC "chmul")
   (CONJUNCTS_THEN2 (LABEL_TAC "cheig") (K ALL_TAC)))))) THEN
  SUBGOAL_THEN `?v0:C. v0 IN tm /\ ~(v0 = group_id vg)`
  (X_CHOOSE_THEN `v0:C` STRIP_ASSUME_TAC) THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [irreducible_group_module]) THEN
    ASM_REWRITE_TAC[trivial_group; FST; CONJUNCT2 SUBGROUP_GENERATED] THEN
    UNDISCH_TAC `group_id vg IN (tm:C->bool)` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v0:C) IN uf /\ v0 IN group_carrier vg`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [UNDISCH_TAC `(tm:C->bool) SUBSET uf` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`v0:C`; `chm:D->A`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:D`; `t:D`; `d:D`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:D ring`; `a:D`; `d:D`] lu) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div f t d IN ring_carrier (f:D ring) /\
    ring_div f (ring_div f t d) (ring_div f a d) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(act:D^2^2->C->C) (ring_mat2 d (ring_0 f) (ring_0 f) d)
      (act (ring_mat2 (ring_div f a d) (ring_div f t d) (ring_0 f)
                      (ring_1 f)) v0)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(ISPECL
     [`k:A ring`; gt; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`]
     GROUP_MODULE_ACTION_MUL_EQ1) THEN
    ASM_SIMP_TAC[FST; mulc; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0;
                 RING_UNIT_1] THEN
    MATCH_MP_TAC lm4 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(act:D^2^2->C->C)
      (ring_mat2 (ring_div f a d) (ring_div f t d) (ring_0 f) (ring_1 f))
      v0` THEN
  CONJ_TAC THENL
   [USE_THEN "centre" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "clo" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(act:D^2^2->C->C)
      (ring_mat2 (ring_div f a d) (ring_0 f) (ring_0 f) (ring_1 f))
      (act (ring_mat2 (ring_1 f)
              (ring_div f (ring_div f t d) (ring_div f a d))
              (ring_0 f) (ring_1 f)) v0)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(ISPECL
     [`k:A ring`; gt; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`]
     GROUP_MODULE_ACTION_MUL_EQ1) THEN
    ASM_SIMP_TAC[FST; mulc] THEN MATCH_MP_TAC lm3 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(act:D^2^2->C->C)
      (ring_mat2 (ring_div f a d) (ring_0 f) (ring_0 f) (ring_1 f)) v0` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN USE_THEN "uffix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "cheig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The action of a product of three elements, and of two equal products.     *)

let GROUP_MODULE_ACTION_MUL_EQ3 = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (act:K->B->B) g1 g2 g3 h x.
        group_module r G M act /\
        g1 IN group_carrier G /\ g2 IN group_carrier G /\
        g3 IN group_carrier G /\ x IN group_carrier(FST M) /\
        group_mul G g1 (group_mul G g2 g3) = h
        ==> act g1 (act g2 (act g3 x)) = act h x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))))) THEN
  FIRST_ASSUM(ASSUME_TAC o el 3 o CONJUNCTS o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

let GROUP_MODULE_ACTION_MUL_EQ4 = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (act:K->B->B) g1 g2 g3 g4 h1 h2 x.
        group_module r G M act /\
        g1 IN group_carrier G /\ g2 IN group_carrier G /\
        g3 IN group_carrier G /\ g4 IN group_carrier G /\
        h1 IN group_carrier G /\ h2 IN group_carrier G /\
        x IN group_carrier(FST M) /\
        group_mul G g1 (group_mul G g2 (group_mul G g3 g4)) =
        group_mul G h1 h2
        ==> act g1 (act g2 (act g3 (act g4 x))) = act h1 (act h2 x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN LABEL_TAC "eq" (last ths)) THEN
  FIRST_ASSUM(ASSUME_TAC o el 3 o CONJUNCTS o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  TRANS_TAC EQ_TRANS
   `(act:K->B->B)
      (group_mul G g1 (group_mul G g2 (group_mul G g3 g4))) x` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL];
    USE_THEN "eq" SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The character chm is not trivial. Otherwise v0 is fixed by the upper      *)
(* triangular matrices; w^-1 v0 (w = (0 -1; 1 0)) is fixed by the diagonal   *)
(* matrices, so it is a multiple of v0 and fixed by (1 1; 0 1); the identity *)
(*   (1 1; 0 1) w (1 1; 0 1) w^-1 = w^-1 (1 -1; 0 1)                         *)
(* gives w^-1 v0 = v0. Every matrix is upper triangular or of the form       *)
(* (1 z; 0 1) w b with b upper triangular, so v0 is fixed by the group, the  *)
(* fixed vectors are a nonzero submodule, and the module is trivial.         *)
(* ------------------------------------------------------------------------- *)

let GL2_BOREL_EIGENVECTOR_NONTRIVIAL = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v v0 chm.
        field k /\ field f /\
        irreducible_group_module k (general_linear_group f) M act /\
        v IN group_carrier(FST M) /\
        (!x. x IN group_carrier(FST M) /\
             (!a d. ring_unit f a /\ ring_unit f d
                    ==> act (ring_mat2 a (ring_0 f) (ring_0 f) d) x = x)
             ==> ?c. c IN ring_carrier k /\ x = SND M c v) /\
        ~(!s y. s IN group_carrier(general_linear_group f) /\
                y IN group_carrier(FST M)
                ==> act s y = y) /\
        v0 IN group_carrier(FST M) /\ ~(v0 = group_id(FST M)) /\
        (!a t d. ring_unit f a /\ t IN ring_carrier f /\ ring_unit f d
                 ==> act (ring_mat2 a t (ring_0 f) d) v0 =
                     SND M (chm (ring_div f a d)) v0)
        ==> ?a. ring_unit f a /\ ~(chm a = ring_1 k)`,
  let mw1 = prove
   (`!(f:D ring) a d.
        a IN ring_carrier f /\ d IN ring_carrier f
        ==> ring_matrix_mul f
              (ring_mat2 a (ring_0 f) (ring_0 f) d)
              (ring_mat2 (ring_0 f) (ring_1 f) (ring_neg f (ring_1 f))
                         (ring_0 f)) =
            ring_matrix_mul f
              (ring_mat2 (ring_0 f) (ring_1 f) (ring_neg f (ring_1 f))
                         (ring_0 f))
              (ring_mat2 d (ring_0 f) (ring_0 f) a)`,
    REPEAT STRIP_TAC THEN RING_MAT2_NORM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC)
  and mw2 = prove
   (`!(f:D ring).
        ring_matrix_mul f
          (ring_mat2 (ring_0 f) (ring_neg f (ring_1 f)) (ring_1 f) (ring_0 f))
          (ring_mat2 (ring_0 f) (ring_1 f) (ring_neg f (ring_1 f))
                     (ring_0 f)) =
        ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f) (ring_1 f)`,
    GEN_TAC THEN RING_MAT2_NORM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC)
  and mw3 = prove
   (`!(f:D ring).
        ring_matrix_mul f
          (ring_mat2 (ring_1 f) (ring_1 f) (ring_0 f) (ring_1 f))
          (ring_matrix_mul f
            (ring_mat2 (ring_0 f) (ring_neg f (ring_1 f)) (ring_1 f)
                       (ring_0 f))
            (ring_matrix_mul f
              (ring_mat2 (ring_1 f) (ring_1 f) (ring_0 f) (ring_1 f))
              (ring_mat2 (ring_0 f) (ring_1 f) (ring_neg f (ring_1 f))
                         (ring_0 f)))) =
        ring_matrix_mul f
          (ring_mat2 (ring_0 f) (ring_1 f) (ring_neg f (ring_1 f))
                     (ring_0 f))
          (ring_mat2 (ring_1 f) (ring_neg f (ring_1 f)) (ring_0 f)
                     (ring_1 f))`,
    GEN_TAC THEN RING_MAT2_NORM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC)
  and mw4 = prove
   (`!(f:D ring) a b c d.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\ ~(c = ring_0 f)
        ==> ring_matrix_mul f
              (ring_mat2 (ring_1 f) (ring_div f a c) (ring_0 f) (ring_1 f))
              (ring_matrix_mul f
                (ring_mat2 (ring_0 f) (ring_neg f (ring_1 f)) (ring_1 f)
                           (ring_0 f))
                (ring_mat2 c d (ring_0 f)
                  (ring_div f
                    (ring_sub f (ring_mul f a d) (ring_mul f b c)) c))) =
            ring_mat2 a b c d`,
    REPEAT STRIP_TAC THEN RING_MAT2_NORM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN FIELD_TAC)
  and mdet = prove
   (`!(f:D ring).
        ring_sub f (ring_mul f (ring_0 f) (ring_0 f))
                   (ring_mul f (ring_neg f (ring_1 f)) (ring_1 f)) =
        ring_1 f /\
        ring_sub f (ring_mul f (ring_0 f) (ring_0 f))
                   (ring_mul f (ring_1 f) (ring_neg f (ring_1 f))) =
        ring_1 f`,
    GEN_TAC THEN CONJ_TAC THEN RING_TAC) in
  let lu = prove
   (`!(f:D ring) a d.
        field f /\ ring_unit f a /\ ring_unit f d
        ==> ring_unit f (ring_div f a d)`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0])
  and lfe = prove
   (`!(k:A ring) cx c0.
        field k /\ cx IN ring_carrier k /\ c0 IN ring_carrier k /\
        ~(c0 = ring_0 k)
        ==> ring_mul k (ring_mul k cx (ring_inv k c0)) c0 = cx`,
    FIELD_TAC) in
  let gt = `general_linear_group (f:D ring):(D^2^2)group`
  and mulc = CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))
  and wm =
   `ring_mat2 (ring_0 f) (ring_neg f (ring_1 f)) (ring_1 f)
              (ring_0 (f:D ring)):D^2^2`
  and wi =
   `ring_mat2 (ring_0 f) (ring_1 f) (ring_neg f (ring_1 f))
              (ring_0 (f:D ring)):D^2^2`
  and u1 =
   `ring_mat2 (ring_1 f) (ring_1 f) (ring_0 f) (ring_1 (f:D ring)):D^2^2`
  and um1 =
   `ring_mat2 (ring_1 f) (ring_neg f (ring_1 f)) (ring_0 f)
              (ring_1 (f:D ring)):D^2^2`
  and v0t = `v0:C` in
  let acv gm x = mk_comb(mk_comb(`act:D^2^2->C->C`,gm),x) in
  let wiv = acv wi v0t in
  let ing gm = mk_comb(mk_comb(`(IN):D^2^2->(D^2^2->bool)->bool`,gm),
                       mk_comb(`group_carrier:(D^2^2)group->D^2^2->bool`,gt))
  in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `f:D ring`; `vg:C group`; `sm:A->C->C`; `act:D^2^2->C->C`;
    `v:C`; `v0:C`; `chm:D->A`] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 4 then LABEL_TAC "line" th
      else if i = 5 then LABEL_TAC "nt" th
      else if i = 8 then LABEL_TAC "beig" th
      else ASSUME_TAC th) (zip (0--8) (CONJUNCTS th))) THEN
  REFUTE_THEN(LABEL_TAC "ch1" o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  REWRITE_TAC[FST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "irr"))) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (vg:C group,sm:A->C->C)
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "clo")
   (CONJUNCTS_THEN2 (LABEL_TAC "aid") (CONJUNCTS_THEN2 (LABEL_TAC "amul")
   (CONJUNCTS_THEN2 (LABEL_TAC "aadd") (CONJUNCTS_THEN2 (LABEL_TAC "ainv")
   (CONJUNCTS_THEN2 (LABEL_TAC "azero") (LABEL_TAC "asmul")))))))) THEN
  SUBGOAL_THEN (mk_conj(ing wm,ing wi)) STRIP_ASSUME_TAC THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; mdet; RING_0; RING_1; RING_NEG;
             RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier f
        ==> ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) IN
            group_carrier(general_linear_group (f:D ring))`
  (LABEL_TAC "uin") THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_UNIT_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a t d. ring_unit f a /\ t IN ring_carrier f /\ ring_unit f d
            ==> (act:D^2^2->C->C) (ring_mat2 a t (ring_0 f) d) v0 = v0`
  (LABEL_TAC "bfix") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:D ring`; `a:D`; `d:D`] lu) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL
     (ASSUME `module k (vg:C group,sm:A->C->C)`)];
    ALL_TAC] THEN
  REMOVE_THEN "beig" (K ALL_TAC) THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`(IN):C->(C->bool)->bool`,wiv),
                        `group_carrier (vg:C group)`))
  ASSUME_TAC THENL
   [USE_THEN "clo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_forall(`a:D`,mk_forall(`d:D`,mk_imp
     (`ring_unit f (a:D) /\ ring_unit f (d:D)`,
      mk_eq(acv `ring_mat2 a (ring_0 f) (ring_0 f) (d:D):D^2^2` wiv,wiv)))))
  (LABEL_TAC "xfix") THENL
   [MAP_EVERY X_GEN_TAC [`a:D`; `d:D`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     (acv wi (acv `ring_mat2 d (ring_0 f) (ring_0 f) (a:D):D^2^2` v0t)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`k:A ring`; gt; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`]
       GROUP_MODULE_ACTION_MUL_EQ) THEN
      ASM_SIMP_TAC[FST; mulc; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0] THEN
      MATCH_MP_TAC mw1 THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      AP_TERM_TAC THEN USE_THEN "bfix" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_eq(acv u1 wiv,wiv)) (LABEL_TAC "xu") THENL
   [USE_THEN "line" (MP_TAC o SPEC `v0:C`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "bfix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "v0v" o SYM))) THEN
    USE_THEN "line" (MP_TAC o SPEC wiv) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "xfix" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `cx:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xv" o SYM))) THEN
    SUBGOAL_THEN `~(c0:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(v0:C = group_id vg)` THEN REWRITE_TAC[] THEN
      USE_THEN "v0v" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL
       (ASSUME `module k (vg:C group,sm:A->C->C)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_eq(wiv,`(sm:A->C->C) (ring_mul k cx (ring_inv k c0)) v0`))
    SUBST1_TAC THENL
     [USE_THEN "xv" (SUBST1_TAC o SYM) THEN
      USE_THEN "v0v" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       `(sm:A->C->C)
          (ring_mul k (ring_mul k cx (ring_inv k c0)) c0) v` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL
         (ASSUME `module k (vg:C group,sm:A->C->C)`)) THEN
        ASM_SIMP_TAC[RING_MUL; RING_INV];
        AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC lfe THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_1; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_eq(acv wm wiv,v0t)) (LABEL_TAC "wwi") THENL
   [TRANS_TAC EQ_TRANS
     (acv `ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f)
                     (ring_1 (f:D ring)):D^2^2` v0t) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`k:A ring`; gt; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`]
       GROUP_MODULE_ACTION_MUL_EQ1) THEN
      ASM_REWRITE_TAC[FST; mulc; mw2];
      USE_THEN "bfix" MATCH_MP_TAC THEN REWRITE_TAC[RING_UNIT_1; RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_eq(wiv,v0t)) (LABEL_TAC "wiv") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; gt; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`;
      u1; wm; u1; wi; wi; um1; v0t] GROUP_MODULE_ACTION_MUL_EQ4) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FST; mulc; mw3; RING_1; RING_NEG]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_1; RING_NEG] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_eq(acv wm v0t,v0t)) (LABEL_TAC "wv") THENL
   [USE_THEN "wwi" MP_TAC THEN
    USE_THEN "wiv" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm. gm IN group_carrier(general_linear_group (f:D ring))
         ==> (act:D^2^2->C->C) gm v0 = v0`
  (LABEL_TAC "gfix") THENL
   [REWRITE_TAC[FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:D`; `b:D`; `c:D`; `d:D`] THEN DISCH_TAC THEN
    ASM_CASES_TAC `c = ring_0 (f:D ring)` THENL
     [UNDISCH_TAC
       `ring_mat2 a b c d IN
        group_carrier(general_linear_group (f:D ring))` THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN DISCH_TAC THEN
      USE_THEN "bfix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_mat2 a b c d IN
      group_carrier(general_linear_group (f:D ring))` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_unit f (c:D) /\
      ring_unit f
       (ring_div f (ring_sub f (ring_mul f a d) (ring_mul f b c)) c) /\
      ring_div f a c IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_unit f (ring_sub f (ring_mul f a d) (ring_mul f b (c:D)))` THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_DIV; FIELD_DIV_EQ_0; RING_SUB;
                   RING_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; gt; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`;
      `ring_mat2 (ring_1 f) (ring_div f a c) (ring_0 f)
                 (ring_1 (f:D ring)):D^2^2`;
      wm;
      `ring_mat2 c d (ring_0 f)
        (ring_div f (ring_sub f (ring_mul f a d) (ring_mul f b c))
                    (c:D)):D^2^2`;
      `ring_mat2 a b c (d:D):D^2^2`; v0t]
     GROUP_MODULE_ACTION_MUL_EQ3) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FST; mulc; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER;
                   RING_UNIT_1] THEN
      MATCH_MP_TAC mw4 THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  REMOVE_THEN "irr" (MP_TAC o SPEC
   `{x | x IN group_carrier vg /\
         !gm. gm IN group_carrier(general_linear_group (f:D ring))
              ==> (act:D^2^2->C->C) gm x = x}`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[group_submodule; submodule; subgroup_of; SUBSET;
                IN_ELIM_THM; GROUP_ID] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[GROUP_INV];
      ASM_SIMP_TAC[GROUP_MUL];
      ASM_SIMP_TAC[MATCH_MP MODULE_SMUL
       (ASSUME `module k (vg:C group,sm:A->C->C)`)];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (MP_TAC o SPEC `v0:C`) (fun th ->
    USE_THEN "nt" MP_TAC THEN REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`s:D^2^2`; `y:C`] THEN STRIP_TAC THEN
    MP_TAC(SPEC `y:C` th) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `s:D^2^2`) THEN ASM_REWRITE_TAC[])) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Averaging a linear form. Let hs be a finite subgroup of G whose order is  *)
(* not 0 in k, cf a character of hs with values in the units of k, v0 a      *)
(* vector with s v0 = cf(s) v0 for s in hs, and ell0 a linear form with      *)
(* ell0(v0) not 0. Then there is a linear form ell with ell(v0) = 1 and      *)
(* ell(s y) = cf(s) ell(y) for s in hs.                                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_EIGENFORM_AVERAGE = prove
 (`!(k:A ring) (G:L group) (M:C group#(A->C->C)) act hs (cf:L->A) v0 ell0.
        field k /\ group_module k G M act /\
        hs subgroup_of G /\ FINITE hs /\
        ~(ring_of_num k (CARD hs) = ring_0 k) /\
        (!s. s IN hs ==> cf s IN ring_carrier k /\ ~(cf s = ring_0 k)) /\
        (!s s'. s IN hs /\ s' IN hs
                ==> cf (group_mul G s s') = ring_mul k (cf s) (cf s')) /\
        v0 IN group_carrier(FST M) /\
        (!s. s IN hs ==> act s v0 = SND M (cf s) v0) /\
        module_homomorphism k (M,ring_module k) ell0 /\
        ~(ell0 v0 = ring_0 k)
        ==> ?ell. module_homomorphism k (M,ring_module k) ell /\
                  ell v0 = ring_1 k /\
                  (!s y. s IN hs /\ y IN group_carrier(FST M)
                         ==> ell (act s y) = ring_mul k (cf s) (ell y))`,
  let lf1 = prove
   (`!(k:A ring) n e c.
        field k /\ n IN ring_carrier k /\ ~(n = ring_0 k) /\
        e IN ring_carrier k /\ ~(e = ring_0 k) /\
        c IN ring_carrier k /\ ~(c = ring_0 k)
        ==> ring_mul k
              (ring_mul k (ring_mul k (ring_inv k n) (ring_inv k e))
                          (ring_inv k c))
              (ring_mul k c e) = ring_inv k n`,
    FIELD_TAC)
  and lf3 = prove
   (`!(k:A ring) n e c c' x.
        field k /\ n IN ring_carrier k /\ ~(n = ring_0 k) /\
        e IN ring_carrier k /\ ~(e = ring_0 k) /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        c' IN ring_carrier k /\ ~(c' = ring_0 k) /\ x IN ring_carrier k
        ==> ring_mul k
              (ring_mul k (ring_mul k (ring_inv k n) (ring_inv k e))
                          (ring_inv k c)) x =
            ring_mul k c'
             (ring_mul k
               (ring_mul k (ring_mul k (ring_inv k n) (ring_inv k e))
                           (ring_inv k (ring_mul k c c'))) x)`,
    FIELD_TAC) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `G:L group`; `vg:C group`; `sm:A->C->C`; `act:L->C->C`;
    `hs:L->bool`; `cf:L->A`; `v0:C`; `ell0:C->A`] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 5 then LABEL_TAC "cfc" th
      else if i = 6 then LABEL_TAC "cfm" th
      else if i = 8 then LABEL_TAC "eig" th
      else ASSUME_TAC th) (zip (0--10) (CONJUNCTS th))) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (G:L group) (vg:C group,sm:A->C->C) (act:L->C->C)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "clo")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "amul")
     (K ALL_TAC))))) THEN
  FIRST_ASSUM(LABEL_TAC "ahom" o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier vg ==> (ell0:C->A) x IN ring_carrier k) /\
    (!a x. a IN ring_carrier k /\ x IN group_carrier vg
           ==> ell0((sm:A->C->C) a x) = ring_mul k a (ell0 x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism k ((vg:C group,sm:A->C->C),ring_module k)
                          (ell0:C->A)` THEN
    REWRITE_TAC[module_homomorphism; ring_module] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
             RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s:L. s IN hs ==> s IN group_carrier G) /\
    group_carrier(subgroup_generated G (hs:L->bool)) = hs /\
    (!s s':L. s IN hs /\ s' IN hs ==> group_mul G s s' IN hs)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    UNDISCH_TAC `(hs:L->bool) subgroup_of G` THEN
    SIMP_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ell0:C->A) v0 IN ring_carrier k /\
    ring_mul k (ring_of_num k (CARD(hs:L->bool)))
               (ring_inv k (ring_of_num k (CARD hs))) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RINV; FIELD_UNIT; RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?c0:A. c0 IN ring_carrier k /\
           (!c. c IN ring_carrier k /\ ~(c = ring_0 k)
                ==> ring_mul k (ring_mul k c0 (ring_inv k c))
                               (ring_mul k c ((ell0:C->A) v0)) =
                    ring_inv k (ring_of_num k (CARD(hs:L->bool)))) /\
           (!c c' x. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                     c' IN ring_carrier k /\ ~(c' = ring_0 k) /\
                     x IN ring_carrier k
                     ==> ring_mul k (ring_mul k c0 (ring_inv k c)) x =
                         ring_mul k c'
                          (ring_mul k
                            (ring_mul k c0 (ring_inv k (ring_mul k c c')))
                            x))`
  (X_CHOOSE_THEN `c0:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "key1") (LABEL_TAC "key3")))) THENL
   [EXISTS_TAC
     `ring_mul k (ring_inv k (ring_of_num k (CARD(hs:L->bool))))
                 (ring_inv k ((ell0:C->A) v0))` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_OF_NUM] THEN CONJ_TAC THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC lf1; MATCH_MP_TAC lf3] THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  EXISTS_TAC
   `\y:C. ring_sum k (hs:L->bool)
           (\s. ring_mul k (ring_mul k c0 (ring_inv k ((cf:L->A) s)))
                           ((ell0:C->A) ((act:L->C->C) s y)))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `(vg:C group,sm:A->C->C)`; `hs:L->bool`;
      `\(s:L) (y:C).
          ring_mul k (ring_mul k c0 (ring_inv k ((cf:L->A) s)))
                     ((ell0:C->A) ((act:L->C->C) s y))`]
     MODULE_HOMOMORPHISM_RING_SUM_FUNCTIONALS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:L` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\y:C. ring_mul k (ring_mul k c0 (ring_inv k ((cf:L->A) s)))
                        ((ell0:C->A) ((act:L->C->C) s y))) =
      ring_mul k (ring_mul k c0 (ring_inv k (cf s))) o ell0 o act s`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ring_module (k:A ring)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(vg:C group,sm:A->C->C)` THEN ASM_SIMP_TAC[];
      REWRITE_TAC[ring_module] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN
      REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV]];
    ALL_TAC;
    ALL_TAC] THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k (hs:L->bool)
        (\s. ring_inv k (ring_of_num k (CARD(hs:L->bool))):A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:L` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "eig" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(s:L) IN hs`)]) THEN
      USE_THEN "cfc" (STRIP_ASSUME_TAC o
        C MATCH_MP (ASSUME `(s:L) IN hs`)) THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th
       (CONJ (ASSUME `(cf:L->A) s IN ring_carrier k`)
             (ASSUME `(v0:C) IN group_carrier vg`))]) THEN
      USE_THEN "key1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_SUM_CONST; RING_INV; RING_OF_NUM]];
    MAP_EVERY X_GEN_TAC [`s':L`; `y:C`] THEN STRIP_TAC THEN
    USE_THEN "cfc" (STRIP_ASSUME_TAC o
      C MATCH_MP (ASSUME `(s':L) IN hs`)) THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (hs:L->bool)
       (\s. ring_mul k ((cf:L->A) s')
             ((\t:L. ring_mul k (ring_mul k c0 (ring_inv k (cf t)))
                                ((ell0:C->A) ((act:L->C->C) t y)))
              (group_mul G s s')))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:L` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "cfc" (STRIP_ASSUME_TAC o
        C MATCH_MP (ASSUME `(s:L) IN hs`)) THEN
      SUBGOAL_THEN
       `(s:L) IN group_carrier G /\ (s':L) IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "amul" (fun th -> REWRITE_TAC[MATCH_MP th
       (CONJ (ASSUME `(s:L) IN group_carrier G`)
        (CONJ (ASSUME `(s':L) IN group_carrier G`)
              (ASSUME `(y:C) IN group_carrier vg`)))]) THEN
      USE_THEN "cfm" (fun th -> REWRITE_TAC[MATCH_MP th
       (CONJ (ASSUME `(s:L) IN hs`) (ASSUME `(s':L) IN hs`))]) THEN
      USE_THEN "key3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "key3" (K ALL_TAC) THEN
      REMOVE_THEN "key1" (K ALL_TAC) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "key3" (K ALL_TAC) THEN REMOVE_THEN "key1" (K ALL_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `subgroup_generated G (hs:L->bool)`;
      `\t:L. ring_mul k (ring_mul k c0 (ring_inv k ((cf:L->A) t)))
                        ((ell0:C->A) ((act:L->C->C) t y))`; `s':L`]
     RING_SUM_GROUP_TRANSLATE) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `\s:L. (\t:L. ring_mul k (ring_mul k c0 (ring_inv k ((cf:L->A) t)))
                               ((ell0:C->A) ((act:L->C->C) t y)))
             (group_mul G s s')`;
      `(cf:L->A) s'`; `hs:L->bool`] RING_SUM_LMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:L` THEN DISCH_TAC THEN
      USE_THEN "cfc" (STRIP_ASSUME_TAC o
        C MATCH_MP (ASSUME `(s:L) IN hs`)) THEN
      SUBGOAL_THEN
       `(s:L) IN group_carrier G /\ (s':L) IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "amul" (fun th -> REWRITE_TAC[MATCH_MP th
       (CONJ (ASSUME `(s:L) IN group_carrier G`)
        (CONJ (ASSUME `(s':L) IN group_carrier G`)
              (ASSUME `(y:C) IN group_carrier vg`)))]) THEN
      USE_THEN "cfm" (fun th -> REWRITE_TAC[MATCH_MP th
       (CONJ (ASSUME `(s:L) IN hs`) (ASSUME `(s':L) IN hs`))]) THEN
      SUBGOAL_THEN
       `ring_inv k (ring_mul k ((cf:L->A) s) (cf s')) IN ring_carrier k /\
        (ell0:C->A) ((act:L->C->C) s (act s' y)) IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ========================================================================= *)
(* THE LINEAR FORM ell: ell(v0) = 1 and ell(b y) = chm(a/d) ell(y) for the   *)
(* upper triangular matrices b = (a t; 0 d). It is the average over the      *)
(* matrices (a t; 0 1) of a form y |-> lam(g0 y) that does not vanish at v0  *)
(* (such a form exists since M is irreducible).                              *)
(* ========================================================================= *)

let GL2_BOREL_EIGENFORM = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v lam v0 chm.
        field k /\ ring_char k = 0 /\ field f /\ FINITE(ring_carrier f) /\
        irreducible_group_module k (general_linear_group f) M act /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        v IN group_carrier(FST M) /\
        module_homomorphism k (M,ring_module k) lam /\
        ~(lam v = ring_0 k) /\
        v0 IN group_carrier(FST M) /\ ~(v0 = group_id(FST M)) /\
        (!a. ring_unit f a ==> chm a IN ring_carrier k) /\
        chm (ring_1 f) = ring_1 k /\
        (!a a'. ring_unit f a /\ ring_unit f a'
                ==> chm (ring_mul f a a') = ring_mul k (chm a) (chm a')) /\
        (!a t d. ring_unit f a /\ t IN ring_carrier f /\ ring_unit f d
                 ==> act (ring_mat2 a t (ring_0 f) d) v0 =
                     SND M (chm (ring_div f a d)) v0)
        ==> ?ell. module_homomorphism k (M,ring_module k) ell /\
                  ell v0 = ring_1 k /\
                  (!a t d y. ring_unit f a /\ t IN ring_carrier f /\
                             ring_unit f d /\ y IN group_carrier(FST M)
                             ==> ell (act (ring_mat2 a t (ring_0 f) d) y) =
                                 ring_mul k (chm (ring_div f a d)) (ell y))`,
  let lm4 = prove
   (`!(f:D ring) a t d.
        field f /\ a IN ring_carrier f /\ t IN ring_carrier f /\
        d IN ring_carrier f /\ ~(d = ring_0 f)
        ==> ring_matrix_mul f
              (ring_mat2 d (ring_0 f) (ring_0 f) d)
              (ring_mat2 (ring_div f a d) (ring_div f t d) (ring_0 f)
                         (ring_1 f)) =
            ring_mat2 a t (ring_0 f) d`,
    REPEAT STRIP_TAC THEN RING_MAT2_NORM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN FIELD_TAC)
  and lu = prove
   (`!(f:D ring) a d.
        field f /\ ring_unit f a /\ ring_unit f d
        ==> ring_unit f (ring_div f a d) /\ a IN ring_carrier f /\
            d IN ring_carrier f /\ ~(d = ring_0 f)`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0]) in
  let gt = `general_linear_group (f:D ring):(D^2^2)group`
  and mulc = CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))
  and af =
   `{ring_mat2 a t (ring_0 f) (ring_1 f) | a,t |
     ring_unit (f:D ring) a /\ t IN ring_carrier f}` in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `f:D ring`; `vg:C group`; `sm:A->C->C`; `act:D^2^2->C->C`;
    `v:C`; `lam:C->A`; `v0:C`; `chm:D->A`] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 5 then LABEL_TAC "centre" th
      else if i = 11 then LABEL_TAC "chc" th
      else if i = 13 then LABEL_TAC "chmul" th
      else if i = 14 then LABEL_TAC "beig" th
      else ASSUME_TAC th) (zip (0--14) (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (vg:C group,sm:A->C->C)
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "clo" o CONJUNCT1)) THEN
  FIRST_ASSUM(LABEL_TAC "ahom" o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  let afs tm = vsubst [af,`afv:D^2^2->bool`] tm in
  let afsub = afs
   `(afv:D^2^2->bool) subgroup_of general_linear_group (f:D ring)` in
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL o
    check (fun th -> concl th = `field(k:A ring)`)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; gt; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`;
    `lam:C->A`; `v:C`; `v0:C`] IRREDUCIBLE_GROUP_MODULE_FORM_SEPARATES) THEN
  ASM_REWRITE_TAC[FST] THEN REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:D^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_homomorphism k ((vg:C group,sm:A->C->C),ring_module k)
      (\y. (lam:C->A) ((act:D^2^2->C->C) g0 y))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\y. (lam:C->A) ((act:D^2^2->C->C) g0 y)) = lam o act g0`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(vg:C group,sm:A->C->C)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. ring_unit f a ==> ~((chm:D->A) a = ring_0 k)`
  (LABEL_TAC "chnz") THENL
   [X_GEN_TAC `a:D` THEN DISCH_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "chmul" (MP_TAC o SPECL [`a:D`; `ring_inv f (a:D)`]) THEN
    ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_RINV; RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN (afs
   `!a t. ring_unit (f:D ring) a /\ t IN ring_carrier f
          ==> ring_mat2 a t (ring_0 f) (ring_1 f) IN (afv:D^2^2->bool)`)
  (LABEL_TAC "afin") THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN afsub ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; CONJUNCT2 GENERAL_LINEAR_GROUP; SUBSET] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[RING_MATRIX_1_MAT2] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE];
      USE_THEN "afin" MATCH_MP_TAC THEN REWRITE_TAC[RING_UNIT_1; RING_0];
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_AFFINE] THEN
      USE_THEN "afin" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_UNIT_INV; RING_NEG; RING_MUL; RING_INV];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_AFFINE; RING_UNIT_IN_CARRIER] THEN
      USE_THEN "afin" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; RING_ADD; RING_MUL;
                   RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN (afs
   `FINITE(afv:D^2^2->bool) /\
    ~(ring_of_num k (CARD(afv:D^2^2->bool)):A = ring_0 k)`)
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(general_linear_group (f:D ring):
                                (D^2^2)group)` THEN
      ASM_SIMP_TAC[FINITE_GENERAL_LINEAR_GROUP] THEN
      UNDISCH_TAC afsub THEN SIMP_TAC[subgroup_of];
      DISCH_TAC THEN UNDISCH_TAC `ring_char(k:A ring) = 0` THEN
      REWRITE_TAC[RING_CHAR_EQ_0] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC
       `ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f)
                  (ring_1 (f:D ring)):D^2^2` THEN
      USE_THEN "afin" MATCH_MP_TAC THEN REWRITE_TAC[RING_UNIT_1; RING_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; gt; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`; af;
    `\s:D^2^2. (chm:D->A) (s$1$1)`; `v0:C`;
    `\y:C. (lam:C->A) ((act:D^2^2->C->C) g0 y)`]
   GROUP_MODULE_EIGENFORM_AVERAGE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; mulc] THEN
    REPEAT CONJ_TAC THEN REPEAT(GEN_TAC ORELSE DISCH_TAC) THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_AFFINE; RING_UNIT_IN_CARRIER;
                   RING_MAT2_COMPONENT];
      ASM_SIMP_TAC[RING_UNIT_1; RING_DIV_1; RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ell:C->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "afeq"))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:D`; `t:D`; `d:D`; `y:C`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:D ring`; `a:D`; `d:D`] lu) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_div f t d IN ring_carrier (f:D ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:D^2^2->C->C) (ring_mat2 a t (ring_0 f) d) y =
    act (ring_mat2 (ring_div f a d) (ring_div f t d) (ring_0 f) (ring_1 f))
        y`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(act:D^2^2->C->C) (ring_mat2 d (ring_0 f) (ring_0 f) d)
        (act (ring_mat2 (ring_div f a d) (ring_div f t d) (ring_0 f)
                        (ring_1 f)) y)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(ISPECL
       [`k:A ring`; gt; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`]
       GROUP_MODULE_ACTION_MUL_EQ1) THEN
      ASM_SIMP_TAC[FST; mulc; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0;
                   RING_UNIT_1] THEN
      MATCH_MP_TAC lm4 THEN ASM_REWRITE_TAC[];
      USE_THEN "centre" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "clo" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE]];
    ALL_TAC] THEN
  USE_THEN "afeq" (MP_TAC o SPECL
   [`ring_mat2 (ring_div f a d) (ring_div f t d) (ring_0 f)
               (ring_1 (f:D ring)):D^2^2`; `y:C`]) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "afin" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE LINES. gl2_line_matrix f L is a matrix of determinant 1 that carries  *)
(* the line of (1,0) to the line L: the identity for the line of (1,0) and   *)
(* (z -1; 1 0) for the line of (z,1). A matrix that fixes the line of (1,0)  *)
(* is upper triangular.                                                      *)
(* ========================================================================= *)

let gl2_line_matrix = new_definition
 `gl2_line_matrix (f:A ring) (L:A^2->bool) =
        if L = ring_vector_line f (ring_vector_basis f 1)
        then ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f) (ring_1 f)
        else ring_mat2
              (@z. z IN ring_carrier f /\
                   L = ring_vector_line f
                         (lambda i. if i = 1 then z else ring_1 f))
              (ring_neg f (ring_1 f)) (ring_1 f) (ring_0 f)`;;

let GL2_LINE_MATRIX_CLAUSES = prove
 (`!(f:A ring).
        field f
        ==> gl2_line_matrix f (ring_vector_line f (ring_vector_basis f 1)) =
            ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f) (ring_1 f) /\
            !z. z IN ring_carrier f
                ==> gl2_line_matrix f
                      (ring_vector_line f
                        (lambda i. if i = 1 then z else ring_1 f)) =
                    ring_mat2 z (ring_neg f (ring_1 f)) (ring_1 f)
                              (ring_0 f)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[gl2_line_matrix] THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_2_DISTINCT] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `w:A` THEN REWRITE_TAC[] THEN EQ_TAC THENL
   [ASM_MESON_TAC[RING_VECTOR_LINE_2_DISTINCT];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let GL2_LINE_MATRIX = prove
 (`!(f:A ring) (L:A^2->bool).
        field f /\ L IN ring_lines f
        ==> gl2_line_matrix f L IN group_carrier(general_linear_group f) /\
            ring_matrix_det f (gl2_line_matrix f L) = ring_1 f /\
            IMAGE (ring_matrix_vector_mul f (gl2_line_matrix f L))
                  (ring_vector_line f (ring_vector_basis f 1)) = L`,
  let ld = prove
   (`!(f:A ring) z.
        z IN ring_carrier f
        ==> ring_sub f (ring_mul f z (ring_0 f))
                       (ring_mul f (ring_neg f (ring_1 f)) (ring_1 f)) =
            ring_1 f`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and ld0 = prove
   (`!(f:A ring).
        ring_sub f (ring_mul f (ring_1 f) (ring_1 f))
                   (ring_mul f (ring_0 f) (ring_0 f)) = ring_1 f`,
    GEN_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[RING_LINES_2_CASES] THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[GL2_LINE_MATRIX_CLAUSES;
                 IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_UNIT_1; RING_0;
                 RING_MAT2_AFFINE_ACTION; RING_MATRIX_DET_MAT2; RING_1; ld0];
    ASM_SIMP_TAC[GL2_LINE_MATRIX_CLAUSES; IN_GENERAL_LINEAR_GROUP_MAT2;
                 RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_NEG; ld;
                 RING_UNIT_1] THEN
    REWRITE_TAC[ring_vector_basis] THEN
    ASM_SIMP_TAC[IMAGE_RING_MAT2_VECTOR_LINE; RING_0; RING_1; RING_NEG;
                 RING_MUL_RZERO; RING_MUL_RID; RING_MUL_LID;
                 RING_ADD_RZERO]]);;

let GL2_FIXING_INFINITY_UPPER = prove
 (`!(f:A ring) h.
        field f /\ h IN group_carrier(general_linear_group f) /\
        IMAGE (ring_matrix_vector_mul f h)
              (ring_vector_line f (ring_vector_basis f 1)) =
        ring_vector_line f (ring_vector_basis f 1)
        ==> ?a t d. ring_unit f a /\ t IN ring_carrier f /\ ring_unit f d /\
                    h = ring_mat2 a t (ring_0 f) d`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `d:A`]
    RING_MAT2_FIXING_INFINITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `d:A`] THEN
  UNDISCH_TAC
   `ring_mat2 a b (ring_0 f) d IN
    group_carrier(general_linear_group (f:A ring))` THEN
  SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER]);;

(* ------------------------------------------------------------------------- *)
(* The cocycle. For a linear form ell that transforms by chm(a/d) under the  *)
(* upper triangular matrices (a t; 0 d), a matrix s and a line L:            *)
(*   ell(r(L)^-1 s y) = chm(a/d) ell(r(s^-1 L)^-1 y),  a d = det s,          *)
(* where r = gl2_line_matrix f (the matrix r(L)^-1 s r(s^-1 L) fixes the     *)
(* line of (1,0), so it is upper triangular, with diagonal (a,d)).           *)
(* ------------------------------------------------------------------------- *)

let GL2_BOREL_FORM_COCYCLE = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act (ell:C->A) (chm:D->A)
    s L.
        field f /\ group_module k (general_linear_group f) M act /\
        (!a t d y. ring_unit f a /\ t IN ring_carrier f /\ ring_unit f d /\
                   y IN group_carrier(FST M)
                   ==> ell (act (ring_mat2 a t (ring_0 f) d) y) =
                       ring_mul k (chm (ring_div f a d)) (ell y)) /\
        s IN group_carrier(general_linear_group f) /\ L IN ring_lines f
        ==> IMAGE (ring_matrix_vector_mul f (ring_matrix_inv f s)) L IN
            ring_lines f /\
            ?a d. ring_unit f a /\ ring_unit f d /\
                  ring_mul f a d = ring_matrix_det f s /\
                  !y. y IN group_carrier(FST M)
                      ==> ell (act (ring_matrix_inv f (gl2_line_matrix f L))
                                   (act s y)) =
                          ring_mul k (chm (ring_div f a d))
                           (ell (act (ring_matrix_inv f
                                   (gl2_line_matrix f
                                     (IMAGE (ring_matrix_vector_mul f
                                              (ring_matrix_inv f s)) L)))
                                 y))`,
  let gt = `general_linear_group (f:D ring):(D^2^2)group`
  and lnt = `ring_lines (f:D ring):(D^2->bool)->bool`
  and lat = `\m:D^2^2. IMAGE (ring_matrix_vector_mul (f:D ring) m)` in
  let ga = INST_TYPE [`:2`,`:N`]
    (ISPEC `f:D ring` GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES) in
  let lclo = CONJUNCT1(REWRITE_RULE[group_action] ga)
  and lmul = CONJUNCT2(CONJUNCT2(REWRITE_RULE[group_action] ga))
  and llinv = REWRITE_RULE[ga] (ISPECL [gt; lnt; lat] GROUP_ACTION_LINV)
  and lrinv = REWRITE_RULE[ga] (ISPECL [gt; lnt; lat] GROUP_ACTION_RINV)
  and dh = REWRITE_RULE[group_homomorphism; UNIT_GROUP; SUBSET;
                        FORALL_IN_IMAGE; IN_ELIM_THM]
    (INST_TYPE [`:2`,`:N`]
      (ISPEC `f:D ring` GROUP_HOMOMORPHISM_RING_MATRIX_DET))
  and ld = prove
   (`!(f:D ring) a t d.
        a IN ring_carrier f /\ t IN ring_carrier f /\ d IN ring_carrier f
        ==> ring_sub f (ring_mul f a d) (ring_mul f t (ring_0 f)) =
            ring_mul f a d`,
    RING_TAC)
  and ldet = prove
   (`!(f:D ring) x.
        x IN ring_carrier f
        ==> ring_mul f (ring_inv f (ring_1 f)) (ring_mul f x (ring_1 f)) =
            x`,
    SIMP_TAC[RING_INV_1; RING_MUL_LID; RING_MUL_RID; RING_MUL; RING_1])
  and gid = prove
   (`!(G:K group) r s r'.
        r IN group_carrier G /\ s IN group_carrier G /\ r' IN group_carrier G
        ==> group_mul G (group_inv G r) s =
            group_mul G (group_mul G (group_inv G r) (group_mul G s r'))
                        (group_inv G r')`,
    GROUP_TAC) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `f:D ring`; `vg:C group`; `sm:A->C->C`; `act:D^2^2->C->C`;
    `ell:C->A`; `chm:D->A`; `s:D^2^2`; `L:D^2->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "beq") STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (vg:C group,sm:A->C->C)
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(LABEL_TAC "clo" o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_vector_line f (ring_vector_basis f 1:D^2) IN ring_lines (f:D ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_LINES_2_CASES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group f) s IN
    group_carrier(general_linear_group (f:D ring):(D^2^2)group)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`group_inv (general_linear_group (f:D ring)) (s:D^2^2)`;
                 `L:D^2->bool`] lclo) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:D ring`; `L:D^2->bool`] GL2_LINE_MATRIX) THEN
  MP_TAC(ISPECL
   [`f:D ring`;
    `IMAGE (ring_matrix_vector_mul (f:D ring)
             (group_inv (general_linear_group f) (s:D^2^2)))
           (L:D^2->bool)`] GL2_LINE_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group f) (gl2_line_matrix f L) IN
    group_carrier(general_linear_group (f:D ring)) /\
    group_inv (general_linear_group f)
     (gl2_line_matrix f
       (IMAGE (ring_matrix_vector_mul f
                (group_inv (general_linear_group f) s)) L)) IN
    group_carrier(general_linear_group (f:D ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_vector_mul f
            (group_inv (general_linear_group f) (gl2_line_matrix f L)))
          (L:D^2->bool) =
    ring_vector_line f (ring_vector_basis f 1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`gl2_line_matrix (f:D ring) (L:D^2->bool)`;
      `ring_vector_line (f:D ring) (ring_vector_basis f 1:D^2)`] llinv) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a t d. ring_unit f a /\ t IN ring_carrier f /\ ring_unit f d /\
            group_mul (general_linear_group f)
              (group_inv (general_linear_group f) (gl2_line_matrix f L))
              (group_mul (general_linear_group f) s
                (gl2_line_matrix f
                  (IMAGE (ring_matrix_vector_mul f
                           (group_inv (general_linear_group f) s)) L))) =
            ring_mat2 a t (ring_0 (f:D ring)) d`
  (X_CHOOSE_THEN `a:D` (X_CHOOSE_THEN `t:D` (X_CHOOSE_THEN `d:D`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "heq"))))))) THENL
   [MATCH_MP_TAC GL2_FIXING_INFINITY_UPPER THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; lmul; lrinv];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f a d = ring_matrix_det (f:D ring) (s:D^2^2)`
  ASSUME_TAC THENL
   [USE_THEN "heq"
     (MP_TAC o AP_TERM `ring_matrix_det (f:D ring):D^2^2->D`) THEN
    ASM_SIMP_TAC[dh; GROUP_MUL; RING_MATRIX_DET_MAT2; RING_0;
                 RING_UNIT_IN_CARRIER; ld; ldet] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group f)
      (group_inv (general_linear_group f) (gl2_line_matrix f L)) s =
    group_mul (general_linear_group f)
      (ring_mat2 a t (ring_0 (f:D ring)) d)
      (group_inv (general_linear_group f)
        (gl2_line_matrix f
          (IMAGE (ring_matrix_vector_mul f
                   (group_inv (general_linear_group f) s)) L)))`
  ASSUME_TAC THENL
   [USE_THEN "heq" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC gid THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a:D`; `d:D`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (f:D ring):(D^2^2)group`;
    `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`;
    `group_inv (general_linear_group (f:D ring)) (gl2_line_matrix f L)`;
    `s:D^2^2`; `ring_mat2 a t (ring_0 (f:D ring)) d:D^2^2`;
    `group_inv (general_linear_group (f:D ring))
       (gl2_line_matrix f
         (IMAGE (ring_matrix_vector_mul f
                  (group_inv (general_linear_group f) (s:D^2^2)))
                (L:D^2->bool)))`;
    `y:C`] GROUP_MODULE_ACTION_MUL_EQ) THEN
  ASM_REWRITE_TAC[FST; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN
  DISCH_THEN SUBST1_TAC THEN USE_THEN "beq" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "clo" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* An upper triangular matrix fixes the line of (1,0).                       *)

let GL2_UPPER_FIXES_INFINITY = prove
 (`!(f:A ring) a t d.
        field f /\ ring_unit f a /\ t IN ring_carrier f /\ ring_unit f d
        ==> IMAGE (ring_matrix_vector_mul f (ring_mat2 a t (ring_0 f) d))
                  (ring_vector_line f (ring_vector_basis f 1)) =
            ring_vector_line f (ring_vector_basis f 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier f /\ ~(a = ring_0 f) /\ d IN ring_carrier f /\
    ~(ring_1 f = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_UNIT_IN_CARRIER] THEN
    UNDISCH_TAC `ring_unit f (a:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  REWRITE_TAC[ring_vector_basis] THEN
  ASM_SIMP_TAC[IMAGE_RING_MAT2_VECTOR_LINE; RING_0; RING_1; RING_MUL_RID;
               RING_MUL_RZERO; RING_MUL_LZERO; RING_ADD_RZERO] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a:A`; `ring_0 f:A`; `ring_1 f:A`; `ring_0 f:A`]
   RING_VECTOR_LINE_2_EQ) THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO]);;

(* ========================================================================= *)
(* THE PAIR (v0, ell). gl2_borel_pair k f M act v0 chm ell: M is an          *)
(* irreducible module of GL2(f) over the field k of characteristic 0, f a    *)
(* finite field, v0 a vector with (a t; 0 d) v0 = chm(a/d) v0 for a          *)
(* character chm of the units of f, and ell a linear form with ell(v0) = 1   *)
(* and ell(b y) = chm(a/d) ell(y) for the matrices b = (a t; 0 d).           *)
(* ========================================================================= *)

let gl2_borel_pair = new_definition
 `gl2_borel_pair (k:A ring) (f:D ring) (M:C group#(A->C->C))
                 (act:D^2^2->C->C) (v0:C) (chm:D->A) (ell:C->A) <=>
        field k /\ ring_char k = 0 /\ field f /\ FINITE(ring_carrier f) /\
        irreducible_group_module k (general_linear_group f) M act /\
        v0 IN group_carrier(FST M) /\
        (!a. ring_unit f a ==> chm a IN ring_carrier k) /\
        chm (ring_1 f) = ring_1 k /\
        (!a a'. ring_unit f a /\ ring_unit f a'
                ==> chm (ring_mul f a a') = ring_mul k (chm a) (chm a')) /\
        (!a t d. ring_unit f a /\ t IN ring_carrier f /\ ring_unit f d
                 ==> act (ring_mat2 a t (ring_0 f) d) v0 =
                     SND M (chm (ring_div f a d)) v0) /\
        module_homomorphism k (M,ring_module k) ell /\
        ell v0 = ring_1 k /\
        (!a t d y. ring_unit f a /\ t IN ring_carrier f /\ ring_unit f d /\
                   y IN group_carrier(FST M)
                   ==> ell (act (ring_mat2 a t (ring_0 f) d) y) =
                       ring_mul k (chm (ring_div f a d)) (ell y))`;;

let GL2_BOREL_PAIR_EXISTS = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act bs v lam.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field f /\ FINITE(ring_carrier f) /\
        irreducible_group_module k (general_linear_group f) M act /\
        FINITE bs /\ module_basis k M bs /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        v IN group_carrier(FST M) /\
        module_homomorphism k (M,ring_module k) lam /\
        ~(lam v = ring_0 k) /\
        (?y. y IN group_carrier(FST M) /\ ~(y = group_id(FST M)) /\
             !t. t IN ring_carrier f
                 ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) y =
                     y)
        ==> ?v0 chm ell. gl2_borel_pair k f M act v0 chm ell /\
                         ~(v0 = group_id(FST M))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 7 then LABEL_TAC "centre" th
      else if i = 11 then LABEL_TAC "ufix" th
      else ASSUME_TAC th) (zip (0--11) (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`; `M:C group#(A->C->C)`; `act:D^2^2->C->C`;
    `bs:C->bool`] GL2_UNIPOTENT_FIXED_EIGENVECTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v0:C` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `chm:D->A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`; `M:C group#(A->C->C)`; `act:D^2^2->C->C`;
    `v:C`; `lam:C->A`; `v0:C`; `chm:D->A`] GL2_BOREL_EIGENFORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ell:C->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[gl2_borel_pair]);;

(* ------------------------------------------------------------------------- *)
(* The value of ell at m v0 for a matrix m that does not fix the line of     *)
(* (1,0): with w = (0 -1; 1 0) and m = (a b; c d), c not 0,                  *)
(*   m = (1 a/c; 0 1) w (c d; 0 e),  e = det(m)/c,                           *)
(* so that ell(m v0) = chm(c/e) ell(w v0).                                   *)
(* ------------------------------------------------------------------------- *)

let GL2_BOREL_COEFFICIENT = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v0 chm ell m.
        gl2_borel_pair k f M act v0 chm ell /\
        m IN group_carrier(general_linear_group f) /\
        ~(IMAGE (ring_matrix_vector_mul f m)
                (ring_vector_line f (ring_vector_basis f 1)) =
          ring_vector_line f (ring_vector_basis f 1))
        ==> ?c e. ring_unit f c /\ ring_unit f e /\
                  ring_mul f c e = ring_matrix_det f m /\
                  ell (act m v0) =
                  ring_mul k (chm (ring_div f c e))
                   (ell (act (ring_mat2 (ring_0 f) (ring_neg f (ring_1 f))
                                        (ring_1 f) (ring_0 f)) v0))`,
  let mw4 = prove
   (`!(f:D ring) a b c d.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\ ~(c = ring_0 f)
        ==> ring_matrix_mul f
              (ring_mat2 (ring_1 f) (ring_div f a c) (ring_0 f) (ring_1 f))
              (ring_matrix_mul f
                (ring_mat2 (ring_0 f) (ring_neg f (ring_1 f)) (ring_1 f)
                           (ring_0 f))
                (ring_mat2 c d (ring_0 f)
                  (ring_div f
                    (ring_sub f (ring_mul f a d) (ring_mul f b c)) c))) =
            ring_mat2 a b c d`,
    REPEAT STRIP_TAC THEN RING_MAT2_NORM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN FIELD_TAC)
  and lce = prove
   (`!(f:D ring) c x.
        field f /\ c IN ring_carrier f /\ x IN ring_carrier f /\
        ~(c = ring_0 f)
        ==> ring_mul f c (ring_div f x c) = x`,
    FIELD_TAC)
  and mdet = prove
   (`!(f:D ring).
        ring_sub f (ring_mul f (ring_0 f) (ring_0 f))
                   (ring_mul f (ring_neg f (ring_1 f)) (ring_1 f)) =
        ring_1 f`,
    GEN_TAC THEN RING_TAC) in
  let mulc = CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))
  and gt = `general_linear_group (f:D ring):(D^2^2)group`
  and wm =
   `ring_mat2 (ring_0 f) (ring_neg f (ring_1 f)) (ring_1 f)
              (ring_0 (f:D ring)):D^2^2`
  and um =
   `ring_mat2 (ring_1 f) (ring_div f a c) (ring_0 f)
              (ring_1 (f:D ring)):D^2^2`
  and et =
   `ring_div f (ring_sub f (ring_mul f a d) (ring_mul f b c)) (c:D)`
  and bm =
   `ring_mat2 c d (ring_0 f)
     (ring_div f (ring_sub f (ring_mul f a d) (ring_mul f b c))
                 (c:D)):D^2^2` in
  let ing x = mk_comb(mk_comb(`(IN):D^2^2->(D^2^2->bool)->bool`,x),
                      mk_comb(`group_carrier:(D^2^2)group->D^2^2->bool`,gt))
  and wv = mk_comb(mk_comb(`act:D^2^2->C->C`,wm),`v0:C`) in
  REWRITE_TAC[gl2_borel_pair; FORALL_PAIR_THM; FST; SND;
              FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `f:D ring`; `vg:C group`; `sm:A->C->C`; `act:D^2^2->C->C`;
    `v0:C`; `chm:D->A`; `ell:C->A`; `a:D`; `b:D`; `c:D`; `d:D`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nfix"))) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 6 then LABEL_TAC "chin" th
      else if i = 9 then LABEL_TAC "beig" th
      else if i = 12 then LABEL_TAC "beq" th
      else ASSUME_TAC th) (zip (0--12) (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (vg:C group,sm:A->C->C)
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "clo" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "asmul" (el 7 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier vg ==> (ell:C->A) x IN ring_carrier k) /\
    (!a x. a IN ring_carrier k /\ x IN group_carrier vg
           ==> ell((sm:A->C->C) a x) = ring_mul k a (ell x))`
  (CONJUNCTS_THEN2 (LABEL_TAC "ellin") (LABEL_TAC "ellsm")) THENL
   [UNDISCH_TAC
     `module_homomorphism k ((vg:C group,sm:A->C->C),ring_module k)
                          (ell:C->A)` THEN
    REWRITE_TAC[module_homomorphism; ring_module] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
             RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ASM_CASES_TAC `c = ring_0 (f:D ring)` THENL
   [REMOVE_THEN "nfix" MP_TAC THEN
    UNDISCH_TAC
     `ring_mat2 a b c d IN
      group_carrier(general_linear_group (f:D ring))` THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC GL2_UPPER_FIXES_INFINITY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_mat2 a b c d IN group_carrier(general_linear_group (f:D ring))` THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit f (c:D) /\
    ring_unit f
     (ring_div f (ring_sub f (ring_mul f a d) (ring_mul f b c)) c) /\
    ring_div f a c IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit f (ring_sub f (ring_mul f a d) (ring_mul f b (c:D)))` THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_DIV; FIELD_DIV_EQ_0; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`c:D`; et] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN MATCH_MP_TAC lce THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_conj [ing wm; ing um; ing bm]) STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1] THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; mdet; RING_0; RING_1; RING_NEG;
             RING_UNIT_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; gt; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`;
    um; wm; bm; `ring_mat2 a b c (d:D):D^2^2`; `v0:C`]
   GROUP_MODULE_ACTION_MUL_EQ3) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FST; mulc] THEN MATCH_MP_TAC mw4 THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,
      mk_comb(`chm:D->A`,mk_comb(mk_comb(`ring_div (f:D ring)`,`c:D`),et))),
      `ring_carrier (k:A ring)`))
  ASSUME_TAC THENL
   [USE_THEN "chin" MATCH_MP_TAC THEN MATCH_MP_TAC RING_UNIT_DIV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`(IN):C->(C->bool)->bool`,wv),
            `group_carrier (vg:C group)`))
  ASSUME_TAC THENL
   [USE_THEN "clo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "beig" (MP_TAC o SPECL [`c:D`; `d:D`; et]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_1; RING_1; RING_DIV_1; RING_MUL_LID]);;

(* The laws of the action of the matrices on the lines.                      *)

let GL2_LINES_ACTION = prove
 (`!(f:A ring).
        (!gm (x:A^N->bool).
              gm IN group_carrier(general_linear_group f) /\
              x IN ring_lines f
              ==> IMAGE (ring_matrix_vector_mul f gm) x IN ring_lines f) /\
        (!gm h (x:A^N->bool).
              gm IN group_carrier(general_linear_group f) /\
              h IN group_carrier(general_linear_group f) /\
              x IN ring_lines f
              ==> IMAGE (ring_matrix_vector_mul f
                          (group_mul (general_linear_group f) gm h)) x =
                  IMAGE (ring_matrix_vector_mul f gm)
                        (IMAGE (ring_matrix_vector_mul f h) x)) /\
        (!gm (x:A^N->bool).
              gm IN group_carrier(general_linear_group f) /\
              x IN ring_lines f
              ==> IMAGE (ring_matrix_vector_mul f
                          (group_inv (general_linear_group f) gm))
                        (IMAGE (ring_matrix_vector_mul f gm) x) = x) /\
        (!gm (x:A^N->bool).
              gm IN group_carrier(general_linear_group f) /\
              x IN ring_lines f
              ==> IMAGE (ring_matrix_vector_mul f gm)
                        (IMAGE (ring_matrix_vector_mul f
                                 (group_inv (general_linear_group f) gm))
                               x) = x)`,
  GEN_TAC THEN
  MP_TAC(ISPEC `f:A ring` GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES) THEN
  DISCH_THEN(fun ga ->
    MP_TAC(MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] GROUP_ACTION_RINV) ga) THEN
    MP_TAC(MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] GROUP_ACTION_LINV) ga) THEN
    MP_TAC(REWRITE_RULE[group_action] ga)) THEN
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The linear forms ph L (y) = ell(r(L)^-1 y), r = gl2_line_matrix f, L a    *)
(* line: they are linear, and together they separate the vectors.            *)
(* ------------------------------------------------------------------------- *)

let GL2_BOREL_FORM_LINEAR = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v0 chm ell L.
        gl2_borel_pair k f M act v0 chm ell /\ L IN ring_lines f
        ==> module_homomorphism k (M,ring_module k)
              (\y. ell (act (ring_matrix_inv f (gl2_line_matrix f L)) y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gl2_borel_pair] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:D ring`; `L:D^2->bool`] GL2_LINE_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  REWRITE_TAC[group_module] THEN
  DISCH_THEN(MP_TAC o SPEC
    `ring_matrix_inv f (gl2_line_matrix (f:D ring) L)` o
    CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GROUP_INV];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `(\y. (ell:C->A)
          ((act:D^2^2->C->C) (ring_matrix_inv f (gl2_line_matrix f L)) y)) =
    ell o act (ring_matrix_inv f (gl2_line_matrix f L))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `M:C group#(A->C->C)` THEN ASM_REWRITE_TAC[]);;

let GL2_BOREL_FORM_SEPARATES = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v0 chm ell y.
        gl2_borel_pair k f M act v0 chm ell /\
        y IN group_carrier(FST M) /\
        (!L. L IN ring_lines f
             ==> ell (act (ring_matrix_inv f (gl2_line_matrix f L)) y) =
                 ring_0 k)
        ==> y = group_id(FST M)`,
  let gcancel = prove
   (`!(G:K group) r x.
        r IN group_carrier G /\ x IN group_carrier G
        ==> group_mul G (group_inv G r) (group_mul G r x) = x`,
    GROUP_TAC)
  and inf = `ring_vector_line (f:D ring) (ring_vector_basis f 1:D^2)`
  and r0 =
   `gl2_line_matrix (f:D ring) (ring_vector_line f (ring_vector_basis f 1))`
  and st =
   `group_mul (general_linear_group f)
     (gl2_line_matrix (f:D ring) (ring_vector_line f (ring_vector_basis f 1)))
     (gm:D^2^2)` in
  REPEAT GEN_TAC THEN REWRITE_TAC[gl2_borel_pair] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "van"))) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 6 then LABEL_TAC "chin" th
      else if i = 12 then LABEL_TAC "beq" th
      else ASSUME_TAC th) (zip (0--12) (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group (f:D ring):(D^2^2)group`;
    `M:C group#(A->C->C)`; `act:D^2^2->C->C`; `ell:C->A`; `v0:C`; `y:C`]
   IRREDUCIBLE_GROUP_MODULE_FORM_SEPARATES) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
  X_GEN_TAC `gm:D^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_vector_line f (ring_vector_basis f 1:D^2) IN ring_lines (f:D ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_LINES_2_CASES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:D ring`; inf] GL2_LINE_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`; `M:C group#(A->C->C)`; `act:D^2^2->C->C`;
    `ell:C->A`; `chm:D->A`; st; inf] GL2_BOREL_FORM_COCYCLE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REMOVE_THEN "van" (MP_TAC o SPEC
   (mk_comb(mk_comb(`IMAGE:(D^2->D^2)->(D^2->bool)->(D^2->bool)`,
      mk_comb(`ring_matrix_vector_mul (f:D ring):D^2^2->D^2->D^2`,
              mk_comb(`ring_matrix_inv (f:D ring):D^2^2->D^2^2`,st))),
      inf))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `a:D` (X_CHOOSE_THEN `d:D`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (MP_TAC o SPEC `y:C`)))))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   (mk_eq(mk_comb(mk_comb(`act:D^2^2->C->C`,
            mk_comb(`ring_matrix_inv (f:D ring):D^2^2->D^2^2`,r0)),
            mk_comb(mk_comb(`act:D^2^2->C->C`,st),`y:C`)),
          `(act:D^2^2->C->C) gm y`))
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `general_linear_group (f:D ring):(D^2^2)group`;
      `M:C group#(A->C->C)`; `act:D^2^2->C->C`]
     GROUP_MODULE_ACTION_MUL_EQ1) THEN
    REWRITE_TAC[GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; gcancel];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_UNIT_DIV]);;

(* ------------------------------------------------------------------------- *)
(* The values of the forms ph L at the vectors r(L') v0: 1 for L = L', and   *)
(* chm(c/e) ell(w v0) with c e = 1 otherwise (w = (0 -1; 1 0)).              *)
(* ------------------------------------------------------------------------- *)

let GL2_BOREL_FORM_VALUES = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v0 chm ell L L'.
        gl2_borel_pair k f M act v0 chm ell /\
        L IN ring_lines f /\ L' IN ring_lines f
        ==> (L = L'
             ==> ell (act (ring_matrix_inv f (gl2_line_matrix f L))
                          (act (gl2_line_matrix f L') v0)) = ring_1 k) /\
            (~(L = L')
             ==> ?c e. ring_unit f c /\ ring_unit f e /\
                       ring_mul f c e = ring_1 f /\
                       ell (act (ring_matrix_inv f (gl2_line_matrix f L))
                                (act (gl2_line_matrix f L') v0)) =
                       ring_mul k (chm (ring_div f c e))
                        (ell (act (ring_mat2 (ring_0 f)
                                    (ring_neg f (ring_1 f)) (ring_1 f)
                                    (ring_0 f)) v0)))`,
  let dh = REWRITE_RULE[group_homomorphism; UNIT_GROUP; SUBSET;
                        FORALL_IN_IMAGE; IN_ELIM_THM]
    (INST_TYPE [`:2`,`:N`]
      (ISPEC `f:D ring` GROUP_HOMOMORPHISM_RING_MATRIX_DET))
  and la = INST_TYPE [`:2`,`:N`] (ISPEC `f:D ring` GL2_LINES_ACTION) in
  let lmul = el 1 (CONJUNCTS la) and lrinv = el 3 (CONJUNCTS la)
  and gt = `general_linear_group (f:D ring):(D^2^2)group`
  and mt =
   `group_mul (general_linear_group f)
     (group_inv (general_linear_group f) (gl2_line_matrix (f:D ring) L))
     (gl2_line_matrix f (L':D^2->bool))` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN MP_TAC th)
    STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[gl2_borel_pair] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (M:C group#(A->C->C))
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "clo" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "aid" (el 2 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `ring_vector_line f (ring_vector_basis f 1:D^2) IN ring_lines (f:D ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_LINES_2_CASES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:D ring`; `L:D^2->bool`] GL2_LINE_MATRIX) THEN
  MP_TAC(ISPECL [`f:D ring`; `L':D^2->bool`] GL2_LINE_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group f) (gl2_line_matrix f L) IN
    group_carrier(general_linear_group (f:D ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN
     `(act:D^2^2->C->C)
        (group_inv (general_linear_group f) (gl2_line_matrix f L))
        (act (gl2_line_matrix f L) v0) = v0`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(act:D^2^2->C->C) (group_id (general_linear_group f)) v0` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL
         [`k:A ring`; gt; `M:C group#(A->C->C)`; `act:D^2^2->C->C`]
         GROUP_MODULE_ACTION_MUL_EQ1) THEN
        ASM_SIMP_TAC[GROUP_MUL_LINV];
        ASM_SIMP_TAC[]];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`; `M:C group#(A->C->C)`; `act:D^2^2->C->C`;
    `v0:C`; `chm:D->A`; `ell:C->A`; mt] GL2_BOREL_COEFFICIENT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; lmul] THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `IMAGE (ring_matrix_vector_mul (f:D ring) (gl2_line_matrix f L)):
      (D^2->bool)->(D^2->bool)`) THEN
    ASM_SIMP_TAC[lrinv] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(mk_comb(`ring_matrix_det (f:D ring):D^2^2->D`,mt),
          `ring_1 (f:D ring)`))
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[dh; RING_INV_1; RING_MUL_LID; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(mk_comb(mk_comb(`act:D^2^2->C->C`,mt),`v0:C`),
     `(act:D^2^2->C->C)
        (group_inv (general_linear_group f) (gl2_line_matrix f L))
        (act (gl2_line_matrix f L') v0)`))
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; gt; `M:C group#(A->C->C)`; `act:D^2^2->C->C`]
     GROUP_MODULE_ACTION_MUL_EQ1) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A character c of the units of a field with c^2 = 1: c(a/d) = c(a d).     *)
(* ------------------------------------------------------------------------- *)

let FIELD_CHARACTER_SQUARE_DIV = prove
 (`!(f:D ring) (k:A ring) chf a d.
        field f /\
        (!u. ring_unit f u ==> chf u IN ring_carrier k) /\
        (!u v. ring_unit f u /\ ring_unit f v
               ==> chf (ring_mul f u v) = ring_mul k (chf u) (chf v)) /\
        (!u. ring_unit f u ==> ring_mul k (chf u) (chf u) = ring_1 k) /\
        ring_unit f a /\ ring_unit f d
        ==> chf (ring_div f a d) = chf (ring_mul f a d)`,
  let ldiv = prove
   (`!(f:D ring) a d.
        field f /\ a IN ring_carrier f /\ d IN ring_carrier f /\
        ~(d = ring_0 f)
        ==> ring_mul f (ring_div f a d) d = a`,
    FIELD_TAC)
  and lk = prove
   (`!(k:A ring) x y.
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_mul k y y = ring_1 k
        ==> ring_mul k (ring_mul k x y) y = x`,
    RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "chin")
   (CONJUNCTS_THEN2 (LABEL_TAC "chmul") (CONJUNCTS_THEN2 (LABEL_TAC "chsq")
     STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `ring_unit f (ring_div f a d:D) /\ a IN ring_carrier f /\
    d IN ring_carrier f /\ ~(d = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_DIV; RING_UNIT_IN_CARRIER] THEN
    UNDISCH_TAC `ring_unit f (d:D)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:D ring`; `a:D`; `d:D`] ldiv) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "chmul" (MP_TAC o SPECL [`a:D`; `d:D`]) THEN
  REMOVE_THEN "chmul" (MP_TAC o SPECL [`ring_div f a d:D`; `d:D`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC lk THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If chm(a)^2 is not 1 for some a, then ell(w v0) = 0, w = (0 -1; 1 0):     *)
(* the identity (a 0; 0 1) w = w (1 0; 0 a) gives                            *)
(* chm(a) ell(w v0) = chm(1/a) ell(w v0).                                    *)
(* ------------------------------------------------------------------------- *)

let GL2_BOREL_WEYL_VALUE = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v0 chm ell a.
        gl2_borel_pair k f M act v0 chm ell /\ ring_unit f a /\
        ~(ring_mul k (chm a) (chm a) = ring_1 k)
        ==> ell (act (ring_mat2 (ring_0 f) (ring_neg f (ring_1 f))
                                (ring_1 f) (ring_0 f)) v0) = ring_0 k`,
  let mwd = prove
   (`!(f:D ring) a.
        a IN ring_carrier f
        ==> ring_matrix_mul f
              (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f))
              (ring_mat2 (ring_0 f) (ring_neg f (ring_1 f)) (ring_1 f)
                         (ring_0 f)) =
            ring_matrix_mul f
              (ring_mat2 (ring_0 f) (ring_neg f (ring_1 f)) (ring_1 f)
                         (ring_0 f))
              (ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f) a)`,
    REPEAT STRIP_TAC THEN RING_MAT2_NORM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC)
  and lz = prove
   (`!(k:A ring) x c1 kap.
        field k /\ x IN ring_carrier k /\ c1 IN ring_carrier k /\
        kap IN ring_carrier k /\ ring_mul k x c1 = ring_1 k /\
        ring_mul k x kap = ring_mul k c1 kap /\
        ~(ring_mul k x x = ring_1 k)
        ==> kap = ring_0 k`,
    FIELD_TAC)
  and linv = prove
   (`!(f:D ring) d.
        field f /\ d IN ring_carrier f /\ ~(d = ring_0 f)
        ==> ring_mul f d (ring_div f (ring_1 f) d) = ring_1 f`,
    FIELD_TAC)
  and mdet = prove
   (`!(f:D ring).
        ring_sub f (ring_mul f (ring_0 f) (ring_0 f))
                   (ring_mul f (ring_neg f (ring_1 f)) (ring_1 f)) =
        ring_1 f`,
    GEN_TAC THEN RING_TAC) in
  let mulc = CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))
  and gt = `general_linear_group (f:D ring):(D^2^2)group`
  and wm =
   `ring_mat2 (ring_0 f) (ring_neg f (ring_1 f)) (ring_1 f)
              (ring_0 (f:D ring)):D^2^2`
  and da = `ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 (f:D ring)):D^2^2`
  and da' = `ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f) (a:D):D^2^2`
  and c1 = `(chm:D->A) (ring_div f (ring_1 f) a)` in
  let ing x = mk_comb(mk_comb(`(IN):D^2^2->(D^2^2->bool)->bool`,x),
                      mk_comb(`group_carrier:(D^2^2)group->D^2^2->bool`,gt))
  and acv gm x = mk_comb(mk_comb(`act:D^2^2->C->C`,gm),x) in
  let wv = acv wm `v0:C` in
  let ellv x = mk_comb(`ell:C->A`,x) in
  REWRITE_TAC[gl2_borel_pair; FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `f:D ring`; `vg:C group`; `sm:A->C->C`; `act:D^2^2->C->C`;
    `v0:C`; `chm:D->A`; `ell:C->A`; `a:D`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 6 then LABEL_TAC "chin" th
      else if i = 8 then LABEL_TAC "chmul" th
      else if i = 9 then LABEL_TAC "beig" th
      else if i = 12 then LABEL_TAC "beq" th
      else ASSUME_TAC th) (zip (0--12) (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (vg:C group,sm:A->C->C)
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "clo" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "asmul" (el 7 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier vg ==> (ell:C->A) x IN ring_carrier k) /\
    (!a x. a IN ring_carrier k /\ x IN group_carrier vg
           ==> ell((sm:A->C->C) a x) = ring_mul k a (ell x))`
  (CONJUNCTS_THEN2 (LABEL_TAC "ellin") (LABEL_TAC "ellsm")) THENL
   [UNDISCH_TAC
     `module_homomorphism k ((vg:C group,sm:A->C->C),ring_module k)
                          (ell:C->A)` THEN
    REWRITE_TAC[module_homomorphism; ring_module] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
             RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:D) IN ring_carrier f /\ ~(a = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit f (a:D)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit f (ring_div f (ring_1 f) (a:D))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_DIV; RING_UNIT_1]; ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_conj [ing wm; ing da; ing da']) STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0] THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; mdet; RING_0; RING_1; RING_NEG;
             RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`(IN):C->(C->bool)->bool`,wv),
            `group_carrier (vg:C group)`))
  ASSUME_TAC THENL
   [USE_THEN "clo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_conj
     [`(chm:D->A) a IN ring_carrier k`;
      mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,c1),
              `ring_carrier (k:A ring)`);
      mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,ellv wv),
              `ring_carrier (k:A ring)`)])
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC lz THEN MAP_EVERY EXISTS_TAC [`(chm:D->A) a`; c1] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REMOVE_THEN "chmul" (MP_TAC o SPECL
     [`a:D`; `ring_div f (ring_1 f) (a:D)`]) THEN
    ASM_SIMP_TAC[linv] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS (ellv (acv da wv)) THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    REMOVE_THEN "beq" (MP_TAC o SPECL
     [`a:D`; `ring_0 (f:D ring)`; `ring_1 (f:D ring)`; wv]) THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_0; RING_DIV_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(acv da wv,mk_comb(mk_comb(`sm:A->C->C`,c1),wv)))
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS (acv wm (acv da' `v0:C`)) THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`k:A ring`; gt; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`]
       GROUP_MODULE_ACTION_MUL_EQ) THEN
      ASM_REWRITE_TAC[FST; mulc] THEN MATCH_MP_TAC mwd THEN
      ASM_REWRITE_TAC[];
      REMOVE_THEN "beig" (MP_TAC o SPECL
       [`ring_1 (f:D ring)`; `ring_0 (f:D ring)`; `a:D`]) THEN
      ASM_SIMP_TAC[RING_UNIT_1; RING_0]];
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* THE FIRST CASE: chm(a0)^2 is not 1 for some a0. Then the vectors          *)
(* r(L) v0 and the forms ph L are dual to each other: they give a basis of   *)
(* M indexed by the lines, a basis of the lattice of the y with all ph L (y) *)
(* in iota(b), and the trace chm(a) + 1/chm(a) of (a 0; 0 1), a not 1.       *)
(* ========================================================================= *)

let GL2_BOREL_DUAL_FAMILY = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v0 chm ell a0 L L'.
        gl2_borel_pair k f M act v0 chm ell /\ ring_unit f a0 /\
        ~(ring_mul k (chm a0) (chm a0) = ring_1 k) /\
        L IN ring_lines f /\ L' IN ring_lines f
        ==> ell (act (ring_matrix_inv f (gl2_line_matrix f L))
                     (act (gl2_line_matrix f L') v0)) =
            if L = L' then ring_1 k else ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`; `M:C group#(A->C->C)`; `act:D^2^2->C->C`;
    `v0:C`; `chm:D->A`; `ell:C->A`; `a0:D`] GL2_BOREL_WEYL_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`; `M:C group#(A->C->C)`; `act:D^2^2->C->C`;
    `v0:C`; `chm:D->A`; `ell:C->A`; `L:D^2->bool`; `L':D^2->bool`]
   GL2_BOREL_FORM_VALUES) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:D` (X_CHOOSE_THEN `e:D`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_RZERO THEN
  FIRST_ASSUM(MATCH_MP_TAC o el 6 o CONJUNCTS o
    GEN_REWRITE_RULE I [gl2_borel_pair]) THEN
  MATCH_MP_TAC RING_UNIT_DIV THEN ASM_REWRITE_TAC[]);;

let GL2_BOREL_DUAL_BASIS = prove
 (`!(b:B ring) (iota:B->A) (k:A ring) (f:D ring) (M:C group#(A->C->C))
    act v0 chm ell a0 la.
        gl2_borel_pair k f M act v0 chm ell /\ ring_unit f a0 /\
        ~(ring_mul k (chm a0) (chm a0) = ring_1 k) /\
        ring_monomorphism (b,k) iota /\
        la = {y | y IN group_carrier(FST M) /\
                  !L. L IN ring_lines f
                      ==> ?z. z IN ring_carrier b /\
                              iota z =
                              ell (act (ring_matrix_inv f
                                         (gl2_line_matrix f L)) y)}
        ==> FINITE(IMAGE (\L. act (gl2_line_matrix f L) v0)
                         (ring_lines f)) /\
            (!L L'. L IN ring_lines f /\ L' IN ring_lines f /\
                    act (gl2_line_matrix f L) v0 =
                    act (gl2_line_matrix f L') v0
                    ==> L = L') /\
            (!y. y IN group_carrier(FST M)
                 ==> y = group_sum (FST M) (ring_lines f)
                          (\L. SND M
                                (ell (act (ring_matrix_inv f
                                            (gl2_line_matrix f L)) y))
                                (act (gl2_line_matrix f L) v0))) /\
            module_basis k M
              (IMAGE (\L. act (gl2_line_matrix f L) v0) (ring_lines f)) /\
            submodule b (restrict_scalars iota M) la /\
            module_basis b
              (subgroup_generated (FST M) la,SND(restrict_scalars iota M))
              (IMAGE (\L. act (gl2_line_matrix f L) v0) (ring_lines f))`,
  let args = [`k:A ring`; `f:D ring`; `M:C group#(A->C->C)`;
              `act:D^2^2->C->C`; `v0:C`; `chm:D->A`; `ell:C->A`] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [gl2_borel_pair]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (M:C group#(A->C->C))
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN LABEL_TAC "clo" (el 1 (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(iota:B->A) (ring_1 b) = ring_1 k /\ iota (ring_0 b) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`b:B ring`; `iota:B->A`; `k:A ring`; `M:C group#(A->C->C)`;
    `ring_lines (f:D ring):(D^2->bool)->bool`;
    `ring_lines (f:D ring):(D^2->bool)->bool`;
    `\(L:D^2->bool) (y:C).
        (ell:C->A) ((act:D^2^2->C->C)
          (ring_matrix_inv f (gl2_line_matrix f L)) y)`;
    `\L:D^2->bool. (act:D^2^2->C->C) (gl2_line_matrix f L) v0`;
    `{y | y IN group_carrier(FST(M:C group#(A->C->C))) /\
          !L. L IN ring_lines (f:D ring)
              ==> ?z. z IN ring_carrier (b:B ring) /\
                      (iota:B->A) z =
                      ell ((act:D^2^2->C->C)
                            (ring_matrix_inv f (gl2_line_matrix f L)) y)}`]
   MODULE_DUAL_FAMILY_LATTICE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET_REFL] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPEC `f:D ring` HAS_SIZE_RING_LINES_2) THEN
    ASM_SIMP_TAC[HAS_SIZE];
    X_GEN_TAC `L:D^2->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL (args @ [`L:D^2->bool`]) GL2_BOREL_FORM_LINEAR) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `L:D^2->bool` THEN DISCH_TAC THEN
    USE_THEN "clo" MATCH_MP_TAC THEN ASM_SIMP_TAC[GL2_LINE_MATRIX];
    MAP_EVERY X_GEN_TAC [`L:D^2->bool`; `L':D^2->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL (args @ [`a0:D`; `L:D^2->bool`; `L':D^2->bool`])
      GL2_BOREL_DUAL_FAMILY) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`L:D^2->bool`; `L':D^2->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL (args @ [`a0:D`; `L:D^2->bool`; `L':D^2->bool`])
      GL2_BOREL_DUAL_FAMILY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THENL
     [EXISTS_TAC `ring_1 b:B`; EXISTS_TAC `ring_0 b:B`] THEN
    ASM_REWRITE_TAC[RING_1; RING_0];
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL (args @ [`y:C`]) GL2_BOREL_FORM_SEPARATES) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The trace of g = (a 0; 0 1), a not 1, in the first case: the sum over the *)
(* lines L of ph L (g r(L) v0) = ell(m v0), m = r(L)^-1 g r(L). For the line *)
(* of (1,0) m = g; for the line of (z,1) m = (1 0; z - a z, a), which fixes  *)
(* the line of (1,0) only for z = 0.                                         *)
(* ------------------------------------------------------------------------- *)

let GL2_BOREL_TORUS_TRACE = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v0 chm ell a0 a.
        gl2_borel_pair k f M act v0 chm ell /\ ring_unit f a0 /\
        ~(ring_mul k (chm a0) (chm a0) = ring_1 k) /\
        ring_unit f a /\ ~(a = ring_1 f)
        ==> module_trace k M
              (act (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f))) =
            ring_add k (chm a) (ring_inv k (chm a))`,
  let gconj = prove
   (`!(G:K group) r x m.
        r IN group_carrier G /\ x IN group_carrier G /\
        m IN group_carrier G
        ==> (group_mul G (group_inv G r) (group_mul G x r) = m <=>
             group_mul G x r = group_mul G r m)`,
    GROUP_TAC)
  and lnz = prove
   (`!(f:D ring) a z.
        field f /\ a IN ring_carrier f /\ z IN ring_carrier f /\
        ~(z = ring_0 f) /\ ~(a = ring_1 f)
        ==> ~(ring_sub f z (ring_mul f a z) = ring_0 f)`,
    FIELD_TAC)
  and mcj = prove
   (`!(f:D ring) a z.
        a IN ring_carrier f /\ z IN ring_carrier f
        ==> ring_matrix_mul f
              (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f))
              (ring_mat2 z (ring_neg f (ring_1 f)) (ring_1 f) (ring_0 f)) =
            ring_matrix_mul f
              (ring_mat2 z (ring_neg f (ring_1 f)) (ring_1 f) (ring_0 f))
              (ring_mat2 (ring_1 f) (ring_0 f)
                         (ring_sub f z (ring_mul f a z)) a)`,
    REPEAT STRIP_TAC THEN RING_MAT2_NORM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC)
  and ldz = prove
   (`!(f:D ring) a c.
        a IN ring_carrier f /\ c IN ring_carrier f
        ==> ring_sub f (ring_mul f (ring_1 f) a)
                       (ring_mul f (ring_0 f) c) = a`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and ldz0 = prove
   (`!(f:D ring) a.
        a IN ring_carrier f
        ==> ring_sub f (ring_0 f) (ring_mul f a (ring_0 f)) = ring_0 f`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and linv = prove
   (`!(f:D ring) d.
        field f /\ d IN ring_carrier f /\ ~(d = ring_0 f)
        ==> ring_mul f d (ring_div f (ring_1 f) d) = ring_1 f`,
    FIELD_TAC) in
  let mt = `(vg:C group,sm:A->C->C)` in
  let args = [`k:A ring`; `f:D ring`; mt; `act:D^2^2->C->C`; `v0:C`;
              `chm:D->A`; `ell:C->A`] in
  let dbth =
    let th = ISPECL ([`k:A ring`; `\x:A. x`] @ args @ [`a0:D`])
               GL2_BOREL_DUAL_BASIS in
    let st = rand(last(conjuncts(lhand(snd(dest_forall(concl th)))))) in
    REWRITE_RULE[RING_MONOMORPHISM_ID; FST; SND] (SPEC st th) in
  let mulc = CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))
  and gt = `general_linear_group (f:D ring):(D^2^2)group`
  and gm = `ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 (f:D ring)):D^2^2`
  and inf = `ring_vector_line (f:D ring) (ring_vector_basis f 1:D^2)`
  and c1 = `(chm:D->A) (ring_div f (ring_1 f) a)`
  and hfun =
   `\L:D^2->bool.
       (ell:C->A) ((act:D^2^2->C->C)
         (ring_matrix_inv f (gl2_line_matrix f L))
         (act (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f))
              (act (gl2_line_matrix f L) v0)))` in
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `f:D ring`; `vg:C group`; `sm:A->C->C`; `act:D^2^2->C->C`;
    `v0:C`; `chm:D->A`; `ell:C->A`; `a0:D`; `a:D`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 6 then LABEL_TAC "chin" th
      else if i = 8 then LABEL_TAC "chmul" th
      else if i = 9 then ALL_TAC
      else if i = 12 then LABEL_TAC "beq" th
      else ASSUME_TAC th)
     (zip (0--12) (CONJUNCTS(REWRITE_RULE[FST; SND]
        (GEN_REWRITE_RULE I [gl2_borel_pair] th))))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (vg:C group,sm:A->C->C)
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN LABEL_TAC "clo" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "aid" (el 2 (CONJUNCTS th))) THEN
  FIRST_ASSUM(LABEL_TAC "ahom" o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier vg ==> (ell:C->A) x IN ring_carrier k`
  (LABEL_TAC "ellin") THENL
   [UNDISCH_TAC
     `module_homomorphism k ((vg:C group,sm:A->C->C),ring_module k)
                          (ell:C->A)` THEN
    REWRITE_TAC[module_homomorphism; ring_module] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
             RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL (args @ [`a0:D`]) GL2_BOREL_WEYL_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:D) IN ring_carrier f /\ ~(a = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit f (a:D)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit f (ring_div f (ring_1 f) (a:D))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_DIV; RING_UNIT_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_conj(`(chm:D->A) a IN ring_carrier k`,
            mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,c1),
                    `ring_carrier (k:A ring)`)))
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`(IN):D^2^2->(D^2^2->bool)->bool`,gm),
            mk_comb(`group_carrier:(D^2^2)group->D^2^2->bool`,gt)))
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_vector_line f (ring_vector_basis f 1:D^2) IN ring_lines (f:D ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_LINES_2_CASES]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ring_lines (f:D ring):(D^2->bool)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `f:D ring` HAS_SIZE_RING_LINES_2) THEN
    ASM_SIMP_TAC[HAS_SIZE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!L. L IN ring_lines f
        ==> gl2_line_matrix f L IN
            group_carrier(general_linear_group (f:D ring)) /\
            ring_matrix_inv f (gl2_line_matrix f L) IN
            group_carrier(general_linear_group f)`
  (LABEL_TAC "min") THENL
   [X_GEN_TAC `L:D^2->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GROUP_INV; GL2_LINE_MATRIX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!L. L IN ring_lines f
         ==> (act:D^2^2->C->C) (gl2_line_matrix f L) v0 IN
             group_carrier vg) /\
    (!L x. L IN ring_lines f /\ x IN group_carrier vg
           ==> (ell:C->A)
                 (act (ring_matrix_inv f (gl2_line_matrix f L)) x) IN
               ring_carrier k)`
  (CONJUNCTS_THEN2 (LABEL_TAC "yvin") (LABEL_TAC "phin")) THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_comb(`module_homomorphism:A ring->
       (C group#(A->C->C))#(C group#(A->C->C))->(C->C)->bool`,
      [`k:A ring`; mk_pair(mt,mt); mk_comb(`act:D^2^2->C->C`,gm)]))
  ASSUME_TAC THENL
   [USE_THEN "ahom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC dbth THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL
     [`k:A ring`; mt; `ring_lines (f:D ring):(D^2->bool)->bool`;
      `\(L:D^2->bool) (y:C).
          (ell:C->A) ((act:D^2^2->C->C)
            (ring_matrix_inv f (gl2_line_matrix f L)) y)`;
      `\L:D^2->bool. (act:D^2^2->C->C) (gl2_line_matrix f L) v0`;
      mk_comb(`act:D^2^2->C->C`,gm)] MODULE_TRACE_COORDINATE_FORMS) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[el 1 (CONJUNCTS th); el 2 (CONJUNCTS th);
                      el 3 (CONJUNCTS th)];
      DISCH_THEN SUBST1_TAC]) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:D ring`; hfun] RING_SUM_RING_LINES_2) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  let linez =
   `ring_vector_line (f:D ring)
      ((lambda i. if i = 1 then z else ring_1 f):D^2)`
  and rz =
   `ring_mat2 z (ring_neg f (ring_1 f)) (ring_1 f)
              (ring_0 (f:D ring)):D^2^2`
  and mz =
   `ring_mat2 (ring_1 f) (ring_0 f) (ring_sub f z (ring_mul f a z))
              (a:D):D^2^2`
  and cz = `ring_sub f z (ring_mul (f:D ring) a z)`
  and acv gm x = mk_comb(mk_comb(`act:D^2^2->C->C`,gm),x)
  and ing x = mk_comb(mk_comb(`(IN):D^2^2->(D^2^2->bool)->bool`,x),
                      mk_comb(`group_carrier:(D^2^2)group->D^2^2->bool`,gt))
  and rsum h = list_mk_comb(`ring_sum:A ring->(D->bool)->(D->A)->A`,
                            [`k:A ring`; `ring_carrier (f:D ring)`; h]) in
  let hinf = rand(concl(BETA_CONV(mk_comb(hfun,inf))))
  and hz = rand(concl(BETA_CONV(mk_comb(hfun,linez)))) in
  SUBGOAL_THEN (mk_eq(hinf,`(chm:D->A) a`)) SUBST1_TAC THENL
   [ASM_SIMP_TAC[GL2_LINE_MATRIX_CLAUSES] THEN
    REWRITE_TAC[GSYM RING_MATRIX_1_MAT2] THEN
    REWRITE_TAC[GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP));
                GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    REWRITE_TAC[GROUP_INV_ID] THEN
    ASM_SIMP_TAC[RING_0; RING_UNIT_1; RING_DIV_1; RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_eq(rsum (mk_abs(`z:D`,hz)),c1)) SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     (rsum (mk_abs(`z:D`,mk_cond(`z = ring_0 (f:D ring)`,c1,
                                 `ring_0 (k:A ring)`)))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:D` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       (mk_comb(mk_comb(`(IN):(D^2->bool)->((D^2->bool)->bool)->bool`,
          linez),`ring_lines (f:D ring):(D^2->bool)->bool`))
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_LINES_2_CASES] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "min" (MP_TAC o SPEC linez) THEN
      ASM_SIMP_TAC[GL2_LINE_MATRIX_CLAUSES] THEN STRIP_TAC THEN
      SUBGOAL_THEN (ing mz) ASSUME_TAC THENL
       [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
                     RING_SUB; RING_MUL; ldz];
        ALL_TAC] THEN
      SUBGOAL_THEN
       (mk_eq(acv (mk_comb(`ring_matrix_inv (f:D ring):D^2^2->D^2^2`,rz))
                  (acv gm (acv rz `v0:C`)),acv mz `v0:C`))
      SUBST1_TAC THENL
       [MATCH_MP_TAC(ISPECL
         [`k:A ring`; gt; mt; `act:D^2^2->C->C`]
         GROUP_MODULE_ACTION_MUL_EQ3) THEN
        ASM_REWRITE_TAC[FST] THEN
        REWRITE_TAC[GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
        ASM_SIMP_TAC[gconj] THEN REWRITE_TAC[mulc] THEN
        MATCH_MP_TAC mcj THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_CASES_TAC `z = ring_0 (f:D ring)` THEN ASM_REWRITE_TAC[] THENL
       [ASM_SIMP_TAC[ldz0; RING_0; RING_UNIT_1; RING_MUL_RID]; ALL_TAC] THEN
      MP_TAC(ISPECL (args @ [mz]) GL2_BOREL_COEFFICIENT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`f:D ring`; `ring_1 (f:D ring)`; `ring_0 (f:D ring)`; cz; `a:D`]
         RING_MAT2_FIXING_INFINITY) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC lnz THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:D` (X_CHOOSE_THEN `e:D`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (SUBST1_TAC o CONJUNCT2))))) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_RZERO THEN
      USE_THEN "chin" MATCH_MP_TAC THEN MATCH_MP_TAC RING_UNIT_DIV THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_SUM_DELTA] THEN ASM_REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "chmul" (MP_TAC o SPECL
   [`a:D`; `ring_div f (ring_1 f) (a:D)`]) THEN
  ASM_SIMP_TAC[linv] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The orders of the values of chm. A unit of a finite ring has finite       *)
(* order; if the traces of the matrices are rational, every value of chm is  *)
(* a root of unity z with z + 1/z rational or has square 1, so all values    *)
(* have order dividing 4 or all have order dividing 6.                       *)
(* ------------------------------------------------------------------------- *)

let FINITE_RING_UNIT_POW_ORDER = prove
 (`!(f:D ring) u.
        FINITE(ring_carrier f) /\ ring_unit f u
        ==> ?n. ~(n = 0) /\ ring_pow f u n = ring_1 f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(unit_group (f:D ring))) /\
    u IN group_carrier(unit_group f)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ring_carrier (f:D ring)` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  EXISTS_TAC `CARD(group_carrier(unit_group (f:D ring)))` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[];
    REWRITE_TAC[GSYM UNIT_GROUP_POW] THEN
    REWRITE_TAC[GSYM(el 1 (CONJUNCTS UNIT_GROUP))] THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID; GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER]]);;

let GL2_BOREL_CHARACTER_ORDERS = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v0 chm ell.
        gl2_borel_pair k f M act v0 chm ell /\
        (!gm. gm IN group_carrier(general_linear_group f)
              ==> ?ia ib. ~(ib = &0) /\
                          ring_mul k (ring_of_int k ib)
                                     (module_trace k M (act gm)) =
                          ring_of_int k ia)
        ==> (!u. ring_unit f u ==> ring_pow k (chm u) 4 = ring_1 k) \/
            (!u. ring_unit f u ==> ring_pow k (chm u) 6 = ring_1 k)`,
  let lsq4 = prove
   (`!(k:A ring) x.
        x IN ring_carrier k /\ ring_mul k x x = ring_1 k
        ==> ring_pow k x 4 = ring_1 k`,
    RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rat")) THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 6 then LABEL_TAC "chin" th
      else if i = 8 then LABEL_TAC "chmul" th
      else if i = 9 || i = 12 then ALL_TAC
      else ASSUME_TAC th)
     (zip (0--12) (CONJUNCTS(GEN_REWRITE_RULE I [gl2_borel_pair] th)))) THEN
  ASM_CASES_TAC
   `!u. ring_unit f u
        ==> ring_mul k ((chm:D->A) u) (chm u) = ring_1 k`
  THENL
   [DISJ1_TAC THEN X_GEN_TAC `u:D` THEN DISCH_TAC THEN
    MATCH_MP_TAC lsq4 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:D` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `unit_group (f:D ring)`; `chm:D->A`]
    GROUP_CHARACTER_ROOTS_4_OR_6) THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "chin" ACCEPT_TAC; USE_THEN "chmul" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `u:D` THEN DISCH_TAC THEN
  ASM_CASES_TAC `u = ring_1 (f:D ring)` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[RING_POW_ONE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`; `M:C group#(A->C->C)`; `act:D^2^2->C->C`;
    `v0:C`; `chm:D->A`; `ell:C->A`; `a0:D`; `u:D`]
   GL2_BOREL_TORUS_TRACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "rat" (MP_TAC o SPEC
   `ring_mat2 u (ring_0 f) (ring_0 f) (ring_1 (f:D ring)):D^2^2`) THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `ia:int` (X_CHOOSE_THEN `ib:int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:D ring`; `u:D`] FINITE_RING_UNIT_POW_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC ROOT_OF_UNITY_RATIONAL_TRACE THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `ia:int`; `ib:int`] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!m. (chm:D->A) (ring_pow f u m) = ring_pow k (chm u) m`
  (fun th -> REWRITE_TAC[GSYM th]) THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow; RING_UNIT_POW];
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE SECOND CASE: chm(u)^2 = 1 for all u. Then ph L (s y) = chm(det s)     *)
(* ph (s^-1 L) (y), and the sum sg of the ph L is a linear form with         *)
(* sg(s y) = chm(det s) sg(y). It vanishes at a vector v fixed by the        *)
(* matrices (a 0; 0 1) (take a with chm(a) not 1), hence at all s v, hence   *)
(* everywhere, M being irreducible and v not 0.                              *)
(* ========================================================================= *)

let GL2_BOREL_SQUARE_SUM = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v0 chm ell v y.
        gl2_borel_pair k f M act v0 chm ell /\
        (!u. ring_unit f u ==> ring_mul k (chm u) (chm u) = ring_1 k) /\
        (?a. ring_unit f a /\ ~(chm a = ring_1 k)) /\
        v IN group_carrier(FST M) /\ ~(v = group_id(FST M)) /\
        (!a. ring_unit f a
             ==> act (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f)) v = v) /\
        y IN group_carrier(FST M)
        ==> ring_sum k (ring_lines f)
              (\L. ell (act (ring_matrix_inv f (gl2_line_matrix f L)) y)) =
            ring_0 k`,
  let ldt = prove
   (`!(f:D ring) a.
        a IN ring_carrier f
        ==> ring_sub f (ring_mul f a (ring_1 f))
                       (ring_mul f (ring_0 f) (ring_0 f)) = a`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lfix = prove
   (`!(k:A ring) c x.
        field k /\ c IN ring_carrier k /\ x IN ring_carrier k /\
        ~(c = ring_1 k) /\ x = ring_mul k c x
        ==> x = ring_0 k`,
    FIELD_TAC)
  and dh = REWRITE_RULE[group_homomorphism; UNIT_GROUP; SUBSET;
                        FORALL_IN_IMAGE; IN_ELIM_THM]
    (INST_TYPE [`:2`,`:N`]
      (ISPEC `f:D ring` GROUP_HOMOMORPHISM_RING_MATRIX_DET))
  and la = INST_TYPE [`:2`,`:N`] (ISPEC `f:D ring` GL2_LINES_ACTION)
  and ga = INST_TYPE [`:2`,`:N`]
    (ISPEC `f:D ring` GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES) in
  let lclo = el 0 (CONJUNCTS la)
  and mt = `(vg:C group,sm:A->C->C)`
  and gt = `general_linear_group (f:D ring):(D^2^2)group`
  and sgt =
   `\x:C. ring_sum k (ring_lines (f:D ring))
           (\L. (ell:C->A) ((act:D^2^2->C->C)
                  (ring_matrix_inv f (gl2_line_matrix f L)) x))`
  and pht =
   `\(L:D^2->bool) (x:C).
       (ell:C->A) ((act:D^2^2->C->C)
         (ring_matrix_inv f (gl2_line_matrix f L)) x)` in
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `f:D ring`; `vg:C group`; `sm:A->C->C`; `act:D^2^2->C->C`;
    `v0:C`; `chm:D->A`; `ell:C->A`; `v:C`; `y:C`] THEN
  REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "chsq" (el 1 ths) THEN
    LABEL_TAC "chnt" (el 2 ths) THEN ASSUME_TAC(el 3 ths) THEN
    ASSUME_TAC(el 4 ths) THEN LABEL_TAC "vfix" (el 5 ths) THEN
    ASSUME_TAC(el 6 ths)) THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 6 then LABEL_TAC "chin" th
      else if i = 8 then LABEL_TAC "chmul" th
      else if i = 9 then ALL_TAC
      else if i = 12 then LABEL_TAC "beq" th
      else ASSUME_TAC th)
     (zip (0--12) (CONJUNCTS(REWRITE_RULE[FST; SND]
        (GEN_REWRITE_RULE I [gl2_borel_pair] th))))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (vg:C group,sm:A->C->C)
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN LABEL_TAC "clo" (el 1 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier vg ==> (ell:C->A) x IN ring_carrier k`
  (LABEL_TAC "ellin") THENL
   [UNDISCH_TAC
     `module_homomorphism k ((vg:C group,sm:A->C->C),ring_module k)
                          (ell:C->A)` THEN
    REWRITE_TAC[module_homomorphism; ring_module] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
             RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ring_lines (f:D ring):(D^2->bool)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `f:D ring` HAS_SIZE_RING_LINES_2) THEN
    ASM_SIMP_TAC[HAS_SIZE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!L. L IN ring_lines f
        ==> ring_matrix_inv f (gl2_line_matrix f L) IN
            group_carrier(general_linear_group (f:D ring))`
  (LABEL_TAC "min") THENL
   [X_GEN_TAC `L:D^2->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GROUP_INV; GL2_LINE_MATRIX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!L x. L IN ring_lines f /\ x IN group_carrier vg
          ==> (ell:C->A)
                ((act:D^2^2->C->C)
                   (ring_matrix_inv f (gl2_line_matrix f L)) x) IN
              ring_carrier k`
  (LABEL_TAC "phin") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s x. s IN group_carrier(general_linear_group (f:D ring)) /\
          x IN group_carrier vg
          ==> ring_sum k (ring_lines f)
                (\L. (ell:C->A) ((act:D^2^2->C->C)
                       (ring_matrix_inv f (gl2_line_matrix f L))
                       (act s x))) =
              ring_mul k (chm (ring_matrix_det f s))
               (ring_sum k (ring_lines f)
                 (\L. ell (act (ring_matrix_inv f (gl2_line_matrix f L))
                               x)))`
  (LABEL_TAC "equiv") THENL
   [MAP_EVERY X_GEN_TAC [`s:D^2^2`; `x:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_inv f (s:D^2^2) IN
      group_carrier(general_linear_group (f:D ring)) /\
      (chm:D->A) (ring_matrix_det f s) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
      ASM_SIMP_TAC[GROUP_INV; dh];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (ring_lines (f:D ring))
        (\L. ring_mul k ((chm:D->A) (ring_matrix_det f s))
               ((ell:C->A) ((act:D^2^2->C->C)
                  (ring_matrix_inv f (gl2_line_matrix f
                     (IMAGE (ring_matrix_vector_mul f
                              (ring_matrix_inv f s)) L))) x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `L:D^2->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `f:D ring`; mt; `act:D^2^2->C->C`; `ell:C->A`;
        `chm:D->A`; `s:D^2^2`; `L:D^2->bool`] GL2_BOREL_FORM_COCYCLE) THEN
      REWRITE_TAC[FST; SND] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      DISCH_THEN(X_CHOOSE_THEN `a:D` (X_CHOOSE_THEN `d:D`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (MP_TAC o SPEC `x:C`)))))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC(ISPECL [`f:D ring`; `k:A ring`; `chm:D->A`]
        FIELD_CHARACTER_SQUARE_DIV) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `\L:D^2->bool.
          (ell:C->A) ((act:D^2^2->C->C)
            (ring_matrix_inv f (gl2_line_matrix f
               (IMAGE (ring_matrix_vector_mul f (ring_matrix_inv f s))
                      L))) x)`;
      `(chm:D->A) (ring_matrix_det f (s:D^2^2))`;
      `ring_lines (f:D ring):(D^2->bool)->bool`] RING_SUM_LMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `L:D^2->bool` THEN DISCH_TAC THEN
      USE_THEN "phin" MATCH_MP_TAC THEN ASM_SIMP_TAC[lclo];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; gt; `ring_lines (f:D ring):(D^2->bool)->bool`;
      `\m:D^2^2. IMAGE (ring_matrix_vector_mul (f:D ring) m)`;
      `ring_matrix_inv (f:D ring) (s:D^2^2)`;
      `\L:D^2->bool.
          (ell:C->A) ((act:D^2^2->C->C)
            (ring_matrix_inv f (gl2_line_matrix f L)) x)`]
     PERMUTATION_SUM_ACTION) THEN
    ASM_REWRITE_TAC[ga] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `L:D^2->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k ((vg:C group,sm:A->C->C),ring_module k)
     (\x. ring_sum k (ring_lines (f:D ring))
           (\L. (ell:C->A) ((act:D^2^2->C->C)
                  (ring_matrix_inv f (gl2_line_matrix f L)) x)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; mt; `ring_lines (f:D ring):(D^2->bool)->bool`; pht]
     MODULE_HOMOMORPHISM_RING_SUM_FUNCTIONALS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `L:D^2->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:D ring`; mt; `act:D^2^2->C->C`; `v0:C`; `chm:D->A`;
      `ell:C->A`; `L:D^2->bool`] GL2_BOREL_FORM_LINEAR) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k (ring_lines (f:D ring))
      (\L. (ell:C->A) ((act:D^2^2->C->C)
             (ring_matrix_inv f (gl2_line_matrix f L)) v)) = ring_0 k`
  (LABEL_TAC "sgv") THENL
   [REMOVE_THEN "chnt" (X_CHOOSE_THEN `a:D` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC lfix THEN EXISTS_TAC `(chm:D->A) a` THEN
    ASM_SIMP_TAC[RING_SUM] THEN
    SUBGOAL_THEN
     `ring_matrix_det f
        (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f):D^2^2) = a`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1;
                   RING_UNIT_IN_CARRIER; ldt];
      ALL_TAC] THEN
    REMOVE_THEN "equiv" (MP_TAC o SPECL
     [`ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 (f:D ring)):D^2^2`;
      `v:C`]) THEN
    USE_THEN "vfix" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `ring_unit f (a:D)`)]) THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_0];
    ALL_TAC] THEN
  REFUTE_THEN ASSUME_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; gt; mt; `act:D^2^2->C->C`; sgt; `y:C`; `v:C`]
   IRREDUCIBLE_GROUP_MODULE_FORM_SEPARATES) THEN
  REWRITE_TAC[FST] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `gm:D^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; dh]);;

(* In the second case ph L (r(L') v0) = ell(w v0) for L, L' different.       *)

let GL2_BOREL_SQUARE_VALUES = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v0 chm ell L L'.
        gl2_borel_pair k f M act v0 chm ell /\
        (!u. ring_unit f u ==> ring_mul k (chm u) (chm u) = ring_1 k) /\
        L IN ring_lines f /\ L' IN ring_lines f
        ==> ell (act (ring_matrix_inv f (gl2_line_matrix f L))
                     (act (gl2_line_matrix f L') v0)) =
            if L = L' then ring_1 k
            else ell (act (ring_mat2 (ring_0 f) (ring_neg f (ring_1 f))
                                     (ring_1 f) (ring_0 f)) v0)`,
  let mdet = prove
   (`!(f:D ring).
        ring_sub f (ring_mul f (ring_0 f) (ring_0 f))
                   (ring_mul f (ring_neg f (ring_1 f)) (ring_1 f)) =
        ring_1 f`,
    GEN_TAC THEN RING_TAC) in
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `f:D ring`; `vg:C group`; `sm:A->C->C`; `act:D^2^2->C->C`;
    `v0:C`; `chm:D->A`; `ell:C->A`; `L:D^2->bool`; `L':D^2->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "chsq") STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 6 then LABEL_TAC "chin" th
      else if i = 8 then LABEL_TAC "chmul" th
      else if i = 9 || i = 12 then ALL_TAC
      else ASSUME_TAC th)
     (zip (0--12) (CONJUNCTS(REWRITE_RULE[FST; SND]
        (GEN_REWRITE_RULE I [gl2_borel_pair] th))))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (vg:C group,sm:A->C->C)
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(LABEL_TAC "clo" o el 1 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier vg ==> (ell:C->A) x IN ring_carrier k`
  (LABEL_TAC "ellin") THENL
   [UNDISCH_TAC
     `module_homomorphism k ((vg:C group,sm:A->C->C),ring_module k)
                          (ell:C->A)` THEN
    REWRITE_TAC[module_homomorphism; ring_module] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
             RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`;
    `v0:C`; `chm:D->A`; `ell:C->A`; `L:D^2->bool`; `L':D^2->bool`]
   GL2_BOREL_FORM_VALUES) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:D` (X_CHOOSE_THEN `e:D`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:D ring`; `k:A ring`; `chm:D->A`; `c:D`; `e:D`]
    FIELD_CHARACTER_SQUARE_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_MUL_LID THEN USE_THEN "ellin" MATCH_MP_TAC THEN
  USE_THEN "clo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; mdet; RING_0; RING_1; RING_NEG;
           RING_UNIT_1]);;

(* The value kappa = ell(w v0) in the second case: 1 + q kappa = 0, q the    *)
(* number of elements of f (the sum of the ph L vanishes at v0).             *)

let GL2_BOREL_SQUARE_WEYL = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v0 chm ell v.
        gl2_borel_pair k f M act v0 chm ell /\
        (!u. ring_unit f u ==> ring_mul k (chm u) (chm u) = ring_1 k) /\
        (?a. ring_unit f a /\ ~(chm a = ring_1 k)) /\
        v IN group_carrier(FST M) /\ ~(v = group_id(FST M)) /\
        (!a. ring_unit f a
             ==> act (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f)) v = v)
        ==> ring_add k (ring_1 k)
              (ring_mul k (ring_of_num k (CARD(ring_carrier f)))
                (ell (act (ring_mat2 (ring_0 f) (ring_neg f (ring_1 f))
                                     (ring_1 f) (ring_0 f)) v0))) =
            ring_0 k`,
  let mdet = prove
   (`!(f:D ring).
        ring_sub f (ring_mul f (ring_0 f) (ring_0 f))
                   (ring_mul f (ring_neg f (ring_1 f)) (ring_1 f)) =
        ring_1 f`,
    GEN_TAC THEN RING_TAC) in
  let mt = `(vg:C group,sm:A->C->C)`
  and inf = `ring_vector_line (f:D ring) (ring_vector_basis f 1:D^2)`
  and linez =
   `ring_vector_line (f:D ring)
      ((lambda i. if i = 1 then z else ring_1 f):D^2)`
  and kap =
   `(ell:C->A) ((act:D^2^2->C->C)
      (ring_mat2 (ring_0 f) (ring_neg f (ring_1 f)) (ring_1 f)
                 (ring_0 (f:D ring))) v0)`
  and yinf =
   `(act:D^2^2->C->C)
      (gl2_line_matrix (f:D ring)
        (ring_vector_line f (ring_vector_basis f 1))) v0`
  and hfun =
   `\L:D^2->bool.
       (ell:C->A) ((act:D^2^2->C->C)
         (ring_matrix_inv f (gl2_line_matrix f L))
         (act (gl2_line_matrix f
                (ring_vector_line f (ring_vector_basis f 1))) v0))` in
  let args = [`k:A ring`; `f:D ring`; mt; `act:D^2^2->C->C`; `v0:C`;
              `chm:D->A`; `ell:C->A`]
  and hz = rand(concl(BETA_CONV(mk_comb(hfun,linez))))
  and rsum h = list_mk_comb(`ring_sum:A ring->(D->bool)->(D->A)->A`,
                            [`k:A ring`; `ring_carrier (f:D ring)`; h])
  and inlines x =
    mk_comb(mk_comb(`(IN):(D^2->bool)->((D^2->bool)->bool)->bool`,x),
            `ring_lines (f:D ring):(D^2->bool)->bool`) in
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `f:D ring`; `vg:C group`; `sm:A->C->C`; `act:D^2^2->C->C`;
    `v0:C`; `chm:D->A`; `ell:C->A`; `v:C`] THEN
  REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 6 || i = 8 || i = 9 || i = 12 then ALL_TAC
      else ASSUME_TAC th)
     (zip (0--12) (CONJUNCTS(REWRITE_RULE[FST; SND]
        (GEN_REWRITE_RULE I [gl2_borel_pair] th))))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (vg:C group,sm:A->C->C)
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(LABEL_TAC "clo" o el 1 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier vg ==> (ell:C->A) x IN ring_carrier k`
  (LABEL_TAC "ellin") THENL
   [UNDISCH_TAC
     `module_homomorphism k ((vg:C group,sm:A->C->C),ring_module k)
                          (ell:C->A)` THEN
    REWRITE_TAC[module_homomorphism; ring_module] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
             RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN (inlines inf) ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_LINES_2_CASES]; ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`(IN):C->(C->bool)->bool`,yinf),
            `group_carrier (vg:C group)`))
  ASSUME_TAC THENL
   [USE_THEN "clo" MATCH_MP_TAC THEN ASM_SIMP_TAC[GL2_LINE_MATRIX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,kap),
            `ring_carrier (k:A ring)`))
  ASSUME_TAC THENL
   [USE_THEN "ellin" MATCH_MP_TAC THEN USE_THEN "clo" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; mdet; RING_0; RING_1; RING_NEG;
             RING_UNIT_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL (args @ [`v:C`; yinf]) GL2_BOREL_SQUARE_SUM) THEN
  REWRITE_TAC[FST; SND] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:D ring`; hfun] RING_SUM_RING_LINES_2) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL (args @ [inf; inf]) GL2_BOREL_SQUARE_VALUES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL (args @ [inf; inf]) GL2_BOREL_SQUARE_VALUES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   (mk_eq(rsum (mk_abs(`z:D`,hz)),
          list_mk_comb(`ring_mul (k:A ring)`,
           [`ring_of_num (k:A ring) (CARD(ring_carrier (f:D ring)))`;
            kap])))
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS (rsum (mk_abs(`z:D`,kap))) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:D` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN (inlines linez) ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_LINES_2_CASES] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL (args @ [linez; inf]) GL2_BOREL_SQUARE_VALUES) THEN
      ASM_SIMP_TAC[RING_VECTOR_LINE_2_DISTINCT];
      MATCH_MP_TAC RING_SUM_CONST THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The basis in the second case. With kappa = ell(w v0) = -1/q and c0 =      *)
(* 1/(1 - kappa), the vectors yb L = c0 (r(L) v0 - v0), L not the line of    *)
(* (1,0), satisfy ph L' (yb L) = 1 for L' = L, -1 for L' the line of (1,0)   *)
(* and 0 otherwise; the sum of the ph L being 0, they are dual to the ph L   *)
(* with L not the line of (1,0), and these forms separate the vectors.       *)
(* ------------------------------------------------------------------------- *)

let GL2_BOREL_SQUARE_BASIS = prove
 (`!(b:B ring) (iota:B->A) (k:A ring) (f:D ring) (M:C group#(A->C->C))
    act v0 chm ell v la.
        gl2_borel_pair k f M act v0 chm ell /\
        (!u. ring_unit f u ==> ring_mul k (chm u) (chm u) = ring_1 k) /\
        (?a. ring_unit f a /\ ~(chm a = ring_1 k)) /\
        v IN group_carrier(FST M) /\ ~(v = group_id(FST M)) /\
        (!a. ring_unit f a
             ==> act (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f)) v = v) /\
        ring_monomorphism (b,k) iota /\
        la = {y | y IN group_carrier(FST M) /\
                  !L. L IN ring_lines f
                      ==> ?z. z IN ring_carrier b /\
                              iota z =
                              ell (act (ring_matrix_inv f
                                         (gl2_line_matrix f L)) y)}
        ==> submodule b (restrict_scalars iota M) la /\
            ?bl. FINITE bl /\
                 module_basis b
                  (subgroup_generated (FST M) la,
                   SND(restrict_scalars iota M)) bl /\
                 module_basis k M bl`,
  let lalg = prove
   (`!(k:A ring) kap.
        field k /\ kap IN ring_carrier k /\
        ~(ring_sub k (ring_1 k) kap = ring_0 k)
        ==> ring_mul k (ring_inv k (ring_sub k (ring_1 k) kap))
                       (ring_add k (ring_1 k) (ring_neg k kap)) =
            ring_1 k /\
            ring_mul k (ring_inv k (ring_sub k (ring_1 k) kap))
                       (ring_add k kap (ring_neg k kap)) = ring_0 k /\
            ring_mul k (ring_inv k (ring_sub k (ring_1 k) kap))
                       (ring_add k kap (ring_neg k (ring_1 k))) =
            ring_neg k (ring_1 k)`,
    REPEAT STRIP_TAC THEN FIELD_TAC)
  and lsw = prove
   (`!(k:A ring) x.
        x IN ring_carrier k
        ==> ring_add k x (ring_1 k) =
            ring_add k (ring_1 k) (ring_mul k x (ring_1 k))`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and mdet = prove
   (`!(f:D ring).
        ring_sub f (ring_mul f (ring_0 f) (ring_0 f))
                   (ring_mul f (ring_neg f (ring_1 f)) (ring_1 f)) =
        ring_1 f`,
    GEN_TAC THEN RING_TAC) in
  let lne = prove
   (`!(k:A ring) kap n.
        field k /\ ring_char k = 0 /\ kap IN ring_carrier k /\
        ring_add k (ring_1 k) (ring_mul k (ring_of_num k n) kap) = ring_0 k
        ==> ~(ring_sub k (ring_1 k) kap = ring_0 k)`,
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `ring_sub k (ring_1 k) kap:A = ring_0 k` THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC `ring_char (k:A ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(MP_TAC o SPEC `SUC n`) THEN
    REWRITE_TAC[NOT_SUC; ring_of_num] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_num (k:A ring) n`] lsw) THEN
    REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[]) in
  let mt = `(vg:C group,sm:A->C->C)`
  and inf = `ring_vector_line (f:D ring) (ring_vector_basis f 1:D^2)`
  and lines = `ring_lines (f:D ring):(D^2->bool)->bool`
  and ix =
   `ring_lines (f:D ring) DELETE
    ring_vector_line f (ring_vector_basis f 1:D^2)`
  and linez =
   `ring_vector_line (f:D ring)
      ((lambda i. if i = 1 then z else ring_1 f):D^2)`
  and kap =
   `(ell:C->A) ((act:D^2^2->C->C)
      (ring_mat2 (ring_0 f) (ring_neg f (ring_1 f)) (ring_1 f)
                 (ring_0 (f:D ring))) v0)`
  and yinf =
   `(act:D^2^2->C->C)
      (gl2_line_matrix (f:D ring)
        (ring_vector_line f (ring_vector_basis f 1))) v0`
  and pht =
   `\(L:D^2->bool) (x:C).
       (ell:C->A) ((act:D^2^2->C->C)
         (ring_matrix_inv f (gl2_line_matrix f L)) x)`
  and ybt =
   `\L:D^2->bool.
      (sm:A->C->C)
       (ring_inv k (ring_sub k (ring_1 k)
         ((ell:C->A) ((act:D^2^2->C->C)
            (ring_mat2 (ring_0 f) (ring_neg f (ring_1 f)) (ring_1 f)
                       (ring_0 (f:D ring))) v0))))
       (group_mul vg (act (gl2_line_matrix f L) v0)
         (group_inv vg
           (act (gl2_line_matrix f
                  (ring_vector_line f (ring_vector_basis f 1))) v0)))`
  and laset =
   `{y | y IN group_carrier (vg:C group) /\
         !L. L IN ring_lines (f:D ring)
             ==> ?z. z IN ring_carrier (b:B ring) /\
                     (iota:B->A) z =
                     ell ((act:D^2^2->C->C)
                           (ring_matrix_inv f (gl2_line_matrix f L)) y)}` in
  let args = [`k:A ring`; `f:D ring`; mt; `act:D^2^2->C->C`; `v0:C`;
              `chm:D->A`; `ell:C->A`]
  and inlines x =
    mk_comb(mk_comb(`(IN):(D^2->bool)->((D^2->bool)->bool)->bool`,x),
            `ring_lines (f:D ring):(D^2->bool)->bool`)
  and invg x = mk_comb(mk_comb(`(IN):C->(C->bool)->bool`,x),
                       `group_carrier (vg:C group)`)
  and ink x = mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,x),
                      `ring_carrier (k:A ring)`) in
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`b:B ring`; `iota:B->A`; `k:A ring`; `f:D ring`; `vg:C group`;
    `sm:A->C->C`; `act:D^2^2->C->C`; `v0:C`; `chm:D->A`; `ell:C->A`;
    `v:C`; `la:C->bool`] THEN
  REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN SUBST1_TAC(last ths)) THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 6 || i = 8 || i = 9 || i = 12 then ALL_TAC
      else ASSUME_TAC th)
     (zip (0--12) (CONJUNCTS(REWRITE_RULE[FST; SND]
        (GEN_REWRITE_RULE I [gl2_borel_pair] th))))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (vg:C group,sm:A->C->C)
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN LABEL_TAC "clo" (el 1 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier vg ==> (ell:C->A) x IN ring_carrier k`
  (LABEL_TAC "ellin") THENL
   [UNDISCH_TAC
     `module_homomorphism k ((vg:C group,sm:A->C->C),ring_module k)
                          (ell:C->A)` THEN
    REWRITE_TAC[module_homomorphism; ring_module] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
             RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(iota:B->A) (ring_1 b) = ring_1 k /\ iota (ring_0 b) = ring_0 k /\
    iota (ring_neg b (ring_1 b)) = ring_neg k (ring_1 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0;
                  RING_HOMOMORPHISM_NEG; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN (inlines inf) ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_LINES_2_CASES]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ring_lines (f:D ring):(D^2->bool)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `f:D ring` HAS_SIZE_RING_LINES_2) THEN
    ASM_SIMP_TAC[HAS_SIZE];
    ALL_TAC] THEN
  SUBGOAL_THEN (ink kap) ASSUME_TAC THENL
   [USE_THEN "ellin" MATCH_MP_TAC THEN USE_THEN "clo" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; mdet; RING_0; RING_1; RING_NEG;
             RING_UNIT_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL (args @ [`v:C`]) GL2_BOREL_SQUARE_WEYL) THEN
  REWRITE_TAC[FST; SND] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; kap; `CARD(ring_carrier (f:D ring))`] lne) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; kap] lalg) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  let c0 = mk_comb(`ring_inv (k:A ring)`,
             list_mk_comb(`ring_sub (k:A ring)`,[`ring_1 (k:A ring)`; kap])) in
  SUBGOAL_THEN (ink c0) ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_SUB; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!L. L IN ring_lines f
        ==> (act:D^2^2->C->C) (gl2_line_matrix f L) v0 IN group_carrier vg`
  (LABEL_TAC "yvin") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "clo" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GL2_LINE_MATRIX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_conj(invg yinf,
            invg (mk_comb(`group_inv (vg:C group)`,yinf))))
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!L. L IN ring_lines f
        ==> (!x. x IN group_carrier vg
                 ==> (ell:C->A) ((act:D^2^2->C->C)
                       (ring_matrix_inv f (gl2_line_matrix f L)) x) IN
                     ring_carrier k) /\
            (!x. x IN group_carrier vg
                 ==> ell (act (ring_matrix_inv f (gl2_line_matrix f L))
                              (group_inv vg x)) =
                     ring_neg k
                      (ell (act (ring_matrix_inv f (gl2_line_matrix f L))
                                x))) /\
            (!x y. x IN group_carrier vg /\ y IN group_carrier vg
                   ==> ell (act (ring_matrix_inv f (gl2_line_matrix f L))
                                (group_mul vg x y)) =
                       ring_add k
                        (ell (act (ring_matrix_inv f (gl2_line_matrix f L))
                                  x))
                        (ell (act (ring_matrix_inv f (gl2_line_matrix f L))
                                  y))) /\
            (!a x. a IN ring_carrier k /\ x IN group_carrier vg
                   ==> ell (act (ring_matrix_inv f (gl2_line_matrix f L))
                                ((sm:A->C->C) a x)) =
                       ring_mul k a
                        (ell (act (ring_matrix_inv f (gl2_line_matrix f L))
                                  x)))`
  (LABEL_TAC "phl") THENL
   [X_GEN_TAC `L:D^2->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL (args @ [`L:D^2->bool`]) GL2_BOREL_FORM_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[module_homomorphism; ring_module] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
             RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier vg
        ==> ring_sum k (ring_lines (f:D ring))
              (\L. (ell:C->A) ((act:D^2^2->C->C)
                     (ring_matrix_inv f (gl2_line_matrix f L)) y)) =
            ring_0 k`
  (LABEL_TAC "sg") THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL (args @ [`v:C`; `y:C`]) GL2_BOREL_SQUARE_SUM) THEN
    REWRITE_TAC[FST; SND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!L L'. L IN ring_lines f /\ L' IN ring_lines f
           ==> (ell:C->A) ((act:D^2^2->C->C)
                 (ring_matrix_inv f (gl2_line_matrix f L))
                 (act (gl2_line_matrix f L') v0)) =
               if L = L' then ring_1 k
               else ell (act (ring_mat2 (ring_0 f) (ring_neg f (ring_1 f))
                                        (ring_1 f) (ring_0 f)) v0)`
  (LABEL_TAC "bval") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL (args @ [`L:D^2->bool`; `L':D^2->bool`])
      GL2_BOREL_SQUARE_VALUES) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  let ybl = rand(concl(BETA_CONV(mk_comb(ybt,`L:D^2->bool`)))) in
  let yblhs =
    mk_comb(`ell:C->A`,mk_comb(mk_comb(`act:D^2^2->C->C`,
      `ring_matrix_inv (f:D ring) (gl2_line_matrix f (L':D^2->bool))`),ybl))
  and ybrhs =
    list_mk_comb(`ring_mul (k:A ring)`,
     [c0; list_mk_comb(`ring_add (k:A ring)`,
       [mk_cond(`L':D^2->bool = L`,`ring_1 (k:A ring)`,kap);
        mk_comb(`ring_neg (k:A ring)`,
          mk_cond(mk_eq(`L':D^2->bool`,inf),`ring_1 (k:A ring)`,kap))])]) in
  SUBGOAL_THEN
   (list_mk_forall([`L:D^2->bool`; `L':D^2->bool`],
      mk_imp(mk_conj(inlines `L:D^2->bool`,inlines `L':D^2->bool`),
             mk_eq(yblhs,ybrhs))))
  (LABEL_TAC "ybval") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`b:B ring`; `iota:B->A`; `k:A ring`; mt; lines; ix; pht; ybt; laset]
   MODULE_DUAL_FAMILY_LATTICE) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DELETE; DELETE_SUBSET; IN_DELETE] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `L:D^2->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL (args @ [`L:D^2->bool`]) GL2_BOREL_FORM_LINEAR) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `L:D^2->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_SMUL
        (ASSUME `module k (vg:C group,sm:A->C->C)`); GROUP_MUL];
      MAP_EVERY X_GEN_TAC [`L':D^2->bool`; `L:D^2->bool`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`L':D^2->bool`; `L:D^2->bool`] THEN
      STRIP_TAC THEN
      ASM_CASES_TAC `L':D^2->bool = L` THENL
       [ASM_SIMP_TAC[] THEN EXISTS_TAC `ring_1 b:B` THEN
        ASM_REWRITE_TAC[RING_1];
        ALL_TAC] THEN
      ASM_CASES_TAC (mk_eq(`L':D^2->bool`,inf)) THENL
       [ASM_SIMP_TAC[] THEN EXISTS_TAC `ring_neg b (ring_1 b):B` THEN
        ASM_SIMP_TAC[RING_NEG; RING_1];
        ASM_SIMP_TAC[] THEN EXISTS_TAC `ring_0 b:B` THEN
        ASM_REWRITE_TAC[RING_0]];
      ALL_TAC];
    ALL_TAC] THENL
   [(let hy =
      `\L:D^2->bool.
          (ell:C->A) ((act:D^2^2->C->C)
            (ring_matrix_inv f (gl2_line_matrix f L)) y)`
     and rsum h = list_mk_comb(`ring_sum:A ring->(D->bool)->(D->A)->A`,
                               [`k:A ring`; `ring_carrier (f:D ring)`; h]) in
     let hz = rand(concl(BETA_CONV(mk_comb(hy,linez)))) in
     X_GEN_TAC `y:C` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "van")) THEN
     MP_TAC(ISPECL (args @ [`y:C`]) GL2_BOREL_FORM_SEPARATES) THEN
     REWRITE_TAC[FST] THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `L:D^2->bool` THEN DISCH_TAC THEN
     ASM_CASES_TAC (mk_eq(`L:D^2->bool`,inf)) THENL
      [ALL_TAC; USE_THEN "van" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
     ASM_REWRITE_TAC[] THEN
     REMOVE_THEN "sg" (MP_TAC o SPEC `y:C`) THEN ASM_REWRITE_TAC[] THEN
     MP_TAC(ISPECL [`k:A ring`; `f:D ring`; hy] RING_SUM_RING_LINES_2) THEN
     REWRITE_TAC[] THEN ANTS_TAC THENL
      [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
     SUBGOAL_THEN (mk_eq(rsum (mk_abs(`z:D`,hz)),`ring_0 (k:A ring)`))
     SUBST1_TAC THENL
      [TRANS_TAC EQ_TRANS (rsum `\z:D. ring_0 (k:A ring)`) THEN
       CONJ_TAC THENL
        [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:D` THEN DISCH_TAC THEN
         REWRITE_TAC[] THEN USE_THEN "van" MATCH_MP_TAC THEN
         ASM_SIMP_TAC[RING_VECTOR_LINE_2_DISTINCT; RING_LINES_2_CASES] THEN
         ASM_SMT_TAC[];
         REWRITE_TAC[RING_SUM_0]];
       ASM_SIMP_TAC[RING_ADD_RZERO]]);
    DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      REWRITE_TAC[el 4 ths] THEN
      EXISTS_TAC
       (mk_comb(mk_comb(
          `IMAGE:((D^2->bool)->C)->((D^2->bool)->bool)->C->bool`,ybt),
          ix)) THEN
      REWRITE_TAC[el 0 ths; el 3 ths; el 5 ths])]);;

(* ------------------------------------------------------------------------- *)
(* The lattice of the y with all ph L (y) in iota(b), in both cases: it is a *)
(* submodule over b with a finite basis that is a basis of M.                *)
(* ------------------------------------------------------------------------- *)

let GL2_BOREL_LATTICE_BASIS = prove
 (`!(b:B ring) (iota:B->A) (k:A ring) (f:D ring) (M:C group#(A->C->C))
    act v0 chm ell v la.
        gl2_borel_pair k f M act v0 chm ell /\
        (?a. ring_unit f a /\ ~(chm a = ring_1 k)) /\
        v IN group_carrier(FST M) /\ ~(v = group_id(FST M)) /\
        (!a. ring_unit f a
             ==> act (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f)) v = v) /\
        ring_monomorphism (b,k) iota /\
        la = {y | y IN group_carrier(FST M) /\
                  !L. L IN ring_lines f
                      ==> ?z. z IN ring_carrier b /\
                              iota z =
                              ell (act (ring_matrix_inv f
                                         (gl2_line_matrix f L)) y)}
        ==> submodule b (restrict_scalars iota M) la /\
            ?bl. FINITE bl /\
                 module_basis b
                  (subgroup_generated (FST M) la,
                   SND(restrict_scalars iota M)) bl /\
                 module_basis k M bl`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_CASES_TAC
   `!u. ring_unit f u
        ==> ring_mul k ((chm:D->A) u) (chm u) = ring_1 k`
  THENL
   [MP_TAC(ISPECL
     [`b:B ring`; `iota:B->A`; `k:A ring`; `f:D ring`;
      `M:C group#(A->C->C)`; `act:D^2^2->C->C`; `v0:C`; `chm:D->A`;
      `ell:C->A`; `v:C`; `la:C->bool`] GL2_BOREL_SQUARE_BASIS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:D` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`b:B ring`; `iota:B->A`; `k:A ring`; `f:D ring`;
    `M:C group#(A->C->C)`; `act:D^2^2->C->C`; `v0:C`; `chm:D->A`;
    `ell:C->A`; `a0:D`; `la:C->bool`] GL2_BOREL_DUAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `IMAGE (\L. (act:D^2^2->C->C) (gl2_line_matrix f L) v0)
          (ring_lines (f:D ring))` THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE REDUCTION. For a prime q and M with a pair (v0, ell) as above, a      *)
(* nontrivial chm and a vector fixed by the matrices (a 0; 0 1): if the      *)
(* values of chm lie in iota(b) and reduce under pl to chq1 with chq1^2 = 1, *)
(* then the lattice of the y with all ph L (y) in iota(b) reduces, by        *)
(* y |-> (L |-> pl(ph L (y))), onto a submodule sa of the functions on the   *)
(* projective line with values in kf, equivariant for the action twisted by  *)
(* chq1(det s) (pl is onto with kernel generated by pu).                     *)
(* ========================================================================= *)

let GL2_PRINCIPAL_SPHERICAL_REDUCTION = prove
 (`!q (b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K) pu
    (M:C group#(A->C->C)) act v0 chm ell v chq1.
        prime q /\
        gl2_borel_pair k (integer_mod_ring q) M act v0 chm ell /\
        (?a. ring_unit (integer_mod_ring q) a /\ ~(chm a = ring_1 k)) /\
        v IN group_carrier(FST M) /\ ~(v = group_id(FST M)) /\
        (!a. ring_unit (integer_mod_ring q) a
             ==> act (ring_mat2 a (ring_0 (integer_mod_ring q))
                                  (ring_0 (integer_mod_ring q))
                                  (ring_1 (integer_mod_ring q))) v = v) /\
        ring_monomorphism (b,k) iota /\ field kf /\
        ring_epimorphism (b,kf) pl /\
        pu IN ring_carrier b /\ ~(pu = ring_0 b) /\
        (!d. d IN ring_carrier b
             ==> (pl d = ring_0 kf <=>
                  ?z. z IN ring_carrier b /\ d = ring_mul b pu z)) /\
        (!u. ring_unit (integer_mod_ring q) u
             ==> ?z. z IN ring_carrier b /\ iota z = chm u /\
                     pl z = chq1 u) /\
        (!u. ring_unit (integer_mod_ring q) u
             ==> ring_mul kf (chq1 u) (chq1 u) = ring_1 kf)
        ==> ?sa. group_submodule kf
                   (general_linear_group (integer_mod_ring q))
                   (product_module (cuspidal_projline q)
                      (\L:int^2->bool. ring_module kf))
                   (cuspidal_ind q kf) sa /\
                 group_lattice_reduction b iota k kf pl
                   (general_linear_group (integer_mod_ring q)) M act
                   (quotient_module
                     (subgroup_generated
                       (FST(product_module (cuspidal_projline q)
                              (\L:int^2->bool. ring_module kf))) sa,
                      SND(product_module (cuspidal_projline q)
                            (\L:int^2->bool. ring_module kf)))
                     {group_id(FST(product_module (cuspidal_projline q)
                                    (\L:int^2->bool. ring_module kf)))})
                   (\s y. SND(quotient_module
                               (subgroup_generated
                                 (FST(product_module (cuspidal_projline q)
                                        (\L:int^2->bool. ring_module kf)))
                                 sa,
                                SND(product_module (cuspidal_projline q)
                                      (\L:int^2->bool. ring_module kf)))
                               {group_id
                                 (FST(product_module (cuspidal_projline q)
                                       (\L:int^2->bool. ring_module kf)))})
                             (chq1 (ring_matrix_det (integer_mod_ring q) s))
                             (group_quotient_module_action
                               (subgroup_generated
                                 (FST(product_module (cuspidal_projline q)
                                        (\L:int^2->bool. ring_module kf)))
                                 sa,
                                SND(product_module (cuspidal_projline q)
                                      (\L:int^2->bool. ring_module kf)))
                               {group_id
                                 (FST(product_module (cuspidal_projline q)
                                       (\L:int^2->bool. ring_module kf)))}
                               (cuspidal_ind q kf) s y))`,
  let fq = `integer_mod_ring q`
  and gt = `general_linear_group (integer_mod_ring q):(int^2^2)group`
  and kp =
   `product_module (cuspidal_projline q)
      (\L:int^2->bool. ring_module (kf:K ring))`
  and pht =
   `\(L:int^2->bool) (y:C).
       (ell:C->A) ((act:int^2^2->C->C)
         (ring_matrix_inv (integer_mod_ring q)
           (gl2_line_matrix (integer_mod_ring q) L)) y)`
  and aft =
   `\(s:int^2^2) (L:int^2->bool).
       IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
               (ring_matrix_inv (integer_mod_ring q) s)) L`
  and chqt =
   `\s:int^2^2. (chq1:int->K) (ring_matrix_det (integer_mod_ring q) s)`
  and laset =
   `{y | y IN group_carrier(FST(M:C group#(A->C->C))) /\
         !L. L IN ring_lines (integer_mod_ring q)
             ==> ?z. z IN ring_carrier (b:B ring) /\
                     (iota:B->A) z =
                     ell ((act:int^2^2->C->C)
                           (ring_matrix_inv (integer_mod_ring q)
                             (gl2_line_matrix (integer_mod_ring q) L)) y)}` in
  let dh = REWRITE_RULE[group_homomorphism; UNIT_GROUP; SUBSET;
                        FORALL_IN_IMAGE; IN_ELIM_THM]
    (INST_TYPE [`:2`,`:N`] (ISPEC fq GROUP_HOMOMORPHISM_RING_MATRIX_DET))
  and lclo =
    el 0 (CONJUNCTS(INST_TYPE [`:2`,`:N`] (ISPEC fq GL2_LINES_ACTION)))
  and args = [`k:A ring`; fq; `M:C group#(A->C->C)`; `act:int^2^2->C->C`;
              `v0:C`; `chm:int->A`; `ell:C->A`]
  and nt = mk_pair(mk_comb(mk_comb(
     `subgroup_generated:((int^2->bool)->K)group->
        (((int^2->bool)->K)->bool)->((int^2->bool)->K)group`,
     mk_icomb(`FST:A#B->A`,kp)),`sa:((int^2->bool)->K)->bool`),
     mk_icomb(`SND:A#B->B`,kp)) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 11 then LABEL_TAC "ker" th
      else if i = 12 then LABEL_TAC "val" th
      else if i = 13 then LABEL_TAC "csq" th
      else ASSUME_TAC th) (zip (0--13) (CONJUNCTS th))) THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 6 then LABEL_TAC "chin" th
      else if i = 8 then LABEL_TAC "chmul" th
      else if i = 9 then ALL_TAC
      else if i = 12 then LABEL_TAC "beq" th
      else ASSUME_TAC th)
     (zip (0--12) (CONJUNCTS(GEN_REWRITE_RULE I [gl2_borel_pair] th)))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!u. ring_unit (integer_mod_ring q) u
        ==> (chq1:int->K) u IN ring_carrier kf`
  (LABEL_TAC "c1") THENL
   [X_GEN_TAC `u:int` THEN DISCH_TAC THEN
    USE_THEN "val" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `ring_unit (integer_mod_ring q) u`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u u'. ring_unit (integer_mod_ring q) u /\
           ring_unit (integer_mod_ring q) u'
           ==> (chq1:int->K) (ring_mul (integer_mod_ring q) u u') =
               ring_mul kf (chq1 u) (chq1 u')`
  (LABEL_TAC "c2") THENL
   [MAP_EVERY X_GEN_TAC [`u:int`; `u':int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_unit (integer_mod_ring q) (ring_mul (integer_mod_ring q) u u')`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
    USE_THEN "val" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME
       `ring_unit (integer_mod_ring q)
                  (ring_mul (integer_mod_ring q) u u')`)) THEN
      MP_TAC(MATCH_MP th (ASSUME `ring_unit (integer_mod_ring q) u'`)) THEN
      MP_TAC(MATCH_MP th (ASSUME `ring_unit (integer_mod_ring q) u`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `z':B` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `z'':B` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
    SUBGOAL_THEN `z'':B = ring_mul b z z'` SUBST1_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism (b:B ring,k:A ring) iota`)];
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism (b:B ring,kf:K ring) pl`)]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_comb(`group_homomorphism:((int^2^2)group#K group)->
                   (int^2^2->K)->bool`,
      [mk_pair(gt,`unit_group (kf:K ring)`); chqt]))
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_unit (integer_mod_ring q)
          (ring_matrix_det (integer_mod_ring q) (s:int^2^2))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[dh]; ALL_TAC] THEN
      REWRITE_TAC[ring_unit] THEN ASM_SIMP_TAC[] THEN
      EXISTS_TAC
       `(chq1:int->K) (ring_matrix_det (integer_mod_ring q) (s:int^2^2))` THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`s:int^2^2`; `s':int^2^2`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[dh]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   ([`b:B ring`; `iota:B->A`] @ args @ [`v:C`; laset])
   GL2_BOREL_LATTICE_BASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`; gt;
    `M:C group#(A->C->C)`; `act:int^2^2->C->C`; `cuspidal_projline q`;
    pht; `cuspidal_ind q (kf:K ring)`; aft; chqt; `pu:B`; laset]
   GROUP_FUNCTION_LATTICE_REDUCTION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_MODULE_CUSPIDAL_IND; cuspidal_ind] THEN
    REWRITE_TAC[CUSPIDAL_PROJLINE_RING_LINES] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC fq HAS_SIZE_RING_LINES_2) THEN ASM_SIMP_TAC[HAS_SIZE];
      X_GEN_TAC `L:int^2->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL (args @ [`L:int^2->bool`]) GL2_BOREL_FORM_LINEAR) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `y:C` THEN STRIP_TAC THEN
      MP_TAC(ISPECL (args @ [`y:C`]) GL2_BOREL_FORM_SEPARATES) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`s:int^2^2`; `L:int^2->bool`] THEN STRIP_TAC THEN
      MATCH_MP_TAC lclo THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
      ASM_SIMP_TAC[GROUP_INV];
      MAP_EVERY X_GEN_TAC [`s:int^2^2`; `L:int^2->bool`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; fq; `M:C group#(A->C->C)`; `act:int^2^2->C->C`;
        `ell:C->A`; `chm:int->A`; `s:int^2^2`; `L:int^2->bool`]
       GL2_BOREL_FORM_COCYCLE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `d:int`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "adet") (LABEL_TAC "coc")))))) THEN
      SUBGOAL_THEN
       `ring_unit (integer_mod_ring q) (ring_div (integer_mod_ring q) a d)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_DIV]; ALL_TAC] THEN
      USE_THEN "val" (fun th -> MP_TAC(MATCH_MP th (ASSUME
       `ring_unit (integer_mod_ring q)
                  (ring_div (integer_mod_ring q) a d)`))) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "adet" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(ISPECL [fq; `kf:K ring`; `chq1:int->K`]
        FIELD_CHARACTER_SQUARE_DIV) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sa:((int^2->bool)->K)->bool`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `sa:((int^2->bool)->K)->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`; gt;
    `M:C group#(A->C->C)`; `act:int^2^2->C->C`; nt;
    `cuspidal_ind q (kf:K ring)`; chqt]
   GROUP_LATTICE_REDUCTION_QUOTIENT_ZERO) THEN
  REWRITE_TAC[FST; SND; CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_SUBMODULE_IMP_GROUP_MODULE THEN
  ASM_REWRITE_TAC[GROUP_MODULE_CUSPIDAL_IND]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := gl2_torus_principal_saved_interface;;
type_invention_error := gl2_torus_principal_saved_invention;;
