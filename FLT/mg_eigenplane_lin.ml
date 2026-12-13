(* ========================================================================= *)
(* Common eigenspaces under an extension of the field of scalars, and the    *)
(* common eigenspaces of a complexified lattice.                             *)
(*                                                                           *)
(* The two main statements (3 and 4 below), with the general statements they *)
(* come from. Everything in this file is general linear algebra.             *)
(*                                                                           *)
(* 1. Tools: a linear functional of a sum of multiples; finitely many        *)
(*    vectors lie in the span of a finite independent set, with their        *)
(*    coordinates.                                                           *)
(* 2. SEMILINEAR MAPS WITH A MATCHED BASIS. kf and lf are fields, h a        *)
(*    homomorphism from kf to lf, (G,e) a module over kf with a finite basis *)
(*    b, (H,f) a module over lf, and u an additive map from G to H with      *)
(*    u(a x) = h(a) u(x) that carries b bijectively onto a basis of H (so H  *)
(*    is "lf (x) G": the base change of G is the instance of section 3).     *)
(*    Then: elements of lf that are independent over kf stay independent     *)
(*    over u(G) (MODULE_SEMILINEAR_MATCHED_INDEPENDENT_SUM); u carries       *)
(*    independent sets to independent sets                                   *)
(*    (MODULE_SEMILINEAR_MATCHED_INDEPENDENT); and for families T i of       *)
(*    endomorphisms of G and S i of H with S i o u = u o T i and scalars c   *)
(*    i of kf, the common eigenspace of the S i with the eigenvalues h(c i)  *)
(*    is the span of the image of the common eigenspace of the T i           *)
(*    (MODULE_COMMON_EIGENSPACE_SEMILINEAR_SPAN), and u carries a basis of   *)
(*    the one to a basis of the other                                        *)
(*    (MODULE_COMMON_EIGENSPACE_SEMILINEAR_BASIS).                           *)
(* 3. The first main statement: the dimension of a common eigenspace does    *)
(*    not change under base change to an extension field                     *)
(*    (MODULE_COMMON_EIGENSPACE_BASE_CHANGE_DIMENSION).                      *)
(* 4. The second main statement: a lattice L with a finite basis over the    *)
(*    integers and a homomorphism inc from L to a complex vector space G     *)
(*    that carries the                                                       *)
(*    basis to a real basis of G. Then C (x) L is G x G-bar                  *)
(*    (COMPLEX_REAL_BASIS_SPLIT, COMPLEX_LATTICE_STRUCTURE: a linear map pm  *)
(*    and a conjugate-linear map qm, the pair bijective), and the common     *)
(*    eigenspace of the complexified lattice has the dimension of the common *)
(*    eigenspace plus that of the common eigenspace at the conjugate         *)
(*    eigenvalues (COMPLEX_SPLIT_COMMON_EIGENSPACE_DIMENSION,                *)
(*    COMPLEX_LATTICE_COMMON_EIGENSPACE_DIMENSION).                          *)
(*                                                                           *)
(* The proofs of 2 are by coordinates in the matched basis (dual coordinate  *)
(* functionals, MODULE_BASIS_DUAL_COORDINATES) and not by flatness: the span *)
(* form is stronger than the equality of dimensions and is what the          *)
(* eigenplane of a newform needs.                                            *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs lines   *)
(* (the calls before the last needs line fix the order below num); the       *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 33 of the 35 theorems of this file are kept.  *)

type_invention_error := false;;
needs "FLT/moduleendeigen.ml";;
type_invention_error := false;;
needs "FLT/dvrstackedbasis.ml";;
type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;
type_invention_error := false;;
needs "Library/vectorspaces.ml";;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "Library/tensor.ml";;

let mg_eigenplane_lin_saved_interface = !the_interface;;
let mg_eigenplane_lin_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* 1. Tools.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MODULE_FUNCTIONAL_GROUP_SUM_SMUL = prove
 (`!r G (e:A->B->B) ph (k:K->bool) a z.
        module r (G,e) /\ module_homomorphism r ((G,e),ring_module r) ph /\
        FINITE k /\
        (!i. i IN k ==> a i IN ring_carrier r /\ z i IN group_carrier G)
        ==> ph(group_sum G k (\i. e (a i) (z i))) =
            ring_sum r k (\i. ring_mul r (a i) (ph (z i)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "md hom fin az" THEN
  USE_THEN "hom" (STRIP_ASSUME_TAC o
    REWRITE_RULE[module_homomorphism; ring_module]) THEN
  SUBGOAL_THEN `abelian_group (G:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k ==> (e:A->B->B) (a i) (z (i:K)) IN group_carrier G`
  ASSUME_TAC THENL
   [USE_THEN "md" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {i | i IN k /\ ~((e:A->B->B) (a i) (z (i:K)) = group_id G)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `k:K->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:B group`; `ring_additive_group (r:A ring)`; `ph:B->A`; `k:K->bool`;
    `\i:K. (e:A->B->B) (a i) (z i)`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]);;

let FIELD_MODULE_FINITE_SUBSET_INDEPENDENT_SPAN = prove
 (`!r G (e:A->B->B) t.
        field r /\ module r (G,e) /\ FINITE t /\ t SUBSET group_carrier G
        ==> ?b. FINITE b /\ module_independent r (G,e) b /\
                t SUBSET module_span r (G,e) b`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `field (r:A ring)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `module r (G:B group,e:A->B->B)` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`t:B->bool`,`t:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `{}:B->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; MODULE_INDEPENDENT_EMPTY; EMPTY_SUBSET];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:B`; `t:B->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `(v:B) IN module_span r (G,e:A->B->B) b` THENL
   [EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `(v:B) INSERT b` THEN ASM_REWRITE_TAC[FINITE_INSERT] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_INDEPENDENT_INSERT THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`k:A`; `m:B`] THEN STRIP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~((v:B) IN module_span r (G,e:A->B->B) b)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`]
      SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[submodule; subgroup_of; SUBSET] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(m:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) k v IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
    SUBGOAL_THEN `(v:B) = (e:A->B->B) (ring_inv r k) (group_inv G m)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `group_inv G (m:B) = e (k:A) (v:B)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_RINV_EQ]; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th); RING_INV;
                     FIELD_MUL_LINV; MATCH_MP MODULE_1_SMUL th]);
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV]];
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `(v:B) INSERT b`]
      MODULE_SPAN_SUPERSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INSERT_SUBSET] THEN
      ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET];
      SET_TAC[]];
    TRANS_TAC SUBSET_TRANS `module_span r (G,e:A->B->B) b` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[]]);;

let FIELD_MODULE_FINITE_FAMILY_COORDINATES = prove
 (`!r G (e:A->B->B) (s:K->bool) vf.
        field r /\ module r (G,e) /\ FINITE s /\
        (!x. x IN s ==> vf x IN group_carrier G)
        ==> ?b c. FINITE b /\ module_independent r (G,e) b /\
                  (!x v. x IN s /\ v IN b ==> c x v IN ring_carrier r) /\
                  (!x. x IN s
                       ==> vf x = group_sum G b (\v. e (c x v) v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `IMAGE (vf:K->B) s`]
   FIELD_MODULE_FINITE_SUBSET_INDEPENDENT_SPAN) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x:K. ?cx. x IN s
               ==> (!v. v IN b ==> cx v IN ring_carrier r) /\
                   (vf:K->B) x = group_sum G b (\v. (e:A->B->B) (cx v) v)`
  MP_TAC THENL
   [X_GEN_TAC `x:K` THEN ASM_CASES_TAC `(x:K) IN s` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_SPAN_FINITE_COMBINATION THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET];
    REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `c:K->B->A` THEN MESON_TAC[]]);;

let FIELD_HOMOMORPHISM_EQ_0 = prove
 (`!kf lf (h:A->C) a.
        field kf /\ field lf /\ ring_homomorphism(kf,lf) h /\
        a IN ring_carrier kf
        ==> (h a = ring_0 lf <=> a = ring_0 kf)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`kf:A ring`; `lf:C ring`; `h:A->C`]
    FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL; RING_1];
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]]);;

(* A linear functional that is a coordinate at x0 on the vectors z i picks  *)
(* the coefficient a x0 out of the sum of the multiples a i of the z i.     *)

let MODULE_FUNCTIONAL_GROUP_SUM_SMUL_DELTA = prove
 (`!r G (e:A->B->B) ph (k:K->bool) a z x0.
        module r (G,e) /\ module_homomorphism r ((G,e),ring_module r) ph /\
        FINITE k /\ x0 IN k /\
        (!i. i IN k ==> a i IN ring_carrier r /\ z i IN group_carrier G) /\
        (!i. i IN k ==> ph (z i) = if i = x0 then ring_1 r else ring_0 r)
        ==> ph(group_sum G k (\i. e (a i) (z i))) = a x0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `ph:B->A`; `k:K->bool`;
    `a:K->A`; `z:K->B`] MODULE_FUNCTIONAL_GROUP_SUM_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r k (\i:K. if i = x0 then (a:K->A) x0 else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

(* ------------------------------------------------------------------------- *)
(* 2. Semilinear maps with a matched basis. The hypotheses of this section   *)
(* are always the same ten, on kf, lf, h, (G,e), (H,f), u and b; the tactic  *)
(* MATCHED_SETUP_TAC introduces them with their first consequences.          *)
(* ------------------------------------------------------------------------- *)

let MATCHED_SETUP_TAC : tactic =
  INTRO_TAC "fk fl hom mg mh su fin bas bash inj" THEN
  SUBGOAL_THEN `!y. y IN b ==> (y:B) IN group_carrier G`
  (LABEL_TAC "bin") THENL
   [ASM_MESON_TAC[MODULE_BASIS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier kf ==> (h:A->C) a IN ring_carrier lf`
  (LABEL_TAC "hin") THENL
   [USE_THEN "hom" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (G,H) (u:B->D) /\
    (!a x. a IN ring_carrier kf /\ x IN group_carrier G
           ==> u ((e:A->B->B) a x) = (f:C->D->D) ((h:A->C) a) (u x))`
  (CONJUNCTS_THEN2 (LABEL_TAC "ugh") (LABEL_TAC "usl")) THENL
   [USE_THEN "su" (MP_TAC o REWRITE_RULE[module_homomorphism]) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN group_carrier G ==> (u:B->D) y IN group_carrier H`
  (LABEL_TAC "uin") THENL
   [USE_THEN "ugh" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module kf (H:D group,\a. (f:C->D->D) ((h:A->C) a))`
  (LABEL_TAC "mhk") THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `lf:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* Dual coordinates on both sides: crd x on G and crh x on H, for x in b,   *)
(* with crh x (u w) = h (crd x w).                                           *)

let MODULE_SEMILINEAR_MATCHED_COORDINATES = prove
 (`!(kf:A ring) (lf:C ring) (h:A->C) (G:B group) (e:A->B->B)
    (H:D group) (f:C->D->D) (u:B->D) b.
        field kf /\ field lf /\ ring_homomorphism(kf,lf) h /\
        module kf (G,e) /\ module lf (H,f) /\
        module_homomorphism kf ((G,e),(H,\a. f (h a))) u /\
        FINITE b /\ module_basis kf (G,e) b /\
        module_basis lf (H,f) (IMAGE u b) /\
        (!x y. x IN b /\ y IN b /\ u x = u y ==> x = y)
        ==> ?crd crh.
              (!x. x IN b
                   ==> module_homomorphism kf ((G,e),ring_module kf)
                                           (crd x)) /\
              (!x. x IN b
                   ==> module_homomorphism lf ((H,f),ring_module lf)
                                           (crh x)) /\
              (!w. w IN group_carrier G /\
                   (!x. x IN b ==> crd x w = ring_0 kf)
                   ==> w = group_id G) /\
              (!x w. x IN b /\ w IN group_carrier G
                     ==> crh x (u w) = h (crd x w))`,
  REPEAT GEN_TAC THEN MATCHED_SETUP_TAC THEN
  MP_TAC(ISPECL [`kf:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_BASIS_DUAL_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `crd:B->B->A` (CONJUNCTS_THEN2 (LABEL_TAC "c1")
   (CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "c3")))) THEN
  MP_TAC(ISPECL [`lf:C ring`; `H:D group`; `f:C->D->D`; `IMAGE (u:B->D) b`]
    MODULE_BASIS_DUAL_COORDINATES) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `crh0:D->D->C` (CONJUNCTS_THEN2 (LABEL_TAC "d1")
   (CONJUNCTS_THEN2 (LABEL_TAC "d2") (K ALL_TAC)))) THEN
  EXISTS_TAC `crd:B->B->A` THEN EXISTS_TAC `\x:B. (crh0:D->D->C) (u x)` THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "c3" (K ALL_TAC) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `w:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!y. y IN b
         ==> (crd:B->B->A) x y = if y = x then ring_1 kf else ring_0 kf) /\
    (!y. y IN b
         ==> (crh0:D->D->C) (u x) ((u:B->D) y) =
             if y = x then ring_1 lf else ring_0 lf)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THENL
     [REMOVE_THEN "c2" (MP_TAC o SPECL [`x:B`; `y:B`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN
      REFL_TAC;
      REMOVE_THEN "d2" (MP_TAC o SPECL [`(u:B->D) x`; `(u:B->D) y`]) THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE] THEN DISCH_THEN SUBST1_TAC THEN
      AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REMOVE_THEN "inj" (MP_TAC o SPECL [`x:B`; `y:B`]) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`; `w:B`]
    MODULE_BASIS_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `(u:B->D) (group_sum G b (\y. (e:A->B->B) (c y) y)) =
    group_sum H b (\y. (f:C->D->D) ((h:A->C) (c y)) (u y))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`kf:A ring`; `G:B group`; `e:A->B->B`; `H:D group`;
      `\a. (f:C->D->D) ((h:A->C) a)`; `u:B->D`; `b:B->bool`; `c:B->A`]
     MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(crd:B->B->A) x (group_sum G b (\y. (e:A->B->B) (c y) y)) = c x /\
    (crh0:D->D->C) ((u:B->D) x)
      (group_sum H b (\y. (f:C->D->D) ((h:A->C) (c y)) (u y))) = h (c x)`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`kf:A ring`; `G:B group`; `e:A->B->B`; `(crd:B->B->A) x`; `b:B->bool`;
      `c:B->A`; `\y:B. y`; `x:B`] MODULE_FUNCTIONAL_GROUP_SUM_SMUL_DELTA) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`lf:C ring`; `H:D group`; `f:C->D->D`; `(crh0:D->D->C) ((u:B->D) x)`;
      `b:B->bool`; `\y:B. (h:A->C) (c y)`; `u:B->D`; `x:B`]
     MODULE_FUNCTIONAL_GROUP_SUM_SMUL_DELTA) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE]]);;

(* The setup with the dual coordinates: c1, c2 the two families of          *)
(* functionals, c3 (a nonzero vector of G has a nonzero coordinate; in this  *)
(* form it is harmless as a conditional rewrite), c4 their relation.         *)

let MATCHED_COORD_TAC : tactic =
  let contra = MESON[]
   `(!w:B. w IN s /\ (!x:B. x IN b ==> (c:B->B->A) x w = z) ==> w = i)
    ==> (!w. w IN s /\ ~(w = i) ==> ?x. x IN b /\ ~(c x w = z))` in
  DISCH_THEN(fun th -> MP_TAC th THEN
    MP_TAC(MATCH_MP MODULE_SEMILINEAR_MATCHED_COORDINATES th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `crd:B->B->A` (X_CHOOSE_THEN `crh:B->D->C`
   (CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "c2")
     (CONJUNCTS_THEN2 (LABEL_TAC "c3" o MATCH_MP contra)
       (LABEL_TAC "c4")))))) THEN
  MATCHED_SETUP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN b
        ==> (!w. w IN group_carrier G
                 ==> (crd:B->B->A) x w IN ring_carrier kf) /\
            (!y. y IN group_carrier H
                 ==> (crh:B->D->C) x y IN ring_carrier lf) /\
            crh x (group_id H) = ring_0 lf /\
            (!a y. a IN ring_carrier lf /\ y IN group_carrier H
                   ==> crh x ((f:C->D->D) a y) = ring_mul lf a (crh x y))`
  (LABEL_TAC "c5") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "c2" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:B) IN b`))) THEN
    USE_THEN "c1" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:B) IN b`))) THEN
    REWRITE_TAC[module_homomorphism; ring_module; group_homomorphism;
                RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC];;

let MODULE_SEMILINEAR_MATCHED_INJECTIVE = prove
 (`!(kf:A ring) (lf:C ring) (h:A->C) (G:B group) (e:A->B->B)
    (H:D group) (f:C->D->D) (u:B->D) b.
        field kf /\ field lf /\ ring_homomorphism(kf,lf) h /\
        module kf (G,e) /\ module lf (H,f) /\
        module_homomorphism kf ((G,e),(H,\a. f (h a))) u /\
        FINITE b /\ module_basis kf (G,e) b /\
        module_basis lf (H,f) (IMAGE u b) /\
        (!x y. x IN b /\ y IN b /\ u x = u y ==> x = y)
        ==> group_monomorphism (G,H) u`,
  REPEAT GEN_TAC THEN MATCHED_COORD_TAC THEN
  ASM_REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN
  X_GEN_TAC `w:B` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  REMOVE_THEN "c3" (MP_TAC o SPEC `w:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  USE_THEN "c5" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:B) IN b`))) THEN
  USE_THEN "c4" (MP_TAC o SPECL [`x:B`; `w:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN
  MP_TAC(ISPECL [`kf:A ring`; `lf:C ring`; `h:A->C`; `(crd:B->B->A) x w`]
    FIELD_HOMOMORPHISM_EQ_0) THEN
  ASM_SIMP_TAC[]);;

(* Elements of lf that are independent over kf are independent over u(G).  *)

let MODULE_SEMILINEAR_MATCHED_INDEPENDENT_SUM = prove
 (`!(kf:A ring) (lf:C ring) (h:A->C) (G:B group) (e:A->B->B)
    (H:D group) (f:C->D->D) (u:B->D) b.
        field kf /\ field lf /\ ring_homomorphism(kf,lf) h /\
        module kf (G,e) /\ module lf (H,f) /\
        module_homomorphism kf ((G,e),(H,\a. f (h a))) u /\
        FINITE b /\ module_basis kf (G,e) b /\
        module_basis lf (H,f) (IMAGE u b) /\
        (!x y. x IN b /\ y IN b /\ u x = u y ==> x = y)
        ==> !lam w. FINITE lam /\
                    module_independent kf (algebra_module (kf,lf) h) lam /\
                    (!t. t IN lam ==> w t IN group_carrier G) /\
                    group_sum H lam (\t. f t (u (w t))) = group_id H
                    ==> !t. t IN lam ==> w t = group_id G`,
  REPEAT GEN_TAC THEN MATCHED_COORD_TAC THEN
  MAP_EVERY X_GEN_TAC [`lam:C->bool`; `w:C->B`] THEN
  INTRO_TAC "flam ind win sum" THEN
  X_GEN_TAC `t0:C` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  REMOVE_THEN "c3" (MP_TAC o SPEC `(w:C->B) t0`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  USE_THEN "c5" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:B) IN b`))) THEN
  USE_THEN "ind" (MP_TAC o
    REWRITE_RULE[algebra_module; module_independent;
                 RING_ADDITIVE_GROUP]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lsub") (LABEL_TAC "lind")) THEN
  SUBGOAL_THEN `!t. t IN lam ==> (t:C) IN ring_carrier lf`
  (LABEL_TAC "lin") THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum lf lam
      (\t. ring_mul lf ((h:A->C) ((crd:B->B->A) x ((w:C->B) t))) t) =
    ring_0 lf`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`lf:C ring`; `H:D group`; `f:C->D->D`; `(crh:B->D->C) x`;
      `lam:C->bool`; `\t:C. t`; `\t:C. (u:B->D) (w t)`]
     MODULE_FUNCTIONAL_GROUP_SUM_SMUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:C` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "lind" (MP_TAC o SPECL
   [`lam:C->bool`; `\t:C. (crd:B->B->A) x ((w:C->B) t)`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET_REFL] THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t0:C`) THEN ASM_REWRITE_TAC[]);;

(* A combination of the u x (x in a finite set d) with coefficients cf x in *)
(* lf is a combination, with coefficients t in a finite set lam of elements  *)
(* of lf that are independent over kf, of images under u.                    *)

let MODULE_SEMILINEAR_MATCHED_REPRESENTATION = prove
 (`!(kf:A ring) (lf:C ring) (h:A->C) (G:B group) (e:A->B->B)
    (H:D group) (f:C->D->D) (u:B->D) b.
        field kf /\ field lf /\ ring_homomorphism(kf,lf) h /\
        module kf (G,e) /\ module lf (H,f) /\
        module_homomorphism kf ((G,e),(H,\a. f (h a))) u /\
        FINITE b /\ module_basis kf (G,e) b /\
        module_basis lf (H,f) (IMAGE u b) /\
        (!x y. x IN b /\ y IN b /\ u x = u y ==> x = y)
        ==> !d cf. FINITE d /\ d SUBSET group_carrier G /\
                   (!x. x IN d ==> cf x IN ring_carrier lf)
                   ==> ?lam xc.
                         FINITE lam /\
                         module_independent kf
                           (algebra_module (kf,lf) h) lam /\
                         (!x t. x IN d /\ t IN lam
                                ==> xc x t IN ring_carrier kf) /\
                         (!x. x IN d
                              ==> cf x =
                                  ring_sum lf lam
                                   (\t. ring_mul lf (h (xc x t)) t)) /\
                         group_sum H d (\x. f (cf x) (u x)) =
                         group_sum H lam
                          (\t. f t (u (group_sum G d
                                        (\x. e (xc x t) x))))`,
  REPEAT GEN_TAC THEN MATCHED_SETUP_TAC THEN
  MAP_EVERY X_GEN_TAC [`d:B->bool`; `cf:B->C`] THEN
  INTRO_TAC "fd dsub cfin" THEN
  SUBGOAL_THEN `!x. x IN d ==> (x:B) IN group_carrier G`
  (LABEL_TAC "din") THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:A ring`; `ring_additive_group (lf:C ring)`;
    `\a x. ring_mul lf ((h:A->C) a) x`; `d:B->bool`; `cf:B->C`]
   FIELD_MODULE_FINITE_FAMILY_COORDINATES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    USE_THEN "hom" (MP_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
    REWRITE_TAC[algebra_module];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:C->bool` (X_CHOOSE_THEN `xc:B->C->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "flam") (CONJUNCTS_THEN2 (LABEL_TAC "ind")
     (CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "cfeq")))))) THEN
  EXISTS_TAC `lam:C->bool` THEN EXISTS_TAC `xc:B->C->A` THEN
  SUBGOAL_THEN `!t. t IN lam ==> (t:C) IN ring_carrier lf`
  (LABEL_TAC "lin") THENL
   [USE_THEN "ind" (MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[algebra_module] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "cfeq" (fun th ->
      SUBST1_TAC(MATCH_MP th (ASSUME `(x:B) IN d`))) THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum H lam
     (\t. (f:C->D->D) t
           (group_sum H d
             (\x. f ((h:A->C) ((xc:B->C->A) x t)) ((u:B->D) x))))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`lf:C ring`; `H:D group`; `f:C->D->D`; `lam:C->bool`; `d:B->bool`;
      `\t:C. t`; `\(t:C) (x:B). (h:A->C) ((xc:B->C->A) x t)`; `u:B->D`]
     MODULE_GROUP_SUM_SMUL_EXPAND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "cfeq" (fun th ->
      SUBST1_TAC(MATCH_MP th (ASSUME `(x:B) IN d`))) THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:C` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `t:C` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`kf:A ring`; `G:B group`; `e:A->B->B`; `H:D group`;
      `\a. (f:C->D->D) ((h:A->C) a)`; `u:B->D`; `d:B->bool`;
      `\x:B. (xc:B->C->A) x t`] MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* u carries independent sets to independent sets.                          *)

let MODULE_SEMILINEAR_MATCHED_INDEPENDENT = prove
 (`!(kf:A ring) (lf:C ring) (h:A->C) (G:B group) (e:A->B->B)
    (H:D group) (f:C->D->D) (u:B->D) b.
        field kf /\ field lf /\ ring_homomorphism(kf,lf) h /\
        module kf (G,e) /\ module lf (H,f) /\
        module_homomorphism kf ((G,e),(H,\a. f (h a))) u /\
        FINITE b /\ module_basis kf (G,e) b /\
        module_basis lf (H,f) (IMAGE u b) /\
        (!x y. x IN b /\ y IN b /\ u x = u y ==> x = y)
        ==> !d. module_independent kf (G,e) d
                ==> module_independent lf (H,f) (IMAGE u d)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC th THEN
    LABEL_TAC "mono" (MATCH_MP MODULE_SEMILINEAR_MATCHED_INJECTIVE th) THEN
    LABEL_TAC "key"
     (MATCH_MP MODULE_SEMILINEAR_MATCHED_INDEPENDENT_SUM th) THEN
    LABEL_TAC "rep"
     (MATCH_MP MODULE_SEMILINEAR_MATCHED_REPRESENTATION th)) THEN
  MATCHED_SETUP_TAC THEN X_GEN_TAC `d:B->bool` THEN INTRO_TAC "dind" THEN
  SUBGOAL_THEN `FINITE (d:B->bool)` (LABEL_TAC "fd") THENL
   [MP_TAC(ISPECL [`kf:A ring`; `G:B group`; `e:A->B->B`; `d:B->bool`]
      MODULE_INDEPENDENT_CARD_LE_DIMENSION) THEN
    ASM_SIMP_TAC[FINITELY_GENERATED_MODULE_FINITE_BASIS] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN d ==> (x:B) IN group_carrier G`
  (LABEL_TAC "din") THENL
   [USE_THEN "dind" (MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_INDEPENDENT_IMAGE_INJECTIVE THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "mono" (MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_monomorphism]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `cf:B->C` THEN INTRO_TAC "cfin csum" THEN
  REMOVE_THEN "rep" (MP_TAC o SPECL [`d:B->bool`; `cf:B->C`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:C->bool` (X_CHOOSE_THEN `xc:B->C->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "flam") (CONJUNCTS_THEN2 (LABEL_TAC "ind")
     (CONJUNCTS_THEN2 (LABEL_TAC "xin") (CONJUNCTS_THEN2
       (LABEL_TAC "cfeq") (LABEL_TAC "seq"))))))) THEN
  SUBGOAL_THEN `!t. t IN lam ==> (t:C) IN ring_carrier lf`
  (LABEL_TAC "lin") THENL
   [USE_THEN "ind" (MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET o
      REWRITE_RULE[algebra_module]) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET];
    ALL_TAC] THEN
  REMOVE_THEN "key" (MP_TAC o SPECL
   [`lam:C->bool`;
    `\t:C. group_sum G d (\x:B. (e:A->B->B) ((xc:B->C->A) x t) x)`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GROUP_SUM] THEN REMOVE_THEN "seq" (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "wz")] THEN
  SUBGOAL_THEN
   `!x t. x IN d /\ t IN lam ==> (xc:B->C->A) x t = ring_0 kf`
  (LABEL_TAC "xz") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "dind" (MP_TAC o SPECL
     [`d:B->bool`; `\x:B. (xc:B->C->A) x t`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [module_independent]) THEN
    REWRITE_TAC[SUBSET_REFL] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  USE_THEN "cfeq" (fun th ->
    SUBST1_TAC(MATCH_MP th (ASSUME `(x:B) IN d`))) THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `t:C` THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "hom" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 th; RING_MUL_LZERO]));;

(* Two more tools: a linear map of a sum of multiples of a family, and the  *)
(* common eigenspace as a submodule.                                         *)

let MODULE_HOMOMORPHISM_GROUP_SUM_SMUL_FAMILY_GEN = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) ph (k:K->bool) a z.
        module r (G,e) /\ module r (G',e') /\
        module_homomorphism r ((G,e),(G',e')) ph /\
        FINITE k /\
        (!i. i IN k ==> a i IN ring_carrier r /\ z i IN group_carrier G)
        ==> ph(group_sum G k (\i. e (a i) (z i))) =
            group_sum G' k (\i. e' (a i) (ph (z i)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "md md' hom fin az" THEN
  USE_THEN "hom" (STRIP_ASSUME_TAC o REWRITE_RULE[module_homomorphism]) THEN
  SUBGOAL_THEN `abelian_group (G:B group) /\ abelian_group (G':C group)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k ==> (e:A->B->B) (a i) (z (i:K)) IN group_carrier G`
  ASSUME_TAC THENL
   [USE_THEN "md" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {i | i IN k /\ ~((e:A->B->B) (a i) (z (i:K)) = group_id G)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `k:K->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:B group`; `G':C group`; `ph:B->C`; `k:K->bool`;
    `\i:K. (e:A->B->B) (a i) (z i)`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]);;

let SUBMODULE_COMMON_EIGENSPACE = prove
 (`!r G (e:A->B->B) (idx:K->bool) op c.
        module r (G,e) /\
        (!i. i IN idx
             ==> module_homomorphism r ((G,e),(G,e)) (op i) /\
                 c i IN ring_carrier r)
        ==> submodule r (G,e)
             {x | x IN group_carrier G /\
                  !i. i IN idx ==> op i x = e (c i) x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i:K. i IN idx
          ==> submodule r (G,e)
               {x | x IN group_carrier G /\
                    (op:K->B->B) i x = (e:A->B->B) (c i) x}`
  MP_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`;
      `(op:K->B->B) i`; `(e:A->B->B) (c (i:K))`] SUBMODULE_EQUALIZER) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; FST];
    ALL_TAC] THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `G:B group` GROUP_ID) THEN
  MP_TAC(ISPEC `G:B group` GROUP_INV) THEN
  MP_TAC(ISPEC `G:B group` GROUP_MUL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_SMUL) THEN
  POP_ASSUM MP_TAC THEN SMT_TAC[]);;

(* The common eigenspace upstairs is the span of the image of the common    *)
(* eigenspace downstairs.                                                    *)

let MODULE_COMMON_EIGENSPACE_SEMILINEAR_SPAN = prove
 (`!(kf:A ring) (lf:C ring) (h:A->C) (G:B group) (e:A->B->B)
    (H:D group) (f:C->D->D) (u:B->D) b.
        field kf /\ field lf /\ ring_homomorphism(kf,lf) h /\
        module kf (G,e) /\ module lf (H,f) /\
        module_homomorphism kf ((G,e),(H,\a. f (h a))) u /\
        FINITE b /\ module_basis kf (G,e) b /\
        module_basis lf (H,f) (IMAGE u b) /\
        (!x y. x IN b /\ y IN b /\ u x = u y ==> x = y)
        ==> !(idx:K->bool) opk opl c.
              (!i. i IN idx
                   ==> module_homomorphism kf ((G,e),(G,e)) (opk i) /\
                       module_homomorphism lf ((H,f),(H,f)) (opl i) /\
                       c i IN ring_carrier kf /\
                       (!x. x IN group_carrier G
                            ==> opl i (u x) = u (opk i x)))
              ==> {y | y IN group_carrier H /\
                       !i. i IN idx ==> opl i y = f (h (c i)) y} =
                  module_span lf (H,f)
                   (IMAGE u {w | w IN group_carrier G /\
                                 !i. i IN idx ==> opk i w = e (c i) w})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC th THEN
    LABEL_TAC "key"
     (MATCH_MP MODULE_SEMILINEAR_MATCHED_INDEPENDENT_SUM th) THEN
    LABEL_TAC "rep"
     (MATCH_MP MODULE_SEMILINEAR_MATCHED_REPRESENTATION th)) THEN
  MATCHED_SETUP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`idx:K->bool`; `opk:K->B->B`; `opl:K->D->D`; `c:K->A`] THEN
  INTRO_TAC "fam" THEN
  SUBGOAL_THEN `abelian_group (H:D group)` (LABEL_TAC "abh") THENL
   [USE_THEN "mh" (ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`lf:C ring`; `H:D group`; `f:C->D->D`; `idx:K->bool`;
        `opl:K->D->D`; `\i:K. (h:A->C) (c i)`]
       SUBMODULE_COMMON_EIGENSPACE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `y:D` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[]]] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:D` THEN
  INTRO_TAC "yin yeig" THEN
  SUBGOAL_THEN
   `?cf. (!x. x IN b ==> (cf:B->C) x IN ring_carrier lf) /\
         y = group_sum H b (\x. (f:C->D->D) (cf x) ((u:B->D) x))`
  (X_CHOOSE_THEN `cf:B->C`
    (CONJUNCTS_THEN2 (LABEL_TAC "cfin") (LABEL_TAC "yeq"))) THENL
   [MP_TAC(ISPECL
     [`lf:C ring`; `(H:D group,f:C->D->D)`; `IMAGE (u:B->D) b`; `y:D`]
     MODULE_BASIS_COORDINATES) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FST; SND; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:D->C`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC `\x:B. (c0:D->C) ((u:B->D) x)` THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`H:D group`; `u:B->D`; `\z:D. (f:C->D->D) (c0 z) z`; `b:B->bool`]
     GROUP_SUM_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  REMOVE_THEN "rep" (MP_TAC o SPECL [`b:B->bool`; `cf:B->C`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:C->bool` (X_CHOOSE_THEN `xc:B->C->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "flam") (CONJUNCTS_THEN2 (LABEL_TAC "ind")
     (CONJUNCTS_THEN2 (LABEL_TAC "xin") (CONJUNCTS_THEN2
       (K ALL_TAC) (LABEL_TAC "seq"))))))) THEN
  SUBGOAL_THEN `!t. t IN lam ==> (t:C) IN ring_carrier lf`
  (LABEL_TAC "lin") THENL
   [USE_THEN "ind" (MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET o
      REWRITE_RULE[algebra_module]) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w. (!t. t IN lam ==> (w:C->B) t IN group_carrier G) /\
        y = group_sum H lam (\t. (f:C->D->D) t ((u:B->D) (w t)))`
  (X_CHOOSE_THEN `w:C->B`
    (CONJUNCTS_THEN2 (LABEL_TAC "win") (LABEL_TAC "yw"))) THENL
   [EXISTS_TAC
     `\t:C. group_sum G b (\x:B. (e:A->B->B) ((xc:B->C->A) x t) x)` THEN
    REWRITE_TAC[GROUP_SUM] THEN USE_THEN "yeq" SUBST1_TAC THEN
    USE_THEN "seq" ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "yeq" (K ALL_TAC) THEN REMOVE_THEN "seq" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!i t. i IN idx /\ t IN lam
          ==> (opk:K->B->B) i ((w:C->B) t) = (e:A->B->B) (c i) (w t)`
  (LABEL_TAC "weig") THENL
   [ALL_TAC;
    USE_THEN "yw" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`\z:D. z IN module_span lf (H,(f:C->D->D))
               (IMAGE (u:B->D)
                 {w | w IN group_carrier G /\
                      !i:K. i IN idx
                            ==> (opk:K->B->B) i w = (e:A->B->B) (c i) w})`;
      `H:D group`; `lam:C->bool`;
      `\t:C. (f:C->D->D) t ((u:B->D) ((w:C->B) t))`] GROUP_SUM_CLOSED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "mh" (STRIP_ASSUME_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `t:C` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`lf:C ring`; `H:D group`; `f:C->D->D`;
      `IMAGE (u:B->D)
        {w | w IN group_carrier G /\
             !i:K. i IN idx
                   ==> (opk:K->B->B) i w = (e:A->B->B) (c i) w}`]
     MODULE_SPAN_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[]]] THEN
  X_GEN_TAC `i:K` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  USE_THEN "fam" (fun th ->
    DESTRUCT_TAC "hk hl ci com" (MATCH_MP th (ASSUME `(i:K) IN idx`))) THEN
  SUBGOAL_THEN
   `!t. t IN lam
        ==> (opk:K->B->B) i ((w:C->B) t) IN group_carrier G /\
            (e:A->B->B) (c i) (w t) IN group_carrier G`
  (LABEL_TAC "tin") THENL
   [X_GEN_TAC `t:C` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "hk" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism] o CONJUNCT1 o
        GEN_REWRITE_RULE I [module_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      USE_THEN "mg" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th])];
    ALL_TAC] THEN
  USE_THEN "key" (MP_TAC o SPECL
   [`lam:C->bool`;
    `\t:C. group_div G ((opk:K->B->B) i ((w:C->B) t))
                       ((e:A->B->B) (c i) (w t))`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:C` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_DIV THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_div H ((opl:K->D->D) i y) ((f:C->D->D) ((h:A->C) (c i)) y)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      USE_THEN "yeig" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(i:K) IN idx`)]) THEN
      MATCH_MP_TAC GROUP_DIV_REFL THEN
      USE_THEN "mh" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th])] THEN
    MP_TAC(ISPECL
     [`lf:C ring`; `H:D group`; `f:C->D->D`; `H:D group`; `f:C->D->D`;
      `\z:D. group_div H ((opl:K->D->D) i z)
                         ((f:C->D->D) ((h:A->C) (c i)) z)`;
      `lam:C->bool`; `\t:C. t`; `\t:C. (u:B->D) ((w:C->B) t)`]
     MODULE_HOMOMORPHISM_GROUP_SUM_SMUL_FAMILY_GEN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL
       [`lf:C ring`; `H:D group`; `f:C->D->D`; `H:D group`; `f:C->D->D`;
        `(opl:K->D->D) i`; `(f:C->D->D) ((h:A->C) (c (i:K)))`]
       MODULE_HOMOMORPHISM_GROUP_DIV) THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN USE_THEN "yw" (fun th -> REWRITE_TAC[GSYM th]) THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `t:C` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    USE_THEN "ugh" (fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]);
    REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "kz") THEN
    X_GEN_TAC `t:C` THEN DISCH_TAC THEN
    USE_THEN "kz" (MP_TAC o SPEC `t:C`) THEN
    ASM_SIMP_TAC[GROUP_DIV_EQ_ID]]);;

(* A basis of a submodule, in terms of the ambient module.                  *)

let MODULE_BASIS_SUBGROUP_GENERATED = prove
 (`!r G (e:A->B->B) s b.
        module r (G,e) /\ submodule r (G,e) s
        ==> (module_basis r (subgroup_generated G s,e) b <=>
             b SUBSET s /\ module_independent r (G,e) b /\
             module_span r (G,e) b = s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  ASM_SIMP_TAC[module_basis; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  ASM_CASES_TAC `(b:B->bool) SUBSET s` THENL
   [ASM_SIMP_TAC[MODULE_INDEPENDENT_SUBGROUP_GENERATED;
                 MODULE_SPAN_SUBGROUP_GENERATED];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET o
      CONJUNCT1) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]]);;

(* The two common eigenspaces as submodules (subk, subl), abbreviated ef   *)
(* and el.                                                                   *)

let MATCHED_EIGEN_TAC : tactic =
  SUBGOAL_THEN
   `submodule kf (G,e)
     {w | w IN group_carrier G /\
          !i:K. i IN idx ==> (opk:K->B->B) i w = (e:A->B->B) (c i) w} /\
    submodule lf (H,f)
     {y | y IN group_carrier H /\
          !i:K. i IN idx
                ==> (opl:K->D->D) i y = (f:C->D->D) ((h:A->C) (c i)) y}`
  (CONJUNCTS_THEN2 (LABEL_TAC "subk") (LABEL_TAC "subl")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_COMMON_EIGENSPACE THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`lf:C ring`; `H:D group`; `f:C->D->D`; `idx:K->bool`;
        `opl:K->D->D`; `\i:K. (h:A->C) (c i)`]
       SUBMODULE_COMMON_EIGENSPACE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `ef = {w | w IN group_carrier G /\
              !i:K. i IN idx ==> (opk:K->B->B) i w = (e:A->B->B) (c i) w}` THEN
  ABBREV_TAC
   `el = {y | y IN group_carrier H /\
              !i:K. i IN idx
                    ==> (opl:K->D->D) i y =
                        (f:C->D->D) ((h:A->C) (c i)) y}`;;

(* u carries a basis of the common eigenspace downstairs to a basis of the  *)
(* common eigenspace upstairs, without repetition.                           *)

let MODULE_COMMON_EIGENSPACE_SEMILINEAR_BASIS = prove
 (`!(kf:A ring) (lf:C ring) (h:A->C) (G:B group) (e:A->B->B)
    (H:D group) (f:C->D->D) (u:B->D) b.
        field kf /\ field lf /\ ring_homomorphism(kf,lf) h /\
        module kf (G,e) /\ module lf (H,f) /\
        module_homomorphism kf ((G,e),(H,\a. f (h a))) u /\
        FINITE b /\ module_basis kf (G,e) b /\
        module_basis lf (H,f) (IMAGE u b) /\
        (!x y. x IN b /\ y IN b /\ u x = u y ==> x = y)
        ==> !(idx:K->bool) opk opl c.
              (!i. i IN idx
                   ==> module_homomorphism kf ((G,e),(G,e)) (opk i) /\
                       module_homomorphism lf ((H,f),(H,f)) (opl i) /\
                       c i IN ring_carrier kf /\
                       (!x. x IN group_carrier G
                            ==> opl i (u x) = u (opk i x)))
              ==> !d. module_basis kf
                       (subgroup_generated G
                         {w | w IN group_carrier G /\
                              !i. i IN idx ==> opk i w = e (c i) w},e) d
                      ==> module_basis lf
                           (subgroup_generated H
                             {y | y IN group_carrier H /\
                                  !i. i IN idx
                                      ==> opl i y = f (h (c i)) y},f)
                           (IMAGE u d) /\
                          (!x y. x IN d /\ y IN d /\ u x = u y ==> x = y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC th THEN
    LABEL_TAC "mono" (MATCH_MP MODULE_SEMILINEAR_MATCHED_INJECTIVE th) THEN
    LABEL_TAC "al2" (MATCH_MP MODULE_SEMILINEAR_MATCHED_INDEPENDENT th) THEN
    LABEL_TAC "al1"
     (MATCH_MP MODULE_COMMON_EIGENSPACE_SEMILINEAR_SPAN th)) THEN
  MATCHED_SETUP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`idx:K->bool`; `opk:K->B->B`; `opl:K->D->D`; `c:K->A`] THEN
  INTRO_TAC "fam" THEN
  USE_THEN "fam" (fun fam ->
    REMOVE_THEN "al1" (fun th -> LABEL_TAC "al1" (MATCH_MP th fam))) THEN
  MATCHED_EIGEN_TAC THEN
  X_GEN_TAC `d:B->bool` THEN
  USE_THEN "mg" (fun mg -> USE_THEN "subk" (fun sk ->
    REWRITE_TAC[MATCH_MP MODULE_BASIS_SUBGROUP_GENERATED (CONJ mg sk)])) THEN
  USE_THEN "mh" (fun mh -> USE_THEN "subl" (fun sl ->
    REWRITE_TAC[MATCH_MP MODULE_BASIS_SUBGROUP_GENERATED (CONJ mh sl)])) THEN
  INTRO_TAC "dsub dind dspan" THEN
  SUBGOAL_THEN `!x. x IN d ==> (x:B) IN group_carrier G`
  (LABEL_TAC "din") THENL
   [USE_THEN "dind" (MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_span lf (H,(f:C->D->D)) (IMAGE (u:B->D) d) = el`
  (LABEL_TAC "lspan") THENL
   [USE_THEN "al1" SUBST1_TAC THEN USE_THEN "dspan" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MONO THEN MATCH_MP_TAC IMAGE_SUBSET THEN
      MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[SUBSET];
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`kf:A ring`; `lf:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`;
          `(H:D group,f:C->D->D)`; `u:B->D`; `d:B->bool`]
         MODULE_SPAN_SEMILINEAR_IMAGE_SUBSET) THEN
        REWRITE_TAC[FST; SND] THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET]; SET_TAC[]]]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "lspan" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    USE_THEN "al2" MATCH_MP_TAC THEN USE_THEN "dind" ACCEPT_TAC;
    USE_THEN "lspan" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "mono" (MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_monomorphism]) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* 4. The second main statement: the complexification of a lattice. (G,e) is *)
(* a complex vector space, L an abelian group with a finite basis bs over    *)
(* the integers and inc a homomorphism from L to G such that the vectors inc *)
(* x, x in bs, are a basis of G over the reals. Then C (x) L is G x G-bar:   *)
(* there are a linear map pm and a conjugate-linear map qm from C (x) L to G *)
(* with pm (1 (x) x) = qm (1 (x) x) = inc x, and (pm,qm) is a bijection onto *)
(* G x G (COMPLEX_LATTICE_STRUCTURE); they carry the base change of an       *)
(* endomorphism of L to an endomorphism of G that extends it. Hence the      *)
(* dimension formula of the statement.                                       *)
(* ------------------------------------------------------------------------- *)

(* A sum of multiples with coefficients a1 c1 + a2 c2.                      *)

let MODULE_GROUP_SUM_SMUL_LINEAR = prove
 (`!r G (e:A->B->B) (k:K->bool) a1 a2 c1 c2 v.
        module r (G,e) /\ FINITE k /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        (!i. i IN k ==> c1 i IN ring_carrier r /\ c2 i IN ring_carrier r /\
                        v i IN group_carrier G)
        ==> group_sum G k
             (\i. e (ring_add r (ring_mul r a1 (c1 i))
                                (ring_mul r a2 (c2 i))) (v i)) =
            group_mul G (e a1 (group_sum G k (\i. e (c1 i) (v i))))
                        (e a2 (group_sum G k (\i. e (c2 i) (v i))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "md fin a1 a2 cv" THEN
  SUBGOAL_THEN `abelian_group (G:B group)` (LABEL_TAC "ab") THENL
   [USE_THEN "md" (ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a c. a IN ring_carrier r /\ (!i. i IN k ==> c i IN ring_carrier r)
          ==> (e:A->B->B) a (group_sum G k (\i:K. e (c i) (v i))) =
              group_sum G k (\i. e (ring_mul r a (c i)) (v i)) /\
              (!i. i IN k
                   ==> e (ring_mul r a (c i)) (v i) IN group_carrier G)`
  (LABEL_TAC "hmg") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`; `e:A->B->B`;
        `(e:A->B->B) a`; `k:K->bool`; `c:K->A`; `v:K->B`]
       MODULE_HOMOMORPHISM_GROUP_SUM_SMUL_FAMILY_GEN) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "md" (fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[];
      USE_THEN "md" (fun th ->
        ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; RING_MUL])];
    ALL_TAC] THEN
  REMOVE_THEN "hmg" (fun th ->
    MP_TAC(SPECL [`a1:A`; `c1:K->A`] th) THEN
    MP_TAC(SPECL [`a2:A`; `c2:K->A`] th)) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`G:B group`; `k:K->bool`;
    `\i:K. (e:A->B->B) (ring_mul r a1 (c1 i)) (v i)`;
    `\i:K. (e:A->B->B) (ring_mul r a2 (c2 i)) (v i)`]
   ABELIAN_GROUP_SUM_MUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `k:K->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "md" (fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL th; RING_MUL]));;

(* Coordinates in a basis that is the image of a finite set.                *)

let MODULE_BASIS_IMAGE_COORDINATES = prove
 (`!r H (f:A->D->D) (u:B->D) b y.
        module r (H,f) /\ FINITE b /\ module_basis r (H,f) (IMAGE u b) /\
        (!x x'. x IN b /\ x' IN b /\ u x = u x' ==> x = x') /\
        y IN group_carrier H
        ==> ?cf. (!x. x IN b ==> cf x IN ring_carrier r) /\
                 y = group_sum H b (\x. f (cf x) (u x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(H:D group,f:A->D->D)`; `IMAGE (u:B->D) b`; `y:D`]
   MODULE_BASIS_COORDINATES) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FST; SND; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:D->A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  EXISTS_TAC `\x:B. (c0:D->A) ((u:B->D) x)` THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`H:D group`; `u:B->D`; `\z:D. (f:A->D->D) (c0 z) z`; `b:B->bool`]
   GROUP_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

(* Identities between complex numbers, by components.                       *)

let mg_lin_cx_arith tm =
  prove(tm,
    REWRITE_TAC[COMPLEX_EQ; cnj; ii; CX_DEF; complex_add; complex_neg;
                complex_sub; complex_mul; RE; IM] THEN
    REAL_ARITH_TAC);;

(* The linear algebra of the statement: a complex space H with a basis u x,  *)
(* x in bs, a complex space G with a real basis iv x, a linear map pm and a  *)
(* conjugate-linear map qm from H to G that carry u x to iv x: the pair      *)
(* (pm,qm) is injective and onto G x G.                                      *)

let COMPLEX_REAL_BASIS_SPLIT = prove
 (`!(G:B group) e (H:C group) f (u:D->C) (iv:D->B) bs pm qm.
        module complex_ring (G,e) /\ module complex_ring (H,f) /\
        FINITE bs /\ module_basis complex_ring (H,f) (IMAGE u bs) /\
        (!x x'. x IN bs /\ x' IN bs /\ u x = u x' ==> x = x') /\
        (!x. x IN bs ==> iv x IN group_carrier G) /\
        (!r. group_sum G bs (\x. e (Cx(r x)) (iv x)) = group_id G
             ==> !x. x IN bs ==> r x = &0) /\
        (!v. v IN group_carrier G
             ==> ?r. v = group_sum G bs (\x. e (Cx(r x)) (iv x))) /\
        module_homomorphism complex_ring ((H,f),(G,e)) pm /\
        module_homomorphism complex_ring ((H,f),(G,(\a. e (cnj a)))) qm /\
        (!x. x IN bs ==> pm (u x) = iv x /\ qm (u x) = iv x)
        ==> (!y. y IN group_carrier H /\
                 pm y = group_id G /\ qm y = group_id G
                 ==> y = group_id H) /\
            (!v1 v2. v1 IN group_carrier G /\ v2 IN group_carrier G
                     ==> ?y. y IN group_carrier H /\ pm y = v1 /\ qm y = v2)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "mg mh fin bas inj ivin hli hsp pmh qmh pq" THEN
  SUBGOAL_THEN `!x. x IN bs ==> (u:D->C) x IN group_carrier H`
  (LABEL_TAC "uin") THENL
   [USE_THEN "bas" (MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `module complex_ring (G:B group,\a. e (cnj a))`
  (LABEL_TAC "mgc") THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. pm (group_sum H bs (\x. (f:complex->C->C) (z x) ((u:D->C) x))) =
        group_sum G bs (\x. (e:complex->B->B) (z x) ((iv:D->B) x)) /\
        qm (group_sum H bs (\x. f (z x) (u x))) =
        group_sum G bs (\x. e (cnj (z x)) (iv x))`
  (LABEL_TAC "pqs") THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`complex_ring`; `H:C group`; `f:complex->C->C`; `G:B group`;
        `e:complex->B->B`; `pm:C->B`; `bs:D->bool`; `z:D->complex`;
        `u:D->C`] MODULE_HOMOMORPHISM_GROUP_SUM_SMUL_FAMILY_GEN);
      MP_TAC(ISPECL
       [`complex_ring`; `H:C group`; `f:complex->C->C`; `G:B group`;
        `\a. (e:complex->B->B) (cnj a)`; `qm:C->B`; `bs:D->bool`;
        `z:D->complex`; `u:D->C`]
       MODULE_HOMOMORPHISM_GROUP_SUM_SMUL_FAMILY_GEN)] THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!v. v IN group_carrier G ==> (e:complex->B->B) (Cx(&1)) v = v) /\
    (!v. v IN group_carrier G ==> (e:complex->B->B) (Cx(&0)) v = group_id G) /\
    (!a. (e:complex->B->B) a (group_id G) = group_id G) /\
    (!a v. v IN group_carrier G ==> (e:complex->B->B) a v IN group_carrier G)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ev1") (CONJUNCTS_THEN2 (LABEL_TAC "e0")
    (CONJUNCTS_THEN2 (LABEL_TAC "eid") (LABEL_TAC "ein")))) THENL
   [USE_THEN "mg" (fun th ->
      MP_TAC(MATCH_MP MODULE_SMUL th) THEN
      MP_TAC(MATCH_MP MODULE_SMUL_ID th) THEN
      MP_TAC(MATCH_MP MODULE_0_SMUL th) THEN
      MP_TAC(MATCH_MP MODULE_1_SMUL th)) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:C` THEN INTRO_TAC "yin py qy" THEN
    MP_TAC(ISPECL
     [`complex_ring`; `H:C group`; `f:complex->C->C`; `u:D->C`;
      `bs:D->bool`; `y:C`] MODULE_BASIS_IMAGE_COORDINATES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:D->complex`
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "yz"))) THEN
    USE_THEN "pqs" (MP_TAC o SPEC `z:D->complex`) THEN
    USE_THEN "yz" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "py" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "qy" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wz" o SYM)
                               (LABEL_TAC "wc" o SYM)) THEN
    SUBGOAL_THEN
     `group_sum G bs
       (\x. (e:complex->B->B) (Cx(Re((z:D->complex) x))) ((iv:D->B) x)) =
      group_id G /\
      group_sum G bs (\x. e (Cx(Im(z x))) (iv x)) = group_id G`
    (CONJUNCTS_THEN2 (LABEL_TAC "wre") (LABEL_TAC "wim")) THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[mg_lin_cx_arith
         `!z. Cx(Re z) = Cx(&1 / &2) * z + Cx(&1 / &2) * cnj z`] THEN
        MP_TAC(ISPECL
         [`complex_ring`; `G:B group`; `e:complex->B->B`; `bs:D->bool`;
          `Cx(&1 / &2)`; `Cx(&1 / &2)`; `z:D->complex`;
          `\x:D. cnj((z:D->complex) x)`; `iv:D->B`]
         MODULE_GROUP_SUM_SMUL_LINEAR);
        REWRITE_TAC[mg_lin_cx_arith
         `!z. Cx(Im z) = (--ii * Cx(&1 / &2)) * z +
                         (ii * Cx(&1 / &2)) * cnj z`] THEN
        MP_TAC(ISPECL
         [`complex_ring`; `G:B group`; `e:complex->B->B`; `bs:D->bool`;
          `--ii * Cx(&1 / &2)`; `ii * Cx(&1 / &2)`; `z:D->complex`;
          `\x:D. cnj((z:D->complex) x)`; `iv:D->B`]
         MODULE_GROUP_SUM_SMUL_LINEAR)] THEN
      (ANTS_TAC THENL
        [ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC]) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "wz" SUBST1_TAC THEN USE_THEN "wc" SUBST1_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
      ALL_TAC] THEN
    REMOVE_THEN "hli" (fun th ->
      MP_TAC(SPEC `\x:D. Re((z:D->complex) x)` th) THEN
      MP_TAC(SPEC `\x:D. Im((z:D->complex) x)` th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_SUM_EQ_ID THEN X_GEN_TAC `x:D` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(z:D->complex) x = Cx(&0)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_EQ; RE_CX; IM_CX]; ALL_TAC] THEN
    USE_THEN "mh" (fun th ->
      MP_TAC(SPEC `(u:D->C) x` (MATCH_MP MODULE_0_SMUL th))) THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u1 u2. u1 IN group_carrier G /\ u2 IN group_carrier G
            ==> ?y. y IN group_carrier H /\
                    (pm:C->B) y =
                    group_mul G ((e:complex->B->B) (Cx(&1)) u1) (e ii u2) /\
                    (qm:C->B) y =
                    group_mul G (e (Cx(&1)) u1) (e (--ii) u2)`
  (LABEL_TAC "solve") THENL
   [MAP_EVERY X_GEN_TAC [`u1:B`; `u2:B`] THEN STRIP_TAC THEN
    USE_THEN "hsp" (fun th ->
      X_CHOOSE_THEN `s:D->real` (LABEL_TAC "u1s")
       (MATCH_MP th (ASSUME `(u1:B) IN group_carrier G`)) THEN
      X_CHOOSE_THEN `t:D->real` (LABEL_TAC "u2t")
       (MATCH_MP th (ASSUME `(u2:B) IN group_carrier G`))) THEN
    EXISTS_TAC
     `group_sum H bs
       (\x. (f:complex->C->C)
              (Cx(&1) * Cx((s:D->real) x) + ii * Cx((t:D->real) x))
              ((u:D->C) x))` THEN
    REWRITE_TAC[GROUP_SUM] THEN
    USE_THEN "pqs" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[mg_lin_cx_arith
     `!s t. cnj(Cx(&1) * Cx s + ii * Cx t) =
            Cx(&1) * Cx s + --ii * Cx t`] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`complex_ring`; `G:B group`; `e:complex->B->B`; `bs:D->bool`;
        `Cx(&1)`; `ii`; `\x:D. Cx((s:D->real) x)`;
        `\x:D. Cx((t:D->real) x)`; `iv:D->B`]
       MODULE_GROUP_SUM_SMUL_LINEAR);
      MP_TAC(ISPECL
       [`complex_ring`; `G:B group`; `e:complex->B->B`; `bs:D->bool`;
        `Cx(&1)`; `--ii`; `\x:D. Cx((s:D->real) x)`;
        `\x:D. Cx((t:D->real) x)`; `iv:D->B`]
       MODULE_GROUP_SUM_SMUL_LINEAR)] THEN
    (ANTS_TAC THENL
      [ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC]) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "u1s" (SUBST1_TAC o SYM) THEN
    USE_THEN "u2t" (SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d v. v IN group_carrier G
                ==> group_mul G ((e:complex->B->B) a (e b v)) (e c (e d v)) =
                    e (a * b + c * d) v`
  (LABEL_TAC "comb") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "mg" (fun th ->
      MP_TAC(MATCH_MP MODULE_ADD_SMUL th) THEN
      MP_TAC(MATCH_MP MODULE_MUL_SMUL th)) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v1:B`; `v2:B`] THEN STRIP_TAC THEN
  REMOVE_THEN "solve" (fun th ->
    MP_TAC(SPECL
     [`(e:complex->B->B) (Cx(&1 / &2)) v2`;
      `(e:complex->B->B) (ii * Cx(&1 / &2)) v2`] th) THEN
    MP_TAC(SPECL
     [`(e:complex->B->B) (Cx(&1 / &2)) v1`;
      `(e:complex->B->B) (--ii * Cx(&1 / &2)) v1`] th)) THEN
  ASM_SIMP_TAC[mg_lin_cx_arith
   `Cx(&1) * Cx(&1 / &2) + ii * (--ii * Cx(&1 / &2)) = Cx(&1) /\
    Cx(&1) * Cx(&1 / &2) + --ii * (--ii * Cx(&1 / &2)) = Cx(&0) /\
    Cx(&1) * Cx(&1 / &2) + ii * (ii * Cx(&1 / &2)) = Cx(&0) /\
    Cx(&1) * Cx(&1 / &2) + --ii * (ii * Cx(&1 / &2)) = Cx(&1)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:C` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `y2:C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `group_mul H (y1:C) y2` THEN
  USE_THEN "pmh" (fun th -> ASM_SIMP_TAC[GROUP_MUL; MATCH_MP
    GROUP_HOMOMORPHISM_MUL
     (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM th)]) THEN
  USE_THEN "qmh" (fun th -> ASM_SIMP_TAC[MATCH_MP
    GROUP_HOMOMORPHISM_MUL
     (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM th)]) THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID]);;

(* A linear map out of a base change that intertwines u and d on the        *)
(* vectors 1 (x) x intertwines the base change of u and d.                   *)

let BASE_CHANGE_MAP_INTERTWINE = prove
 (`!r s (h:A->C) G (e:A->B->B) P (sm:C->D->D) k u d.
        ring_homomorphism(r,s) h /\ module r (G,e) /\ module s (P,sm) /\
        module_homomorphism s (base_change_module (r,s) h (G,e),(P,sm)) k /\
        module_homomorphism r ((G,e),(G,e)) u /\
        module_homomorphism s ((P,sm),(P,sm)) d /\
        (!x. x IN group_carrier G
             ==> k(module_tensor r (algebra_module (r,s) h,(G,e))
                                 (ring_1 s) (u x)) =
                 d(k(module_tensor r (algebra_module (r,s) h,(G,e))
                                   (ring_1 s) x)))
        ==> !z. z IN group_carrier(FST(base_change_module (r,s) h (G,e)))
                ==> k(base_change_map (r,s) h ((G,e),(G,e)) u z) = d(k z)`,
  REPEAT GEN_TAC THEN INTRO_TAC "hom mg mp kh uh dh kd" THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `G:B group`; `e:A->B->B`; `u:B->B`] BASE_CHANGE_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bh") (LABEL_TAC "bt")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `P:D group`; `sm:C->D->D`;
    `(k:((C#B->A)->bool)->D) o
     base_change_map (r,s) (h:A->C) ((G:B group,e:A->B->B),(G,e)) u`;
    `(d:D->D) o (k:((C#B->A)->bool)->D)`]
   BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B)` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(P:D group,sm:C->D->D)` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      USE_THEN "bt" (fun th -> ASM_SIMP_TAC[th; RING_1])];
    REWRITE_TAC[o_THM]]);;

(* The complexification of a lattice with a real basis: pm and qm.          *)

let COMPLEX_LATTICE_STRUCTURE = prove
 (`!(G:B group) e (L:D group) (inc:D->B) bs.
        module complex_ring (G,e) /\ abelian_group L /\
        group_homomorphism (L,G) inc /\
        FINITE bs /\
        module_basis integer_ring (L,(\a x. group_zpow L x a)) bs /\
        (!r. group_sum G bs (\x. e (Cx(r x)) (inc x)) = group_id G
             ==> !x. x IN bs ==> r x = &0) /\
        (!v. v IN group_carrier G
             ==> ?r. v = group_sum G bs (\x. e (Cx(r x)) (inc x)))
        ==> ?pm qm.
              module_homomorphism complex_ring
               (base_change_module (integer_ring,complex_ring)
                  (ring_of_int complex_ring) (L,(\a x. group_zpow L x a)),
                (G,e)) pm /\
              module_homomorphism complex_ring
               (base_change_module (integer_ring,complex_ring)
                  (ring_of_int complex_ring) (L,(\a x. group_zpow L x a)),
                (G,(\a. e (cnj a)))) qm /\
              (!x. x IN group_carrier L
                   ==> pm (module_tensor integer_ring
                            (algebra_module (integer_ring,complex_ring)
                               (ring_of_int complex_ring),
                             (L,(\a x. group_zpow L x a)))
                            (ring_1 complex_ring) x) = inc x /\
                       qm (module_tensor integer_ring
                            (algebra_module (integer_ring,complex_ring)
                               (ring_of_int complex_ring),
                             (L,(\a x. group_zpow L x a)))
                            (ring_1 complex_ring) x) = inc x) /\
              (!y. y IN group_carrier
                         (FST(base_change_module (integer_ring,complex_ring)
                               (ring_of_int complex_ring)
                               (L,(\a x. group_zpow L x a)))) /\
                   pm y = group_id G /\ qm y = group_id G
                   ==> y = group_id
                            (FST(base_change_module
                                  (integer_ring,complex_ring)
                                  (ring_of_int complex_ring)
                                  (L,(\a x. group_zpow L x a))))) /\
              (!v1 v2. v1 IN group_carrier G /\ v2 IN group_carrier G
                       ==> ?y. y IN group_carrier
                                     (FST(base_change_module
                                           (integer_ring,complex_ring)
                                           (ring_of_int complex_ring)
                                           (L,(\a x. group_zpow L x a)))) /\
                               pm y = v1 /\ qm y = v2)`,
  REPEAT GEN_TAC THEN INTRO_TAC "mg abl inc fin bas hli hsp" THEN
  SUBGOAL_THEN `module complex_ring (G:B group,\a. e (cnj a))`
  (LABEL_TAC "mgc") THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `module integer_ring (L:D group,\a x. group_zpow L x a)`
  (LABEL_TAC "ml") THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism integer_ring
     ((L,(\a x. group_zpow L x a)),
      (G,(\a. (e:complex->B->B) (ring_of_int complex_ring a)))) (inc:D->B)`
  (LABEL_TAC "inz") THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    ASM_REWRITE_TAC[FST] THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[ETA_AX; RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN bs ==> (x:D) IN group_carrier L`
  (LABEL_TAC "bin") THENL
   [USE_THEN "bas" (MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier L ==> (inc:D->B) x IN group_carrier G`
  (LABEL_TAC "incin") THENL
   [USE_THEN "inc" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
    `L:D group`; `\a (x:D). group_zpow L x a`; `G:B group`;
    `\a. (e:complex->B->B) (cnj a)`; `inc:D->B`]
   BASE_CHANGE_MODULE_UNIVERSAL) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
    `L:D group`; `\a (x:D). group_zpow L x a`; `G:B group`;
    `e:complex->B->B`; `inc:D->B`] BASE_CHANGE_MODULE_UNIVERSAL) THEN
  REWRITE_TAC[prove
   (`!a. cnj(ring_of_int complex_ring a) = ring_of_int complex_ring a`,
    REWRITE_TAC[COMPLEX_RING_OF_INT; CNJ_CX])] THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `pm:((complex#D->int)->bool)->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "pmh")
     (CONJUNCTS_THEN2 (LABEL_TAC "pm1") (K ALL_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `qm:((complex#D->int)->bool)->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "qmh")
     (CONJUNCTS_THEN2 (LABEL_TAC "qm1") (K ALL_TAC)))) THEN
  EXISTS_TAC `pm:((complex#D->int)->bool)->B` THEN
  EXISTS_TAC `qm:((complex#D->int)->bool)->B` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`G:B group`; `e:complex->B->B`;
    `FST(base_change_module (integer_ring,complex_ring)
          (ring_of_int complex_ring)
          (L:D group,(\a x. group_zpow L x a)))`;
    `SND(base_change_module (integer_ring,complex_ring)
          (ring_of_int complex_ring)
          (L:D group,(\a x. group_zpow L x a)))`;
    `module_tensor integer_ring
      (algebra_module (integer_ring,complex_ring)
         (ring_of_int complex_ring),
       (L:D group,(\a x. group_zpow L x a))) (ring_1 complex_ring)`;
    `inc:D->B`; `bs:D->bool`; `pm:((complex#D->int)->bool)->B`;
    `qm:((complex#D->int)->bool)->B`] COMPLEX_REAL_BASIS_SPLIT) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
    `(L:D group,(\a (x:D). group_zpow L x a))`; `bs:D->bool`]
   MODULE_BASIS_BASE_CHANGE_MODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]; ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP FIELD_IMP_NONTRIVIAL_RING FIELD_COMPLEX_RING] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC MODULE_BASE_CHANGE_MODULE THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

(* The conjugate scalar action a . x = (cnj a) x on a complex vector space: *)
(* the same submodules, spans, independent sets, bases and dimension.        *)

let COMPLEX_MODULE_CONJUGATE_SUBMODULE = prove
 (`!(H:C group) f s.
        submodule complex_ring (H,(\a. f (cnj a))) s <=>
        submodule complex_ring (H,f) s`,
  REWRITE_TAC[submodule; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  MESON_TAC[CNJ_CNJ]);;

let COMPLEX_MODULE_CONJUGATE_SPAN = prove
 (`!(H:C group) f s.
        module_span complex_ring (H,(\a. f (cnj a))) s =
        module_span complex_ring (H,f) s`,
  REWRITE_TAC[module_span; COMPLEX_MODULE_CONJUGATE_SUBMODULE]);;

let COMPLEX_MODULE_CONJUGATE_INDEPENDENT = prove
 (`!(H:C group) f s.
        module_independent complex_ring (H,(\a. f (cnj a))) s <=>
        module_independent complex_ring (H,f) s`,
  let lemma = prove
   (`!(H:C group) f s.
          module_independent complex_ring (H,f) s
          ==> module_independent complex_ring (H,(\a. f (cnj a))) s`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[module_independent; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`t:C->bool`; `c:C->complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`t:C->bool`; `\x:C. cnj((c:C->complex) x)`]) THEN
    ASM_REWRITE_TAC[CNJ_EQ_0]) in
  REPEAT GEN_TAC THEN EQ_TAC THEN REWRITE_TAC[lemma] THEN
  DISCH_THEN(MP_TAC o MATCH_MP lemma) THEN
  REWRITE_TAC[CNJ_CNJ; ETA_AX]);;

let COMPLEX_MODULE_CONJUGATE_BASIS = prove
 (`!(H:C group) f b.
        module_basis complex_ring (H,(\a. f (cnj a))) b <=>
        module_basis complex_ring (H,f) b`,
  REWRITE_TAC[module_basis; COMPLEX_MODULE_CONJUGATE_INDEPENDENT;
              COMPLEX_MODULE_CONJUGATE_SPAN]);;

let COMPLEX_MODULE_CONJUGATE_DIMENSION = prove
 (`!(H:C group) f.
        module_dimension complex_ring (H,(\a. f (cnj a))) =
        module_dimension complex_ring (H,f)`,
  REWRITE_TAC[module_dimension; COMPLEX_MODULE_CONJUGATE_BASIS]);;

let COMPLEX_MODULE_CONJUGATE_FINITELY_GENERATED = prove
 (`!(H:C group) f.
        finitely_generated_module complex_ring (H,(\a. f (cnj a))) <=>
        finitely_generated_module complex_ring (H,f)`,
  REWRITE_TAC[finitely_generated_module; COMPLEX_MODULE_CONJUGATE_SPAN]);;

let MODULE_HOMOMORPHISM_CONJUGATE_SCALARS = prove
 (`!(G:B group) e d.
        module_homomorphism complex_ring ((G,e),(G,e)) d
        ==> module_homomorphism complex_ring
             ((G,(\a. e (cnj a))),(G,(\a. e (cnj a)))) d`,
  REWRITE_TAC[module_homomorphism; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  SIMP_TAC[]);;

let FINITELY_GENERATED_MODULE_SUBMODULE_FIELD = prove
 (`!r G (e:A->B->B) s.
        field r /\ module r (G,e) /\ finitely_generated_module r (G,e) /\
        submodule r (G,e) s
        ==> finitely_generated_module r (subgroup_generated G s,e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `s:B->bool`]
    FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD) THEN
  ASM_REWRITE_TAC[submodule_generated] THEN
  SUBGOAL_THEN `module_span r (G,e:A->B->B) s = s` SUBST1_TAC THENL
   [ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF]; REWRITE_TAC[]]);;

(* The dimension formula for a complex space H that is G x G-bar through a  *)
(* linear map pm and a conjugate-linear map qm, and operators hop i on H     *)
(* that pm and qm carry to operators dop i on G.                             *)

let COMPLEX_SPLIT_COMMON_EIGENSPACE_DIMENSION = prove
 (`!(G:B group) e (H:C group) f pm qm (idx:K->bool) hop dop c.
        module complex_ring (G,e) /\ module complex_ring (H,f) /\
        finitely_generated_module complex_ring (G,e) /\
        module_homomorphism complex_ring ((H,f),(G,e)) pm /\
        module_homomorphism complex_ring ((H,f),(G,(\a. e (cnj a)))) qm /\
        (!y. y IN group_carrier H /\ pm y = group_id G /\ qm y = group_id G
             ==> y = group_id H) /\
        (!v1 v2. v1 IN group_carrier G /\ v2 IN group_carrier G
                 ==> ?y. y IN group_carrier H /\ pm y = v1 /\ qm y = v2) /\
        (!i. i IN idx
             ==> module_homomorphism complex_ring ((H,f),(H,f)) (hop i) /\
                 module_homomorphism complex_ring ((G,e),(G,e)) (dop i) /\
                 (!y. y IN group_carrier H
                      ==> pm (hop i y) = dop i (pm y) /\
                          qm (hop i y) = dop i (qm y)))
        ==> module_dimension complex_ring
             (subgroup_generated H
               {y | y IN group_carrier H /\
                    !i. i IN idx ==> hop i y = f (c i) y},f) =
            module_dimension complex_ring
             (subgroup_generated G
               {v | v IN group_carrier G /\
                    !i. i IN idx ==> dop i v = e (c i) v},e) +
            module_dimension complex_ring
             (subgroup_generated G
               {v | v IN group_carrier G /\
                    !i. i IN idx ==> dop i v = e (cnj(c i)) v},e)`,
  REPEAT GEN_TAC THEN INTRO_TAC "mg mh fg pmh qmh inj sur fam" THEN
  SUBGOAL_THEN `module complex_ring (G:B group,\a. e (cnj a))`
  (LABEL_TAC "mgc") THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (H,G) (pm:C->B) /\
    group_homomorphism (H,G) (qm:C->B) /\
    (!y. y IN group_carrier H ==> pm y IN group_carrier G) /\
    (!y. y IN group_carrier H ==> qm y IN group_carrier G) /\
    (!a y. y IN group_carrier H
           ==> pm ((f:complex->C->C) a y) = (e:complex->B->B) a (pm y)) /\
    (!a y. y IN group_carrier H ==> qm (f a y) = e (cnj a) (qm y)) /\
    (!a y. y IN group_carrier H ==> f a y IN group_carrier H) /\
    (!a v. v IN group_carrier G ==> e a v IN group_carrier G)`
  (DESTRUCT_TAC "pmg qmg pmin qmin pml qml fsm esm") THENL
   [USE_THEN "pmh" (MP_TAC o REWRITE_RULE[module_homomorphism]) THEN
    USE_THEN "qmh" (MP_TAC o REWRITE_RULE[module_homomorphism]) THEN
    USE_THEN "mh" (MP_TAC o MATCH_MP MODULE_SMUL) THEN
    USE_THEN "mg" (MP_TAC o MATCH_MP MODULE_SMUL) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; group_homomorphism;
                SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i IN idx
         ==> module_homomorphism complex_ring ((H,f),(H,f))
                                 ((hop:K->C->C) i)) /\
    (!i. i IN idx
         ==> module_homomorphism complex_ring ((G,e),(G,e))
                                 ((dop:K->B->B) i)) /\
    (!i y. i IN idx /\ y IN group_carrier H
           ==> (pm:C->B) (hop i y) = dop i (pm y) /\
               (qm:C->B) (hop i y) = dop i (qm y)) /\
    (!i y. i IN idx /\ y IN group_carrier H
           ==> hop i y IN group_carrier H)`
  (DESTRUCT_TAC "hoph doph com hin") THENL
   [REPEAT CONJ_TAC THEN TRY(X_GEN_TAC `i:K`) THEN
    TRY(X_GEN_TAC `y:C`) THEN STRIP_TAC THEN
    USE_THEN "fam" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(i:K) IN idx`))) THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism] o CONJUNCT1 o
      GEN_REWRITE_RULE I [module_homomorphism] o
      check (fun th -> free_in `hop:K->C->C` (concl th))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "fam" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `submodule complex_ring (H,f)
     {y | y IN group_carrier H /\
          !i:K. i IN idx ==> (hop:K->C->C) i y = (f:complex->C->C) (c i) y} /\
    submodule complex_ring (G,e)
     {v | v IN group_carrier G /\
          !i:K. i IN idx
                ==> (dop:K->B->B) i v = (e:complex->B->B) (c i) v} /\
    submodule complex_ring (G,e)
     {v | v IN group_carrier G /\
          !i:K. i IN idx
                ==> (dop:K->B->B) i v = (e:complex->B->B) (cnj(c i)) v}`
  (DESTRUCT_TAC "sh s1 s2") THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_COMMON_EIGENSPACE THEN
      ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      MATCH_MP_TAC SUBMODULE_COMMON_EIGENSPACE THEN
      ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      MP_TAC(ISPECL
       [`complex_ring`; `G:B group`; `e:complex->B->B`; `idx:K->bool`;
        `dop:K->B->B`; `\i:K. cnj((c:K->complex) i)`]
       SUBMODULE_COMMON_EIGENSPACE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]];
    ALL_TAC] THEN
  ABBREV_TAC
   `eh = {y | y IN group_carrier H /\
              !i:K. i IN idx
                    ==> (hop:K->C->C) i y = (f:complex->C->C) (c i) y}` THEN
  ABBREV_TAC
   `ev1 = {v | v IN group_carrier G /\
              !i:K. i IN idx
                    ==> (dop:K->B->B) i v = (e:complex->B->B) (c i) v}` THEN
  ABBREV_TAC
   `ev2 = {v | v IN group_carrier G /\
              !i:K. i IN idx
                    ==> (dop:K->B->B) i v =
                        (e:complex->B->B) (cnj(c i)) v}` THEN
  SUBGOAL_THEN
   `(!y. y IN eh <=>
         y IN group_carrier H /\
         !i:K. i IN idx ==> (hop:K->C->C) i y = (f:complex->C->C) (c i) y) /\
    (!v. v IN ev1 <=>
         v IN group_carrier G /\
         !i:K. i IN idx ==> (dop:K->B->B) i v = (e:complex->B->B) (c i) v) /\
    (!v. v IN ev2 <=>
         v IN group_carrier G /\
         !i:K. i IN idx ==> dop i v = e (cnj(c i)) v)`
  (DESTRUCT_TAC "meh me1 me2") THENL
   [MAP_EVERY EXPAND_TAC ["eh"; "ev1"; "ev2"] THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated H (eh:C->bool)) = eh /\
    group_carrier (subgroup_generated G (ev1:B->bool)) = ev1 /\
    group_carrier (subgroup_generated G (ev2:B->bool)) = ev2`
  (DESTRUCT_TAC "ch c1 c2") THENL
   [REPEAT CONJ_TAC THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THENL
     [USE_THEN "sh" (ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP);
      USE_THEN "s1" (ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP);
      USE_THEN "s2" (ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN eh ==> (pm:C->B) y IN ev1) /\
    (!y. y IN eh ==> (qm:C->B) y IN ev2)`
  (DESTRUCT_TAC "pme qme") THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    REMOVE_THEN "com" (fun th -> ASM_SIMP_TAC[GSYM th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism complex_ring
     ((subgroup_generated H eh,f),
      prod_module (subgroup_generated G ev1,(e:complex->B->B))
                  (subgroup_generated G ev2,(\a. e (cnj a))))
     (\y. (pm:C->B) y,(qm:C->B) y)`
  (LABEL_TAC "phom") THENL
   [REWRITE_TAC[MODULE_HOMOMORPHISM_PAIRED; ETA_AX] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`complex_ring`; `(subgroup_generated H (eh:C->bool),
                          (f:complex->C->C))`;
        `(G:B group,e:complex->B->B)`; `ev1:B->bool`; `pm:C->B`]
       MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "pmh" (fun th -> REWRITE_TAC[REWRITE_RULE[FST; SND]
        (MATCH_MP MODULE_HOMOMORPHISM_FROM_SUBMODULE th)]);
      MP_TAC(ISPECL
       [`complex_ring`; `(subgroup_generated H (eh:C->bool),
                          (f:complex->C->C))`;
        `(G:B group,(\a. (e:complex->B->B) (cnj a)))`; `ev2:B->bool`;
        `qm:C->B`] MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "qmh" (fun th -> REWRITE_TAC[REWRITE_RULE[FST; SND]
        (MATCH_MP MODULE_HOMOMORPHISM_FROM_SUBMODULE th)])] THEN
    USE_THEN "ch" (fun th -> REWRITE_TAC[th; SUBSET; FORALL_IN_IMAGE]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y y'. y IN group_carrier H /\ y' IN group_carrier H /\
           (pm:C->B) y = pm y' /\ (qm:C->B) y = qm y'
           ==> y = y'`
  (LABEL_TAC "divz") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`H:C group`; `y:C`; `y':C`] GROUP_DIV_EQ_ID) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_DIV] THEN
    USE_THEN "pmg" (fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
    USE_THEN "qmg" (fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
    ASM_SIMP_TAC[GROUP_DIV_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism complex_ring
     ((subgroup_generated H eh,f),
      prod_module (subgroup_generated G ev1,(e:complex->B->B))
                  (subgroup_generated G ev2,(\a. e (cnj a))))
     (\y. (pm:C->B) y,(qm:C->B) y)`
  (LABEL_TAC "iso") THENL
   [USE_THEN "phom" (fun th ->
      REWRITE_TAC[module_isomorphism; prod_module;
                  REWRITE_RULE[prod_module] th]) THEN
    USE_THEN "phom" (STRIP_ASSUME_TAC o
      REWRITE_RULE[MODULE_HOMOMORPHISM_PAIRED; ETA_AX;
                   module_homomorphism]) THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM_PAIRED; PROD_GROUP;
                ETA_AX] THEN
    USE_THEN "ch" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "c1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "c2" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                  IN_IMAGE; PAIR_EQ] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `y:C` THEN DISCH_TAC THEN CONJ_TAC THENL
         [USE_THEN "pme" MATCH_MP_TAC; USE_THEN "qme" MATCH_MP_TAC] THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`v1:B`; `v2:B`] THEN STRIP_TAC THEN
      USE_THEN "me1" (fun th ->
        STRIP_ASSUME_TAC(REWRITE_RULE[th] (ASSUME `(v1:B) IN ev1`))) THEN
      USE_THEN "me2" (fun th ->
        STRIP_ASSUME_TAC(REWRITE_RULE[th] (ASSUME `(v2:B) IN ev2`))) THEN
      USE_THEN "sur" (MP_TAC o SPECL [`v1:B`; `v2:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      USE_THEN "divz" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      USE_THEN "meh" (fun th -> REWRITE_TAC[th]) THEN
      MAP_EVERY X_GEN_TAC [`y:C`; `y':C`] THEN STRIP_TAC THEN
      USE_THEN "divz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module complex_ring (subgroup_generated H eh,(f:complex->C->C)) /\
    module complex_ring (subgroup_generated G ev1,(e:complex->B->B)) /\
    module complex_ring
     (subgroup_generated G ev2,(\a. (e:complex->B->B) (cnj a))) /\
    finitely_generated_module complex_ring
     (subgroup_generated G ev1,(e:complex->B->B)) /\
    finitely_generated_module complex_ring
     (subgroup_generated G ev2,(e:complex->B->B))`
  (DESTRUCT_TAC "m0 m1 m2 f1 f2") THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_SUBMODULE THEN
      ASM_REWRITE_TAC[COMPLEX_MODULE_CONJUGATE_SUBMODULE];
      MATCH_MP_TAC FINITELY_GENERATED_MODULE_SUBMODULE_FIELD THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING];
      MATCH_MP_TAC FINITELY_GENERATED_MODULE_SUBMODULE_FIELD THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `(subgroup_generated G (ev1:B->bool),(e:complex->B->B))`;
    `(subgroup_generated G (ev2:B->bool),(\a. (e:complex->B->B) (cnj a)))`]
   MODULE_DIMENSION_PROD_MODULE) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING;
                  COMPLEX_MODULE_CONJUGATE_FINITELY_GENERATED;
                  COMPLEX_MODULE_CONJUGATE_DIMENSION] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHISM THEN
  EXISTS_TAC `\y:C. (pm:C->B) y,(qm:C->B) y` THEN
  ASM_SIMP_TAC[MODULE_PROD_MODULE]);;

(* A sum of multiples of vectors of s lies in the span of s.                *)

let MODULE_GROUP_SUM_SMUL_IN_SPAN = prove
 (`!r G (e:A->B->B) (k:K->bool) a z s.
        module r (G,e) /\ s SUBSET group_carrier G /\
        (!i. i IN k ==> a i IN ring_carrier r /\ z i IN s)
        ==> group_sum G k (\i. e (a i) (z i)) IN module_span r (G,e) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:B. x IN module_span r (G,(e:A->B->B)) s`; `G:B group`;
    `k:K->bool`; `\i:K. (e:A->B->B) (a i) (z i)`] GROUP_SUM_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `i:K` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
    MODULE_SPAN_SUPERSET) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[]);;

let COMPLEX_LATTICE_COMMON_EIGENSPACE_DIMENSION = prove
 (`!(G:B group) e (L:D group) (inc:D->B) bs (idx:K->bool) dop aop c.
        module complex_ring (G,e) /\ abelian_group L /\
        group_homomorphism (L,G) inc /\
        FINITE bs /\
        module_basis integer_ring (L,(\a x. group_zpow L x a)) bs /\
        (!r. group_sum G bs (\x. e (Cx(r x)) (inc x)) = group_id G
             ==> !x. x IN bs ==> r x = &0) /\
        (!v. v IN group_carrier G
             ==> ?r. v = group_sum G bs (\x. e (Cx(r x)) (inc x))) /\
        (!i. i IN idx
             ==> module_homomorphism complex_ring ((G,e),(G,e)) (dop i) /\
                 group_homomorphism (L,L) (aop i) /\
                 (!x. x IN group_carrier L
                      ==> inc (aop i x) = dop i (inc x)))
        ==> module_dimension complex_ring
             (subgroup_generated
               (FST(base_change_module (integer_ring,complex_ring)
                     (ring_of_int complex_ring)
                     (L,(\a x. group_zpow L x a))))
               {y | y IN group_carrier
                          (FST(base_change_module (integer_ring,complex_ring)
                                (ring_of_int complex_ring)
                                (L,(\a x. group_zpow L x a)))) /\
                    !i. i IN idx
                        ==> base_change_map (integer_ring,complex_ring)
                              (ring_of_int complex_ring)
                              ((L,(\a x. group_zpow L x a)),
                               (L,(\a x. group_zpow L x a))) (aop i) y =
                            SND(base_change_module (integer_ring,complex_ring)
                                 (ring_of_int complex_ring)
                                 (L,(\a x. group_zpow L x a))) (c i) y},
              SND(base_change_module (integer_ring,complex_ring)
                   (ring_of_int complex_ring)
                   (L,(\a x. group_zpow L x a)))) =
            module_dimension complex_ring
             (subgroup_generated G
               {v | v IN group_carrier G /\
                    !i. i IN idx ==> dop i v = e (c i) v},e) +
            module_dimension complex_ring
             (subgroup_generated G
               {v | v IN group_carrier G /\
                    !i. i IN idx ==> dop i v = e (cnj(c i)) v},e)`,
  REPEAT GEN_TAC THEN INTRO_TAC "mg abl inc fin bas hli hsp fam" THEN
  MP_TAC(ISPECL
   [`G:B group`; `e:complex->B->B`; `L:D group`; `inc:D->B`; `bs:D->bool`]
   COMPLEX_LATTICE_STRUCTURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pm:((complex#D->int)->bool)->B`
   (X_CHOOSE_THEN `qm:((complex#D->int)->bool)->B`
     (DESTRUCT_TAC "pmh qmh pq1 pinj psur"))) THEN
  SUBGOAL_THEN `module integer_ring (L:D group,\a x. group_zpow L x a)`
  (LABEL_TAC "ml") THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN bs ==> (x:D) IN group_carrier L) /\
    (!x. x IN group_carrier L ==> (inc:D->B) x IN group_carrier G)`
  (DESTRUCT_TAC "bin incin") THENL
   [USE_THEN "bas" (MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    USE_THEN "inc" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `finitely_generated_module complex_ring (G:B group,e)`
  (LABEL_TAC "fg") THENL
   [REWRITE_TAC[finitely_generated_module] THEN
    EXISTS_TAC `IMAGE (inc:D->B) bs` THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    SUBGOAL_THEN `IMAGE (inc:D->B) bs SUBSET group_carrier G`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    USE_THEN "hsp" (fun th ->
      X_CHOOSE_THEN `r:D->real` SUBST1_TAC
       (MATCH_MP th (ASSUME `(v:B) IN group_carrier G`))) THEN
    MATCH_MP_TAC MODULE_GROUP_SUM_SMUL_IN_SPAN THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:B group`; `e:complex->B->B`;
    `FST(base_change_module (integer_ring,complex_ring)
          (ring_of_int complex_ring)
          (L:D group,(\a x. group_zpow L x a)))`;
    `SND(base_change_module (integer_ring,complex_ring)
          (ring_of_int complex_ring)
          (L:D group,(\a x. group_zpow L x a)))`;
    `pm:((complex#D->int)->bool)->B`; `qm:((complex#D->int)->bool)->B`;
    `idx:K->bool`;
    `\i:K. base_change_map (integer_ring,complex_ring)
             (ring_of_int complex_ring)
             ((L:D group,(\a x. group_zpow L x a)),
              (L,(\a x. group_zpow L x a))) (aop i)`;
    `dop:K->B->B`; `c:K->complex`]
   COMPLEX_SPLIT_COMMON_EIGENSPACE_DIMENSION) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_BASE_CHANGE_MODULE THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  USE_THEN "fam" (fun th ->
    DESTRUCT_TAC "dh ah ad" (MATCH_MP th (ASSUME `(i:K) IN idx`))) THEN
  SUBGOAL_THEN
   `module_homomorphism integer_ring
     ((L,(\a x. group_zpow L x a)),(L,(\a x. group_zpow L x a)))
     ((aop:K->D->D) i) /\
    (!x. x IN group_carrier L ==> aop i x IN group_carrier L)`
  (DESTRUCT_TAC "az ain") THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
      ASM_REWRITE_TAC[FST];
      USE_THEN "ah" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
    `L:D group`; `\a (x:D). group_zpow L x a`; `L:D group`;
    `\a (x:D). group_zpow L x a`; `(aop:K->D->D) i`] BASE_CHANGE_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
    `L:D group`; `\a (x:D). group_zpow L x a`; `G:B group`;
    `e:complex->B->B`; `pm:((complex#D->int)->bool)->B`;
    `(aop:K->D->D) i`; `(dop:K->B->B) i`] BASE_CHANGE_MAP_INTERTWINE) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
    `L:D group`; `\a (x:D). group_zpow L x a`; `G:B group`;
    `\a. (e:complex->B->B) (cnj a)`; `qm:((complex#D->int)->bool)->B`;
    `(aop:K->D->D) i`; `(dop:K->B->B) i`] BASE_CHANGE_MAP_INTERTWINE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
               MODULE_HOMOMORPHISM_CONJUGATE_SCALARS] THEN
  SUBGOAL_THEN `module complex_ring (G:B group,\a. e (cnj a))`
  (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_CNJ];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* 5. A semilinear map t between two base changes that is c (x) x ->         *)
(* q c (x) f x on the tensors (BASE_CHANGE_SEMILINEAR_MAP) carries the base  *)
(* change of an operator u to the base change of an operator u' when f       *)
(* carries u to u'.                                                          *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_SEMILINEAR_MAP_INTERTWINE = prove
 (`!(r:A ring) (r':K ring) (s:C ring) (s':L ring) h h' p q
    (M:B group#(A->B->B)) (M':D group#(K->D->D)) f t u u'.
        ring_homomorphism(r,r') p /\ ring_homomorphism(r,s) h /\
        ring_homomorphism(r',s') h' /\ ring_homomorphism(s,s') q /\
        (!a. a IN ring_carrier r ==> q(h a) = h'(p a)) /\
        module r M /\ module r' M' /\
        module_homomorphism r (M,(FST M',\a. SND M' (p a))) f /\
        group_homomorphism
         (FST(base_change_module (r,s) h M),
          FST(base_change_module (r',s') h' M')) t /\
        (!c x. c IN ring_carrier s /\ x IN group_carrier(FST M)
               ==> t(module_tensor r (algebra_module (r,s) h,M) c x) =
                   module_tensor r' (algebra_module (r',s') h',M')
                                 (q c) (f x)) /\
        module_homomorphism r (M,M) u /\
        module_homomorphism r' (M',M') u' /\
        (!x. x IN group_carrier(FST M) ==> f(u x) = u'(f x))
        ==> !z. z IN group_carrier(FST(base_change_module (r,s) h M))
                ==> base_change_map (r',s') h' (M',M') u' (t z) =
                    t(base_change_map (r,s) h (M,M) u z)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `r':K ring`; `s:C ring`; `s':L ring`; `h:A->C`; `h':K->L`;
    `p:A->K`; `q:C->L`; `G:B group`; `e:A->B->B`; `G':D group`;
    `e':K->D->D`; `f:B->D`; `t:((C#B->A)->bool)->(L#D->K)->bool`;
    `u:B->B`; `u':D->D`] THEN
  REWRITE_TAC[FST; SND] THEN
  INTRO_TAC "hp hh hh' hq comp mm mm' fh th tt uh uh' fu" THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier s ==> (q:C->L) c IN ring_carrier s') /\
    (!x. x IN group_carrier G ==> (f:B->D) x IN group_carrier G') /\
    (!x. x IN group_carrier G ==> (u:B->B) x IN group_carrier G)`
  (DESTRUCT_TAC "qin fin uin") THENL
   [USE_THEN "hq" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    USE_THEN "fh" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism] o CONJUNCT1 o
      GEN_REWRITE_RULE I [module_homomorphism]) THEN
    USE_THEN "uh" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism] o CONJUNCT1 o
      GEN_REWRITE_RULE I [module_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `G:B group`; `e:A->B->B`; `u:B->B`] BASE_CHANGE_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "bg" o CONJUNCT1 o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN])
   (LABEL_TAC "bt")) THEN
  MP_TAC(ISPECL
   [`r':K ring`; `s':L ring`; `h':K->L`; `G':D group`; `e':K->D->D`;
    `G':D group`; `e':K->D->D`; `u':D->D`] BASE_CHANGE_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "bg'" o CONJUNCT1 o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN])
   (LABEL_TAC "bt'")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r':K ring`; `s:C ring`; `s':L ring`; `h:A->C`; `h':K->L`;
    `p:A->K`; `q:C->L`; `(G:B group,e:A->B->B)`;
    `(G':D group,e':K->D->D)`; `(f:B->D) o (u:B->B)`]
   BASE_CHANGE_SEMILINEAR_MAP) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(G:B group,e:A->B->B)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:((C#B->A)->bool)->(L#D->K)->bool`
   (LABEL_TAC "uniq" o CONJUNCT2 o CONJUNCT2)) THEN
  USE_THEN "uniq" (MP_TAC o SPEC
   `(t:((C#B->A)->bool)->(L#D->K)->bool) o
    base_change_map (r,s) (h:A->C) ((G:B group,e:A->B->B),(G,e)) u`) THEN
  REMOVE_THEN "uniq" (MP_TAC o SPEC
   `base_change_map (r',s') (h':K->L) ((G':D group,e':K->D->D),(G',e')) u' o
    (t:((C#B->A)->bool)->(L#D->K)->bool)`) THEN
  REWRITE_TAC[o_THM] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `FST(base_change_module (r',s') (h':K->L)
             (G':D group,e':K->D->D))` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "eq1")] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `FST(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B))` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "eq2")] THEN
  X_GEN_TAC `z:(C#B->A)->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 6. Descent of a common eigenspace from one extension field to another     *)
(* through a common subfield kf: a module G over kf with a finite basis and  *)
(* matched semilinear maps uc to a module HC over cf and uk to a module HK   *)
(* over lf (section 2 twice), operators opk i, opc i, opl i that the maps    *)
(* carry to each other, and eigenvalues c i in kf. The dimension of the      *)
(* common eigenspace in HC is the size of a basis of the common eigenspace   *)
(* in HK, and an operator that kills the one kills the other.                *)
(* ------------------------------------------------------------------------- *)

let MODULE_COMMON_EIGENSPACE_DESCENT = prove
 (`!(kf:A ring) (cf:C ring) (lf:L ring) (hc:A->C) (hk:A->L)
    (G:B group) (e:A->B->B) (HC:D group) (fc:C->D->D) (uc:B->D)
    (HK:P group) (fk:L->P->P) (uk:B->P) b
    (idx:K->bool) opk opc opl c n.
        field kf /\ field cf /\ field lf /\
        ring_homomorphism(kf,cf) hc /\ ring_homomorphism(kf,lf) hk /\
        module kf (G,e) /\ module cf (HC,fc) /\ module lf (HK,fk) /\
        module_homomorphism kf ((G,e),(HC,\a. fc (hc a))) uc /\
        module_homomorphism kf ((G,e),(HK,\a. fk (hk a))) uk /\
        FINITE b /\ module_basis kf (G,e) b /\
        module_basis cf (HC,fc) (IMAGE uc b) /\
        (!x y. x IN b /\ y IN b /\ uc x = uc y ==> x = y) /\
        module_basis lf (HK,fk) (IMAGE uk b) /\
        (!x y. x IN b /\ y IN b /\ uk x = uk y ==> x = y) /\
        (!i. i IN idx
             ==> module_homomorphism kf ((G,e),(G,e)) (opk i) /\
                 module_homomorphism cf ((HC,fc),(HC,fc)) (opc i) /\
                 module_homomorphism lf ((HK,fk),(HK,fk)) (opl i) /\
                 c i IN ring_carrier kf /\
                 (!x. x IN group_carrier G
                      ==> opc i (uc x) = uc (opk i x)) /\
                 (!x. x IN group_carrier G
                      ==> opl i (uk x) = uk (opk i x)))
        ==> (module_dimension cf
              (subgroup_generated HC
                {y | y IN group_carrier HC /\
                     !i. i IN idx ==> opc i y = fc (hc (c i)) y},fc) = n
             ==> ?d. d HAS_SIZE n /\
                     module_basis lf
                      (subgroup_generated HK
                        {y | y IN group_carrier HK /\
                             !i. i IN idx ==> opl i y = fk (hk (c i)) y},fk)
                      d) /\
            (!xk xc xl.
                module_homomorphism kf ((G,e),(G,e)) xk /\
                module_homomorphism lf ((HK,fk),(HK,fk)) xl /\
                (!x. x IN group_carrier G ==> xc (uc x) = uc (xk x)) /\
                (!x. x IN group_carrier G ==> xl (uk x) = uk (xk x)) /\
                (!y. y IN group_carrier HC /\
                     (!i. i IN idx ==> opc i y = fc (hc (c i)) y)
                     ==> xc y = group_id HC)
                ==> !y. y IN group_carrier HK /\
                        (!i. i IN idx ==> opl i y = fk (hk (c i)) y)
                        ==> xl y = group_id HK)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "fk fc fl hhc hhk mg mc ml uch ukh fin bas basc injc bask injk fam" THEN
  MP_TAC(ISPECL
   [`kf:A ring`; `cf:C ring`; `hc:A->C`; `G:B group`; `e:A->B->B`;
    `HC:D group`; `fc:C->D->D`; `uc:B->D`; `b:B->bool`]
   MODULE_COMMON_EIGENSPACE_SEMILINEAR_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`idx:K->bool`; `opk:K->B->B`; `opc:K->D->D`; `c:K->A`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(LABEL_TAC "bc")] THEN
  MP_TAC(ISPECL
   [`kf:A ring`; `lf:L ring`; `hk:A->L`; `G:B group`; `e:A->B->B`;
    `HK:P group`; `fk:L->P->P`; `uk:B->P`; `b:B->bool`]
   MODULE_COMMON_EIGENSPACE_SEMILINEAR_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`idx:K->bool`; `opk:K->B->B`; `opl:K->P->P`; `c:K->A`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(LABEL_TAC "bk")] THEN
  MP_TAC(ISPECL
   [`kf:A ring`; `lf:L ring`; `hk:A->L`; `G:B group`; `e:A->B->B`;
    `HK:P group`; `fk:L->P->P`; `uk:B->P`; `b:B->bool`]
   MODULE_COMMON_EIGENSPACE_SEMILINEAR_SPAN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`idx:K->bool`; `opk:K->B->B`; `opl:K->P->P`; `c:K->A`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(LABEL_TAC "sk")] THEN
  MP_TAC(ISPECL
   [`kf:A ring`; `cf:C ring`; `hc:A->C`; `G:B group`; `e:A->B->B`;
    `HC:D group`; `fc:C->D->D`; `uc:B->D`; `b:B->bool`]
   MODULE_SEMILINEAR_MATCHED_INJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN
    DISCH_THEN(LABEL_TAC "mono" o CONJUNCT2)] THEN
  USE_THEN "uch" (STRIP_ASSUME_TAC o REWRITE_RULE
   [module_homomorphism; group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  USE_THEN "ukh" (STRIP_ASSUME_TAC o REWRITE_RULE
   [module_homomorphism; group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  USE_THEN "hhc" (ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  SUBGOAL_THEN
   `submodule kf (G,e)
     {w | w IN group_carrier G /\
          !i:K. i IN idx ==> (opk:K->B->B) i w = (e:A->B->B) (c i) w} /\
    submodule cf (HC,fc)
     {y | y IN group_carrier HC /\
          !i:K. i IN idx
                ==> (opc:K->D->D) i y = (fc:C->D->D) ((hc:A->C) (c i)) y}`
  (DESTRUCT_TAC "sf sc") THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_COMMON_EIGENSPACE THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`cf:C ring`; `HC:D group`; `fc:C->D->D`; `idx:K->bool`;
        `opc:K->D->D`; `\i:K. (hc:A->C) (c i)`]
       SUBMODULE_COMMON_EIGENSPACE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `ef = {w | w IN group_carrier G /\
              !i:K. i IN idx ==> (opk:K->B->B) i w = (e:A->B->B) (c i) w}` THEN
  ABBREV_TAC
   `ec = {y | y IN group_carrier HC /\
              !i:K. i IN idx
                    ==> (opc:K->D->D) i y =
                        (fc:C->D->D) ((hc:A->C) (c i)) y}` THEN
  ABBREV_TAC
   `ek = {y | y IN group_carrier HK /\
              !i:K. i IN idx
                    ==> (opl:K->P->P) i y =
                        (fk:L->P->P) ((hk:A->L) (c i)) y}` THEN
  SUBGOAL_THEN
   `(!w. w IN ef <=>
         w IN group_carrier G /\
         !i:K. i IN idx ==> (opk:K->B->B) i w = (e:A->B->B) (c i) w) /\
    (!y. y IN ek <=>
         y IN group_carrier HK /\
         !i:K. i IN idx
               ==> (opl:K->P->P) i y = (fk:L->P->P) ((hk:A->L) (c i)) y)`
  (DESTRUCT_TAC "mef mek") THENL
   [MAP_EVERY EXPAND_TAC ["ef"; "ek"] THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?dF. FINITE dF /\
         module_basis kf (subgroup_generated G ef,(e:A->B->B)) dF`
  (X_CHOOSE_THEN `dF:B->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "fdf") (LABEL_TAC "dfb"))) THENL
   [MP_TAC(ISPECL [`kf:A ring`; `G:B group`; `e:A->B->B`; `ef:B->bool`]
      SUBMODULE_FINITE_BASIS_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITELY_GENERATED_MODULE_FINITE_BASIS] THEN
      EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `dF:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dprops")) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "mg" (fun mg -> USE_THEN "sf" (fun sf ->
      REWRITE_TAC[MATCH_MP MODULE_BASIS_SUBGROUP_GENERATED
                   (CONJ mg sf)])) THEN
    USE_THEN "dprops" ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [INTRO_TAC "dim" THEN
    USE_THEN "dfb" (fun th -> USE_THEN "bc" (fun bc ->
      STRIP_ASSUME_TAC(MATCH_MP bc th))) THEN
    USE_THEN "dfb" (fun th -> USE_THEN "bk" (fun bk ->
      STRIP_ASSUME_TAC(MATCH_MP bk th))) THEN
    EXISTS_TAC `IMAGE (uk:B->P) dF` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[HAS_SIZE] THEN
    MP_TAC(ISPECL
     [`cf:C ring`; `subgroup_generated HC (ec:D->bool)`; `fc:C->D->D`;
      `IMAGE (uc:B->D) dF`] MODULE_DIMENSION_EQ_CARD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_SUBMODULE; FINITE_IMAGE]; ALL_TAC] THEN
    USE_THEN "dim" SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`xk:B->B`; `xc:D->D`; `xl:P->P`] THEN
  INTRO_TAC "xkh xlh comc comk killc" THEN
  SUBGOAL_THEN `!w. w IN ef ==> (xk:B->B) w = group_id G`
  (LABEL_TAC "kf0") THENL
   [X_GEN_TAC `w:B` THEN USE_THEN "mef" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN USE_THEN "mono" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "xkh" (MP_TAC o REWRITE_RULE
       [module_homomorphism; group_homomorphism; SUBSET;
        FORALL_IN_IMAGE]) THEN
      MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC))
       ["mono"; "bk"; "bc"; "injk"; "injc"] THEN
      ASM_SIMP_TAC[];
      REMOVE_THEN "comc" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
      USE_THEN "killc" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `y:P` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:P) IN ek` MP_TAC THENL
   [USE_THEN "mek" (fun th -> ASM_REWRITE_TAC[th]); ALL_TAC] THEN
  USE_THEN "sk" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`lf:L ring`; `HK:P group`; `fk:L->P->P`; `IMAGE (uk:B->P) ef`;
    `group_kernel (HK:P group,HK) (xl:P->P)`] MODULE_SPAN_MINIMAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_GROUP_KERNEL THEN EXISTS_TAC `fk:L->P->P` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; group_kernel; IN_ELIM_THM] THEN
      X_GEN_TAC `z:P` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w:B`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "mef" (fun th ->
        STRIP_ASSUME_TAC(REWRITE_RULE[th] (ASSUME `(w:B) IN ef`))) THEN
      MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC))
       ["mono"; "bk"; "bc"; "injk"; "injc"] THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN MESON_TAC[]]);;

the_interface := mg_eigenplane_lin_saved_interface;;
type_invention_error := mg_eigenplane_lin_saved_tie;;
