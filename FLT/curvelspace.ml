(* ========================================================================= *)
(* The Riemann-Roch spaces L(D) of a function field and their dimension      *)
(* (ell).                                                                    *)
(*                                                                           *)
(* curve_lspace (k,l) h d is L(D), a k-subspace of l                         *)
(* (CURVE_LSPACE_SUBMODULE); ell D is module_dimension k of its span. Two    *)
(* properties are used here as hypotheses: curve_has_principal_divisors, and *)
(* finite residue fields (places of nonzero degree). L(D) L(E) lies in L(D + *)
(* E) (CURVE_LSPACE_MUL); L(D) = 0 when deg D < 0 (CURVE_LSPACE_EQ_0,        *)
(* CURVE_LSPACE_DIMENSION_0); L(D + div x) has the dimension of L(D)         *)
(* (CURVE_LSPACE_DIMENSION_PRINCIPAL); dim L(D) <= dim L(D - P) + deg P      *)
(* (CURVE_LSPACE_DIMENSION_SUB_OF, Stichtenoth 1.4.8) and dim L(D2) - dim    *)
(* L(D1) <= deg D2 - deg D1 for D1 <= D2 (CURVE_LSPACE_DIMENSION_SUB); every *)
(* L(D) is finite dimensional when L(0) is (CURVE_LSPACE_FINITE), with dim   *)
(* L(D) <= deg D + dim L(0) for D >= 0 (CURVE_LSPACE_DIMENSION_LE), and L(0) *)
(* is when l is finite over k(x) (CURVE_LSPACE_ZERO_FINITE).                 *)
(* module_dimension is unspecified for infinite-dimensional modules, so the  *)
(* dimension statements assume finite dimension.                             *)
(* ========================================================================= *)

needs "FLT/curvedivisor.ml";;

(* ------------------------------------------------------------------------- *)
(* The constant                                                              *)
(* ------------------------------------------------------------------------- *)

(* L(D): the x with x = 0 or ord_w x + D(w) >= 0 at every place (the name    *)
(* lspace is Multivariate's). ell D is module_dimension k of its span        *)
(* submodule_generated k (algebra_module (k,l) h) (curve_lspace (k,l) h d),  *)
(* and finite dimension of L(D) is finitely_generated_module of it.          *)
let curve_lspace = new_definition
 `curve_lspace (k:A ring,l:B ring) (h:A->B) (d:(B->bool)frag) =
        {x | x IN ring_carrier l /\
             (x = ring_0 l \/
              !w. curve_place (k,l) h w
                  ==> &0 <= curve_ord l w x + dest_frag d w)}`;;

(* ------------------------------------------------------------------------- *)
(* L(D) as a k-subspace                                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_LSPACE_SUBMODULE = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h
        ==> submodule k (algebra_module (k,l) h) (curve_lspace (k,l) h d)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[algebra_module; submodule; subgroup_of; RING_ADDITIVE_GROUP;
              curve_lspace; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[RING_0];
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THEN
    ASM_REWRITE_TAC[RING_NEG_0; RING_0] THEN
    ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0] THEN DISJ2_TAC THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_ORD_NEG) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    ASM_CASES_TAC `x:B = ring_0 l` THEN ASM_SIMP_TAC[RING_ADD_LZERO] THEN
    ASM_CASES_TAC `y:B = ring_0 l` THEN ASM_SIMP_TAC[RING_ADD_RZERO] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
    ASM_CASES_TAC `ring_add l x y:B = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                   `y:B`] CURVE_ORD_ADD) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`)) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN
    REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    ASM_CASES_TAC `a:A = ring_0 k` THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN DISJ2_TAC THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `a:A`;
                   `x:B`] CURVE_ORD_SMUL) THEN
    ASM_SIMP_TAC[]]);;

let CURVE_LSPACE_MUL = prove
 (`!k l (h:A->B) d e x y.
        field_extension (k,l) h /\
        x IN curve_lspace (k,l) h d /\ y IN curve_lspace (k,l) h e
        ==> ring_mul l x y IN curve_lspace (k,l) h (frag_add d e)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_ADD] THEN
  ASM_CASES_TAC `x:B = ring_0 l` THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_0] THEN
  ASM_CASES_TAC `y:B = ring_0 l` THEN ASM_SIMP_TAC[RING_MUL_RZERO; RING_0] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN DISJ2_TAC THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`; `y:B`]
    CURVE_ORD_MUL) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`)) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* D <= E gives L(D) <= L(E) *)
let CURVE_LSPACE_MONO = prove
 (`!k l (h:A->B) d e.
        (!w. curve_place (k,l) h w ==> dest_frag d w <= dest_frag e w)
        ==> curve_lspace (k,l) h d SUBSET curve_lspace (k,l) h e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[curve_lspace; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`)) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let CURVE_LSPACE_EQ_0 = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d < &0
        ==> curve_lspace (k,l) h d = {ring_0 l}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM; IN_SING] THEN
  EQ_TAC THENL [ALL_TAC; SIMP_TAC[RING_0]] THEN
  ASM_CASES_TAC `x:B = ring_0 l` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o
    GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frag_add p d IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
                   `p:(B->bool)frag`; `d:(B->bool)frag`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[FREE_ABELIAN_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w ==> &0 <= dest_frag (frag_add p d) w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[DEST_FRAG_ADD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_add p d:(B->bool)frag`]
    CURVE_DIVISOR_DEGREE_NONNEG) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD] THEN
  UNDISCH_TAC `curve_divisor_degree (k,l) (h:A->B) d < &0` THEN
  INT_ARITH_TAC);;

(* The span of L(D) is L(D) itself, as a pair: the subgroup it generates in  *)
(* the additive group of l, with the scalars of algebra_module.              *)
let CURVE_LSPACE_SUBMODULE_GENERATED = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h
        ==> submodule_generated k (algebra_module (k,l) h)
              (curve_lspace (k,l) h d) =
            (subgroup_generated (ring_additive_group l)
              (curve_lspace (k,l) h d),
             (\a x. ring_mul l (h a) x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
    CURVE_LSPACE_SUBMODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] MODULE_ALGEBRA_MODULE) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  REWRITE_TAC[algebra_module; submodule_generated; PAIR_EQ] THEN
  REPEAT DISCH_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF]);;

let CURVE_LSPACE_DIMENSION_0 = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d < &0
        ==> module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d)) = 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_LSPACE_EQ_0) THEN
  FIRST_X_ASSUM(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h d)`] MODULE_DIMENSION_TRIVIAL) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[field_extension];
    MATCH_MP_TAC MODULE_SUBMODULE_GENERATED THEN
    MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP CURVE_LSPACE_SUBMODULE_GENERATED th]) THEN
    ASM_REWRITE_TAC[FST] THEN
    MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET_REFL]]);;

let CURVE_LSPACE_DIMENSION_PRINCIPAL = prove
 (`!k l (h:A->B) d p x.
        field_extension (k,l) h /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        (!w. curve_place (k,l) h w ==> dest_frag p w = curve_ord l w x)
        ==> module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h (frag_add d p))) =
            module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!e. curve_lspace (k,l) (h:A->B) e SUBSET ring_carrier l`
  ASSUME_TAC THENL [SIMP_TAC[curve_lspace; SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l x IN curve_lspace (k,l) (h:A->B) p` ASSUME_TAC THENL
   [REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x IN curve_lspace (k,l) (h:A->B) (frag_neg p)` ASSUME_TAC THENL
   [REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_NEG] THEN
    ASM_SIMP_TAC[INT_ADD_RINV; INT_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_mul l (ring_inv l x)) (curve_lspace (k,l) (h:A->B) d) =
    curve_lspace (k,l) h (frag_add d p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      SUBST1_TAC(FRAG_MODULE
        `frag_add (d:(B->bool)frag) p = frag_add p d`) THEN
      MATCH_MP_TAC CURVE_LSPACE_MUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `ring_mul l x y:B` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID];
        SUBST1_TAC(FRAG_MODULE
          `(d:(B->bool)frag) = frag_add (frag_neg p) (frag_add d p)`) THEN
        MATCH_MP_TAC CURVE_LSPACE_MUL THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP CURVE_LSPACE_SUBMODULE_GENERATED th]) THEN
  MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHISM THEN
  EXISTS_TAC `ring_mul l (ring_inv l x):B->B` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] MODULE_ALGEBRA_MODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_LSPACE_SUBMODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    MODULE_HOMOMORPHISM_ALGEBRA_MODULE_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_inv l x:B`]
    MODULE_HOMOMORPHISM_ALGEBRA_MODULE_MUL) THEN
  ASM_SIMP_TAC[RING_INV; algebra_module] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_BETWEEN_SUBMODULES THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_additive_group l:B group`;
                 `\a y. ring_mul l ((h:A->B) a) y`;
                 `ring_additive_group l:B group`;
                 `\a y. ring_mul l ((h:A->B) a) y`;
                 `ring_mul l (ring_inv l x):B->B`; `ring_mul l x:B->B`]
    MODULE_ISOMORPHISM_FROM_INVERSES) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; FIELD_MUL_RINV;
                 RING_MUL_LID];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

(* ------------------------------------------------------------------------- *)
(* The dimension of L(D)                                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Linear algebra: kernels, extension degrees, finitely generated submodules *)
(* ------------------------------------------------------------------------- *)

(* a linear map to a finite-dimensional space: M is finitely generated       *)
(* when its kernel is, and dim M <= dim ker + dim N                          *)
let MODULE_HOMOMORPHISM_KERNEL_DIMENSION = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        field r /\ module r M /\ module r N /\
        module_homomorphism r (M,N) f /\ finitely_generated_module r N
        ==> (finitely_generated_module r
              (subgroup_generated (FST M) (group_kernel (FST M,FST N) f),
               SND M)
             ==> finitely_generated_module r M) /\
            (finitely_generated_module r M
             ==> module_dimension r M <=
                 module_dimension r
                  (subgroup_generated (FST M) (group_kernel (FST M,FST N) f),
                   SND M) +
                 module_dimension r N)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`;
    `f:B->C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_NOETHERIAN_RING) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`] SUBMODULE_GROUP_KERNEL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`] SUBMODULE_GROUP_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
      NOETHERIAN_MODULE_EQ_FINITELY_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                   `group_kernel (G:B group,G':C group) f`]
      NOETHERIAN_MODULE_SUBMODULE_QUOTIENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`;
        `(subgroup_generated G (group_kernel (G:B group,G':C group) f),
          (e:A->B->B))`] NOETHERIAN_MODULE_EQ_FINITELY_GENERATED) THEN
      ASM_SIMP_TAC[MODULE_SUBMODULE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `quotient_module (G:B group,e:A->B->B) (group_kernel (G,G':C group) f)`;
      `(subgroup_generated G' (group_image (G:B group,G':C group) f),
        (e':A->C->C))`]
      NOETHERIAN_MODULE_ISOMORPHIC) THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_SUBMODULE;
                 FIRST_MODULE_ISOMORPHISM_THEOREM] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NOETHERIAN_MODULE_SUBMODULE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G':C group,e':A->C->C)`]
      NOETHERIAN_MODULE_EQ_FINITELY_GENERATED) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                   `e':A->C->C`; `f:B->C`] MODULE_DIMENSION_KERNEL_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G':C group,e':A->C->C)`;
                   `group_image (G:B group,G':C group) f`]
      MODULE_DIMENSION_QUOTIENT) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN ARITH_TAC]);;

(* a finite extension has dimension its degree                               *)
let FINITE_EXTENSION_MODULE_DIMENSION = prove
 (`!k l (h:A->B).
        finite_extension (k,l) h
        ==> finitely_generated_module k (algebra_module (k,l) h) /\
            module_dimension k (algebra_module (k,l) h) =
            extension_degree (k,l) h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [finite_extension]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[GSYM FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FINITE_EXTENSION_BASIS]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `b:B->bool`]
    EXTENSION_DEGREE_EQ_CARD_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] MODULE_ALGEBRA_MODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b:B->bool`]
    MODULE_BASIS_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[algebra_module] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC MODULE_DIMENSION_EQ_CARD THEN ASM_REWRITE_TAC[]);;

(* a submodule inside a finite span is finitely generated                    *)
let FINITELY_GENERATED_SUBMODULE_SPAN = prove
 (`!r (M:B group#(A->B->B)) s b.
        noetherian_ring r /\ module r M /\ submodule r M s /\
        FINITE b /\ s SUBSET module_span r M b
        ==> finitely_generated_module r (submodule_generated r M s)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`; `b:B->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`;
                 `s:B->bool`] FINITELY_GENERATED_MODULE_SUBMODULE_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `s:B->bool`]
    MODULE_SPAN_EQ_SELF) THEN
  ASM_REWRITE_TAC[submodule_generated] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED]);;

(* a submodule of a finitely generated submodule is finitely generated       *)
let FINITELY_GENERATED_SUBMODULE_MONO = prove
 (`!r (M:B group#(A->B->B)) s t.
        noetherian_ring r /\ module r M /\ submodule r M s /\
        submodule r M t /\ s SUBSET t /\
        finitely_generated_module r (submodule_generated r M t)
        ==> finitely_generated_module r (submodule_generated r M s)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`; `t:B->bool`] THEN
  STRIP_TAC THEN MATCH_MP_TAC FINITELY_GENERATED_SUBMODULE_SPAN THEN
  UNDISCH_TAC
   `finitely_generated_module r
     (submodule_generated r (G:B group,e:A->B->B) t)` THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `t:B->bool`]
    MODULE_SPAN_EQ_SELF) THEN
  ASM_REWRITE_TAC[submodule_generated] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* L(D) and the residue map at a place                                       *)
(* ------------------------------------------------------------------------- *)

(* the k-module L(D) as a pair                                               *)
(* the carrier of the k-module L(D)                                          *)
let CURVE_LSPACE_CARRIER = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h
        ==> group_carrier
             (FST(submodule_generated k (algebra_module (k,l) h)
                   (curve_lspace (k,l) h d))) =
            curve_lspace (k,l) h d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE o
    MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[CARRIER_SUBMODULE_GENERATED; MODULE_SPAN_EQ_SELF;
               CURVE_LSPACE_SUBMODULE]);;

(* L(D - P): the elements of L(D) with ord_P y + D(P) > 0, or y = 0          *)
let CURVE_LSPACE_SUB_OF = prove
 (`!k l (h:A->B) d w.
        curve_place (k,l) h w
        ==> curve_lspace (k,l) h (frag_sub d (frag_of w)) =
            {y | y IN curve_lspace (k,l) h d /\
                 (y = ring_0 l \/ &0 < curve_ord l w y + dest_frag d w)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_lspace] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; DEST_FRAG_SUB; DEST_FRAG_OF] THEN
  X_GEN_TAC `y:B` THEN ASM_CASES_TAC `y:B = ring_0 l` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN INT_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC];
    STRIP_TAC THEN X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC]]);;

(* the residue map L(D) -> O_P/M_P, y |-> class of z y with                  *)
(* ord_P z = D(P): k-linear, kernel L(D - P), target of dimension            *)
(* deg P (Stichtenoth 1.4.8)                                                 *)
let CURVE_LSPACE_RESIDUE = prove
 (`!k l (h:A->B) d w.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        ~(curve_place_degree (k,l) h w = 0)
        ==> ?(N:(B->bool)group#(A->(B->bool)->(B->bool))) (f:B->B->bool).
              module k N /\ finitely_generated_module k N /\
              module_dimension k N = curve_place_degree (k,l) h w /\
              module_homomorphism k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d),N) f /\
              (subgroup_generated
                (FST(submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d)))
                (group_kernel
                  (FST(submodule_generated k (algebra_module (k,l) h)
                        (curve_lspace (k,l) h d)),FST N) f),
               SND(submodule_generated k (algebra_module (k,l) h)
                    (curve_lspace (k,l) h d))) =
              submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h (frag_sub d (frag_of w)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CURVE_LSPACE_SUBMODULE_GENERATED; FST;
      SND] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC
   `m = {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l w) (m:B->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `m:B->bool`] CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l w) = (w:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_PLACE_FINITE_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `m:B->bool`]
    CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `dest_frag d (w:B->bool)`] CURVE_ORD_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
    CURVE_LSPACE_SUBMODULE) THEN
  ASM_REWRITE_TAC[algebra_module; submodule] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (ring_additive_group l)
      (curve_lspace (k,l) (h:A->B) d)) = curve_lspace (k,l) h d`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_lspace (k,l) (h:A->B) d SUBSET ring_carrier l`
  ASSUME_TAC THENL [REWRITE_TAC[curve_lspace] THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN curve_lspace (k,l) (h:A->B) d ==> ring_mul l z y IN w`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
    ASM_CASES_TAC `y:B = ring_0 l` THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `z:B`;
                   `y:B`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `m:B->bool`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!a:B. a IN w
          ==> ring_coset (subring_generated l w) m a IN
              ring_carrier(quotient_ring (subring_generated l w) (m:B->bool))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated l (w:B->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `algebra_module (k,quotient_ring (subring_generated l w) m)
     (ring_coset (subring_generated l w) m o (h:A->B))` THEN
  EXISTS_TAC
   `\y:B. ring_coset (subring_generated l w) (m:B->bool) (ring_mul l z y)` THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `quotient_ring (subring_generated l w) (m:B->bool)`;
                 `ring_coset (subring_generated l w) m o (h:A->B)`]
    FINITE_EXTENSION_MODULE_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[algebra_module; FST] THEN CONJ_TAC THENL
   [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM;
                CONJUNCT2 SUBGROUP_GENERATED; RING_ADDITIVE_GROUP] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD_LDISTRIB];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (h:A->B) a IN ring_carrier l`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET; RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul l z (ring_mul l ((h:A->B) a) x) =
        ring_mul l (h a) (ring_mul l z x)`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_MUL_ASSOC; RING_MUL_SYM]; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel
     (subgroup_generated (ring_additive_group l)
       (curve_lspace (k,l) (h:A->B) d),
      ring_additive_group (quotient_ring (subring_generated l w) m))
     (\y. ring_coset (subring_generated l w) m (ring_mul l z y)) =
    curve_lspace (k,l) h (frag_sub d (frag_of w))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CURVE_LSPACE_SUB_OF] THEN
    REWRITE_TAC[group_kernel; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
    ASM_CASES_TAC `(y:B) IN curve_lspace (k,l) (h:A->B) d` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `m:B->bool`;
                   `ring_mul l z (y:B)`] RING_COSET_EQ_IDEAL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `m:B->bool`; `ring_mul l z (y:B)`]
      CURVE_PLACE_IDEAL_ORD) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `y:B = ring_0 l` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; FIELD_MUL_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `z:B`;
                   `y:B`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    REWRITE_TAC[PAIR_EQ] THEN MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN
    ASM_SIMP_TAC[CURVE_LSPACE_SUB_OF] THEN SET_TAC[]]);;

(* L(D) is finite dimensional when L(D - P) is, for deg P nonzero            *)
let CURVE_LSPACE_FINITE_STEP = prove
 (`!k l (h:A->B) d w.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        ~(curve_place_degree (k,l) h w = 0) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h (frag_sub d (frag_of w))))
        ==> finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `module k (submodule_generated k (algebra_module (k,l) (h:A->B))
     (curve_lspace (k,l) h d))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE_GENERATED THEN
    MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `w:B->bool`] CURVE_LSPACE_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:(B->bool)group#(A->(B->bool)->(B->bool))`
    (X_CHOOSE_THEN `f:B->B->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `submodule_generated k (algebra_module (k,l) (h:A->B))
      (curve_lspace (k,l) h d)`;
    `N:(B->bool)group#(A->(B->bool)->(B->bool))`; `f:B->B->bool`]
   MODULE_HOMOMORPHISM_KERNEL_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_LSPACE_DIMENSION_SUB_OF = prove
 (`!k l (h:A->B) d w.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        ~(curve_place_degree (k,l) h w = 0) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d))
        ==> module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d)) <=
            module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h (frag_sub d (frag_of w)))) +
            curve_place_degree (k,l) h w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `module k (submodule_generated k (algebra_module (k,l) (h:A->B))
     (curve_lspace (k,l) h d))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE_GENERATED THEN
    MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `w:B->bool`] CURVE_LSPACE_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:(B->bool)group#(A->(B->bool)->(B->bool))`
    (X_CHOOSE_THEN `f:B->B->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `submodule_generated k (algebra_module (k,l) (h:A->B))
      (curve_lspace (k,l) h d)`;
    `N:(B->bool)group#(A->(B->bool)->(B->bool))`; `f:B->B->bool`]
   MODULE_HOMOMORPHISM_KERNEL_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* D <= E and L(E) finite dimensional give L(D) finite dimensional           *)
let CURVE_LSPACE_FINITE_MONO = prove
 (`!k l (h:A->B) d e.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w ==> dest_frag d w <= dest_frag e w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h e))
        ==> finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITELY_GENERATED_SUBMODULE_MONO THEN
  EXISTS_TAC `curve_lspace (k,l) (h:A->B) e` THEN
  ASM_SIMP_TAC[CURVE_LSPACE_SUBMODULE; CURVE_LSPACE_MONO;
               MODULE_ALGEBRA_MODULE; FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  ASM_MESON_TAC[field_extension; FIELD_IMP_NOETHERIAN_RING]);;

let CURVE_LSPACE_FINITE = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w ==> ~(curve_place_degree (k,l) h w = 0)) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier
              (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        ==> !e. (finitely_generated_module k
                  (submodule_generated k (algebra_module (k,l) h)
                    (curve_lspace (k,l) h e))
                 ==> finitely_generated_module k
                      (submodule_generated k (algebra_module (k,l) h)
                        (curve_lspace (k,l) h (frag_add e d)))) /\
                (finitely_generated_module k
                  (submodule_generated k (algebra_module (k,l) h)
                    (curve_lspace (k,l) h e))
                 ==> finitely_generated_module k
                      (submodule_generated k (algebra_module (k,l) h)
                        (curve_lspace (k,l) h (frag_sub e d))))`
  MP_TAC THENL
   [MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FRAG_MODULE `frag_add (e:(B->bool)frag) frag_0 = e`;
                  FRAG_MODULE `frag_sub (e:(B->bool)frag) frag_0 = e`];
      MAP_EVERY X_GEN_TAC [`x:(B->bool)frag`; `y:(B->bool)frag`] THEN
      STRIP_TAC THEN X_GEN_TAC `e:(B->bool)frag` THEN
      REWRITE_TAC[FRAG_MODULE
        `frag_add (e:(B->bool)frag) (frag_sub x y) =
         frag_add (frag_sub e y) x`] THEN
      REWRITE_TAC[FRAG_MODULE
        `frag_sub (e:(B->bool)frag) (frag_sub x y) =
         frag_sub (frag_add e y) x`] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `a:B->bool` THEN DISCH_TAC THEN
      X_GEN_TAC `e:(B->bool)frag` THEN CONJ_TAC THEN DISCH_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                       `frag_add e (frag_of(a:B->bool))`; `a:B->bool`]
          CURVE_LSPACE_FINITE_STEP) THEN
        ASM_SIMP_TAC[FRAG_MODULE
          `frag_sub (frag_add (e:(B->bool)frag) (frag_of a)) (frag_of a) = e`];
        MATCH_MP_TAC CURVE_LSPACE_FINITE_MONO THEN
        EXISTS_TAC `e:(B->bool)frag` THEN
        ASM_REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN
        GEN_TAC THEN COND_CASES_TAC THEN INT_ARITH_TAC]];
    DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o SPEC `frag_0:(B->bool)frag`) THEN
    ASM_REWRITE_TAC[FRAG_MODULE `frag_add frag_0 (d:(B->bool)frag) = d`]]);;

(* ------------------------------------------------------------------------- *)
(* dim L(D2) - dim L(D1) <= deg D2 - deg D1, and dim L(D) for D >= 0         *)
(* ------------------------------------------------------------------------- *)

(* the sum of the multiplicities drops by 1 when P is removed                *)
let FRAG_SUM_SUB_OF = prove
 (`!(e:A frag) w.
        w IN frag_support e
        ==> isum (frag_support (frag_sub e (frag_of w)))
                 (dest_frag (frag_sub e (frag_of w))) =
            isum (frag_support e) (dest_frag e) - &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`dest_frag (frag_sub (e:A frag) (frag_of w))`;
                 `frag_support (frag_sub (e:A frag) (frag_of w))`;
                 `frag_support (e:A frag)`] ISUM_SUPERSET) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`e:A frag`; `frag_of(w:A)`] FRAG_SUPPORT_SUB) THEN
      REWRITE_TAC[FRAG_SUPPORT_OF] THEN ASM SET_TAC[];
      REWRITE_TAC[frag_support; IN_ELIM_THM] THEN MESON_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN
  SIMP_TAC[ISUM_SUB; FINITE_FRAG_SUPPORT; ISUM_DELTA] THEN
  ASM_REWRITE_TAC[ETA_AX]);;

(* D1 <= D2 at the places: D2 - D1 is nonnegative everywhere                 *)
let CURVE_DIVISOR_SUB_NONNEG = prove
 (`!k l (h:A->B) d1 d2.
        d1 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        d2 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag d1 w <= dest_frag d2 w)
        ==> !w. &0 <= dest_frag (frag_sub d2 d1) w`,
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[DEST_FRAG_SUB] THEN
  ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    SUBGOAL_THEN `dest_frag d1 (w:B->bool) = &0 /\ dest_frag d2 w = &0`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
    INT_ARITH_TAC]);;

let CURVE_LSPACE_DIMENSION_SUB = prove
 (`!k l (h:A->B) d1 d2.
        field_extension (k,l) h /\
        d1 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        d2 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag d1 w <= dest_frag d2 w) /\
        (!w. w IN frag_support (frag_sub d2 d1)
             ==> ~(curve_place_degree (k,l) h w = 0)) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d2))
        ==> &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d2))) -
            &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d1))) <=
            curve_divisor_degree (k,l) h d2 - curve_divisor_degree (k,l) h d1`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
  SUBGOAL_THEN
   `!n d1 d2.
      field_extension (k,l) (h:A->B) /\
      d1 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
      d2 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
      (!w. curve_place (k,l) h w ==> dest_frag d1 w <= dest_frag d2 w) /\
      (!w. w IN frag_support (frag_sub d2 d1)
           ==> ~(curve_place_degree (k,l) h w = 0)) /\
      finitely_generated_module k
       (submodule_generated k (algebra_module (k,l) h)
         (curve_lspace (k,l) h d2)) /\
      isum (frag_support (frag_sub d2 d1)) (dest_frag (frag_sub d2 d1)) = &n
      ==> &(module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d2))) -
          &(module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d1))) <=
          curve_divisor_degree (k,l) h d2 - curve_divisor_degree (k,l) h d1`
  (LABEL_TAC "ind") THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(LABEL_TAC "ih") THEN
    MAP_EVERY X_GEN_TAC [`d1:(B->bool)frag`; `d2:(B->bool)frag`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d1:(B->bool)frag`;
                   `d2:(B->bool)frag`] CURVE_DIVISOR_SUB_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_CASES_TAC `frag_sub d2 d1:(B->bool)frag = frag_0` THENL
     [FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (FRAG_MODULE
        `!x y:(B->bool)frag. frag_sub x y = frag_0 ==> x = y`)) THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `~(frag_sub d2 d1:(B->bool)frag = frag_0)` THEN
    REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY; GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `w:B->bool`) THEN
    SUBGOAL_THEN
     `frag_support (frag_sub d2 d1) SUBSET {w | curve_place (k,l) (h:A->B) w}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`d2:(B->bool)frag`; `d1:(B->bool)frag`]
        FRAG_SUPPORT_SUB) THEN
      UNDISCH_TAC
       `(d1:(B->bool)frag) IN
        group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
      THEN
      UNDISCH_TAC
       `(d2:(B->bool)frag) IN
        group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
      THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_place (k,l) (h:A->B) w /\ ~(curve_place_degree (k,l) h w = 0) /\
      &1 <= dest_frag (frag_sub d2 d1) w`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]] THEN
      UNDISCH_TAC `(w:B->bool) IN frag_support (frag_sub d2 d1)` THEN
      REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v. &0 <= dest_frag (frag_sub (frag_sub d2 d1) (frag_of w)) (v:B->bool)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(SPEC `v:B->bool`
       (ASSUME `!w:B->bool. &0 <= dest_frag (frag_sub d2 d1) w`)) THEN
      MP_TAC(ASSUME `&1 <= dest_frag (frag_sub d2 d1) (w:B->bool)`) THEN
      REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= isum (frag_support (frag_sub (frag_sub d2 d1) (frag_of w)))
                 (dest_frag (frag_sub (frag_sub d2 d1) (frag_of (w:B->bool))))`
    MP_TAC THENL
     [MATCH_MP_TAC ISUM_POS_LE THEN ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`frag_sub d2 d1:(B->bool)frag`; `w:B->bool`]
      FRAG_SUM_SUB_OF) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `n - 1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`d1:(B->bool)frag`; `frag_sub d2 (frag_of w):(B->bool)frag`]) THEN
    REWRITE_TAC[FRAG_MODULE
     `frag_sub (frag_sub d2 (frag_of w)) d1:(B->bool)frag =
      frag_sub (frag_sub d2 d1) (frag_of w)`] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [UNDISCH_TAC
         `(d2:(B->bool)frag) IN
          group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
        THEN
        REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
        MP_TAC(ISPECL [`d2:(B->bool)frag`; `frag_of(w:B->bool)`]
          FRAG_SUPPORT_SUB) THEN
        REWRITE_TAC[FRAG_SUPPORT_OF] THEN
        UNDISCH_TAC `curve_place (k,l) (h:A->B) w` THEN SET_TAC[];
        X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool` o check (fun th ->
          free_in `dest_frag (d1:(B->bool)frag)` (concl th) &&
          is_forall (concl th))) THEN
        MP_TAC(ASSUME `&1 <= dest_frag (frag_sub d2 d1) (w:B->bool)`) THEN
        REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
        X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        MP_TAC(ISPECL [`frag_sub d2 d1:(B->bool)frag`; `frag_of(w:B->bool)`]
          FRAG_SUPPORT_SUB) THEN
        REWRITE_TAC[FRAG_SUPPORT_OF] THEN ASM SET_TAC[];
        MATCH_MP_TAC CURVE_LSPACE_FINITE_MONO THEN EXISTS_TAC
            `d2:(B->bool)frag` THEN
        ASM_REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN
        GEN_TAC THEN COND_CASES_TAC THEN INT_ARITH_TAC;
        ASM_SIMP_TAC[INT_OF_NUM_SUB]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d2:(B->bool)frag`;
                   `w:B->bool`] CURVE_LSPACE_DIMENSION_SUB_OF) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF;
                GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`d1:(B->bool)frag`; `d2:(B->bool)frag`] THEN
  STRIP_TAC THEN REMOVE_THEN "ind" MATCH_MP_TAC THEN
  EXISTS_TAC
   `num_of_int(isum (frag_support (frag_sub d2 d1))
                    (dest_frag (frag_sub d2 (d1:(B->bool)frag))))` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
  MATCH_MP_TAC ISUM_POS_LE THEN REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d1:(B->bool)frag`;
                 `d2:(B->bool)frag`] CURVE_DIVISOR_SUB_NONNEG) THEN
  ASM_SIMP_TAC[]);;

let CURVE_LSPACE_DIMENSION_LE = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w ==> ~(curve_place_degree (k,l) h w = 0)) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> &0 <= dest_frag d w)
        ==> &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d))) <=
            curve_divisor_degree (k,l) h d +
            &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h frag_0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `frag_0:(B->bool)frag`;
                 `d:(B->bool)frag`] CURVE_LSPACE_DIMENSION_SUB) THEN
  REWRITE_TAC[CURVE_DIVISOR_DEGREE_0; DEST_FRAG_0;
              FRAG_MODULE `frag_sub (d:(B->bool)frag) frag_0 = d`] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CURVE_LSPACE_FINITE] THEN CONJ_TAC THENL
     [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0;
                  EMPTY_SUBSET];
      UNDISCH_TAC
       `(d:(B->bool)frag) IN
        group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
      THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
      ASM_MESON_TAC[]];
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* L(0) for l finite over k(x)                                               *)
(* ------------------------------------------------------------------------- *)

(* integral over the image of k (and 0) means algebraic over k               *)
let INTEGRAL_ELEMENT_CONSTANTS_ALGEBRAIC = prove
 (`!k l (h:A->B) y.
        field_extension (k,l) h /\
        integral_element
         (subring_generated l (ring_0 l INSERT IMAGE h (ring_carrier k)),l) I y
        ==> algebraic_over (k,l) h y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_0 l INSERT IMAGE (h:A->B) (ring_carrier k) = IMAGE h (ring_carrier k)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE `(a:B) IN s ==> a INSERT s = s`) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0 k:A` THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) subring_of l` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[GSYM INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
   [GSYM(CONJUNCT1(SPEC_ALL I_O_ID))] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_TRANS THEN
  EXISTS_TAC `subring_generated l (IMAGE (h:A->B) (ring_carrier k))` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ; SUBSET_REFL] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `IMAGE (h:A->B) (ring_carrier k)`]
      RING_HOMOMORPHISM_INCLUSION) THEN
    REWRITE_TAC[GSYM I_DEF];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ; SUBSET_REFL]]);;

let CURVE_LSPACE_ZERO_FINITE = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h frag_0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier l /\ (!w. curve_place (k,l) (h:A->B) w ==> z IN w)
        ==> algebraic_over (k,l) h z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_CONSTANTS_ALGEBRAIC
       THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_INTEGRAL_ADJOIN_OF_PLACES THEN
    EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `?w. curve_place (k,l) (h:A->B) w` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `w:B->bool`) THEN
    MATCH_MP_TAC CURVE_LSPACE_FINITE_STEP THEN EXISTS_TAC `w:B->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
        CURVE_ORD_EQ_1) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`;
                     `t:B`] CURVE_PLACE_DEGREE_BOUND) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; ARITH_TAC] THEN
      SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `curve_ord l w (t:B) = &1` THEN
        ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
        ASM_REWRITE_TAC[]] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
          CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
        DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                       `ring_inv l t:B`] CURVE_PLACE_ORD_NONNEG) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
          CURVE_ORD_INV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC];
      MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_SIMP_TAC[MODULE_SUBMODULE_GENERATED; CURVE_LSPACE_CARRIER] THEN
      SUBGOAL_THEN
       `curve_lspace (k,l) (h:A->B) (frag_sub frag_0 (frag_of w)) =
        {ring_0 l}`
       (fun th -> REWRITE_TAC[th; FINITE_SING]) THEN
      ASM_SIMP_TAC[CURVE_LSPACE_SUB_OF] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_SING; curve_lspace; DEST_FRAG_0;
                  INT_ADD_RID] THEN
      X_GEN_TAC `y:B` THEN ASM_CASES_TAC `y:B = ring_0 l` THEN
      ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
      SUBGOAL_THEN `algebraic_over (k,l) (h:A->B) y` ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
        MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
          CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`]
        CURVE_ORD_ALGEBRAIC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
      ASM_MESON_TAC[INT_LT_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (k,l) (h:A->B) x` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `finite_extension (k,l) (h:A->B)` MP_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1(SPEC_ALL I_O_ID))] THEN
    MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN
    EXISTS_TAC
     `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[finite_extension] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC FINITELY_GENERATED_SUBMODULE_SPAN THEN EXISTS_TAC `b:B->bool`
      THEN
  ASM_SIMP_TAC[MODULE_SPAN_ALGEBRA_MODULE; CURVE_LSPACE_SUBMODULE;
               FIELD_IMP_NOETHERIAN_RING] THEN
  REWRITE_TAC[curve_lspace] THEN SET_TAC[]);;
