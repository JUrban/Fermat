(* ========================================================================= *)
(* cbd_bad_eulerpoincare.ml -- the matching functions at the non-split bad   *)
(* places of GL2 (Langlands-Tunnell): the Euler-Poincare function of GL2 of  *)
(* a local field and its orbital                                             *)
(* integrals (E1 to E3 below).                                               *)
(*                                                                           *)
(* Setting: a local field rk in the sense of ANT/local_fields.ml with an     *)
(* absolute value fk (local_field_absolute_value rk fk of cbd_bad_defs.ml),  *)
(* O = local_integers rk, K = GL2(O), I = gl2_iwahori_subgroup rk (the       *)
(* elements of K with lower left entry in the maximal ideal), q the          *)
(* cardinality of the residue field, and                                     *)
(*   gl2_euler_poincare_fn rk = 1_K - ((q + 1) / 2) 1_I.                     *)
(*                                                                           *)
(* Main theorems:                                                            *)
(*  GL2_EULER_POINCARE_TEST_FN  the function is locally constant with        *)
(*    compact support on GL2(rk).                                            *)
(*  GL2_EULER_POINCARE_ELLIPTIC  for c in GL2(rk) with nonsquare             *)
(*    discriminant and |det c| = 1, every orbital integral of the function   *)
(*    at c (Haar measures muk of GL2(rk), nu1 of the centralizer) is         *)
(*    muk(K) / nu1{x in the centralizer : |det x| in {1,|t|}}, t a           *)
(*    uniformizer.                                                           *)
(*  GL2_EULER_POINCARE_HYPERBOLIC  for regular c with square discriminant    *)
(*    every orbital integral of the function at c is 0.                      *)
(*                                                                           *)
(* Proofs. Everything about O, its maximal ideal and its units is read off   *)
(* the absolute value (CBDEP_ABS_FACTS, from the statements of               *)
(* cbd_bad_localpair.ml):                                                    *)
(* K is the set of g with entries of absolute value <= 1 and |det g| = 1     *)
(* (CBDEP_GL2_INTEGERS), I its subset with |g_21| < 1 (CBDEP_IWAHORI).       *)
(*  E1. I is K minus the preimage of the unit sphere under g |-> g_21, so    *)
(*    open and closed, hence compact; the function is a sum of two           *)
(*    indicator functions of compact open sets.                              *)
(*  The tree. The lattice and tree theorems of the tree are used at R = O,   *)
(*    K = rk, h = I (CBDEP_LOCAL_DVR). K is the set of elements with         *)
(*    |det| = 1 that fix the standard vertex v0 (CBDEP_INTEGERS_FIX_         *)
(*    STANDARD, CBDEP_STANDARD_STABILIZER, from LATTICE_VERTEX_FIXED_UNIT_   *)
(*    DET_STABLE), an element that fixes v0 has determinant of even          *)
(*    valuation (LATTICE_VERTEX_ORBITAL_PARITY), and I is the stabilizer in  *)
(*    K of the vertex diag(1,t) v0 (CBDEP_STANDARD_EDGE_STABILIZER). So the  *)
(*    cosets k I in K are the neighbours of v0: the index is q + 1           *)
(*    (CBDEP_IWAHORI_INDEX) and muk(K) = (q + 1) muk(I).                     *)
(*  E2. The function is 1_K + a 1_I with a = -(q + 1)/2; orbital integrals   *)
(*    are additive (ORBITAL_INTEGRAL_ADD_LOCAL_FIELD), and                   *)
(*    the orbital integral of 1_U at an elliptic c is muk(U) times the       *)
(*    number of cosets x U, |det x| in {1,|t|}, with x^-1 c x in U, divided  *)
(*    by the measure of the window of the centralizer                        *)
(*    (ORBITAL_INTEGRAL_ELLIPTIC_COUNT). For U = K these cosets are the      *)
(*    fixed vertices                                                         *)
(*    of c (CBDEP_FIXED_VERTEX_COSETS), for U = I the ordered pairs of       *)
(*    adjacent fixed vertices (CBDEP_FIXED_DART_COSETS). The fixed set V is  *)
(*    finite and not empty (GL2_ELLIPTIC_FIXED_OR_SWAP) and                  *)
(*    convex, so it has 2 (#V - 1) such pairs (GRAPH_TREE_CONVEX_INNER_      *)
(*    HAS_SIZE): the value is (muk(K) #V - ((q+1)/2) muk(I) 2 (#V - 1)) / .. *)
(*    = muk(K) / ..                                                          *)
(*  E3. By conjugation c is diagonal, so its centralizer H lies in the upper *)
(*    triangular group B. Orbital integrals of 1_U are sums over             *)
(*    representatives of the double cosets H y U that meet the conjugates of *)
(*    c in U (TWISTED_ORBITAL_INTEGRAL_COSET_SUM_SCALED, with                *)
(*    uniqueness). For U = K there are representatives S in B (GL2_SPLIT_    *)
(*    CONJUGATE_INTEGRAL_FINITE, Iwasawa); then S and S nu, nu = [[0,1],     *)
(*    [t,0]], are representatives for U = I with the same stabilizers        *)
(*    (CBDEP_IWAHORI_REPRESENTATIVES): G = B I u B nu I by the bottom row,   *)
(*    nu normalizes I, and b' nu = b u is impossible for b', b in B and u in *)
(*    I. So O(1_I) / muk(I) = 2 O(1_K) / muk(K), and the integral is         *)
(*    O(1_K) (1 - (q + 1) muk(I) / muk(K)) = 0.                              *)
(*                                                                           *)
(* The first sections hold the general lemmas.                               *)
(*                                                                           *)
(* Loading: besides the files on the non-split bad places,                   *)
(* cbd_inert_elliptic.ml (of the files on the inert unramified places) for   *)
(* the fixed vertices of elliptic elements.                                  *)
(* ========================================================================= *)

let cbd_bad_eulerpoincare_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_bad_defs.ml";;
type_invention_error := false;;
needs "FLT/twistedsum.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_localpair.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_descent.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_orbcalc.ml";;
type_invention_error := false;;
needs "FLT/cbd_inert_elliptic.ml";;
type_invention_error := true;;

let cbd_bad_eulerpoincare_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Tools: the clauses of GENERAL_LINEAR_GROUP for the identity, the inverse  *)
(* and the product; ring identities and group identities; images with the    *)
(* same fibres.                                                              *)
(* ------------------------------------------------------------------------- *)

let cbdep_gl_id,cbdep_gl_inv,cbdep_gl_mul =
  let ths = CONJUNCTS GENERAL_LINEAR_GROUP in
  el 1 ths,el 2 ths,el 3 ths;;

(* A goal that is a ring identity, or an implication from ring equations to  *)
(* a ring equation, by RING_RULE; the carrier conditions by simplification.  *)
let cbdep_ring_tac ths : tactic =
  W(fun (asl,w) ->
    let th = RING_RULE w in
    MATCH_ACCEPT_TAC th ORELSE
    (MATCH_MP_TAC th THEN
     ASM_SIMP_TAC(ths @ [RING_0; RING_1; RING_NEG; RING_ADD; RING_SUB;
                         RING_MUL; RING_POW; RING_OF_NUM; RING_INV])));;

(* Group identities, with the carrier conditions among the assumptions.      *)
let cbdep_group_tac : tactic =
  W(fun (asl,w) ->
    let th = GROUP_RULE w in
    MATCH_ACCEPT_TAC th ORELSE
    (MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC));;

(* IMAGE f s HAS_SIZE n from IMAGE g s HAS_SIZE n, when f and g have the     *)
(* same fibres on s (the types are instantiated from the two functions).     *)
let cbdep_same_fibres_tac g : tactic =
  W(fun (asl,w) ->
    let f = rand(rator(lhand w)) in
    MATCH_MP_TAC(ISPECL [f; g] HAS_SIZE_IMAGE_SAME_FIBRES));;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Group actions and subgroups. (Library/grouptheory.ml)                     *)
(* ------------------------------------------------------------------------- *)

let CBDEP_GROUP_ACTION_EQ = prove
 (`!G s (a:A->X->X) g h x.
     group_action G s a /\ g IN group_carrier G /\ h IN group_carrier G /\
     x IN s
     ==> (a g x = a h x <=> a (group_mul G (group_inv G g) h) x = x)`,
  REWRITE_TAC[group_action] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_inv G (g:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A->X->X) h x IN s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `g:A`] GROUP_MUL_LINV) THEN
  MP_TAC(ISPECL [`G:A group`; `g:A`] GROUP_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`group_inv G (g:A)`; `h:A`; `x:X`] th) THEN
    MP_TAC(SPECL [`group_inv G (g:A)`; `g:A`; `x:X`] th) THEN
    MP_TAC(SPECL [`g:A`; `group_inv G (g:A)`; `(a:A->X->X) h x`] th)) THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `x:X` th) THEN MP_TAC(SPEC `(a:A->X->X) h x` th)) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

(* Conjugates and fixed vertices.                                            *)
let CBDEP_CONJ_FIXES = prove
 (`!G s (a:A->X->X) x c v.
     group_action G s a /\ x IN group_carrier G /\ c IN group_carrier G /\
     v IN s
     ==> (a (group_mul G (group_inv G x) (group_mul G c x)) v = v <=>
          a c (a x v) = a x v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `s:X->bool`; `a:A->X->X`; `x:A`; `group_mul G c x:A`;
    `v:X`] CBDEP_GROUP_ACTION_EQ) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:A`; `x:A`; `v:X`] o
    CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [group_action]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_ACCEPT_TAC EQ_SYM_EQ);;

let CBDEP_SUBGROUP_BIINVARIANT = prove
 (`!G (u:A->bool) g u1 u2.
     u subgroup_of G /\ g IN group_carrier G /\ u1 IN u /\ u2 IN u
     ==> (group_mul G (group_mul G u1 g) u2 IN u <=> g IN u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u1:A) IN group_carrier G /\ u2 IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `g:A = group_mul G (group_inv G u1)
              (group_mul G (group_mul G (group_mul G u1 g) u2)
                 (group_inv G u2))`
    SUBST1_TAC THENL [cbdep_group_tac; ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[]]);;

(* In a group: from n z = k n we get n^-1 (k n) = z.                         *)
let CBDEP_GROUP_CONJ_OF_INTERTWINE = prove
 (`!G (n:A) k z.
     n IN group_carrier G /\ k IN group_carrier G /\ z IN group_carrier G /\
     group_mul G n z = group_mul G k n
     ==> group_mul G (group_inv G n) (group_mul G k n) = z`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Real numbers. (special purpose)                                           *)
(* ------------------------------------------------------------------------- *)

(* a b < 1 for 0 <= a < 1 and 0 <= b <= 1.                                   *)
let CBDEP_REAL_MUL_LT_1 = prove
 (`!a b:real. &0 <= a /\ a < &1 /\ &0 <= b /\ b <= &1 ==> a * b < &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `&1`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* The window {1, q}: a ratio that is an even power of q is 1.               *)
let CBDEP_WINDOW_RATIO = prove
 (`!(q:real) (a:real) (b:real) (k:int).
     &0 < q /\ q < &1 /\ (a = &1 \/ a = q) /\ (b = &1 \/ b = q) /\
     (&2:int) divides k /\ b = a * q zpow k
     ==> q zpow k = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  SUBGOAL_THEN `~(q = &0) /\ ~(q = &1)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(k:int = &1) /\ ~(k:int = -- &1)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(&2:int) divides k` THEN
    REWRITE_TAC[GSYM(CONJUNCT1 INT_REM_2_DIVIDES)] THEN
    DISCH_TAC THEN CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q zpow k = q) /\ ~(q zpow k = inv q)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`q:real`; `k:int`; `&1:int`] REAL_ZPOW_INJ_GEN) THEN
    MP_TAC(SPECL [`q:real`; `k:int`; `-- &1:int`] REAL_ZPOW_INJ_GEN) THEN
    ASM_REWRITE_TAC[REAL_ZPOW_1; REAL_ZPOW_NEG] THEN SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(a:real) = &1 \/ a = q` THEN STRIP_TAC THEN
  UNDISCH_TAC `(b:real) = &1 \/ b = q` THEN STRIP_TAC THEN
  UNDISCH_TAC `(b:real) = a * q zpow k` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`~(q zpow k = q)`; `~(q zpow k = inv q)`; `~(q = &0)`] THEN
  SPEC_TAC(`q zpow k`,`z:real`) THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Sums of vectors. (Multivariate/vectors.ml)                                *)
(* ------------------------------------------------------------------------- *)

(* A sum over s and a sum over s and its image under an injective map g    *)
(* that vanish term by term.                                                 *)
let CBDEP_VSUM_UNION_IMAGE_EQ_0 = prove
 (`!(f1:A->real^N) (f2:A->real^N) (g:A->A) s.
     FINITE s /\ DISJOINT s (IMAGE g s) /\
     (!x y. x IN s /\ y IN s /\ g x = g y ==> x = y) /\
     (!x. x IN s ==> f1 x + f2 x + f2 (g x) = vec 0)
     ==> vsum s f1 + vsum (s UNION IMAGE g s) f2 = vec 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "zero")))) THEN
  MP_TAC(ISPECL [`f2:A->real^N`; `s:A->bool`; `IMAGE (g:A->A) s`]
    VSUM_UNION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`g:A->A`; `f2:A->real^N`; `s:A->bool`] VSUM_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "inj" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`f2:A->real^N`; `(f2:A->real^N) o (g:A->A)`; `s:A->bool`] VSUM_ADD) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`f1:A->real^N`; `\x:A. (f2:A->real^N) x + (f2 o (g:A->A)) x`;
    `s:A->bool`] VSUM_ADD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[o_THM] THEN
  USE_THEN "zero" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two by two matrices: entries, upper triangular matrices, diag(1,t)        *)
(* and nu = [[0,1],[t,0]]. (Library/matrix_groups.ml)                        *)
(* ------------------------------------------------------------------------- *)

let CBDEP_RING_MATRIX_MAP_I = prove
 (`!m:A^N^M. ring_matrix_map I m = m`,
  REWRITE_TAC[I_DEF; RING_MATRIX_MAP_ID]);;

let CBDEP_GL2_ENTRIES = prove
 (`!(r:A ring) (g:A^2^2).
     g IN group_carrier(general_linear_group r)
     ==> g$1$1 IN ring_carrier r /\ g$1$2 IN ring_carrier r /\
         g$2$1 IN ring_carrier r /\ g$2$2 IN ring_carrier r`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2;
              RING_MAT2_COMPONENT] THEN
  SIMP_TAC[]);;

let CBDEP_GL2_INV_ENTRY_21 = prove
 (`!(r:A ring) (g:A^2^2).
     g IN group_carrier(general_linear_group r)
     ==> (ring_matrix_inv r g)$2$1 =
         ring_mul r (ring_inv r (ring_matrix_det r g)) (ring_neg r (g$2$1))`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  SIMP_TAC[RING_MATRIX_INV_MAT2; RING_MATRIX_DET_MAT2;
           RING_MAT2_COMPONENT]);;

let CBDEP_UPPER_MUL = prove
 (`!(r:A ring) (x:A^2^2) (y:A^2^2).
     x IN group_carrier(general_linear_group r) /\
     y IN group_carrier(general_linear_group r) /\
     x$2$1 = ring_0 r
     ==> (group_mul (general_linear_group r) x y)$2$1 =
         ring_mul r (x$2$2) (y$2$1) /\
         (group_mul (general_linear_group r) x y)$2$2 =
         ring_mul r (x$2$2) (y$2$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A^2^2`] CBDEP_GL2_ENTRIES) THEN
  MP_TAC(ISPECL [`r:A ring`; `y:A^2^2`] CBDEP_GL2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  REWRITE_TAC[cbdep_gl_mul] THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A^2^2`; `y:A^2^2`] RING_MATRIX_MUL_2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_2_COMPONENTS] THEN
    ASM_MESON_TAC[RING_0];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_MUL]);;

let CBDEP_UPPER_INV = prove
 (`!(r:A ring) (x:A^2^2).
     x IN group_carrier(general_linear_group r) /\ x$2$1 = ring_0 r
     ==> (group_inv (general_linear_group r) x)$2$1 = ring_0 r`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[cbdep_gl_inv; CBDEP_GL2_INV_ENTRY_21] THEN
  SIMP_TAC[RING_NEG_0; RING_MUL_RZERO; RING_INV; RING_MATRIX_DET]);;

(* An invertible upper triangular matrix has nonzero diagonal entries.       *)
let CBDEP_UPPER_DIAGONAL_NONZERO = prove
 (`!(r:A ring) (x:A^2^2).
     field r /\ x IN group_carrier(general_linear_group r) /\
     x$2$1 = ring_0 r
     ==> ~(x$1$1 = ring_0 r) /\ ~(x$2$2 = ring_0 r)`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2;
              RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ring_unit r (ring_sub r (ring_mul r a d) (ring_mul r b c):A)` THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL;
               INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  SIMP_TAC[DE_MORGAN_THM]);;

let CBDEP_DIAG_NU_IN_GL2 = prove
 (`!(r:A ring) t.
     field r /\ t IN ring_carrier r /\ ~(t = ring_0 r)
     ==> ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) t IN
         group_carrier(general_linear_group r) /\
         ring_mat2 (ring_0 r) (ring_1 r) t (ring_0 r) IN
         group_carrier(general_linear_group r)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; FIELD_UNIT;
               RING_SUB; RING_MUL] THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_SUB_RZERO; RING_0;
               RING_SUB_LZERO; RING_MUL; RING_1; RING_NEG_EQ_0]);;

(* Right multiplication by nu: the bottom row (p,q) becomes (q t,p).         *)
let CBDEP_MUL_NU_ENTRIES = prove
 (`!(r:A ring) t (x:A^2^2).
     t IN ring_carrier r /\ x IN group_carrier(general_linear_group r)
     ==> (ring_matrix_mul r x
            (ring_mat2 (ring_0 r) (ring_1 r) t (ring_0 r)))$2$1 =
         ring_mul r (x$2$2) t /\
         (ring_matrix_mul r x
            (ring_mat2 (ring_0 r) (ring_1 r) t (ring_0 r)))$2$2 = x$2$1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A^2^2`] CBDEP_GL2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `x:A^2^2`;
    `ring_mat2 (ring_0 r) (ring_1 r) (t:A) (ring_0 r)`]
   RING_MATRIX_MUL_2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_2_COMPONENTS; RING_MAT2_COMPONENT; RING_0;
                    RING_1];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL_RID;
               RING_MUL]);;

let CBDEP_MAT2_DIAG_INTERTWINE = prove
 (`!(r:A ring) t a b c d.
     field r /\ t IN ring_carrier r /\ ~(t = ring_0 r) /\
     a IN ring_carrier r /\ b IN ring_carrier r /\
     c IN ring_carrier r /\ d IN ring_carrier r
     ==> ring_matrix_mul r
           (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) t)
           (ring_mat2 a (ring_mul r b t) (ring_mul r c (ring_inv r t)) d) =
         ring_matrix_mul r (ring_mat2 a b c d)
           (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) t) /\
         ring_sub r (ring_mul r a d)
           (ring_mul r (ring_mul r b t) (ring_mul r c (ring_inv r t))) =
         ring_sub r (ring_mul r a d) (ring_mul r b c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_INV] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
  UNDISCH_TAC `ring_mul r t (ring_inv r t) = ring_1 r:A` THEN
  cbdep_ring_tac[]);;

let CBDEP_MAT2_NU_INTERTWINE = prove
 (`!(r:A ring) t a b c d.
     field r /\ t IN ring_carrier r /\ ~(t = ring_0 r) /\
     a IN ring_carrier r /\ b IN ring_carrier r /\
     c IN ring_carrier r /\ d IN ring_carrier r
     ==> ring_matrix_mul r (ring_mat2 (ring_0 r) (ring_1 r) t (ring_0 r))
           (ring_mat2 d (ring_mul r c (ring_inv r t)) (ring_mul r t b) a) =
         ring_matrix_mul r (ring_mat2 a b c d)
           (ring_mat2 (ring_0 r) (ring_1 r) t (ring_0 r)) /\
         ring_sub r (ring_mul r d a)
           (ring_mul r (ring_mul r c (ring_inv r t)) (ring_mul r t b)) =
         ring_sub r (ring_mul r a d) (ring_mul r b c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_INV] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
  UNDISCH_TAC `ring_mul r t (ring_inv r t) = ring_1 r:A` THEN
  cbdep_ring_tac[]);;

(* The centralizer of a diagonal matrix with different eigenvalues is upper  *)
(* triangular.                                                               *)
let CBDEP_DIAGONAL_CENTRALIZER_UPPER = prove
 (`!(r:A ring) l1 l2 (x:A^2^2).
     field r /\ l1 IN ring_carrier r /\ l2 IN ring_carrier r /\ ~(l1 = l2) /\
     ring_mat2 l1 (ring_0 r) (ring_0 r) l2 IN
     group_carrier(general_linear_group r) /\
     x IN group_centralizer (general_linear_group r)
            {ring_mat2 l1 (ring_0 r) (ring_0 r) l2}
     ==> x$2$1 = ring_0 r`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`general_linear_group r:(A^2^2)group`;
    `ring_mat2 (l1:A) (ring_0 r) (ring_0 r) l2`;
    `ring_mat2 (a:A) b c d`] CBDOI_IN_GROUP_CENTRALIZER_SING) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; cbdep_gl_mul] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ] THEN
  DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN `~(ring_sub r l1 l2:A = ring_0 r)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add r (ring_mul r c l1) (ring_mul r d (ring_0 r)):A =
    ring_add r (ring_mul r (ring_0 r) a) (ring_mul r l2 c)
    ==> ring_mul r c (ring_sub r l1 l2) = ring_0 r`
  MP_TAC THENL [cbdep_ring_tac[]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_SUB] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Regular elements and orbital integrals. (FLT/archadelic.ml,               *)
(* FLT/cbd_bad_orbcalc.ml)                                                   *)
(* ------------------------------------------------------------------------- *)

let CBDEP_NONSQUARE_IMP_REGULAR = prove
 (`!(r:A ring) (c:A^2^2).
     field r /\
     ~(?x. x IN ring_carrier r /\
           ring_pow r x 2 =
           ring_sub r (ring_pow r (ring_matrix_trace r c) 2)
             (ring_mul r (ring_of_num r 4) (ring_matrix_det r c)))
     ==> gl2_regular_semisimple r c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gl2_regular_semisimple] THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_POW; RING_MUL; RING_OF_NUM;
               RING_MATRIX_DET; RING_MATRIX_TRACE_IN_CARRIER] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[] THEN EXISTS_TAC `ring_0 r:A` THEN
  ASM_REWRITE_TAC[RING_0] THEN
  SIMP_TAC[RING_POW_2; RING_0; RING_MUL_LZERO]);;

(* The orbital integral of a constant times an indicator function.           *)
let CBDEP_ORBITAL_INTEGRAL_SCALE = prove
 (`!G top (c:A) mu nu (s:A->bool) a w.
     c IN group_carrier G /\ measure_carrier mu SUBSET group_carrier G /\
     ~(a = &0) /\
     is_orbital_integral_on G top c mu nu
       (\x. if x IN s then Cx a else Cx(&0)) w
     ==> is_orbital_integral_on G top c mu nu
           (\x. if x IN s then Cx(&1) else Cx(&0)) (w / Cx a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IS_ORBITAL_INTEGRAL_ON_TWISTED] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `\x:A. x`; `c:A`; `mu:A measure_space`;
    `nu:A measure_space`; `\x:A. Cx a`;
    `\x:A. if x IN s then Cx(&1) else Cx(&0)`; `w:complex`]
   TWISTED_ORBITAL_INTEGRAL_INVARIANT_MULTIPLIER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\x:A. Cx a * (if x IN s then Cx(&1) else Cx(&0))) =
      (\x. if x IN s then Cx a else Cx(&0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO];
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[CX_INJ] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Local fields: the valuation ring as a discrete valuation ring with        *)
(* field of fractions through I. (ANT/local_fields.ml; the last lemma        *)
(* FLT/orbscalar.ml)                                                         *)
(* ------------------------------------------------------------------------- *)

let CBDEP_LOCAL_DVR = prove
 (`!(rk:A ring) t.
     local_field rk /\ local_uniformizer rk t
     ==> field rk /\
         DVR(local_integers rk) /\
         field_of_fractions (local_integers rk,rk) (I:A->A) /\
         ring_homomorphism (local_integers rk,rk) (I:A->A) /\
         ring_irreducible (local_integers rk) t /\
         FINITE(ring_carrier(quotient_ring (local_integers rk)
                  (ideal_generated (local_integers rk) {t}))) /\
         adically_complete (local_integers rk)
           (ideal_generated (local_integers rk) {t})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `rk:A ring` LOCAL_FIELD_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `rk:A ring` FIELD_OF_FRACTIONS_LOCAL_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] LOCAL_UNIFORMIZER_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `local_uniformizer (rk:A ring) t` THEN
  REWRITE_TAC[local_uniformizer] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MAXIMAL_IDEAL_SING_IMP_IRREDUCIBLE THEN
  ASM_REWRITE_TAC[LOCAL_INTEGERS_OPERATIONS]);;

let CBDEP_LOCAL_RESIDUE = prove
 (`!(rk:A ring) t.
     local_uniformizer rk t
     ==> quotient_ring (local_integers rk)
           (ideal_generated (local_integers rk) {t}) =
         local_residue_field rk`,
  SIMP_TAC[local_uniformizer; local_residue_field]);;

(* GL2(O) is the tree's set of integral units.                              *)
let CBDEP_GL2_INTEGERS_UNITS = prove
 (`!rk:A ring.
     local_field rk
     ==> integral_units_set rk (ring_carrier(local_integers rk)) =
         group_carrier(general_linear_group(local_integers rk):
                       (A^2^2)group) /\
         IMAGE (ring_matrix_map (I:A->A))
           (group_carrier(general_linear_group(local_integers rk):
                          (A^2^2)group)) =
         group_carrier(general_linear_group(local_integers rk))`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; CBDEP_RING_MATRIX_MAP_I] THEN
    MESON_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`local_integers (rk:A ring)`; `rk:A ring`; `I:A->A`]
    INTEGRAL_UNITS_SET_IMAGE_EQ) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_OF_FRACTIONS_LOCAL_INTEGERS) THEN
    DISCH_THEN(MP_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    SIMP_TAC[];
    ASM_REWRITE_TAC[IMAGE_I; LOCAL_INTEGERS_SUBRING_GENERATED]]);;

(* ========================================================================= *)
(* The absolute value; GL2(O) and the Iwahori subgroup.                      *)
(* ========================================================================= *)

let CBDEP_ABS_FACTS = prove
 (`!(rk:A ring) (fk:A->real) t.
     local_field_absolute_value rk fk /\ local_uniformizer rk t
     ==> field rk /\ local_field rk /\
         nonarchimedean_absolute_value rk fk /\ absolute_value rk fk /\
         t IN ring_carrier rk /\ ~(t = ring_0 rk) /\
         &0 < fk t /\ fk t < &1 /\
         fk(ring_0 rk) = &0 /\ fk(ring_1 rk) = &1 /\
         (!x. x IN ring_carrier(local_integers rk) <=>
              x IN ring_carrier rk /\ fk x <= &1) /\
         (!x. x IN local_maximal_ideal rk <=>
              x IN ring_carrier rk /\ fk x < &1) /\
         (!x. ring_unit (local_integers rk) x <=>
              x IN ring_carrier rk /\ fk x = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`]
    LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`]
    LOCAL_FIELD_ABSOLUTE_VALUE_UNIFORMIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier rk` ASSUME_TAC THENL
   [UNDISCH_TAC `local_uniformizer (rk:A ring) t` THEN
    REWRITE_TAC[local_uniformizer] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fk:A->real) (ring_0 rk) = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(t:A = ring_0 rk)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&0 < (fk:A->real) (ring_0 rk)` THEN
    ASM_REWRITE_TAC[REAL_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fk:A->real) (ring_1 rk) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. ring_unit (local_integers rk) x <=>
          x IN ring_carrier rk /\ fk x = &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN
    REWRITE_TAC[ring_unit; LOCAL_INTEGERS_OPERATIONS] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
        (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `x:A`; `y:A`]
        ABSOLUTE_VALUE_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `x:A`]
        ABSOLUTE_VALUE_POS) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(fk:A->real) x`; `(fk:A->real) y`; `&1`]
        REAL_LE_LMUL) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
      SUBGOAL_THEN `~(x:A = ring_0 rk)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `(fk:A->real) (ring_0 rk) = &1` THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      EXISTS_TAC `ring_inv rk (x:A)` THEN
      ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; ABSOLUTE_VALUE_INV] THEN
      REWRITE_TAC[REAL_INV_1; REAL_LE_REFL]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* The value group is discrete; the absolute value through the valuation.    *)
let CBDEP_ABS_DISCRETE = prove
 (`!(rk:A ring) (fk:A->real) t x.
     local_field_absolute_value rk fk /\ local_uniformizer rk t /\
     x IN ring_carrier rk
     ==> (fk x < &1 <=> fk x <= fk t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`]
    LOCAL_FIELD_ABSOLUTE_VALUE_UNIFORMIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A` o el 3 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[]);;

let CBDEP_ABS_VALUATION = prove
 (`!(rk:A ring) (fk:A->real) t x.
     local_field_absolute_value rk fk /\ local_uniformizer rk t /\
     x IN ring_carrier rk /\ ~(x = ring_0 rk)
     ==> fk x = fk t zpow (local_valuation rk x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`]
    LOCAL_FIELD_ABSOLUTE_VALUE_UNIFORMIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A` o el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[]);;

(* The same without a uniformizer.                                           *)
let CBDEP_ABS_FACTS0 = prove
 (`!(rk:A ring) (fk:A->real).
     local_field_absolute_value rk fk
     ==> field rk /\ local_field rk /\
         nonarchimedean_absolute_value rk fk /\ absolute_value rk fk /\
         fk(ring_0 rk) = &0 /\ fk(ring_1 rk) = &1 /\
         (!x. x IN ring_carrier rk ==> &0 <= fk x) /\
         (!x. x IN ring_carrier rk /\ fk x = &1 ==> ~(x = ring_0 rk)) /\
         (!x. x IN ring_carrier(local_integers rk) <=>
              x IN ring_carrier rk /\ fk x <= &1) /\
         (!x. x IN local_maximal_ideal rk <=>
              x IN ring_carrier rk /\ fk x < &1) /\
         (!x. ring_unit (local_integers rk) x <=>
              x IN ring_carrier rk /\ fk x = &1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`]
    LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 1 o CONJUNCTS) THEN DISCH_TAC THEN
  MP_TAC(ISPEC `rk:A ring` LOCAL_UNIFORMIZER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:A`) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`] CBDEP_ABS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
    EXISTS_TAC `rk:A ring` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(fk:A->real) (ring_0 rk) = &1` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let CBDEP_ABS_UNIFORMIZER_MUL = prove
 (`!(rk:A ring) (fk:A->real) t.
     local_field_absolute_value rk fk /\ local_uniformizer rk t
     ==> !x. x IN ring_carrier rk
             ==> (fk(ring_mul rk x (ring_inv rk t)) <= &1 <=> fk x < &1) /\
                 (fk(ring_mul rk t x) < &1 <=> fk x <= &1) /\
                 (fk x <= &1 ==> fk(ring_mul rk t x) <= &1) /\
                 (fk x <= &1 ==> fk(ring_mul rk x t) <= &1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`] CBDEP_ABS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= (fk:A->real) x` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `rk:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`; `x:A`]
    CBDEP_ABS_DISCRETE) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`; `ring_mul rk t x:A`]
    CBDEP_ABS_DISCRETE) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV; RING_INV] THEN
  REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
  MP_TAC(SPECL [`(fk:A->real) x`; `&1`; `(fk:A->real) t`]
    REAL_LE_LMUL_EQ) THEN
  ASM_REWRITE_TAC[REAL_MUL_RID] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`(fk:A->real) t`; `(fk:A->real) x`; `&1`] REAL_LE_LMUL) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`(fk:A->real) t`; `(fk:A->real) x`; `&1`] REAL_LE_LMUL) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let CBDEP_MAT2_IN_GL2_INTEGERS = prove
 (`!(rk:A ring) (fk:A->real).
     local_field_absolute_value rk fk
     ==> !a b c d.
           ring_mat2 a b c d IN
           group_carrier(general_linear_group(local_integers rk)) <=>
           a IN ring_carrier rk /\ b IN ring_carrier rk /\
           c IN ring_carrier rk /\ d IN ring_carrier rk /\
           fk a <= &1 /\ fk b <= &1 /\ fk c <= &1 /\ fk d <= &1 /\
           fk(ring_sub rk (ring_mul rk a d) (ring_mul rk b c)) = &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_ABS_FACTS0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; ring_sub;
              LOCAL_INTEGERS_OPERATIONS] THEN
  ASM_REWRITE_TAC[] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_NEG]);;

let CBDEP_GL2_INTEGERS = prove
 (`!(rk:A ring) (fk:A->real).
     local_field_absolute_value rk fk
     ==> !g:A^2^2.
           g IN group_carrier(general_linear_group(local_integers rk)) <=>
           g IN group_carrier(general_linear_group rk) /\
           fk(g$1$1) <= &1 /\ fk(g$1$2) <= &1 /\
           fk(g$2$1) <= &1 /\ fk(g$2$2) <= &1 /\
           fk(ring_matrix_det rk g) = &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_ABS_FACTS0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_MAT2_IN_GL2_INTEGERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; FIELD_UNIT; RING_SUB; RING_MUL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL];
    UNDISCH_TAC
     `(fk:A->real) (ring_matrix_det rk (ring_mat2 a b c d)) = &1` THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2]]);;

(* The two directions as implications (safe to use with ASM_REWRITE_TAC).    *)
let CBDEP_GL2_INTEGERS_IMP = prove
 (`!(rk:A ring) (fk:A->real) (g:A^2^2).
     local_field_absolute_value rk fk /\
     g IN group_carrier(general_linear_group(local_integers rk))
     ==> g IN group_carrier(general_linear_group rk) /\
         g$1$1 IN ring_carrier rk /\ g$1$2 IN ring_carrier rk /\
         g$2$1 IN ring_carrier rk /\ g$2$2 IN ring_carrier rk /\
         fk(g$1$1) <= &1 /\ fk(g$1$2) <= &1 /\
         fk(g$2$1) <= &1 /\ fk(g$2$2) <= &1 /\
         fk(ring_matrix_det rk g) = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_GL2_INTEGERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDEP_GL2_ENTRIES THEN
  ASM_REWRITE_TAC[]);;

let CBDEP_GL2_INTEGERS_INTRO = prove
 (`!(rk:A ring) (fk:A->real) (g:A^2^2).
     local_field_absolute_value rk fk /\
     g IN group_carrier(general_linear_group rk) /\
     fk(g$1$1) <= &1 /\ fk(g$1$2) <= &1 /\
     fk(g$2$1) <= &1 /\ fk(g$2$2) <= &1 /\
     fk(ring_matrix_det rk g) = &1
     ==> g IN group_carrier(general_linear_group(local_integers rk))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_GL2_INTEGERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let CBDEP_IWAHORI = prove
 (`!(rk:A ring) (fk:A->real).
     local_field_absolute_value rk fk
     ==> !g:A^2^2.
           g IN gl2_iwahori_subgroup rk <=>
           g IN group_carrier(general_linear_group(local_integers rk)) /\
           fk(g$2$1) < &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `g:A^2^2` THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_ABS_FACTS0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[gl2_iwahori_subgroup; IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `(g:A^2^2) IN group_carrier(general_linear_group(local_integers rk))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(g:A^2^2)$2$1 IN ring_carrier rk`
   (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`local_integers (rk:A ring)`; `g:A^2^2`]
    CBDEP_GL2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* An upper triangular element of GL2(O) lies in the Iwahori subgroup.       *)
let CBDEP_UPPER_INTEGERS_IWAHORI = prove
 (`!(rk:A ring) (fk:A->real) (g:A^2^2).
     local_field_absolute_value rk fk /\ g$2$1 = ring_0 rk
     ==> (g IN gl2_iwahori_subgroup rk <=>
          g IN group_carrier(general_linear_group(local_integers rk)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_ABS_FACTS0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[REAL_LT_01]);;

(* The lower right entry of an element of the Iwahori subgroup is not 0.     *)
let CBDEP_IWAHORI_ENTRY_22 = prove
 (`!(rk:A ring) (fk:A->real) (u:A^2^2).
     local_field_absolute_value rk fk /\ u IN gl2_iwahori_subgroup rk
     ==> ~(u$2$2 = ring_0 rk)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_ABS_FACTS0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_MAT2_IN_GL2_INTEGERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC
   `(fk:A->real)
    (ring_sub rk (ring_mul rk a (ring_0 rk)) (ring_mul rk b c)) = &1` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_LZERO; RING_MUL;
               ABSOLUTE_VALUE_NEG; ABSOLUTE_VALUE_MUL] THEN
  MP_TAC(SPECL [`(fk:A->real) c`; `(fk:A->real) b`] CBDEP_REAL_MUL_LT_1) THEN
  ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* E1: the Iwahori subgroup is a compact open subgroup; the                  *)
(* Euler-Poincare function is a test function, the sum of two                *)
(* indicator functions.                                                      *)
(* ========================================================================= *)

let CBDEP_IWAHORI_SUBGROUP = prove
 (`!(rk:A ring) (fk:A->real).
     local_field_absolute_value rk fk
     ==> gl2_iwahori_subgroup rk SUBSET
         group_carrier(general_linear_group(local_integers rk):(A^2^2)group) /\
         gl2_iwahori_subgroup rk subgroup_of
         (general_linear_group rk:(A^2^2)group)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN
  REWRITE_TAC[subgroup_of; SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ksub")
   (CONJUNCTS_THEN2 (LABEL_TAC "kid")
     (CONJUNCTS_THEN2 (LABEL_TAC "kinv") (LABEL_TAC "kmul")))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_ABS_FACTS0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "ksub" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL [USE_THEN "kid" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[cbdep_gl_id; RING_MATRIX_1_MAT2; RING_MAT2_COMPONENT] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A^2^2` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `x:A^2^2`]
      CBDEP_GL2_INTEGERS_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "kinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[cbdep_gl_inv; CBDEP_GL2_INV_ENTRY_21] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV; ABSOLUTE_VALUE_NEG;
                 RING_INV; RING_NEG; RING_MATRIX_DET] THEN
    ASM_REWRITE_TAC[REAL_INV_1; REAL_MUL_LID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A^2^2`; `y:A^2^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `x:A^2^2`]
    CBDEP_GL2_INTEGERS_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `y:A^2^2`]
    CBDEP_GL2_INTEGERS_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [USE_THEN "kmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[cbdep_gl_mul] THEN
  MP_TAC(ISPECL [`rk:A ring`; `x:A^2^2`; `y:A^2^2`] RING_MATRIX_MUL_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MATRIX_2_COMPONENTS]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`;
    `ring_mul rk ((x:A^2^2)$2$1) ((y:A^2^2)$1$1):A`;
    `ring_mul rk ((x:A^2^2)$2$2) ((y:A^2^2)$2$1):A`]
   NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
  ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL] THEN
  MP_TAC(SPECL [`(fk:A->real) ((x:A^2^2)$2$1)`;
                `(fk:A->real) ((y:A^2^2)$1$1)`] CBDEP_REAL_MUL_LT_1) THEN
  MP_TAC(SPECL [`(fk:A->real) ((y:A^2^2)$2$1)`;
                `(fk:A->real) ((x:A^2^2)$2$2)`] CBDEP_REAL_MUL_LT_1) THEN
  ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

let CBDEP_IWAHORI_OPEN_COMPACT = prove
 (`!(rk:A ring) (fk:A->real).
     local_field_absolute_value rk fk
     ==> open_in (general_linear_topology rk
                    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
                 (gl2_iwahori_subgroup rk) /\
         closed_in (general_linear_topology rk
                    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
                 (gl2_iwahori_subgroup rk) /\
         compact_in (general_linear_topology rk
                    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
                 (gl2_iwahori_subgroup rk)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_ABS_FACTS0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`]
    CLOPEN_IN_NONARCHIMEDEAN_UNIT_SPHERE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] ABSOLUTE_VALUE_METRIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `mtopology(absolute_value_metric (rk:A ring) fk)`;
    `2`; `1`]
   (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
  ASM_REWRITE_TAC[TOPSPACE_MTOPOLOGY; DIMINDEX_2; ARITH] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `gl2_iwahori_subgroup (rk:A ring) =
    group_carrier(general_linear_group(local_integers rk):(A^2^2)group) DIFF
    {g:A^2^2 | g IN topspace(general_linear_topology rk
                  (mtopology(absolute_value_metric rk fk))) /\
               (\g:A^2^2. g$2$1) g IN
               {x | x IN ring_carrier rk /\ fk x = &1}}`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[EXTENSION; th]) THEN
    X_GEN_TAC `g:A^2^2` THEN
    REWRITE_TAC[IN_DIFF; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_CASES_TAC
     `(g:A^2^2) IN
      group_carrier(general_linear_group(local_integers rk))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `g:A^2^2`]
      CBDEP_GL2_INTEGERS_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_DIFF THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `mtopology(absolute_value_metric (rk:A ring) fk)` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CLOSED_IN_DIFF THEN CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `mtopology(absolute_value_metric (rk:A ring) fk)` THEN
      ASM_REWRITE_TAC[]];
    DISCH_TAC THEN MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC
     `group_carrier(general_linear_group(local_integers rk):(A^2^2)group)` THEN
    ASM_REWRITE_TAC[SUBSET_DIFF]]);;

(* The function as a sum of two indicator functions.                         *)
let CBDEP_EULER_POINCARE_FN_SPLIT = prove
 (`!(rk:A ring) (fk:A->real).
     local_field_absolute_value rk fk
     ==> gl2_euler_poincare_fn rk =
         (\g:A^2^2.
            (if g IN group_carrier(general_linear_group(local_integers rk))
             then Cx(&1) else Cx(&0)) +
            (if g IN gl2_iwahori_subgroup rk
             then Cx(--((&(CARD(ring_carrier(local_residue_field rk))) + &1)
                        / &2))
             else Cx(&0)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  REWRITE_TAC[gl2_euler_poincare_fn; FUN_EQ_THM] THEN
  X_GEN_TAC `g:A^2^2` THEN
  ASM_CASES_TAC `(g:A^2^2) IN gl2_iwahori_subgroup rk` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `g:A^2^2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM CX_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[COMPLEX_ADD_RID] THEN
    COND_CASES_TAC THEN REWRITE_TAC[]]);;

let GL2_EULER_POINCARE_TEST_FN = prove
 (`!(rk:A ring) (fk:A->real).
     local_field_absolute_value rk fk
     ==> is_test_fn_on
           (general_linear_topology rk
              (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
           (gl2_euler_poincare_fn rk)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI_OPEN_COMPACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`]
    CBDEP_EULER_POINCARE_FN_SPLIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC IS_TEST_FN_ON_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC CBDOI_IS_TEST_FN_ON_INDICATOR THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[]);;

(* An orbital integral of the Euler-Poincare function is the sum of orbital  *)
(* integrals of the two indicator functions.                                 *)
let CBDEP_EULER_POINCARE_SPLIT_INTEGRAL = prove
 (`!(rk:A ring) (fk:A->real) (muk:(A^2^2)measure_space)
    (nu1:(A^2^2)measure_space) (c:A^2^2) (v:complex).
     local_field_absolute_value rk fk /\
     haar_measure (general_linear_group rk:(A^2^2)group)
       (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) muk /\
     c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
     gl2_regular_semisimple rk c /\
     haar_measure
       (subgroup_generated (general_linear_group rk:(A^2^2)group)
          (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
       (subtopology
          (general_linear_topology rk
             (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
          (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
       nu1 /\
     is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
       (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
       c muk nu1 (gl2_euler_poincare_fn rk) v
     ==> ?v1 v2.
           is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
             (general_linear_topology rk
                (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
             c muk nu1
             (\g. if g IN
                     group_carrier(general_linear_group(local_integers rk))
                  then Cx(&1) else Cx(&0)) v1 /\
           is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
             (general_linear_topology rk
                (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
             c muk nu1
             (\g. if g IN gl2_iwahori_subgroup rk
                  then Cx(--((&(CARD(ring_carrier(local_residue_field rk))) +
                              &1) / &2))
                  else Cx(&0)) v2 /\
           v = v1 + v2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI_OPEN_COMPACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`]
    CBDEP_EULER_POINCARE_FN_SPLIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
    `nu1:(A^2^2)measure_space`; `c:A^2^2`;
    `\g:A^2^2. if g IN
                  group_carrier(general_linear_group(local_integers rk))
               then Cx(&1) else Cx(&0)`;
    `\g:A^2^2. if g IN gl2_iwahori_subgroup rk
               then Cx(--((&(CARD(ring_carrier(local_residue_field rk))) +
                           &1) / &2))
               else Cx(&0)`;
    `v:complex`]
   ORBITAL_INTEGRAL_ADD_LOCAL_FIELD) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC CBDOI_IS_TEST_FN_ON_INDICATOR THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The tree of the local field: stabilizers of the standard vertex and       *)
(* of the standard edge, representatives in the window, the index of         *)
(* the Iwahori subgroup.                                                     *)
(* ========================================================================= *)

let CBDEP_IWAHORI_DIAG_CONJ = prove
 (`!(rk:A ring) (fk:A->real) t (k:A^2^2).
     local_field_absolute_value rk fk /\ local_uniformizer rk t /\
     k IN group_carrier(general_linear_group(local_integers rk))
     ==> (group_mul (general_linear_group rk)
            (group_inv (general_linear_group rk)
               (ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) t))
            (group_mul (general_linear_group rk) k
               (ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) t)) IN
          group_carrier(general_linear_group(local_integers rk)) <=>
          k IN gl2_iwahori_subgroup rk)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`] CBDEP_ABS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`]
    CBDEP_ABS_UNIFORMIZER_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "um")] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_MAT2_IN_GL2_INTEGERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "kch")] THEN
  UNDISCH_TAC
   `ring_mat2 (a:A) b c d IN
    group_carrier(general_linear_group(local_integers rk))` THEN
  USE_THEN "kch" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`; `a:A`; `b:A`; `c:A`; `d:A`]
    CBDEP_MAT2_DIAG_INTERTWINE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_DIAG_NU_IN_GL2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_unit rk (ring_sub rk (ring_mul rk a d) (ring_mul rk b c):A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_MUL] THEN
    DISCH_THEN(fun th ->
      UNDISCH_TAC
       `(fk:A->real)
        (ring_sub rk (ring_mul rk a d) (ring_mul rk b c)) = &1` THEN
      REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (a:A) b c d IN group_carrier(general_linear_group rk) /\
    ring_mat2 a (ring_mul rk b t) (ring_mul rk c (ring_inv rk t)) d IN
    group_carrier(general_linear_group rk)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MUL; RING_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group rk:(A^2^2)group`;
    `ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) (t:A)`;
    `ring_mat2 (a:A) b c d`;
    `ring_mat2 (a:A) (ring_mul rk b t) (ring_mul rk c (ring_inv rk t)) d`]
   CBDEP_GROUP_CONJ_OF_INTERTWINE) THEN
  ASM_REWRITE_TAC[cbdep_gl_mul] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
  USE_THEN "kch" (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV]);;

(* GL2(O) fixes the standard vertex.                                         *)
let CBDEP_INTEGERS_FIX_STANDARD = prove
 (`!(rk:A ring) (fk:A->real) (g:A^2^2).
     local_field_absolute_value rk fk /\
     g IN group_carrier(general_linear_group(local_integers rk))
     ==> lattice_vertex_action rk g
           (standard_lattice_vertex (local_integers rk,rk) I) =
         standard_lattice_vertex (local_integers rk,rk) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_ABS_FACTS0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPEC `rk:A ring` LOCAL_UNIFORMIZER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:A`) THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_LOCAL_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `g:A^2^2`]
    CBDEP_GL2_INTEGERS_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC LATTICE_VERTEX_ACTION_STANDARD_INTEGRAL THEN
  EXISTS_TAC `ring_matrix_det rk (g:A^2^2)` THEN
  ASM_REWRITE_TAC[IMAGE_I; I_THM; DIMINDEX_2; FORALL_1_2_2;
                  RING_MATRIX_DET]);;

(* An element of GL2(k) that fixes the standard vertex and has a determinant *)
(* of absolute value 1 lies in GL2(O).                                       *)
let CBDEP_STANDARD_STABILIZER = prove
 (`!(rk:A ring) (fk:A->real) (g:A^2^2).
     local_field_absolute_value rk fk /\
     g IN group_carrier(general_linear_group rk) /\
     lattice_vertex_action rk g
       (standard_lattice_vertex (local_integers rk,rk) I) =
     standard_lattice_vertex (local_integers rk,rk) I /\
     fk(ring_matrix_det rk g) = &1
     ==> g IN group_carrier(general_linear_group(local_integers rk))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_ABS_FACTS0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPEC `rk:A ring` LOCAL_UNIFORMIZER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:A`) THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_LOCAL_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`local_integers (rk:A ring)`; `rk:A ring`; `I:A->A`; `t:A`; `g:A^2^2`;
    `ring_matrix_det rk (g:A^2^2)`;
    `standard_lattice (local_integers (rk:A ring),rk) (I:A->A)`]
   LATTICE_VERTEX_FIXED_UNIT_DET_STABLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE; I_THM; RING_MATRIX_DET;
                 IN_FIXED_VERTEX_SET; GSYM standard_lattice_vertex;
                 STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `g:A^2^2`]
    CBDEP_GL2_INTEGERS_INTRO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> (g:A^2^2)$i$j IN ring_carrier(local_integers rk)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rk:A ring`; `g:A^2^2`; `i:num`; `j:num`]
      RING_MATRIX_VECTOR_MUL_BASIS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[DIMINDEX_2] THEN
      UNDISCH_TAC `(g:A^2^2) IN group_carrier(general_linear_group rk)` THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_matrix_vector_mul rk (g:A^2^2) (ring_vector_basis rk j) IN
      standard_lattice (local_integers rk,rk) (I:A->A)`
    MP_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN
      MATCH_MP_TAC RING_VECTOR_BASIS_IN_STANDARD_LATTICE THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_STANDARD_LATTICE; IMAGE_I] THEN
      SUBGOAL_THEN `i = 1 \/ i = 2` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    REWRITE_TAC[FORALL_1_2_2] THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* The absolute value of the determinant of an element that fixes the        *)
(* standard vertex is an even power of that of a uniformizer.                *)
let CBDEP_STANDARD_FIXED_DET = prove
 (`!(rk:A ring) (fk:A->real) t (g:A^2^2).
     local_field_absolute_value rk fk /\ local_uniformizer rk t /\
     g IN group_carrier(general_linear_group rk) /\
     lattice_vertex_action rk g
       (standard_lattice_vertex (local_integers rk,rk) I) =
     standard_lattice_vertex (local_integers rk,rk) I
     ==> ?k. (&2:int) divides k /\ fk(ring_matrix_det rk g) = fk t zpow k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`] CBDEP_ABS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_LOCAL_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_matrix_det rk (g:A^2^2) = ring_0 rk)` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:A^2^2) IN group_carrier(general_linear_group rk)` THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP; FIELD_UNIT] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `local_valuation rk (ring_matrix_det rk (g:A^2^2))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CBDEP_ABS_VALUATION THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET]] THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`; `ring_matrix_det rk (g:A^2^2)`]
    LOCAL_UNIFORMIZER_FACTORIZATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MATRIX_DET]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC (fun fac ->
    MP_TAC(ISPECL
     [`local_integers (rk:A ring)`; `rk:A ring`; `I:A->A`; `t:A`;
      `g:A^2^2`; `local_valuation rk (ring_matrix_det rk (g:A^2^2))`;
      `u:A`]
     LATTICE_VERTEX_ORBITAL_PARITY) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[I_THM] THEN ACCEPT_TAC fac;
      ALL_TAC]))) THEN
  DISCH_THEN(MP_TAC o SPEC
    `standard_lattice_vertex (local_integers (rk:A ring),rk) (I:A->A)` o
    CONJUNCT1) THEN
  ASM_SIMP_TAC[IN_FIXED_VERTEX_SET;
               STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES]);;

(* Every element of GL2(k) acts on the vertices as an element whose          *)
(* determinant has absolute value 1 or that of a uniformizer.                *)
let CBDEP_WINDOW_REPRESENTATIVE = prove
 (`!(rk:A ring) (fk:A->real) t (g:A^2^2).
     local_field_absolute_value rk fk /\ local_uniformizer rk t /\
     g IN group_carrier(general_linear_group rk)
     ==> ?x. x IN group_carrier(general_linear_group rk) /\
             (fk(ring_matrix_det rk x) = &1 \/
              fk(ring_matrix_det rk x) = fk t) /\
             !v. v IN lattice_vertices (local_integers rk,rk) I
                 ==> lattice_vertex_action rk x v =
                     lattice_vertex_action rk g v`,
  let tail k =
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`; k]
      ABSOLUTE_VALUE_ZPOW_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(ring_matrix_scalar rk a:A^2^2) IN
      group_carrier(general_linear_group rk)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR; FIELD_UNIT];
      ALL_TAC] THEN
    EXISTS_TAC
     `group_mul (general_linear_group rk)
        (ring_matrix_scalar rk a:A^2^2) g` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL];
      MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDOI_GL2_ABS_DET) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        MP_TAC(ISPECL [`ring_matrix_scalar rk a:A^2^2`; `g:A^2^2`]
          (CONJUNCT1 th)) THEN
        MP_TAC(SPEC `a:A` (CONJUNCT2(CONJUNCT2 th)))) THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `~((fk:A->real) t zpow m = &0)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_ZPOW_LT THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
        filter (fun th -> is_eq(concl th) &&
                          type_of(lhs(concl th)) = `:real`)) THEN
      CONV_TAC REAL_FIELD;
      X_GEN_TAC `v:(A^2->bool)->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[cbdep_gl_mul] THEN
      MP_TAC(ISPECL
       [`local_integers (rk:A ring)`; `rk:A ring`; `I:A->A`;
        `ring_matrix_scalar rk a:A^2^2`; `g:A^2^2`;
        `v:(A^2->bool)->bool`] LATTICE_VERTEX_ACTION_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`local_integers (rk:A ring)`; `rk:A ring`; `I:A->A`; `a:A`;
        `lattice_vertex_action rk (g:A^2^2) (v:(A^2->bool)->bool)`]
       LATTICE_VERTEX_ACTION_SCALAR) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN
      MATCH_MP_TAC LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES THEN
      ASM_REWRITE_TAC[]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`] CBDEP_ABS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_LOCAL_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_matrix_det rk (g:A^2^2) = ring_0 rk)` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:A^2^2) IN group_carrier(general_linear_group rk)` THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP; FIELD_UNIT] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`;
                 `ring_matrix_det rk (g:A^2^2)`] CBDEP_ABS_VALUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MATRIX_DET]; ALL_TAC] THEN
  ABBREV_TAC `m = local_valuation rk (ring_matrix_det rk (g:A^2^2))` THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`(fk:A->real) t`; `m:int`] CBDOI_ZPOW_WINDOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k1:int` (X_CHOOSE_THEN `k2:int`
   (X_CHOOSE_THEN `e1:real` (X_CHOOSE_THEN `e2:real`
     STRIP_ASSUME_TAC)))) THENL
   [tail `k1:int`; tail `k2:int`]);;

(* The stabilizer in GL2(O) of the vertex diag(1,t) v0 is the Iwahori        *)
(* subgroup.                                                                 *)
let CBDEP_STANDARD_EDGE_STABILIZER = prove
 (`!(rk:A ring) (fk:A->real) t (k:A^2^2).
     local_field_absolute_value rk fk /\ local_uniformizer rk t /\
     k IN group_carrier(general_linear_group(local_integers rk))
     ==> (lattice_vertex_action rk k
            (lattice_vertex_action rk
               (ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) t)
               (standard_lattice_vertex (local_integers rk,rk) I)) =
          lattice_vertex_action rk
            (ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) t)
            (standard_lattice_vertex (local_integers rk,rk) I) <=>
          k IN gl2_iwahori_subgroup rk)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`] CBDEP_ABS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_LOCAL_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_DIAG_NU_IN_GL2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `k:A^2^2`]
    CBDEP_GL2_INTEGERS_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `standard_lattice_vertex (local_integers (rk:A ring),rk) (I:A->A) IN
    lattice_vertices (local_integers rk,rk) I /\
    group_action (general_linear_group rk:(A^2^2)group)
      (lattice_vertices (local_integers rk,rk) (I:A->A))
      (lattice_vertex_action rk)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
                 GROUP_ACTION_LATTICE_VERTEX_ACTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`local_integers (rk:A ring)`; `rk:A ring`; `I:A->A`; `k:A^2^2`;
    `ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) (t:A)`;
    `standard_lattice_vertex (local_integers (rk:A ring),rk) (I:A->A)`]
   LATTICE_VERTEX_ACTION_MUL) THEN
  ASM_REWRITE_TAC[GSYM cbdep_gl_mul] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ] THEN
  MP_TAC(ISPECL
   [`general_linear_group rk:(A^2^2)group`;
    `lattice_vertices (local_integers (rk:A ring),rk) (I:A->A)`;
    `lattice_vertex_action (rk:A ring)`;
    `ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) (t:A)`;
    `group_mul (general_linear_group rk) (k:A^2^2)
       (ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) (t:A))`;
    `standard_lattice_vertex (local_integers (rk:A ring),rk) (I:A->A)`]
   CBDEP_GROUP_ACTION_EQ) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`; `k:A^2^2`]
    CBDEP_IWAHORI_DIAG_CONJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group rk)
      (group_inv (general_linear_group rk)
         (ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) (t:A)))
      (group_mul (general_linear_group rk) (k:A^2^2)
         (ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) t)) IN
    group_carrier(general_linear_group rk)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC CBDEP_STANDARD_STABILIZER THEN
    EXISTS_TAC `fk:A->real` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) (t:A)`;
      `k:A^2^2`] CBDOI_GL_CONJ_TRACE_DET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CBDEP_INTEGERS_FIX_STANDARD THEN
    EXISTS_TAC `fk:A->real` THEN ASM_REWRITE_TAC[]]);;

(* The index of the Iwahori subgroup in GL2(O) is q + 1: the cosets          *)
(* correspond to the neighbours of the standard vertex.                      *)
let CBDEP_IWAHORI_INDEX = prove
 (`!(rk:A ring) (fk:A->real).
     local_field_absolute_value rk fk
     ==> {left_coset (general_linear_group rk) x (gl2_iwahori_subgroup rk) |
          x | x IN group_carrier(general_linear_group(local_integers rk))}
         HAS_SIZE (CARD(ring_carrier(local_residue_field rk)) + 1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_ABS_FACTS0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPEC `rk:A ring` LOCAL_UNIFORMIZER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:A`) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`] CBDEP_ABS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_LOCAL_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_LOCAL_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_DIAG_NU_IN_GL2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN
  REWRITE_TAC[subgroup_of; SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ksub")
   (CONJUNCTS_THEN2 (LABEL_TAC "kid")
     (CONJUNCTS_THEN2 (LABEL_TAC "kinv") (LABEL_TAC "kmul")))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `standard_lattice_vertex (local_integers (rk:A ring),rk) (I:A->A) IN
    lattice_vertices (local_integers rk,rk) I /\
    group_action (general_linear_group rk:(A^2^2)group)
      (lattice_vertices (local_integers rk,rk) (I:A->A))
      (lattice_vertex_action rk) /\
    graph_action (general_linear_group rk:(A^2^2)group)
      (lattice_vertices (local_integers rk,rk) (I:A->A))
      (bruhat_tits_edges (local_integers rk,rk) (I:A->A))
      (lattice_vertex_action rk)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
                 GROUP_ACTION_LATTICE_VERTEX_ACTION;
                 GRAPH_ACTION_BRUHAT_TITS_EDGES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lattice_vertex_action rk
      (ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) (t:A))
      (standard_lattice_vertex (local_integers rk,rk) I) IN
    lattice_vertices (local_integers rk,rk) (I:A->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`local_integers (rk:A ring)`; `rk:A ring`; `I:A->A`; `t:A`;
    `ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) ((I:A->A) t)`;
    `\x:A. ring_mat2 ((I:A->A) x) (ring_1 rk) (ring_1 rk) (ring_0 rk)`]
   BRUHAT_TITS_ADJACENT_STANDARD_VERTEX) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[I_THM] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    LABEL_TAC "nbr" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  GEN_REWRITE_TAC LAND_CONV [SIMPLE_IMAGE] THEN
  cbdep_same_fibres_tac
   `\x:A^2^2. lattice_vertex_action rk x
      (lattice_vertex_action rk
        (ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) (t:A))
        (standard_lattice_vertex (local_integers rk,rk) I))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A^2^2`; `y:A^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:A^2^2) IN group_carrier(general_linear_group rk) /\
      (y:A^2^2) IN group_carrier(general_linear_group rk)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "ksub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`general_linear_group rk:(A^2^2)group`;
      `gl2_iwahori_subgroup (rk:A ring)`;
      `x:A^2^2`; `y:A^2^2`] LEFT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group rk:(A^2^2)group`;
      `lattice_vertices (local_integers (rk:A ring),rk) (I:A->A)`;
      `lattice_vertex_action (rk:A ring)`; `x:A^2^2`; `y:A^2^2`;
      `lattice_vertex_action rk
        (ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) (t:A))
        (standard_lattice_vertex (local_integers rk,rk) I)`]
     CBDEP_GROUP_ACTION_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CBDEP_STANDARD_EDGE_STABILIZER THEN
    EXISTS_TAC `fk:A->real` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "kmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "kinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x:A^2^2. lattice_vertex_action rk x
             (lattice_vertex_action rk
               (ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) (t:A))
               (standard_lattice_vertex (local_integers rk,rk) I)))
          (group_carrier(general_linear_group(local_integers rk))) =
    graph_neighbors (bruhat_tits_edges (local_integers rk,rk) (I:A->A))
      (standard_lattice_vertex (local_integers rk,rk) I)`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC BRUHAT_TITS_STANDARD_NEIGHBOURS_HAS_SIZE THEN
    ASM_REWRITE_TAC[]] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE; IN_GRAPH_NEIGHBORS] THEN
  X_GEN_TAC `y:(A^2->bool)->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:A^2^2`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`general_linear_group rk:(A^2^2)group`;
      `lattice_vertices (local_integers (rk:A ring),rk) (I:A->A)`;
      `bruhat_tits_edges (local_integers (rk:A ring),rk) (I:A->A)`;
      `lattice_vertex_action (rk:A ring)`; `x:A^2^2`;
      `standard_lattice_vertex (local_integers (rk:A ring),rk) (I:A->A)`;
      `lattice_vertex_action rk
        (ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) (t:A))
        (standard_lattice_vertex (local_integers rk,rk) I)`]
     GRAPH_ACTION_EDGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "ksub" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `x:A^2^2`]
      CBDEP_INTEGERS_FIX_STANDARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    DISCH_TAC THEN
    USE_THEN "nbr" (MP_TAC o SPEC `y:(A^2->bool)->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `s0:A` (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)))
    THENL
     [EXISTS_TAC `group_id (general_linear_group rk):A^2^2` THEN
      CONJ_TAC THENL [ALL_TAC; USE_THEN "kid" ACCEPT_TAC] THEN
      CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_action]) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      EXISTS_TAC `ring_mat2 (s0:A) (ring_1 rk) (ring_1 rk) (ring_0 rk)` THEN
      SUBGOAL_THEN
       `ring_mat2 (s0:A) (ring_1 rk) (ring_1 rk) (ring_0 rk) IN
        group_carrier(general_linear_group(local_integers rk))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`]
          CBDEP_MAT2_IN_GL2_INTEGERS) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LID; RING_1; RING_0;
                     RING_SUB_LZERO; ABSOLUTE_VALUE_NEG] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      MP_TAC(ISPECL
       [`local_integers (rk:A ring)`; `rk:A ring`; `I:A->A`;
        `ring_mat2 (s0:A) (ring_1 rk) (ring_1 rk) (ring_0 rk)`;
        `ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) (t:A)`;
        `standard_lattice_vertex (local_integers (rk:A ring),rk) (I:A->A)`]
       LATTICE_VERTEX_ACTION_MUL) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "ksub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* The Haar measure of GL2(O) is q + 1 times that of the Iwahori subgroup.   *)
let CBDEP_IWAHORI_MEASURE = prove
 (`!(rk:A ring) (fk:A->real) (muk:(A^2^2)measure_space).
     local_field_absolute_value rk fk /\
     haar_measure (general_linear_group rk:(A^2^2)group)
       (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) muk
     ==> measure_value muk
           (group_carrier(general_linear_group(local_integers rk):
                          (A^2^2)group)) =
         (&(CARD(ring_carrier(local_residue_field rk))) + &1) *
         measure_value muk (gl2_iwahori_subgroup rk)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI_OPEN_COMPACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI_INDEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[HAS_SIZE] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`general_linear_group rk:(A^2^2)group`;
    `general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology`;
    `muk:(A^2^2)measure_space`; `gl2_iwahori_subgroup (rk:A ring)`;
    `group_carrier(general_linear_group(local_integers rk):(A^2^2)group)`]
   CBDOI_HAAR_MEASURE_COSET_UNION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `group_carrier(general_linear_group(local_integers rk):(A^2^2)group)
      subgroup_of general_linear_group rk` THEN
    REWRITE_TAC[subgroup_of] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `gl2_iwahori_subgroup (rk:A ring) SUBSET
      group_carrier(general_linear_group(local_integers rk):(A^2^2)group)` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD]);;

(* ========================================================================= *)
(* E2: elliptic elements.                                                    *)
(* ========================================================================= *)

(* Two elements of the window that move the standard vertex to the same      *)
(* vertex differ by an element of GL2(O).                                    *)
let CBDEP_WINDOW_QUOTIENT_INTEGRAL = prove
 (`!(rk:A ring) (fk:A->real) t (x:A^2^2) (y:A^2^2).
     local_field_absolute_value rk fk /\ local_uniformizer rk t /\
     x IN group_carrier(general_linear_group rk) /\
     y IN group_carrier(general_linear_group rk) /\
     (fk(ring_matrix_det rk x) = &1 \/ fk(ring_matrix_det rk x) = fk t) /\
     (fk(ring_matrix_det rk y) = &1 \/ fk(ring_matrix_det rk y) = fk t) /\
     lattice_vertex_action rk
       (group_mul (general_linear_group rk)
          (group_inv (general_linear_group rk) x) y)
       (standard_lattice_vertex (local_integers rk,rk) I) =
     standard_lattice_vertex (local_integers rk,rk) I
     ==> group_mul (general_linear_group rk)
           (group_inv (general_linear_group rk) x) y IN
         group_carrier(general_linear_group(local_integers rk))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "wx") (CONJUNCTS_THEN2 (LABEL_TAC "wy")
       ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`] CBDEP_ABS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC
   `w:A^2^2 = group_mul (general_linear_group rk)
                (group_inv (general_linear_group rk) x) y` THEN
  SUBGOAL_THEN `(w:A^2^2) IN group_carrier(general_linear_group rk)`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MATCH_MP_TAC CBDEP_STANDARD_STABILIZER THEN
  EXISTS_TAC `fk:A->real` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`; `w:A^2^2`]
    CBDEP_STANDARD_FIXED_DET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDEP_WINDOW_RATIO THEN
  MAP_EVERY EXISTS_TAC
   [`(fk:A->real) (ring_matrix_det rk (x:A^2^2))`;
    `(fk:A->real) (ring_matrix_det rk (y:A^2^2))`] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "wx" (fun th -> REWRITE_TAC[th]) THEN
  REMOVE_THEN "wy" (fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> is_eq(concl th) &&
              can (term_match [] `(a:real) zpow (b:int)`)
                  (rand(concl th)))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDOI_GL2_ABS_DET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o ISPECL [`x:A^2^2`; `w:A^2^2`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "w" THEN
  CONV_TAC SYM_CONV THEN cbdep_group_tac);;

(* The cosets x GL2(O) in the window that conjugate c into GL2(O), and the   *)
(* fixed vertices of c.                                                      *)
let CBDEP_FIXED_VERTEX_COSETS = prove
 (`!(rk:A ring) (fk:A->real) (c:A^2^2) t n.
     local_field_absolute_value rk fk /\ local_uniformizer rk t /\
     c IN group_carrier(general_linear_group rk) /\
     fk(ring_matrix_det rk c) = &1 /\
     fixed_vertex_set (local_integers rk,rk) I c HAS_SIZE n
     ==> {left_coset (general_linear_group rk) x
            (group_carrier(general_linear_group(local_integers rk))) |
          x | x IN group_carrier(general_linear_group rk) /\
              (fk(ring_matrix_det rk x) = &1 \/
               fk(ring_matrix_det rk x) = fk t) /\
              group_mul (general_linear_group rk)
                (group_inv (general_linear_group rk) x)
                (group_mul (general_linear_group rk) c x) IN
              group_carrier(general_linear_group(local_integers rk))}
         HAS_SIZE n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`] CBDEP_ABS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_LOCAL_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 4 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `standard_lattice_vertex (local_integers (rk:A ring),rk) (I:A->A) IN
    lattice_vertices (local_integers rk,rk) I /\
    group_action (general_linear_group rk:(A^2^2)group)
      (lattice_vertices (local_integers rk,rk) (I:A->A))
      (lattice_vertex_action rk)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
                 GROUP_ACTION_LATTICE_VERTEX_ACTION];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [SIMPLE_IMAGE_GEN] THEN
  cbdep_same_fibres_tac
   `\x:A^2^2. lattice_vertex_action rk x
      (standard_lattice_vertex (local_integers rk,rk) I)` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A^2^2`; `y:A^2^2`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`general_linear_group rk:(A^2^2)group`;
      `group_carrier(general_linear_group(local_integers rk):(A^2^2)group)`;
      `x:A^2^2`; `y:A^2^2`] LEFT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group rk:(A^2^2)group`;
      `lattice_vertices (local_integers (rk:A ring),rk) (I:A->A)`;
      `lattice_vertex_action (rk:A ring)`; `x:A^2^2`; `y:A^2^2`;
      `standard_lattice_vertex (local_integers (rk:A ring),rk) (I:A->A)`]
     CBDEP_GROUP_ACTION_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EQ_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC CBDEP_INTEGERS_FIX_STANDARD THEN
      EXISTS_TAC `fk:A->real` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CBDEP_WINDOW_QUOTIENT_INTEGRAL THEN
      MAP_EVERY EXISTS_TAC [`fk:A->real`; `t:A`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x:A^2^2. lattice_vertex_action rk x
             (standard_lattice_vertex (local_integers rk,rk) I))
          {x | x IN group_carrier(general_linear_group rk) /\
               (fk(ring_matrix_det rk x) = &1 \/
                fk(ring_matrix_det rk x) = fk t) /\
               group_mul (general_linear_group rk)
                 (group_inv (general_linear_group rk) x)
                 (group_mul (general_linear_group rk) c x) IN
               group_carrier(general_linear_group(local_integers rk))} =
    fixed_vertex_set (local_integers rk,rk) (I:A->A) c`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; IN_FIXED_VERTEX_SET] THEN
  X_GEN_TAC `y:(A^2->bool)->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:A^2^2`
      (CONJUNCTS_THEN2 SUBST1_TAC
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES THEN
       ASM_REWRITE_TAC[];
       ALL_TAC]) THEN
    MP_TAC(ISPECL
     [`general_linear_group rk:(A^2^2)group`;
      `lattice_vertices (local_integers (rk:A ring),rk) (I:A->A)`;
      `lattice_vertex_action (rk:A ring)`; `x:A^2^2`; `c:A^2^2`;
      `standard_lattice_vertex (local_integers (rk:A ring),rk) (I:A->A)`]
     CBDEP_CONJ_FIXES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CBDEP_INTEGERS_FIX_STANDARD THEN
    EXISTS_TAC `fk:A->real` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`local_integers (rk:A ring)`; `rk:A ring`; `I:A->A`;
      `y:(A^2->bool)->bool`] EXISTS_LATTICE_VERTEX_ACTION_STANDARD_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A^2^2` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`; `g:A^2^2`]
      CBDEP_WINDOW_REPRESENTATIVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A^2^2`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (MP_TAC o SPEC
          `standard_lattice_vertex (local_integers (rk:A ring),rk)
             (I:A->A)`)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `x:A^2^2` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CBDEP_STANDARD_STABILIZER THEN
    EXISTS_TAC `fk:A->real` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; CBDOI_GL_CONJ_TRACE_DET] THEN
    MP_TAC(ISPECL
     [`general_linear_group rk:(A^2^2)group`;
      `lattice_vertices (local_integers (rk:A ring),rk) (I:A->A)`;
      `lattice_vertex_action (rk:A ring)`; `x:A^2^2`; `c:A^2^2`;
      `standard_lattice_vertex (local_integers (rk:A ring),rk) (I:A->A)`]
     CBDEP_CONJ_FIXES) THEN
    ASM_REWRITE_TAC[]]);;

(* The same for the Iwahori subgroup and the ordered pairs of adjacent       *)
(* fixed vertices.                                                           *)
let CBDEP_FIXED_DART_COSETS = prove
 (`!(rk:A ring) (fk:A->real) (c:A^2^2) t n.
     local_field_absolute_value rk fk /\ local_uniformizer rk t /\
     c IN group_carrier(general_linear_group rk) /\
     fk(ring_matrix_det rk c) = &1 /\
     {(v,y) | v IN fixed_vertex_set (local_integers rk,rk) I c /\
              y IN graph_neighbors
                     (bruhat_tits_edges (local_integers rk,rk) I) v /\
              y IN fixed_vertex_set (local_integers rk,rk) I c}
     HAS_SIZE n
     ==> {left_coset (general_linear_group rk) x (gl2_iwahori_subgroup rk) |
          x | x IN group_carrier(general_linear_group rk) /\
              (fk(ring_matrix_det rk x) = &1 \/
               fk(ring_matrix_det rk x) = fk t) /\
              group_mul (general_linear_group rk)
                (group_inv (general_linear_group rk) x)
                (group_mul (general_linear_group rk) c x) IN
              gl2_iwahori_subgroup rk}
         HAS_SIZE n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`] CBDEP_ABS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_LOCAL_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "isub" o GEN_REWRITE_RULE I [SUBSET]) ASSUME_TAC) THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_DIAG_NU_IN_GL2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `standard_lattice_vertex (local_integers (rk:A ring),rk) (I:A->A) IN
    lattice_vertices (local_integers rk,rk) I /\
    group_action (general_linear_group rk:(A^2^2)group)
      (lattice_vertices (local_integers rk,rk) (I:A->A))
      (lattice_vertex_action rk) /\
    graph_action (general_linear_group rk:(A^2^2)group)
      (lattice_vertices (local_integers rk,rk) (I:A->A))
      (bruhat_tits_edges (local_integers rk,rk) (I:A->A))
      (lattice_vertex_action rk)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
                 GROUP_ACTION_LATTICE_VERTEX_ACTION;
                 GRAPH_ACTION_BRUHAT_TITS_EDGES];
    ALL_TAC] THEN
  ABBREV_TAC
   `v1 = lattice_vertex_action rk
           (ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) (t:A))
           (standard_lattice_vertex (local_integers rk,rk) I)` THEN
  SUBGOAL_THEN
   `(v1:(A^2->bool)->bool) IN
    lattice_vertices (local_integers rk,rk) (I:A->A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v1" THEN
    MATCH_MP_TAC LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the standard edge and the standard darts *)
  MP_TAC(ISPECL
   [`local_integers (rk:A ring)`; `rk:A ring`; `I:A->A`; `t:A`;
    `ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) ((I:A->A) t)`;
    `\x:A. ring_mat2 ((I:A->A) x) (ring_1 rk) (ring_1 rk) (ring_0 rk)`]
   BRUHAT_TITS_ADJACENT_STANDARD_VERTEX) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[I_THM] THEN
  DISCH_TAC THEN
  (* the stabilizer of the standard edge *)
  SUBGOAL_THEN
   `!w:A^2^2. w IN group_carrier(general_linear_group(local_integers rk))
              ==> (lattice_vertex_action rk w v1 = v1 <=>
                   w IN gl2_iwahori_subgroup rk)`
  (LABEL_TAC "edge") THENL
   [X_GEN_TAC `w:A^2^2` THEN DISCH_TAC THEN EXPAND_TAC "v1" THEN
    MATCH_MP_TAC CBDEP_STANDARD_EDGE_STABILIZER THEN
    EXISTS_TAC `fk:A->real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [SIMPLE_IMAGE_GEN] THEN
  cbdep_same_fibres_tac
   `\x:A^2^2. (lattice_vertex_action rk x
                 (standard_lattice_vertex (local_integers rk,rk) I),
               lattice_vertex_action rk x (v1:(A^2->bool)->bool))` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A^2^2`; `y:A^2^2`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`general_linear_group rk:(A^2^2)group`;
      `gl2_iwahori_subgroup (rk:A ring)`;
      `x:A^2^2`; `y:A^2^2`] LEFT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN
    MP_TAC(ISPECL
     [`general_linear_group rk:(A^2^2)group`;
      `lattice_vertices (local_integers (rk:A ring),rk) (I:A->A)`;
      `lattice_vertex_action (rk:A ring)`; `x:A^2^2`; `y:A^2^2`;
      `standard_lattice_vertex (local_integers (rk:A ring),rk) (I:A->A)`]
     CBDEP_GROUP_ACTION_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group rk:(A^2^2)group`;
      `lattice_vertices (local_integers (rk:A ring),rk) (I:A->A)`;
      `lattice_vertex_action (rk:A ring)`; `x:A^2^2`; `y:A^2^2`;
      `v1:(A^2->bool)->bool`]
     CBDEP_GROUP_ACTION_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group rk)
          (group_inv (general_linear_group rk) (x:A^2^2)) y IN
        group_carrier(general_linear_group(local_integers rk))`
      ASSUME_TAC THENL
       [USE_THEN "isub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CBDEP_INTEGERS_FIX_STANDARD THEN
        EXISTS_TAC `fk:A->real` THEN ASM_REWRITE_TAC[];
        USE_THEN "edge" (fun th -> ASM_SIMP_TAC[th])];
      STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group rk)
          (group_inv (general_linear_group rk) (x:A^2^2)) y IN
        group_carrier(general_linear_group(local_integers rk))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC CBDEP_WINDOW_QUOTIENT_INTEGRAL THEN
        MAP_EVERY EXISTS_TAC [`fk:A->real`; `t:A`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "edge" (fun th ->
        FIRST_X_ASSUM(MP_TAC o MATCH_MP th)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x:A^2^2. (lattice_vertex_action rk x
                 (standard_lattice_vertex (local_integers rk,rk) I),
               lattice_vertex_action rk x (v1:(A^2->bool)->bool)))
          {x | x IN group_carrier(general_linear_group rk) /\
               (fk(ring_matrix_det rk x) = &1 \/
                fk(ring_matrix_det rk x) = fk t) /\
               group_mul (general_linear_group rk)
                 (group_inv (general_linear_group rk) x)
                 (group_mul (general_linear_group rk) c x) IN
               gl2_iwahori_subgroup rk} =
    {(v,y) | v IN fixed_vertex_set (local_integers rk,rk) (I:A->A) c /\
             y IN graph_neighbors
                    (bruhat_tits_edges (local_integers rk,rk) I) v /\
             y IN fixed_vertex_set (local_integers rk,rk) I c}`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_IMAGE; IN_ELIM_THM; PAIR_EQ;
              IN_FIXED_VERTEX_SET; IN_GRAPH_NEIGHBORS] THEN
  MAP_EVERY X_GEN_TAC [`v:(A^2->bool)->bool`; `y:(A^2->bool)->bool`] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:A^2^2`
      (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
    ABBREV_TAC
     `z:A^2^2 = group_mul (general_linear_group rk)
                  (group_inv (general_linear_group rk) x)
                  (group_mul (general_linear_group rk) c x)` THEN
    SUBGOAL_THEN
     `(z:A^2^2) IN group_carrier(general_linear_group(local_integers rk))`
    ASSUME_TAC THENL
     [USE_THEN "isub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`lattice_vertex_action rk (x:A^2^2)
         (standard_lattice_vertex (local_integers rk,rk) I)`;
      `lattice_vertex_action rk (x:A^2^2) (v1:(A^2->bool)->bool)`] THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`general_linear_group rk:(A^2^2)group`;
      `lattice_vertices (local_integers (rk:A ring),rk) (I:A->A)`;
      `lattice_vertex_action (rk:A ring)`; `x:A^2^2`; `c:A^2^2`;
      `standard_lattice_vertex (local_integers (rk:A ring),rk) (I:A->A)`]
     CBDEP_CONJ_FIXES) THEN
    MP_TAC(ISPECL
     [`general_linear_group rk:(A^2^2)group`;
      `lattice_vertices (local_integers (rk:A ring),rk) (I:A->A)`;
      `lattice_vertex_action (rk:A ring)`; `x:A^2^2`; `c:A^2^2`;
      `v1:(A^2->bool)->bool`]
     CBDEP_CONJ_FIXES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CBDEP_INTEGERS_FIX_STANDARD THEN
      EXISTS_TAC `fk:A->real` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GRAPH_ACTION_EDGE THEN
      MAP_EVERY EXISTS_TAC
       [`general_linear_group rk:(A^2^2)group`;
        `lattice_vertices (local_integers (rk:A ring),rk) (I:A->A)`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES THEN
      ASM_REWRITE_TAC[];
      USE_THEN "edge" (fun th -> ASM_SIMP_TAC[th])];
    DISCH_THEN(X_CHOOSE_THEN `v':(A^2->bool)->bool`
     (X_CHOOSE_THEN `y':(A^2->bool)->bool`
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
         (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC)))) THEN
    MP_TAC(ISPECL
     [`local_integers (rk:A ring)`; `rk:A ring`; `I:A->A`; `t:A`;
      `ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) ((I:A->A) t)`;
      `\x:A. ring_mat2 ((I:A->A) x) (ring_1 rk) (ring_1 rk) (ring_0 rk)`;
      `(v':(A^2->bool)->bool),(y':(A^2->bool)->bool)`]
     BRUHAT_TITS_DART_STANDARD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_REWRITE_TAC[IN_GRAPH_DARTS];
      ALL_TAC] THEN
    REWRITE_TAC[I_THM; FST; SND] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A^2^2` (X_CHOOSE_THEN `s0:A`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
        STRIP_ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mat2 (s0:A) (ring_1 rk) (ring_1 rk) (ring_0 rk) IN
      group_carrier(general_linear_group(local_integers rk))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`]
        CBDEP_MAT2_IN_GL2_INTEGERS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LID; RING_1; RING_0;
                   RING_SUB_LZERO; ABSOLUTE_VALUE_NEG] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`;
                   `ring_mat2 (s0:A) (ring_1 rk) (ring_1 rk) (ring_0 rk)`]
      CBDEP_GL2_INTEGERS_IMP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ABBREV_TAC
     `g1:A^2^2 = ring_matrix_mul rk g
                   (ring_mat2 (s0:A) (ring_1 rk) (ring_1 rk) (ring_0 rk))` THEN
    SUBGOAL_THEN `(g1:A^2^2) IN group_carrier(general_linear_group rk)`
    ASSUME_TAC THENL
     [EXPAND_TAC "g1" THEN REWRITE_TAC[GSYM cbdep_gl_mul] THEN
      ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `lattice_vertex_action rk (g1:A^2^2)
        (standard_lattice_vertex (local_integers rk,rk) I) = v' /\
      lattice_vertex_action rk (g1:A^2^2) v1 = (y':(A^2->bool)->bool)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "g1" THEN
        MP_TAC(ISPECL
         [`local_integers (rk:A ring)`; `rk:A ring`; `I:A->A`; `g:A^2^2`;
          `ring_mat2 (s0:A) (ring_1 rk) (ring_1 rk) (ring_0 rk)`;
          `standard_lattice_vertex (local_integers (rk:A ring),rk)
             (I:A->A)`]
         LATTICE_VERTEX_ACTION_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MP_TAC(ISPECL
         [`rk:A ring`; `fk:A->real`;
          `ring_mat2 (s0:A) (ring_1 rk) (ring_1 rk) (ring_0 rk)`]
         CBDEP_INTEGERS_FIX_STANDARD) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[];
        EXPAND_TAC "v1" THEN
        MP_TAC(ISPECL
         [`local_integers (rk:A ring)`; `rk:A ring`; `I:A->A`; `g1:A^2^2`;
          `ring_mat2 (ring_1 rk) (ring_0 rk) (ring_0 rk) (t:A)`;
          `standard_lattice_vertex (local_integers (rk:A ring),rk)
             (I:A->A)`]
         LATTICE_VERTEX_ACTION_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`; `g1:A^2^2`]
      CBDEP_WINDOW_REPRESENTATIVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A^2^2`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (fun th ->
           MP_TAC(SPEC `v1:(A^2->bool)->bool` th) THEN
           MP_TAC(SPEC
            `standard_lattice_vertex (local_integers (rk:A ring),rk)
               (I:A->A)` th))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    EXISTS_TAC `x:A^2^2` THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `z:A^2^2 = group_mul (general_linear_group rk)
                  (group_inv (general_linear_group rk) x)
                  (group_mul (general_linear_group rk) c x)` THEN
    SUBGOAL_THEN
     `lattice_vertex_action rk (z:A^2^2)
        (standard_lattice_vertex (local_integers rk,rk) I) =
      standard_lattice_vertex (local_integers rk,rk) I /\
      lattice_vertex_action rk (z:A^2^2) v1 = (v1:(A^2->bool)->bool)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN
      MP_TAC(ISPECL
       [`general_linear_group rk:(A^2^2)group`;
        `lattice_vertices (local_integers (rk:A ring),rk) (I:A->A)`;
        `lattice_vertex_action (rk:A ring)`; `x:A^2^2`; `c:A^2^2`;
        `standard_lattice_vertex (local_integers (rk:A ring),rk) (I:A->A)`]
       CBDEP_CONJ_FIXES) THEN
      MP_TAC(ISPECL
       [`general_linear_group rk:(A^2^2)group`;
        `lattice_vertices (local_integers (rk:A ring),rk) (I:A->A)`;
        `lattice_vertex_action (rk:A ring)`; `x:A^2^2`; `c:A^2^2`;
        `v1:(A^2->bool)->bool`]
       CBDEP_CONJ_FIXES) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(z:A^2^2) IN group_carrier(general_linear_group(local_integers rk))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CBDEP_STANDARD_STABILIZER THEN
      EXISTS_TAC `fk:A->real` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "z" THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; CBDOI_GL_CONJ_TRACE_DET];
      ALL_TAC] THEN
    USE_THEN "edge" (fun th ->
      FIRST_X_ASSUM(MP_TAC o MATCH_MP th)) THEN
    ASM_REWRITE_TAC[]]);;

(* The ordered pairs of adjacent fixed vertices: the fixed set is convex.    *)
let CBDEP_FIXED_DARTS_HAS_SIZE = prove
 (`!(rk:A ring) t (c:A^2^2).
     local_field rk /\ local_uniformizer rk t /\
     c IN group_carrier(general_linear_group rk) /\
     FINITE(fixed_vertex_set (local_integers rk,rk) I c) /\
     ~(fixed_vertex_set (local_integers rk,rk) I c = {})
     ==> {(v,y) | v IN fixed_vertex_set (local_integers rk,rk) I c /\
                  y IN graph_neighbors
                         (bruhat_tits_edges (local_integers rk,rk) I) v /\
                  y IN fixed_vertex_set (local_integers rk,rk) I c}
         HAS_SIZE
         2 * (CARD(fixed_vertex_set (local_integers rk,rk) I c) - 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_LOCAL_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC GRAPH_TREE_CONVEX_INNER_HAS_SIZE THEN
  EXISTS_TAC `lattice_vertices (local_integers (rk:A ring),rk) (I:A->A)` THEN
  ASM_SIMP_TAC[BRUHAT_TITS_TREE; FIXED_VERTEX_SET_SUBSET] THEN
  REWRITE_TAC[fixed_vertex_set] THEN
  MATCH_MP_TAC GRAPH_TREE_ISOMETRY_FIXED_CONVEX THEN
  ASM_SIMP_TAC[BRUHAT_TITS_TREE;
               LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `general_linear_group rk:(A^2^2)group`
    GRAPH_ACTION_DISTANCE) THEN
  EXISTS_TAC `lattice_vertices (local_integers (rk:A ring),rk) (I:A->A)` THEN
  ASM_SIMP_TAC[GRAPH_ACTION_BRUHAT_TITS_EDGES]);;

(* An elliptic element with determinant of absolute value 1 has a finite     *)
(* nonempty set of fixed vertices.                                           *)
let CBDEP_ELLIPTIC_FIXED_NONEMPTY = prove
 (`!(rk:A ring) (fk:A->real) t (c:A^2^2).
     local_field_absolute_value rk fk /\ local_uniformizer rk t /\
     c IN group_carrier(general_linear_group rk) /\
     ~(?x. x IN ring_carrier rk /\
           ring_pow rk x 2 =
           ring_sub rk (ring_pow rk (ring_matrix_trace rk c) 2)
             (ring_mul rk (ring_of_num rk 4) (ring_matrix_det rk c))) /\
     fk(ring_matrix_det rk c) = &1
     ==> FINITE(fixed_vertex_set (local_integers rk,rk) I c) /\
         ~(fixed_vertex_set (local_integers rk,rk) I c = {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`] CBDEP_ABS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_LOCAL_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`local_integers (rk:A ring)`; `rk:A ring`; `I:A->A`; `t:A`; `c:A^2^2`;
    `ring_matrix_det rk (c:A^2^2)`; `&0:int`]
   GL2_ELLIPTIC_FIXED_OR_SWAP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC
       `~(?x:A. x IN ring_carrier rk /\
                ring_pow rk x 2 =
                ring_sub rk (ring_pow rk (ring_matrix_trace rk (c:A^2^2)) 2)
                  (ring_mul rk (ring_of_num rk 4)
                     (ring_matrix_det rk c)))` THEN
      REWRITE_TAC[] THEN EXISTS_TAC `a:A` THEN
      ASM_SIMP_TAC[RING_POW_2];
      ASM_REWRITE_TAC[RING_MATRIX_DET];
      REWRITE_TAC[I_THM; GROUP_ZPOW_0; UNIT_GROUP] THEN
      SIMP_TAC[RING_MUL_RID; RING_MATRIX_DET]];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[INT_DIVIDES_0]]);;

(* The elliptic theorem.                                                     *)
let GL2_EULER_POINCARE_ELLIPTIC = prove
 (`!(rk:A ring) (fk:A->real) (muk:(A^2^2)measure_space)
    (nu1:(A^2^2)measure_space) (c:A^2^2) t (v:complex).
     local_field_absolute_value rk fk /\ ring_char rk = 0 /\
     haar_measure (general_linear_group rk:(A^2^2)group)
       (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) muk /\
     c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
     ~(?x. x IN ring_carrier rk /\
           ring_pow rk x 2 =
           ring_sub rk (ring_pow rk (ring_matrix_trace rk c) 2)
             (ring_mul rk (ring_of_num rk 4) (ring_matrix_det rk c))) /\
     fk(ring_matrix_det rk c) = &1 /\
     haar_measure
       (subgroup_generated (general_linear_group rk:(A^2^2)group)
          (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
       (subtopology
          (general_linear_topology rk
             (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
          (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
       nu1 /\
     local_uniformizer rk t /\
     is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
       (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
       c muk nu1 (gl2_euler_poincare_fn rk) v
     ==> v = Cx(measure_value muk
                  (group_carrier(general_linear_group(local_integers rk):
                                 (A^2^2)group)) /
                measure_value nu1
                 {x | x IN group_centralizer
                        (general_linear_group rk:(A^2^2)group) {c} /\
                      (fk(ring_matrix_det rk x) = &1 \/
                       fk(ring_matrix_det rk x) = fk t)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_ABS_FACTS0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN ASSUME_TAC(el 1 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI_OPEN_COMPACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `c:A^2^2`] CBDEP_NONSQUARE_IMP_REGULAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
    `nu1:(A^2^2)measure_space`; `c:A^2^2`; `v:complex`]
   CBDEP_EULER_POINCARE_SPLIT_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v1:complex` (X_CHOOSE_THEN `v2:complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "o1") (CONJUNCTS_THEN2 (LABEL_TAC "o2")
     SUBST1_TAC)))) THEN
  (* the measure of GL2(O) *)
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`]
    CBDEP_IWAHORI_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "mk")] THEN
  (* the fixed vertices *)
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`; `c:A^2^2`]
    CBDEP_ELLIPTIC_FIXED_NONEMPTY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC
   `n = CARD(fixed_vertex_set (local_integers rk,rk) (I:A->A) (c:A^2^2))` THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[ARITH_RULE `1 <= k <=> ~(k = 0)`] THEN
    ASM_SIMP_TAC[CARD_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `c:A^2^2`; `t:A`; `n:num`]
    CBDEP_FIXED_VERTEX_COSETS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[HAS_SIZE]; ALL_TAC] THEN
  REWRITE_TAC[HAS_SIZE] THEN DISCH_THEN(LABEL_TAC "ca" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`; `c:A^2^2`]
    CBDEP_FIXED_DARTS_HAS_SIZE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `c:A^2^2`; `t:A`;
                 `2 * (n - 1)`] CBDEP_FIXED_DART_COSETS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[HAS_SIZE] THEN DISCH_THEN(LABEL_TAC "cb" o CONJUNCT2) THEN
  (* the two orbital integrals as counts *)
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
    `nu1:(A^2^2)measure_space`; `c:A^2^2`;
    `group_carrier(general_linear_group(local_integers rk):(A^2^2)group)`;
    `t:A`; `v1:complex`]
   ORBITAL_INTEGRAL_ELLIPTIC_COUNT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:A^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `u:A^2^2`]
      CBDEP_GL2_INTEGERS_IMP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "ca" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `~(--((&(CARD(ring_carrier(local_residue_field (rk:A ring)))) + &1) / &2) =
      &0)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `CARD(ring_carrier(local_residue_field (rk:A ring)))`
      REAL_POS) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group rk:(A^2^2)group`;
    `general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology`;
    `c:A^2^2`; `muk:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`;
    `gl2_iwahori_subgroup (rk:A ring)`;
    `--((&(CARD(ring_carrier(local_residue_field (rk:A ring)))) + &1) / &2)`;
    `v2:complex`]
   CBDEP_ORBITAL_INTEGRAL_SCALE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`general_linear_group rk:(A^2^2)group`;
      `general_linear_topology rk
         (mtopology(absolute_value_metric rk fk)):(A^2^2)topology`;
      `muk:(A^2^2)measure_space`] CBDOI_HAAR_MEASURE_FACTS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[el 2 (CONJUNCTS th); SUBSET_REFL]);
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
    `nu1:(A^2^2)measure_space`; `c:A^2^2`;
    `gl2_iwahori_subgroup (rk:A ring)`; `t:A`;
    `v2 / Cx(--((&(CARD(ring_carrier(local_residue_field (rk:A ring)))) +
                 &1) / &2))`]
   ORBITAL_INTEGRAL_ELLIPTIC_COUNT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:A^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `u:A^2^2`]
      CBDEP_GL2_INTEGERS_IMP) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `gl2_iwahori_subgroup (rk:A ring) SUBSET
      group_carrier(general_linear_group(local_integers rk):(A^2^2)group)` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cb" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_FIELD
   `v / a = x ==> ~(a = Cx(&0)) ==> v = a * x`)) THEN
  ASM_REWRITE_TAC[CX_INJ] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "mk" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_ADD; CX_INJ] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB] THEN
  (* one name for the measure of the window: its three occurrences are    *)
  (* equal up to the names of bound variables only                        *)
  ABBREV_TAC
   `w = measure_value nu1
         {x:A^2^2 | x IN group_centralizer (general_linear_group rk) {c} /\
                    (fk(ring_matrix_det rk x) = &1 \/
                     fk(ring_matrix_det rk x) = fk t)}` THEN
  CONV_TAC REAL_FIELD);;

(* ========================================================================= *)
(* E3: hyperbolic elements.                                                  *)
(* ========================================================================= *)

(* G = B I u B nu I, through the bottom row of x u.                          *)
let CBDEP_IWAHORI_BOTTOM_ROW = prove
 (`!(rk:A ring) (fk:A->real) (x:A^2^2).
     local_field_absolute_value rk fk /\
     x IN group_carrier(general_linear_group rk)
     ==> ?u. u IN gl2_iwahori_subgroup rk /\
             ((group_mul (general_linear_group rk) x u)$2$1 = ring_0 rk \/
              (group_mul (general_linear_group rk) x u)$2$2 = ring_0 rk)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `e:A`] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; cbdep_gl_mul] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_ABS_FACTS0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_MAT2_IN_GL2_INTEGERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "kch")] THEN
  SUBGOAL_THEN `&0 <= (fk:A->real) c /\ &0 <= fk e` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(fk:A->real) c < fk e` THENL
   [SUBGOAL_THEN `~(e:A = ring_0 rk)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `(fk:A->real) c < fk(ring_0 rk)` THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (fk:A->real) e` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`rk:A ring`; `e:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_neg rk (ring_mul rk c (ring_inv rk e)):A IN ring_carrier rk`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_INV]; ALL_TAC] THEN
    EXISTS_TAC
     `ring_mat2 (ring_1 rk) (ring_0 rk)
        (ring_neg rk (ring_mul rk c (ring_inv rk e))) (ring_1 rk:A)` THEN
    CONJ_TAC THENL
     [USE_THEN "kch" (fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
      ASM_SIMP_TAC[RING_1; RING_0; RING_NEG; RING_MUL; RING_INV;
                   RING_MUL_LID; RING_MUL_LZERO; RING_SUB_RZERO;
                   ABSOLUTE_VALUE_NEG; ABSOLUTE_VALUE_MUL;
                   ABSOLUTE_VALUE_INV] THEN
      REWRITE_TAC[GSYM real_div] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
      ASM_REAL_ARITH_TAC;
      DISJ1_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_1; RING_0; RING_NEG; RING_MUL;
                   RING_INV; RING_MAT2_COMPONENT] THEN
      UNDISCH_TAC `ring_mul rk e (ring_inv rk e) = ring_1 rk:A` THEN
      cbdep_ring_tac[]];
    SUBGOAL_THEN `~(c:A = ring_0 rk)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      SUBGOAL_THEN `e:A = ring_0 rk` SUBST_ALL_TAC THENL
       [MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `e:A`]
          ABSOLUTE_VALUE_EQ_0) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        UNDISCH_TAC `~((fk:A->real) (ring_0 rk) < fk e)` THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      UNDISCH_TAC
       `ring_unit rk
         (ring_sub rk (ring_mul rk a (ring_0 rk))
                      (ring_mul rk b (ring_0 rk)):A)` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_0; FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (fk:A->real) c` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `rk:A ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rk:A ring`; `c:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_neg rk (ring_mul rk e (ring_inv rk c)):A IN ring_carrier rk`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_INV]; ALL_TAC] THEN
    EXISTS_TAC
     `ring_mat2 (ring_1 rk)
        (ring_neg rk (ring_mul rk e (ring_inv rk c))) (ring_0 rk)
        (ring_1 rk:A)` THEN
    CONJ_TAC THENL
     [USE_THEN "kch" (fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
      ASM_SIMP_TAC[RING_1; RING_0; RING_NEG; RING_MUL; RING_INV;
                   RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO;
                   ABSOLUTE_VALUE_NEG; ABSOLUTE_VALUE_MUL;
                   ABSOLUTE_VALUE_INV] THEN
      REWRITE_TAC[GSYM real_div] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
      ASM_REAL_ARITH_TAC;
      DISJ2_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_1; RING_0; RING_NEG; RING_MUL;
                   RING_INV; RING_MAT2_COMPONENT] THEN
      UNDISCH_TAC `ring_mul rk c (ring_inv rk c) = ring_1 rk:A` THEN
      cbdep_ring_tac[]]]);;

(* Conjugation by nu preserves the Iwahori subgroup.                         *)
let CBDEP_IWAHORI_NU_CONJ = prove
 (`!(rk:A ring) (fk:A->real) t (w:A^2^2).
     local_field_absolute_value rk fk /\ local_uniformizer rk t /\
     w IN group_carrier(general_linear_group rk)
     ==> (group_mul (general_linear_group rk)
            (group_inv (general_linear_group rk)
               (ring_mat2 (ring_0 rk) (ring_1 rk) t (ring_0 rk)))
            (group_mul (general_linear_group rk) w
               (ring_mat2 (ring_0 rk) (ring_1 rk) t (ring_0 rk))) IN
          gl2_iwahori_subgroup rk <=>
          w IN gl2_iwahori_subgroup rk)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`] CBDEP_ABS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`]
    CBDEP_ABS_UNIFORMIZER_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "um")] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`; `a:A`; `b:A`; `c:A`; `d:A`]
    CBDEP_MAT2_NU_INTERTWINE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_DIAG_NU_IN_GL2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_mat2 (d:A) (ring_mul rk c (ring_inv rk t)) (ring_mul rk t b) a IN
    group_carrier(general_linear_group rk)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MUL; RING_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group rk:(A^2^2)group`;
    `ring_mat2 (ring_0 rk) (ring_1 rk) (t:A) (ring_0 rk)`;
    `ring_mat2 (a:A) b c d`;
    `ring_mat2 (d:A) (ring_mul rk c (ring_inv rk t)) (ring_mul rk t b) a`]
   CBDEP_GROUP_CONJ_OF_INTERTWINE) THEN
  ASM_REWRITE_TAC[cbdep_gl_mul] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_MAT2_IN_GL2_INTEGERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* nu u nu^-1 lies in the Iwahori subgroup for u in it.                      *)
let CBDEP_IWAHORI_NU_CONJ_INV = prove
 (`!(rk:A ring) (fk:A->real) t (u:A^2^2).
     local_field_absolute_value rk fk /\ local_uniformizer rk t /\
     u IN gl2_iwahori_subgroup rk
     ==> group_mul (general_linear_group rk)
           (ring_mat2 (ring_0 rk) (ring_1 rk) t (ring_0 rk))
           (group_mul (general_linear_group rk) u
              (group_inv (general_linear_group rk)
                 (ring_mat2 (ring_0 rk) (ring_1 rk) t (ring_0 rk)))) IN
         gl2_iwahori_subgroup rk`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`] CBDEP_ABS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_DIAG_NU_IN_GL2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT2) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `u:A^2^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `nu = ring_mat2 (ring_0 rk) (ring_1 rk) (t:A) (ring_0 rk)` THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `t:A`;
    `group_mul (general_linear_group rk) (nu:A^2^2)
       (group_mul (general_linear_group rk) u
          (group_inv (general_linear_group rk) nu))`]
   CBDEP_IWAHORI_NU_CONJ) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group rk)
      (group_inv (general_linear_group rk) (nu:A^2^2))
      (group_mul (general_linear_group rk)
         (group_mul (general_linear_group rk) nu
            (group_mul (general_linear_group rk) u
               (group_inv (general_linear_group rk) nu))) nu) = u`
  SUBST1_TAC THENL [cbdep_group_tac; ASM_REWRITE_TAC[]]);;

(* b' nu = b u is impossible for upper triangular b', b and u in the         *)
(* Iwahori subgroup.                                                         *)
let CBDEP_NU_NOT_UPPER_IWAHORI = prove
 (`!(rk:A ring) (fk:A->real) t (b':A^2^2) (b:A^2^2) (u:A^2^2).
     local_field_absolute_value rk fk /\ local_uniformizer rk t /\
     b' IN group_carrier(general_linear_group rk) /\ b'$2$1 = ring_0 rk /\
     b IN group_carrier(general_linear_group rk) /\ b$2$1 = ring_0 rk /\
     u IN gl2_iwahori_subgroup rk
     ==> ~(group_mul (general_linear_group rk) b'
             (ring_mat2 (ring_0 rk) (ring_1 rk) t (ring_0 rk)) =
           group_mul (general_linear_group rk) b u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`] CBDEP_ABS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT2) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `u:A^2^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `\m:A^2^2. m$2$2`) THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`; `b':A^2^2`] CBDEP_MUL_NU_ENTRIES) THEN
  ASM_REWRITE_TAC[cbdep_gl_mul] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`rk:A ring`; `b:A^2^2`; `u:A^2^2`] CBDEP_UPPER_MUL) THEN
  ASM_REWRITE_TAC[cbdep_gl_mul] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`rk:A ring`; `b:A^2^2`] CBDEP_UPPER_DIAGONAL_NONZERO) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `u:A^2^2`]
    CBDEP_IWAHORI_ENTRY_22) THEN
  MP_TAC(ISPECL [`rk:A ring`; `b:A^2^2`] CBDEP_GL2_ENTRIES) THEN
  MP_TAC(ISPECL [`rk:A ring`; `u:A^2^2`] CBDEP_GL2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SYM o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]);;

(* Conjugates by upper triangular y and by y nu.                             *)
let CBDEP_UPPER_CONJ_MEMBERSHIP = prove
 (`!(rk:A ring) (fk:A->real) t (y:A^2^2) (z:A^2^2).
     local_field_absolute_value rk fk /\ local_uniformizer rk t /\
     y IN group_carrier(general_linear_group rk) /\ y$2$1 = ring_0 rk /\
     z IN group_carrier(general_linear_group rk) /\ z$2$1 = ring_0 rk
     ==> (group_mul (general_linear_group rk)
            (group_inv (general_linear_group rk) y)
            (group_mul (general_linear_group rk) z y) IN
          gl2_iwahori_subgroup rk <=>
          group_mul (general_linear_group rk)
            (group_inv (general_linear_group rk) y)
            (group_mul (general_linear_group rk) z y) IN
          group_carrier(general_linear_group(local_integers rk))) /\
         (group_mul (general_linear_group rk)
            (group_inv (general_linear_group rk)
               (group_mul (general_linear_group rk) y
                  (ring_mat2 (ring_0 rk) (ring_1 rk) t (ring_0 rk))))
            (group_mul (general_linear_group rk) z
               (group_mul (general_linear_group rk) y
                  (ring_mat2 (ring_0 rk) (ring_1 rk) t (ring_0 rk)))) IN
          gl2_iwahori_subgroup rk <=>
          group_mul (general_linear_group rk)
            (group_inv (general_linear_group rk) y)
            (group_mul (general_linear_group rk) z y) IN
          group_carrier(general_linear_group(local_integers rk)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`] CBDEP_ABS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_DIAG_NU_IN_GL2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ABBREV_TAC
   `w:A^2^2 = group_mul (general_linear_group rk)
                (group_inv (general_linear_group rk) y)
                (group_mul (general_linear_group rk) z y)` THEN
  SUBGOAL_THEN
   `(w:A^2^2) IN group_carrier(general_linear_group rk) /\
    w$2$1 = ring_0 rk`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    SUBGOAL_THEN
     `group_inv (general_linear_group rk) (y:A^2^2) IN
      group_carrier(general_linear_group rk) /\
      group_mul (general_linear_group rk) (z:A^2^2) y IN
      group_carrier(general_linear_group rk)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; CBDEP_UPPER_MUL; CBDEP_UPPER_INV] THEN
    MP_TAC(ISPECL [`rk:A ring`; `y:A^2^2`] CBDEP_GL2_ENTRIES) THEN
    MP_TAC(ISPECL [`rk:A ring`; `z:A^2^2`] CBDEP_GL2_ENTRIES) THEN
    MP_TAC(ISPECL [`rk:A ring`;
                   `group_inv (general_linear_group rk) (y:A^2^2)`]
      CBDEP_GL2_ENTRIES) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDEP_UPPER_INTEGERS_IWAHORI THEN
    EXISTS_TAC `fk:A->real` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`; `w:A^2^2`]
    CBDEP_IWAHORI_NU_CONJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "w" THEN
  cbdep_group_tac);;

(* If b = (t y) k with b, t, y upper triangular and k in GL2(O), then k is   *)
(* in the Iwahori subgroup.                                                  *)
let CBDEP_UPPER_FACTOR_IWAHORI = prove
 (`!(rk:A ring) (fk:A->real) (b:A^2^2) (t:A^2^2) (y:A^2^2) (k:A^2^2).
     local_field_absolute_value rk fk /\
     b IN group_carrier(general_linear_group rk) /\ b$2$1 = ring_0 rk /\
     t IN group_carrier(general_linear_group rk) /\ t$2$1 = ring_0 rk /\
     y IN group_carrier(general_linear_group rk) /\ y$2$1 = ring_0 rk /\
     k IN group_carrier(general_linear_group(local_integers rk)) /\
     b = group_mul (general_linear_group rk)
           (group_mul (general_linear_group rk) t y) k
     ==> k IN gl2_iwahori_subgroup rk`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "bk" o SYM))))))))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `k:A^2^2`]
    CBDEP_GL2_INTEGERS_IMP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `k:A^2^2`]
    CBDEP_UPPER_INTEGERS_IWAHORI) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `k:A^2^2 = group_mul (general_linear_group rk)
               (group_inv (general_linear_group rk)
                  (group_mul (general_linear_group rk) t y)) b`
  SUBST1_TAC THENL
   [REMOVE_THEN "bk" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
    cbdep_group_tac;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group rk) (t:A^2^2) y IN
    group_carrier(general_linear_group rk) /\
    (group_mul (general_linear_group rk) (t:A^2^2) y)$2$1 = ring_0 rk`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; CBDEP_UPPER_MUL] THEN
    MP_TAC(ISPECL [`rk:A ring`; `t:A^2^2`] CBDEP_GL2_ENTRIES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group rk)
      (group_mul (general_linear_group rk) (t:A^2^2) y) IN
    group_carrier(general_linear_group rk) /\
    (group_inv (general_linear_group rk)
      (group_mul (general_linear_group rk) (t:A^2^2) y))$2$1 = ring_0 rk`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV; CBDEP_UPPER_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[CBDEP_UPPER_MUL] THEN
  MP_TAC(ISPECL
   [`rk:A ring`;
    `group_inv (general_linear_group rk)
      (group_mul (general_linear_group rk) (t:A^2^2) y)`]
   CBDEP_GL2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]);;

(* The orbital integral of a constant times the indicator function of a      *)
(* compact open subgroup as a sum over double cosets.                        *)
let CBDEP_INDICATOR_ORBITAL_SUM = prove
 (`!(rk:A ring) (fk:A->real) (muk:(A^2^2)measure_space)
    (nu1:(A^2^2)measure_space) (c:A^2^2) (U:A^2^2->bool) (S:A^2^2->bool)
    (a:complex) (w:complex).
     local_field_absolute_value rk fk /\
     haar_measure (general_linear_group rk:(A^2^2)group)
       (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) muk /\
     c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
     gl2_regular_semisimple rk c /\
     haar_measure
       (subgroup_generated (general_linear_group rk:(A^2^2)group)
          (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
       (subtopology
          (general_linear_topology rk
             (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
          (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
       nu1 /\
     U subgroup_of (general_linear_group rk:(A^2^2)group) /\
     open_in (general_linear_topology rk
                (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) U /\
     compact_in (general_linear_topology rk
                (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) U /\
     FINITE S /\ S SUBSET group_carrier(general_linear_group rk) /\
     (!x y t k. x IN S /\ y IN S /\
                t IN group_centralizer (general_linear_group rk) {c} /\
                k IN U /\
                y = group_mul (general_linear_group rk)
                      (group_mul (general_linear_group rk) t x) k
                ==> y = x) /\
     (!x. x IN group_carrier(general_linear_group rk) /\
          group_mul (general_linear_group rk)
            (group_inv (general_linear_group rk) x)
            (group_mul (general_linear_group rk) c x) IN U
          ==> ?y t k. y IN S /\
                      t IN group_centralizer (general_linear_group rk) {c} /\
                      k IN U /\
                      x = group_mul (general_linear_group rk)
                            (group_mul (general_linear_group rk) t y) k) /\
     is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
       (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
       c muk nu1 (\g. if g IN U then a else Cx(&0)) w
     ==> w = vsum S
              (\y. (measure_value muk U /
                    measure_value nu1
                     {t | t IN group_centralizer
                            (general_linear_group rk) {c} /\
                          group_mul (general_linear_group rk)
                            (group_inv (general_linear_group rk) y)
                            (group_mul (general_linear_group rk) t y) IN U}) %
                   (if group_mul (general_linear_group rk)
                         (group_inv (general_linear_group rk) y)
                         (group_mul (general_linear_group rk) c y) IN U
                    then a else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN ASSUME_TAC(el 1 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
    `nu1:(A^2^2)measure_space`; `c:A^2^2`;
    `\g:A^2^2. if g IN U then (a:complex) else Cx(&0)`; `w:complex`]
   ORBITAL_INTEGRAL_UNIQUE_LOCAL_FIELD) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDOI_IS_TEST_FN_ON_INDICATOR THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IS_ORBITAL_INTEGRAL_ON_TWISTED] THEN
  MP_TAC(ISPECL
   [`general_linear_group rk:(A^2^2)group`;
    `general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology`;
    `\x:A^2^2. x`; `muk:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`;
    `group_centralizer (general_linear_group rk) {c:A^2^2}`;
    `U:A^2^2->bool`; `S:A^2^2->bool`; `c:A^2^2`;
    `\g:A^2^2. if g IN U then (a:complex) else Cx(&0)`]
   TWISTED_ORBITAL_INTEGRAL_COSET_SUM_SCALED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER; GROUP_HOMOMORPHISM_ID;
                  IMAGE_ID; SUBSET_REFL] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CBDOI_GROUP_CENTRALIZER_CLOSED THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:A^2^2`; `y:A^2^2`] THEN STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
    EXISTS_TAC `c:A^2^2` THEN
    ASM_REWRITE_TAC[GSYM gl2_regular_semisimple];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CBDEP_SUBGROUP_BIINVARIANT];
    X_GEN_TAC `x:A^2^2` THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* Representatives of the double cosets that meet the conjugates of c in     *)
(* GL2(O), chosen in the upper triangular group.                             *)
let CBDEP_SPLIT_REPRESENTATIVES = prove
 (`!(rk:A ring) (fk:A->real) (c:A^2^2).
     local_field_absolute_value rk fk /\
     c IN group_carrier(general_linear_group rk) /\
     gl2_regular_semisimple rk c /\ c$2$1 = ring_0 rk
     ==> ?S. FINITE S /\ S SUBSET group_carrier(general_linear_group rk) /\
             (!y:A^2^2. y IN S ==> y$2$1 = ring_0 rk) /\
             (!x y t k.
                x IN S /\ y IN S /\
                t IN group_centralizer (general_linear_group rk) {c} /\
                k IN group_carrier(general_linear_group(local_integers rk)) /\
                y = group_mul (general_linear_group rk)
                      (group_mul (general_linear_group rk) t x) k
                ==> y = x) /\
             (!x. x IN group_carrier(general_linear_group rk) /\
                  group_mul (general_linear_group rk)
                    (group_inv (general_linear_group rk) x)
                    (group_mul (general_linear_group rk) c x) IN
                  group_carrier(general_linear_group(local_integers rk))
                  ==> ?y t k.
                        y IN S /\
                        t IN group_centralizer (general_linear_group rk) {c} /\
                        k IN group_carrier
                              (general_linear_group(local_integers rk)) /\
                        x = group_mul (general_linear_group rk)
                              (group_mul (general_linear_group rk) t y) k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_ABS_FACTS0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPEC `rk:A ring` LOCAL_UNIFORMIZER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t0:A`) THEN
  MP_TAC(ISPECL [`rk:A ring`; `t0:A`] CBDEP_LOCAL_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 4 o CONJUNCTS) THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(GEN_REWRITE_RULE I [subgroup_of] th)) THEN
  REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ksub")
   (CONJUNCTS_THEN2 (LABEL_TAC "kid")
     (CONJUNCTS_THEN2 (LABEL_TAC "kinv") (LABEL_TAC "kmul")))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `c:A^2^2`] CBDEP_GL2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_trace rk (c:A^2^2) = ring_add rk (c$1$1) (c$2$2) /\
    ring_matrix_det rk c = ring_mul rk (c$1$1) (c$2$2)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rk:A ring`; `c:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_MATRIX_2_COMPONENTS]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((c:A^2^2)$1$1 = c$2$2)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `gl2_regular_semisimple rk (c:A^2^2)` THEN
    ASM_REWRITE_TAC[gl2_regular_semisimple] THEN
    SUBGOAL_THEN
     `ring_sub rk
        (ring_pow rk (ring_add rk ((c:A^2^2)$2$2) (c$2$2)) 2)
        (ring_mul rk (ring_of_num rk 4) (ring_mul rk (c$2$2) (c$2$2))) =
      ring_0 rk`
    SUBST1_TAC THENL [cbdep_ring_tac[]; ASM_SIMP_TAC[FIELD_UNIT]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`local_integers (rk:A ring)`; `rk:A ring`; `I:A->A`;
    `local_maximal_ideal (rk:A ring)`; `c:A^2^2`; `ring_1 rk:A`;
    `(c:A^2^2)$1$1`; `(c:A^2^2)$2$2`]
   GL2_SPLIT_CONJUGATE_INTEGRAL_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IDEAL_LOCAL_MAXIMAL_IDEAL; GSYM local_residue_field;
                 FINITE_LOCAL_RESIDUE_FIELD; RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPEC `rk:A ring` CBDEP_GL2_INTEGERS_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IMAGE_I] THEN
  DISCH_THEN(X_CHOOSE_THEN `S0:A^2^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`general_linear_group rk:(A^2^2)group`;
    `group_centralizer (general_linear_group rk) {c:A^2^2}`;
    `group_carrier(general_linear_group(local_integers rk):(A^2^2)group)`;
    `S0:A^2^2->bool`;
    `\x:A^2^2. x IN group_carrier(general_linear_group rk) /\
               group_mul (general_linear_group rk)
                 (group_inv (general_linear_group rk) x)
                 (group_mul (general_linear_group rk) c x) IN
               group_carrier(general_linear_group(local_integers rk))`]
   GROUP_DOUBLE_COSET_REPRESENTATIVES) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER] THEN
    X_GEN_TAC `x:A^2^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`;
      `group_mul (general_linear_group rk)
         (group_inv (general_linear_group rk) (x:A^2^2))
         (group_mul (general_linear_group rk) c x)`]
     CBDEP_GL2_INTEGERS_IMP) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV] THEN STRIP_TAC THEN
    REWRITE_TAC[integral_matrix_set; IN_ELIM_THM; FORALL_1_2_2] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:A^2^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "s1sub" o GEN_REWRITE_RULE I [SUBSET])
     (CONJUNCTS_THEN2 (LABEL_TAC "s1pw") (LABEL_TAC "s1cov"))))) THEN
  (* Iwasawa: an upper triangular representative of every coset y GL2(O) *)
  SUBGOAL_THEN
   `?bf. !y:A^2^2.
           y IN group_carrier(general_linear_group rk)
           ==> bf y IN group_carrier(general_linear_group rk) /\
               (bf y:A^2^2)$2$1 = ring_0 rk /\
               ?u. u IN group_carrier
                         (general_linear_group(local_integers rk)) /\
                   y = group_mul (general_linear_group rk) (bf y) u`
  (X_CHOOSE_THEN `bf:A^2^2->A^2^2` (LABEL_TAC "bf")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `y:A^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`local_integers (rk:A ring)`; `rk:A ring`; `I:A->A`; `y:A^2^2`]
     GL2_IWASAWA_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[cbdep_gl_mul] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (bf:A^2^2->A^2^2) s1` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:A^2^2` THEN DISCH_TAC THEN
    USE_THEN "bf" (MP_TAC o SPEC `y:A^2^2`) THEN
    ANTS_TAC THENL
     [USE_THEN "s1sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
    X_GEN_TAC `y:A^2^2` THEN DISCH_TAC THEN
    USE_THEN "bf" (MP_TAC o SPEC `y:A^2^2`) THEN
    ANTS_TAC THENL
     [USE_THEN "s1sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:A^2^2` THEN DISCH_TAC THEN
    X_GEN_TAC `y:A^2^2` THEN DISCH_TAC THEN
    X_GEN_TAC `t:A^2^2` THEN DISCH_TAC THEN
    X_GEN_TAC `k:A^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(x:A^2^2) IN group_carrier(general_linear_group rk) /\
      (y:A^2^2) IN group_carrier(general_linear_group rk) /\
      (t:A^2^2) IN group_carrier(general_linear_group rk) /\
      (k:A^2^2) IN group_carrier(general_linear_group rk)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "s1sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "s1sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`general_linear_group rk:(A^2^2)group`;
                       `{c:A^2^2}`] SUBGROUP_GROUP_CENTRALIZER) THEN
        DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        USE_THEN "ksub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "bf" (MP_TAC o SPEC `x:A^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `ux:A^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ex"))))) THEN
    USE_THEN "bf" (MP_TAC o SPEC `y:A^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `uy:A^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ey"))))) THEN
    SUBGOAL_THEN
     `(ux:A^2^2) IN group_carrier(general_linear_group rk) /\
      (uy:A^2^2) IN group_carrier(general_linear_group rk)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "ksub" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "eb") THEN
    AP_TERM_TAC THEN
    USE_THEN "s1pw" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`t:A^2^2`;
      `group_mul (general_linear_group rk)
         (group_inv (general_linear_group rk) (ux:A^2^2))
         (group_mul (general_linear_group rk) k uy)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "kmul" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "kinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "kmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REMOVE_THEN "ey" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    REMOVE_THEN "eb" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
    REMOVE_THEN "ex" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [th]) THEN
    cbdep_group_tac;
    X_GEN_TAC `x:A^2^2` THEN STRIP_TAC THEN
    USE_THEN "s1cov" (MP_TAC o SPEC `x:A^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A^2^2` (X_CHOOSE_THEN `t:A^2^2`
     (X_CHOOSE_THEN `k:A^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         SUBST_ALL_TAC)))))) THEN
    SUBGOAL_THEN
     `(y:A^2^2) IN group_carrier(general_linear_group rk) /\
      (t:A^2^2) IN group_carrier(general_linear_group rk) /\
      (k:A^2^2) IN group_carrier(general_linear_group rk)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "s1sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`general_linear_group rk:(A^2^2)group`;
                       `{c:A^2^2}`] SUBGROUP_GROUP_CENTRALIZER) THEN
        DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        USE_THEN "ksub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "bf" (MP_TAC o SPEC `y:A^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `uy:A^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ey"))))) THEN
    SUBGOAL_THEN `(uy:A^2^2) IN group_carrier(general_linear_group rk)`
    ASSUME_TAC THENL
     [USE_THEN "ksub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`(bf:A^2^2->A^2^2) y`; `t:A^2^2`;
      `group_mul (general_linear_group rk) (uy:A^2^2) k`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "kmul" MATCH_MP_TAC THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      REMOVE_THEN "ey" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THEN
      cbdep_group_tac]]);;

(* From representatives for GL2(O) in the upper triangular group to          *)
(* representatives for the Iwahori subgroup: S and S nu.                     *)
let CBDEP_IWAHORI_REPRESENTATIVES = prove
 (`!(rk:A ring) (fk:A->real) t (c:A^2^2) (S:A^2^2->bool).
     local_field_absolute_value rk fk /\ local_uniformizer rk t /\
     c IN group_carrier(general_linear_group rk) /\
     (!x:A^2^2. x IN group_centralizer (general_linear_group rk) {c}
                ==> x$2$1 = ring_0 rk) /\
     S SUBSET group_carrier(general_linear_group rk) /\
     (!y:A^2^2. y IN S ==> y$2$1 = ring_0 rk) /\
     (!x y s k.
        x IN S /\ y IN S /\
        s IN group_centralizer (general_linear_group rk) {c} /\
        k IN group_carrier(general_linear_group(local_integers rk)) /\
        y = group_mul (general_linear_group rk)
              (group_mul (general_linear_group rk) s x) k
        ==> y = x) /\
     (!x. x IN group_carrier(general_linear_group rk) /\
          group_mul (general_linear_group rk)
            (group_inv (general_linear_group rk) x)
            (group_mul (general_linear_group rk) c x) IN
          group_carrier(general_linear_group(local_integers rk))
          ==> ?y s k.
                y IN S /\
                s IN group_centralizer (general_linear_group rk) {c} /\
                k IN group_carrier(general_linear_group(local_integers rk)) /\
                x = group_mul (general_linear_group rk)
                      (group_mul (general_linear_group rk) s y) k)
     ==> DISJOINT S
           (IMAGE (\y. group_mul (general_linear_group rk) y
                         (ring_mat2 (ring_0 rk) (ring_1 rk) t (ring_0 rk)))
                  S) /\
         (!x y. x IN S /\ y IN S /\
                group_mul (general_linear_group rk) x
                  (ring_mat2 (ring_0 rk) (ring_1 rk) t (ring_0 rk)) =
                group_mul (general_linear_group rk) y
                  (ring_mat2 (ring_0 rk) (ring_1 rk) t (ring_0 rk))
                ==> x = y) /\
         (S UNION
          IMAGE (\y. group_mul (general_linear_group rk) y
                       (ring_mat2 (ring_0 rk) (ring_1 rk) t (ring_0 rk))) S)
         SUBSET group_carrier(general_linear_group rk) /\
         (!x y s u.
            x IN S UNION
                 IMAGE (\y. group_mul (general_linear_group rk) y
                              (ring_mat2 (ring_0 rk) (ring_1 rk) t
                                 (ring_0 rk))) S /\
            y IN S UNION
                 IMAGE (\y. group_mul (general_linear_group rk) y
                              (ring_mat2 (ring_0 rk) (ring_1 rk) t
                                 (ring_0 rk))) S /\
            s IN group_centralizer (general_linear_group rk) {c} /\
            u IN gl2_iwahori_subgroup rk /\
            y = group_mul (general_linear_group rk)
                  (group_mul (general_linear_group rk) s x) u
            ==> y = x) /\
         (!x. x IN group_carrier(general_linear_group rk) /\
              group_mul (general_linear_group rk)
                (group_inv (general_linear_group rk) x)
                (group_mul (general_linear_group rk) c x) IN
              gl2_iwahori_subgroup rk
              ==> ?y s u.
                    y IN S UNION
                         IMAGE (\y. group_mul (general_linear_group rk) y
                                      (ring_mat2 (ring_0 rk) (ring_1 rk) t
                                         (ring_0 rk))) S /\
                    s IN group_centralizer (general_linear_group rk) {c} /\
                    u IN gl2_iwahori_subgroup rk /\
                    x = group_mul (general_linear_group rk)
                          (group_mul (general_linear_group rk) s y) u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cup")
     (CONJUNCTS_THEN2 (LABEL_TAC "ssub" o GEN_REWRITE_RULE I [SUBSET])
       (CONJUNCTS_THEN2 (LABEL_TAC "sup")
         (CONJUNCTS_THEN2 (LABEL_TAC "spw") (LABEL_TAC "scov")))))))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`] CBDEP_ABS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0;1;2;3;4;5]) THEN
  MP_TAC(ISPECL [`rk:A ring`; `t:A`] CBDEP_DIAG_NU_IN_GL2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ABBREV_TAC `nu = ring_mat2 (ring_0 rk) (ring_1 rk) (t:A) (ring_0 rk)` THEN
  (* the centralizer *)
  SUBGOAL_THEN
   `!x:A^2^2. x IN group_centralizer (general_linear_group rk) {c}
              ==> x IN group_carrier(general_linear_group rk)`
  (LABEL_TAC "csub") THENL
   [MP_TAC(ISPECL [`general_linear_group rk:(A^2^2)group`; `{c:A^2^2}`]
      SUBGROUP_GROUP_CENTRALIZER) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  (* GL2(O) and the Iwahori subgroup *)
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN
  REWRITE_TAC[subgroup_of; SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ksub") (K ALL_TAC)) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "isub")
   (CONJUNCTS_THEN2 (LABEL_TAC "ig") (CONJUNCTS_THEN2 (LABEL_TAC "iid")
     (CONJUNCTS_THEN2 (LABEL_TAC "iinv") (LABEL_TAC "imul"))))) THEN
  REPEAT CONJ_TAC THENL
   [(* disjoint *)
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE] THEN
    X_GEN_TAC `x:A^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (X_CHOOSE_THEN `y:A^2^2` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `t:A`; `y:A^2^2`;
      `group_mul (general_linear_group rk) (y:A^2^2) nu`;
      `group_id (general_linear_group rk):A^2^2`]
     CBDEP_NU_NOT_UPPER_IWAHORI) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_RID];
    (* injective *)
    MAP_EVERY X_GEN_TAC [`x:A^2^2`; `y:A^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group rk:(A^2^2)group`; `x:A^2^2`; `y:A^2^2`;
      `nu:A^2^2`] GROUP_MUL_RCANCEL) THEN
    ASM_SIMP_TAC[];
    (* in the group *)
    REWRITE_TAC[SUBSET; IN_UNION; FORALL_AND_THM; FORALL_IN_IMAGE;
                TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    (* different double cosets *)
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
    MAP_EVERY X_GEN_TAC [`x:A^2^2`; `y:A^2^2`; `s:A^2^2`; `u:A^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hx")
     (CONJUNCTS_THEN2 (LABEL_TAC "hy") (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq" o SYM))))) THEN
    SUBGOAL_THEN
     `(s:A^2^2) IN group_carrier(general_linear_group rk) /\
      s$2$1 = ring_0 rk /\
      (u:A^2^2) IN group_carrier(general_linear_group rk) /\
      u IN group_carrier(general_linear_group(local_integers rk)) /\
      group_inv (general_linear_group rk) u IN
      group_carrier(general_linear_group rk)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    REMOVE_THEN "hx" (DISJ_CASES_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x0:A^2^2`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
    REMOVE_THEN "hy" (DISJ_CASES_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y0:A^2^2`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THENL
     [USE_THEN "spw" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`s:A^2^2`; `u:A^2^2`] THEN ASM_REWRITE_TAC[];
      USE_THEN "eq" (MP_TAC o SYM) THEN
      MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN EXPAND_TAC "nu" THEN
      MATCH_MP_TAC CBDEP_NU_NOT_UPPER_IWAHORI THEN
      EXISTS_TAC `fk:A->real` THEN
      ASM_SIMP_TAC[GROUP_MUL; CBDEP_UPPER_MUL] THEN
      MP_TAC(ISPECL [`rk:A ring`; `s:A^2^2`] CBDEP_GL2_ENTRIES) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
      SUBGOAL_THEN
       `group_mul (general_linear_group rk)
          (group_mul (general_linear_group rk) (s:A^2^2) x0) nu =
        group_mul (general_linear_group rk) y
          (group_inv (general_linear_group rk) u)`
      MP_TAC THENL
       [REMOVE_THEN "eq" (SUBST1_TAC o SYM) THEN
        SUBGOAL_THEN
         `(x0:A^2^2) IN group_carrier(general_linear_group rk)`
        ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        cbdep_group_tac;
        ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN EXPAND_TAC "nu" THEN
      MATCH_MP_TAC CBDEP_NU_NOT_UPPER_IWAHORI THEN
      EXISTS_TAC `fk:A->real` THEN
      ASM_SIMP_TAC[GROUP_MUL; CBDEP_UPPER_MUL] THEN
      MP_TAC(ISPECL [`rk:A ring`; `s:A^2^2`] CBDEP_GL2_ENTRIES) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
      SUBGOAL_THEN
       `(x0:A^2^2) IN group_carrier(general_linear_group rk) /\
        (y0:A^2^2) IN group_carrier(general_linear_group rk)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "spw" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`s:A^2^2`;
        `group_mul (general_linear_group rk) (nu:A^2^2)
           (group_mul (general_linear_group rk) u
              (group_inv (general_linear_group rk) nu))`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "isub" MATCH_MP_TAC THEN EXPAND_TAC "nu" THEN
        MATCH_MP_TAC CBDEP_IWAHORI_NU_CONJ_INV THEN
        EXISTS_TAC `fk:A->real` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `y0:A^2^2 = group_mul (general_linear_group rk)
                     (group_mul (general_linear_group rk) y0 nu)
                     (group_inv (general_linear_group rk) nu)`
      SUBST1_TAC THENL [cbdep_group_tac; ALL_TAC] THEN
      REMOVE_THEN "eq" (SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `group_inv (general_linear_group rk) (nu:A^2^2) IN
        group_carrier(general_linear_group rk)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      cbdep_group_tac];
    (* every conjugate in the Iwahori subgroup is reached *)
    X_GEN_TAC `x:A^2^2` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `x:A^2^2`]
      CBDEP_IWAHORI_BOTTOM_ROW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u1:A^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "row"))) THEN
    SUBGOAL_THEN
     `(u1:A^2^2) IN group_carrier(general_linear_group rk) /\
      group_inv (general_linear_group rk) u1 IN
      group_carrier(general_linear_group rk) /\
      group_inv (general_linear_group rk) (u1:A^2^2) IN
      gl2_iwahori_subgroup rk /\
      group_inv (general_linear_group rk) (nu:A^2^2) IN
      group_carrier(general_linear_group rk)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ABBREV_TAC
     `m:A^2^2 = group_mul (general_linear_group rk) x u1` THEN
    SUBGOAL_THEN `(m:A^2^2) IN group_carrier(general_linear_group rk)`
    ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group rk)
        (group_inv (general_linear_group rk) (m:A^2^2))
        (group_mul (general_linear_group rk) c m) IN
      gl2_iwahori_subgroup rk`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `group_mul (general_linear_group rk)
          (group_inv (general_linear_group rk) (m:A^2^2))
          (group_mul (general_linear_group rk) c m) =
        group_mul (general_linear_group rk)
          (group_inv (general_linear_group rk) u1)
          (group_mul (general_linear_group rk)
             (group_mul (general_linear_group rk)
                (group_inv (general_linear_group rk) x)
                (group_mul (general_linear_group rk) c x)) u1)`
      SUBST1_TAC THENL
       [EXPAND_TAC "m" THEN cbdep_group_tac; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group rk) m
        (group_inv (general_linear_group rk) u1) = (x:A^2^2)`
    (LABEL_TAC "xm") THENL
     [EXPAND_TAC "m" THEN cbdep_group_tac; ALL_TAC] THEN
    REMOVE_THEN "row" DISJ_CASES_TAC THENL
     [(* the lower left entry of m is 0 *)
      USE_THEN "scov" (MP_TAC o SPEC `m:A^2^2`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "isub" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:A^2^2` (X_CHOOSE_THEN `s:A^2^2`
       (X_CHOOSE_THEN `k:A^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (LABEL_TAC "mk" o SYM))))))) THEN
      SUBGOAL_THEN
       `(y:A^2^2) IN group_carrier(general_linear_group rk) /\
        y$2$1 = ring_0 rk /\
        (s:A^2^2) IN group_carrier(general_linear_group rk) /\
        s$2$1 = ring_0 rk /\
        (k:A^2^2) IN group_carrier(general_linear_group rk)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(k:A^2^2) IN gl2_iwahori_subgroup rk` ASSUME_TAC THENL
       [MATCH_MP_TAC CBDEP_UPPER_FACTOR_IWAHORI THEN
        MAP_EVERY EXISTS_TAC
         [`fk:A->real`; `m:A^2^2`; `s:A^2^2`; `y:A^2^2`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`y:A^2^2`; `s:A^2^2`;
        `group_mul (general_linear_group rk) (k:A^2^2)
           (group_inv (general_linear_group rk) u1)`] THEN
      ASM_REWRITE_TAC[IN_UNION] THEN CONJ_TAC THENL
       [USE_THEN "imul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "xm" (SUBST1_TAC o SYM) THEN
      REMOVE_THEN "mk" (SUBST1_TAC o SYM) THEN
      cbdep_group_tac;
      (* the lower right entry of m is 0 *)
      ABBREV_TAC
       `b:A^2^2 = group_mul (general_linear_group rk) m
                    (group_inv (general_linear_group rk) nu)` THEN
      SUBGOAL_THEN `(b:A^2^2) IN group_carrier(general_linear_group rk)`
      ASSUME_TAC THENL
       [EXPAND_TAC "b" THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group rk) b nu = (m:A^2^2)`
      (LABEL_TAC "mb") THENL
       [EXPAND_TAC "b" THEN cbdep_group_tac; ALL_TAC] THEN
      SUBGOAL_THEN `(b:A^2^2)$2$1 = ring_0 rk` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`rk:A ring`; `t:A`; `b:A^2^2`]
          CBDEP_MUL_NU_ENTRIES) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN
        ASM_REWRITE_TAC[GSYM cbdep_gl_mul] THEN MESON_TAC[];
        ALL_TAC] THEN
      USE_THEN "scov" (MP_TAC o SPEC `b:A^2^2`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "isub" MATCH_MP_TAC THEN
        SUBGOAL_THEN
         `group_mul (general_linear_group rk)
            (group_inv (general_linear_group rk) (b:A^2^2))
            (group_mul (general_linear_group rk) c b) =
          group_mul (general_linear_group rk) nu
            (group_mul (general_linear_group rk)
               (group_mul (general_linear_group rk)
                  (group_inv (general_linear_group rk) m)
                  (group_mul (general_linear_group rk) c m))
               (group_inv (general_linear_group rk) nu))`
        SUBST1_TAC THENL
         [EXPAND_TAC "b" THEN cbdep_group_tac; ALL_TAC] THEN
        EXPAND_TAC "nu" THEN
        MATCH_MP_TAC CBDEP_IWAHORI_NU_CONJ_INV THEN
        EXISTS_TAC `fk:A->real` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:A^2^2` (X_CHOOSE_THEN `s:A^2^2`
       (X_CHOOSE_THEN `k:A^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (LABEL_TAC "bk" o SYM))))))) THEN
      SUBGOAL_THEN
       `(y:A^2^2) IN group_carrier(general_linear_group rk) /\
        y$2$1 = ring_0 rk /\
        (s:A^2^2) IN group_carrier(general_linear_group rk) /\
        s$2$1 = ring_0 rk /\
        (k:A^2^2) IN group_carrier(general_linear_group rk)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(k:A^2^2) IN gl2_iwahori_subgroup rk` ASSUME_TAC THENL
       [MATCH_MP_TAC CBDEP_UPPER_FACTOR_IWAHORI THEN
        MAP_EVERY EXISTS_TAC
         [`fk:A->real`; `b:A^2^2`; `s:A^2^2`; `y:A^2^2`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group rk)
          (group_inv (general_linear_group rk) (nu:A^2^2))
          (group_mul (general_linear_group rk) k nu) IN
        gl2_iwahori_subgroup rk`
      ASSUME_TAC THENL
       [EXPAND_TAC "nu" THEN
        MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`; `k:A^2^2`]
          CBDEP_IWAHORI_NU_CONJ) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul (general_linear_group rk) (y:A^2^2) nu`; `s:A^2^2`;
        `group_mul (general_linear_group rk)
           (group_mul (general_linear_group rk)
              (group_inv (general_linear_group rk) (nu:A^2^2))
              (group_mul (general_linear_group rk) k nu))
           (group_inv (general_linear_group rk) u1)`] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ2_TAC THEN
        EXISTS_TAC `y:A^2^2` THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "imul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REMOVE_THEN "xm" (SUBST1_TAC o SYM) THEN
        REMOVE_THEN "mb" (SUBST1_TAC o SYM) THEN
        REMOVE_THEN "bk" (SUBST1_TAC o SYM) THEN
        cbdep_group_tac]]]);;

(* The case of an element whose centralizer is upper triangular.             *)
let CBDEP_EULER_POINCARE_UPPER = prove
 (`!(rk:A ring) (fk:A->real) (muk:(A^2^2)measure_space)
    (nu1:(A^2^2)measure_space) (c:A^2^2) (v:complex).
     local_field_absolute_value rk fk /\
     haar_measure (general_linear_group rk:(A^2^2)group)
       (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) muk /\
     c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
     gl2_regular_semisimple rk c /\
     (!x:A^2^2. x IN group_centralizer (general_linear_group rk) {c}
                ==> x$2$1 = ring_0 rk) /\
     haar_measure
       (subgroup_generated (general_linear_group rk:(A^2^2)group)
          (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
       (subtopology
          (general_linear_topology rk
             (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
          (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
       nu1 /\
     is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
       (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
       c muk nu1 (gl2_euler_poincare_fn rk) v
     ==> v = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "cup")
       (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_ABS_FACTS0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPEC `rk:A ring` LOCAL_UNIFORMIZER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:A`) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [4;5;6]) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_IWAHORI_OPEN_COMPACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `(c:A^2^2)$2$1 = ring_0 rk` ASSUME_TAC THENL
   [USE_THEN "cup" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A^2^2. x IN group_centralizer (general_linear_group rk) {c}
              ==> x IN group_carrier(general_linear_group rk)`
  (LABEL_TAC "csub") THENL
   [MP_TAC(ISPECL [`general_linear_group rk:(A^2^2)group`; `{c:A^2^2}`]
      SUBGROUP_GROUP_CENTRALIZER) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  (* the two orbital integrals *)
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
    `nu1:(A^2^2)measure_space`; `c:A^2^2`; `v:complex`]
   CBDEP_EULER_POINCARE_SPLIT_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v1:complex` (X_CHOOSE_THEN `v2:complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "o1") (CONJUNCTS_THEN2 (LABEL_TAC "o2")
     SUBST1_TAC)))) THEN
  (* representatives *)
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `c:A^2^2`]
    CBDEP_SPLIT_REPRESENTATIVES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:A^2^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sup")
     (CONJUNCTS_THEN2 (LABEL_TAC "spw") (LABEL_TAC "scov")))))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`; `c:A^2^2`;
                 `S:A^2^2->bool`] CBDEP_IWAHORI_REPRESENTATIVES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC);
    ALL_TAC] THEN
  ABBREV_TAC `nu = ring_mat2 (ring_0 rk) (ring_1 rk) (t:A) (ring_0 rk)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inj")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "s2pw")
     (LABEL_TAC "s2cov"))))) THEN
  (* the sums over the representatives *)
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
    `nu1:(A^2^2)measure_space`; `c:A^2^2`;
    `group_carrier(general_linear_group(local_integers rk):(A^2^2)group)`;
    `S:A^2^2->bool`; `Cx(&1)`; `v1:complex`]
   CBDEP_INDICATOR_ORBITAL_SUM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC);
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
    `nu1:(A^2^2)measure_space`; `c:A^2^2`;
    `gl2_iwahori_subgroup (rk:A ring)`;
    `(S:A^2^2->bool) UNION
     IMAGE (\y. group_mul (general_linear_group rk) y (nu:A^2^2)) S`;
    `Cx(--((&(CARD(ring_carrier(local_residue_field (rk:A ring)))) + &1) /
           &2))`;
    `v2:complex`]
   CBDEP_INDICATOR_ORBITAL_SUM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[FINITE_UNION] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`]
    CBDEP_IWAHORI_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  (* the sum over S u S nu *)
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC CBDEP_VSUM_UNION_IMAGE_EQ_0 THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:A^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN
  SUBGOAL_THEN
   `(y:A^2^2) IN group_carrier(general_linear_group rk) /\
    y$2$1 = ring_0 rk`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `(S:A^2^2->bool) SUBSET group_carrier(general_linear_group rk)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "sup" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z:A^2^2 | z IN group_centralizer (general_linear_group rk) {c} /\
               group_mul (general_linear_group rk)
                 (group_inv (general_linear_group rk) y)
                 (group_mul (general_linear_group rk) z y) IN
               gl2_iwahori_subgroup rk} =
    {z | z IN group_centralizer (general_linear_group rk) {c} /\
         group_mul (general_linear_group rk)
           (group_inv (general_linear_group rk) y)
           (group_mul (general_linear_group rk) z y) IN
         group_carrier(general_linear_group(local_integers rk))} /\
    {z:A^2^2 | z IN group_centralizer (general_linear_group rk) {c} /\
               group_mul (general_linear_group rk)
                 (group_inv (general_linear_group rk)
                    (group_mul (general_linear_group rk) y nu))
                 (group_mul (general_linear_group rk) z
                    (group_mul (general_linear_group rk) y nu)) IN
               gl2_iwahori_subgroup rk} =
    {z | z IN group_centralizer (general_linear_group rk) {c} /\
         group_mul (general_linear_group rk)
           (group_inv (general_linear_group rk) y)
           (group_mul (general_linear_group rk) z y) IN
         group_carrier(general_linear_group(local_integers rk))}`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `z:A^2^2` THEN
    ASM_CASES_TAC
     `(z:A^2^2) IN group_centralizer (general_linear_group rk) {c}` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`; `y:A^2^2`; `z:A^2^2`]
      CBDEP_UPPER_CONJ_MEMBERSHIP) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
        [USE_THEN "csub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
         USE_THEN "cup" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
       ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`; `y:A^2^2`; `c:A^2^2`]
    CBDEP_UPPER_CONJ_MEMBERSHIP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  (* one name for the measure of the stabilizer: its three occurrences   *)
  (* are equal up to the names of bound variables only                    *)
  ABBREV_TAC
   `w = measure_value nu1
         {z:A^2^2 | z IN group_centralizer (general_linear_group rk) {c} /\
                    group_mul (general_linear_group rk)
                      (group_inv (general_linear_group rk) y)
                      (group_mul (general_linear_group rk) z y) IN
                    group_carrier
                     (general_linear_group(local_integers rk))}` THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID;
              COMPLEX_MUL_RID] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_ADD; CX_INJ] THEN
  CONV_TAC REAL_FIELD);;

(* The hyperbolic theorem.                                                   *)
let GL2_EULER_POINCARE_HYPERBOLIC = prove
 (`!(rk:A ring) (fk:A->real) (muk:(A^2^2)measure_space)
    (nu1:(A^2^2)measure_space) (c:A^2^2) (v:complex).
     local_field_absolute_value rk fk /\ ring_char rk = 0 /\
     haar_measure (general_linear_group rk:(A^2^2)group)
       (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) muk /\
     c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
     gl2_regular_semisimple rk c /\
     (?x. x IN ring_carrier rk /\
          ring_pow rk x 2 =
          ring_sub rk (ring_pow rk (ring_matrix_trace rk c) 2)
            (ring_mul rk (ring_of_num rk 4) (ring_matrix_det rk c))) /\
     haar_measure
       (subgroup_generated (general_linear_group rk:(A^2^2)group)
          (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
       (subtopology
          (general_linear_topology rk
             (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
          (group_centralizer (general_linear_group rk:(A^2^2)group) {c}))
       nu1 /\
     is_orbital_integral_on (general_linear_group rk:(A^2^2)group)
       (general_linear_topology rk
          (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
       c muk nu1 (gl2_euler_poincare_fn rk) v
     ==> v = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC)
       (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDEP_ABS_FACTS0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 0 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0;1]) THEN
  MP_TAC(ISPECL [`rk:A ring`; `c:A^2^2`] CBDEP_GL2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_matrix_det rk (c:A^2^2) = ring_0 rk) /\
    ~(ring_sub rk (ring_pow rk (ring_matrix_trace rk (c:A^2^2)) 2)
        (ring_mul rk (ring_of_num rk 4) (ring_matrix_det rk c)) = ring_0 rk)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `gl2_regular_semisimple rk (c:A^2^2)` THEN
    UNDISCH_TAC `(c:A^2^2) IN group_carrier(general_linear_group rk)` THEN
    ASM_SIMP_TAC[gl2_regular_semisimple; IN_GENERAL_LINEAR_GROUP;
                 FIELD_UNIT] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x0:A = ring_0 rk)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_pow rk (ring_0 rk:A) 2 =
      ring_sub rk (ring_pow rk (ring_matrix_trace rk (c:A^2^2)) 2)
        (ring_mul rk (ring_of_num rk 4) (ring_matrix_det rk c))` THEN
    SIMP_TAC[RING_POW_2; RING_0; RING_MUL_LZERO] THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num rk 2:A = ring_0 rk)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `ring_matrix_trace rk (c:A^2^2)`;
    `ring_matrix_det rk (c:A^2^2)`; `x0:A`]
   RING_QUADRATIC_DISTINCT_ROOTS_OF_SQUARE_DISC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_DET; RING_MATRIX_TRACE_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l1:A` (X_CHOOSE_THEN `l2:A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(l1:A = ring_0 rk) /\ ~(l2:A = ring_0 rk)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(ring_matrix_det rk (c:A^2^2) = ring_0 rk)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> is_eq(concl th) &&
                rand(concl th) = `ring_matrix_det rk (c:A^2^2)`)) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    SIMP_TAC[DE_MORGAN_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `(c:A^2^2)$1$1`; `(c:A^2^2)$1$2`; `(c:A^2^2)$2$1`;
    `(c:A^2^2)$2$2`; `l1:A`; `l2:A`] RING_MAT2_SPLIT_DIAGONALIZE) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`rk:A ring`; `c:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
    ASM_REWRITE_TAC[RING_MATRIX_2_COMPONENTS] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:A^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ch" o SYM))) THEN
  ABBREV_TAC `a0 = ring_mat2 (l1:A) (ring_0 rk) (ring_0 rk) l2` THEN
  SUBGOAL_THEN `(a0:A^2^2) IN group_carrier(general_linear_group rk)`
  ASSUME_TAC THENL
   [EXPAND_TAC "a0" THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; FIELD_UNIT;
                 RING_MUL_LZERO; RING_SUB_RZERO; RING_MUL; RING_MATRIX_DET;
                 INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ABBREV_TAC `g:A^2^2 = group_inv (general_linear_group rk) h` THEN
  SUBGOAL_THEN
   `(g:A^2^2) IN group_carrier(general_linear_group rk) /\
    group_mul (general_linear_group rk)
      (group_inv (general_linear_group rk) g)
      (group_mul (general_linear_group rk) a0 g) = c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "g" THEN ASM_SIMP_TAC[GROUP_INV];
      REMOVE_THEN "ch" (SUBST1_TAC o SYM) THEN EXPAND_TAC "g" THEN
      cbdep_group_tac];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group rk:(A^2^2)group`;
    `general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology`;
    `muk:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`;
    `a0:A^2^2`; `g:A^2^2`]
   (INST_TYPE [`:2`,`:N`] CBDOI_ORBITAL_INTEGRAL_CONJUGATE)) THEN
  ASM_REWRITE_TAC[] THEN
  (* no type instantiation of the discharged statement: N is 2 already *)
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPECL [`gl2_euler_poincare_fn (rk:A ring)`; `v:complex`])) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC CBDEP_EULER_POINCARE_UPPER THEN
  MAP_EVERY EXISTS_TAC
   [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
    `pushforward_measure (group_conjugation (general_linear_group rk) g)
       (group_centralizer (general_linear_group rk) {a0:A^2^2})
       (nu1:(A^2^2)measure_space)`;
    `a0:A^2^2`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `gl2_regular_semisimple rk (c:A^2^2)` THEN
    MP_TAC(ISPECL [`rk:A ring`; `g:A^2^2`; `a0:A^2^2`]
      CBDOI_GL_CONJ_TRACE_DET) THEN
    ASM_REWRITE_TAC[gl2_regular_semisimple] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[];
    X_GEN_TAC `x:A^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDEP_DIAGONAL_CENTRALIZER_UPPER THEN
    MAP_EVERY EXISTS_TAC [`l1:A`; `l2:A`] THEN
    ASM_REWRITE_TAC[]]);;

the_interface := cbd_bad_eulerpoincare_saved_interface;;
type_invention_error := cbd_bad_eulerpoincare_saved_tie;;
