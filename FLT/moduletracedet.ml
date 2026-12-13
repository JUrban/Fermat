(* ========================================================================= *)
(* Trace, determinant and characteristic polynomial facts for module         *)
(* endomorphisms.                                                            *)
(*                                                                           *)
(* Contents.                                                                 *)
(*   MODULE_TRACE_DET_SEMICONJ  if h is an isomorphism M -> N with           *)
(*                              h o f = g o h on M, then f and g have the    *)
(*                              same trace and the same determinant;         *)
(*   MODULE_CHARPOLY_DIM_2      on a module with a basis of 2 elements,      *)
(*                              charpoly f = x^2 - trace f * x + det f;      *)
(*   MODULE_CHARPOLY_EQ_DIM_2   there, for s and t in the ring,              *)
(*                              charpoly f = x^2 - s * x + t iff             *)
(*                              trace f = s and det f = t;                   *)
(*   MODULE_CAYLEY_HAMILTON_DIM_2                                            *)
(*       with a basis of 2 elements, f(f x) - trace f * f x + det f * x = 0; *)
(*   RING_VECTOR_MODULE_DIMENSION_2                                          *)
(*       over a field, the module of vectors of length 2 has dimension 2;    *)
(*   RING_MATRIX_2_KERNEL_DIMENSION_1                                        *)
(*       over a field, the kernel of a 2 x 2 matrix m has dimension 1 iff    *)
(*       det m = 0 and m is not the zero matrix;                             *)
(*   RING_MATRIX_2_KERNELS_DIMENSION_1_EQ_DET                                *)
(*       for a <> b, the kernels of t - a and t - b both have dimension 1    *)
(*       iff det(t - a) = 0 and det(t - b) = 0;                              *)
(*   RING_VECTOR_2_PARALLEL                                                  *)
(*       over a field, x = c * y for some c iff x1 * y2 = x2 * y1 (y <> 0);  *)
(*   RING_MATRIX_2_COMMUTE_OF_IRREDUCIBLE_MAP_EIGENVECTOR                    *)
(*       2 x 2 matrices over a field k with no common eigenline over k,      *)
(*       whose images under a ring map into a field share an                 *)
(*       eigenvector, commute pairwise;                                      *)
(*   RING_MATRIX_2_LEFT_IDEAL_ANNIHILATOR                                    *)
(*       over a field, a nonzero proper left ideal of 2 x 2 matrices is the  *)
(*       set of the matrices m with m v = 0, for some nonzero vector v;      *)
(*   RING_MATRIX_2_LEFT_IDEALS_UNIPOTENT_TRANSPORT                           *)
(*       for nonzero proper left ideals J and J', some unipotent g <> 1 of   *)
(*       determinant 1 has m g in J' for every m in J;                       *)
(*   RING_MATRIX_2_LEFT_IDEALS_UNIPOTENT_TRANSPORT_STABLE                    *)
(*       if a left ideal J0 lies in neither J nor J', some unipotent g of    *)
(*       determinant 1 maps J into J' and J0 into J0 by m -> m g;            *)
(*   RING_MATRIX_2_ACTION_CARD_EVEN_POWER                                    *)
(*       a finite group with an action of the ring of 2 x 2 matrices over    *)
(*       integer_mod_ring l, l prime, has order l^(2k) for some k;           *)
(*   RING_MATRIX_2_ACTION_SQUAREFREE_FREE_GENERATOR                          *)
(*       a finite abelian group of order N^4 with an action of the ring of   *)
(*       2 x 2 matrices over integer_mod_ring N, N squarefree, is free of    *)
(*       rank one: some v has every element as m v for exactly one m;        *)
(*   RING_MATRIX_2_ACTION_PRIME_LINEAR_EQUIV_SELF                            *)
(*       a finite abelian group of order l^4 with an action of the ring of   *)
(*       2 x 2 matrices over integer_mod_ring l, l prime, is isomorphic to   *)
(*       that ring as a left module over itself;                             *)
(*   RING_MATRIX_2_PROPER_LEFT_IDEALS_CARD_AND_DISJOINT                      *)
(*       over a finite field k, the ring of 2 x 2 matrices over k has        *)
(*       CARD(k) + 1 left ideals other than {0} and itself, and any two      *)
(*       distinct ones meet in {0};                                          *)
(*   RING_MATRIX_2_ACTION_PRIME_POWER_LINEAR_EQUIV_SELF                      *)
(*       a finite abelian group with an action of the ring of 2 x 2          *)
(*       matrices over integer_mod_ring (l^k), l prime, with l^(4j)          *)
(*       elements killed by l^j for j <= k, is isomorphic to that ring       *)
(*       as a left module over itself;                                       *)
(*   RING_MATRIX_2_LEFT_IDEAL_PRIME_POWER_EXTEND                             *)
(*       a left ideal of the ring of 2 x 2 matrices over                     *)
(*       integer_mod_ring (l^(e+1)), l prime, additively isomorphic to       *)
(*       (Z/l^e)^2, lies in a left ideal J' additively isomorphic to         *)
(*       (Z/l^(e+1))^2 with l J' inside it;                                  *)
(*   GENERAL_LINEAR_GROUP_2_MOD_3_IRREDUCIBLE_CARD_DIVIDES_16                *)
(*       a subgroup of GL_2(Z/3) with no common eigenvector, all unit        *)
(*       determinants and at most 24 elements has order dividing 16;         *)
(*   MODULE_TRACE_DET_QUADRATIC_DIM_2                                        *)
(*       there, if f(f x) - t * f x + n * x = 0 for all x, then              *)
(*       (trace f - t) * f x = (det f - n) * x;                              *)
(*   MODULE_BASIS_SMUL_EQ_ID                                                 *)
(*       over an integral domain, c * p = 0 for a basis vector p gives c = 0; *)
(*   MODULE_TRACE_QUADRATIC_DIM_2                                            *)
(*       over an integral domain, with f(f x) - t * f x + n * x = 0 and      *)
(*       u = trace f - t: u * (u^2 - (t^2 - 4 * n)) = 0;                     *)
(*   MODULE_TRACE_EQ_QUADRATIC_DET_DIM_2                                     *)
(*       there, with f(f x) - a * f x + d * x = 0, det f = d and d nonzero:  *)
(*       trace f = a;                                                        *)
(*   MODULE_CHARPOLY_UNIPOTENT_DIM_2                                         *)
(*       over an integral domain, with a basis of 2 elements and             *)
(*       (f - 1)((f - 1) x) = 0 for all x: charpoly f = (x - 1)^2;           *)
(*   MODULE_HOMOMORPHISM_EXISTS_INT_NOT_IN                                   *)
(*       over a field of characteristic 0, finitely many module maps f t     *)
(*       from k^n with f t c not in a submodule W t for some c: one integer  *)
(*       vector c has f t c not in W t for all t;                            *)
(*   MODULE_HOMOMORPHISM_EXISTS_INT_NE                                       *)
(*       over a field of characteristic 0, finitely many nonzero module      *)
(*       maps f t from k^n and values a t: one integer vector c has          *)
(*       f t c different from a t for all t;                                 *)
(*   MODULE_BILINEAR_ORTHOGONAL_SUBSET_OF_SIMILITUDE                         *)
(*       over a field, with b bilinear and nondegenerate on the right,       *)
(*       g a map of the module onto itself with b (g x) (g y) =              *)
(*       c * b x y, c <> 1 and g x - x in a submodule s for all x:           *)
(*       every y with b x y = 0 for all x in s is in s;                      *)
(*   MODULE_MONOMORPHISM_EXISTS_COMP_EQ_SMUL                                 *)
(*       for a ring homomorphism f from an integral domain k to r,           *)
(*       r-modules V, Y, M with V finitely generated over k and M            *)
(*       torsion-free over k, i: Y -> M and J: V -> M injective and          *)
(*       every m with f(a) m in the image of i for some a <> 0: one          *)
(*       a <> 0 and an injective j: V -> Y with i (j v) = f(a) (J v);        *)
(*   MODULE_EXISTS_ORBIT_KERNEL_SUBMODULE                                    *)
(*       over an integral domain r, a group acting on an r-module by         *)
(*       module maps rho g, a normal subgroup H and a linear form f          *)
(*       with f (rho t x) = f x for t in H: the x with f (rho g x) = 0       *)
(*       for all g form a submodule M, stable under every rho g,             *)
(*       containing rho t x - x for t in H, with x in M whenever             *)
(*       a x is in M for some a <> 0, and inside the kernel of f;            *)
(*   MODULE_EXACTNESS_ALTERNATING_SUM_DIMENSION                              *)
(*       for finite-dimensional vector spaces A n, Q n over a field k in     *)
(*       a long exact sequence A n -> B n -> Q n -> A (n + 1) with f 0       *)
(*       and f M injective: every B n is finitely generated and the sums     *)
(*       over n < M of (-1)^n dim B n and of (-1)^n (dim A n + dim Q n)      *)
(*       agree;                                                              *)
(*   MODULE_IDEAL_PRODUCT_FREE_MODULE_CANCEL                                 *)
(*       for a ring map h: s -> r, an ideal j of r with h b x in j only      *)
(*       if b = 0 or x in j, and a <> 0 in s: if h(a) y is in j F for        *)
(*       the free r-module F = free_module r k, then y is in j F;            *)
(*   CARD_GENERAL_LINEAR_GROUP_INTEGER_MOD_2                                 *)
(*       for a prime p, the group GL_2 over integer_mod_ring p has           *)
(*       (p^2 - 1) (p^2 - p) elements;                                       *)
(*   RING_MATRIX_COMMUTE_SPANNING_IMP_SCALAR                                 *)
(*       a matrix M over r that commutes with every matrix of a set S        *)
(*       whose finite r-combinations give every matrix is scalar;            *)
(*   CARD_SPECIAL_LINEAR_GROUP_INTEGER_MOD_2                                 *)
(*       for a prime p, the group SL_2 over integer_mod_ring p has           *)
(*       p (p^2 - 1) elements;                                               *)
(*   SPECIAL_LINEAR_GROUP_2_GENERATED_DIAGONAL_UNIPOTENT_WEYL                *)
(*       over a field k, SL_2 over k is generated by the matrices            *)
(*       diag(a, 1/a), the matrices [1 z; 0 1] and [0 1; -1 0];              *)
(*   SPECIAL_LINEAR_GROUP_2_INTEGER_EXISTS_REDUCE_EQ_UNIT_SMUL               *)
(*       for a unit a modulo m, every integer pair w is sent to a w          *)
(*       modulo m by some integer matrix of determinant 1;                   *)
(*   RING_MATRIX_2_EQ_SCALAR_OF_SPECIAL_LINEAR_MUL_EQ_SMUL_MUL               *)
(*       a 2 x 2 matrix with nonzero determinant that commutes up to         *)
(*       scalars with SL_2 modulo q (mapped into k) is scalar;               *)
(*   EXISTS_INTEGER_MATRIX_DET_CHINESE_UNITS                                 *)
(*       for distinct primes l, q and units u mod l, v mod q there is an     *)
(*       integer 2 x 2 matrix g whose determinant is a unit mod q l and is   *)
(*       congruent to u mod l and to v mod q;                                *)
(*   RING_MATRIX_MAP_SPANNING                                                *)
(*       if finite k-combinations of a set S of matrices over k give every   *)
(*       matrix over k, then for a ring homomorphism f: k -> K the finite    *)
(*       K-combinations of the images of S under f give every matrix over K; *)
(*   RING_SUM_RELATION_DESCENT                                               *)
(*       for a ring homomorphism f from a field k into L and finitely        *)
(*       many elements v_i of L, not all 0, there are elements w_i of        *)
(*       k, not all 0, satisfying every k-linear relation of the v_i         *)
(*       (coefficients mapped by f);                                         *)
(*   RING_MATRIX_VECTOR_MUL_KERNEL_DESCENT                                   *)
(*       a nonzero common kernel vector over L of the images under f         *)
(*       of square matrices over k gives one over k;                         *)
(*   EXISTS_INTEGER_MATRIX_INVERSE_MOD                                       *)
(*       an integer matrix g whose determinant is a unit mod n has an        *)
(*       integer matrix g' with unit determinant mod n and g g' = 1 = g' g   *)
(*       mod n;                                                              *)
(*   INTEGER_MATRIX_RATIONAL_INVERSE_P_INTEGRAL                              *)
(*       an integer matrix m whose determinant is prime to p has unit        *)
(*       determinant over the reals, and every entry of its inverse is a / b *)
(*       for integers a, b with b prime to p;                                *)
(*   MODULE_CHARPOLY_GROUP_CONJUGATE                                         *)
(*       for a map rho from a group to the endomorphisms of a module with a  *)
(*       finite basis, with rho(1) = I and rho(g h) = rho g o rho h, the     *)
(*       characteristic polynomial of rho(t s t^-1) is that of rho s;        *)
(*   RING_CHARPOLY_USTRING                                                   *)
(*       the characteristic polynomial of the u-string matrix of size        *)
(*       e + 1 is X - a (e = 0) or X^(e - 1) (X^2 - a X + b);                *)
(*   RING_DET_DIAGONAL_ADD_CONST                                             *)
(*       over a finite index set s and any ring, the determinant of          *)
(*       (if i = j then d i else 0) + c is the product of d plus c times the *)
(*       sum over i of the product of d over s DELETE i;                     *)
(*   INTEGER_MATRIX_DET_DIAGONAL_ADD_CONST                                   *)
(*       the same for integer N x N matrices, with iproduct and isum;        *)
(*   RING_KRONECKER_COMMUTE_ONE_UNIQUE                                       *)
(*       a matrix x over r indexed by A#B, A and B finite, commuting with    *)
(*       every a (x) 1 is 1 (x) b for a unique matrix b over r.              *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 49 theorems of this file are kept.   *)

needs "Library/linear_algebra.ml";;
needs "Algebra/flatness.ml";;

let MODULE_CHARPOLY_DIM_2 = prove
 (`!r (M:B group#(A->B->B)) f b.
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE b /\ module_basis r M b /\ CARD b = 2
        ==> module_charpoly r M f =
            poly_add r
             (poly_sub r (poly_pow r (poly_var r one) 2)
                (poly_mul r (poly_const r (module_trace r M f))
                   (poly_var r one)))
             (poly_const r (module_det r M f))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_basis]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`]
    MODULE_ENDOMORPHISM_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`;
                 `a:B->B->A`] MODULE_CHARPOLY_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`;
                 `a:B->B->A`] MODULE_DET_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`;
                 `a:B->B->A`] MODULE_TRACE_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(b:B->bool = {})` ASSUME_TAC THENL
   [ASM_MESON_TAC[CARD_CLAUSES; ARITH_RULE `~(0 = 2)`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff 0 (ring_charpoly r b (a:B->B->A)) = ring_det r b a /\
    coeff 1 (ring_charpoly r b a) = ring_neg r (ring_sum r b (\i. a i i)) /\
    coeff 2 (ring_charpoly r b a) = ring_1 r /\
    !d. 2 < d ==> coeff d (ring_charpoly r b a) = ring_0 r`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`]
      RING_CHARPOLY_COEFF_TRACE) THEN
    MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`]
      RING_CHARPOLY_COEFF_0) THEN
    MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`]
      RING_CHARPOLY_DEG_COEFF) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[RING_DET; RING_RULE
       `ring_mul r (ring_pow r (ring_neg r (ring_1 r)) 2) (x:A) = x`];
      MATCH_MP_TAC COEFF_ABOVE_DEG THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`]
          RING_CHARPOLY) THEN
        SIMP_TAC[POLY_RING; IN_ELIM_THM];
        ASM_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `d:num` THEN
  ASM_SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_SUB; COEFF_POLY_VARPOW;
               COEFF_POLY_MUL_VAR; RING_POWERSERIES_CONST; RING_SUM;
               COEFF_POLY_CONST] THEN
  SUBGOAL_THEN `d = 0 \/ d = 1 \/ d = 2 \/ 2 < d` STRIP_ASSUME_TAC THENL
   [ARITH_TAC;
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_SIMP_TAC[ARITH_RULE `2 < d ==> ~(d = 2) /\ ~(d = 0) /\ ~(d - 1 = 0)`]]
      THEN
  ASM_SIMP_TAC[RING_SUB_LZERO; RING_SUB_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
               RING_NEG_0; RING_0; RING_1; RING_DET; RING_SUM; RING_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Quadratic relations of an endomorphism in dimension 2.                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_CAYLEY_HAMILTON_DIM_2 = prove
 (`!r (M:B group#(A->B->B)) f b.
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE b /\ module_basis r M b /\ CARD b = 2
        ==> !x. x IN group_carrier(FST M)
                ==> group_mul (FST M) (SND M (module_det r M f) x)
                     (group_mul (FST M)
                        (SND M (ring_neg r (module_trace r M f)) (f x))
                        (f(f x))) = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`] THEN
  STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_trace r (G:B group,e:A->B->B) f IN ring_carrier r /\
    module_det r (G,e) f IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[MODULE_TRACE]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_basis]) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`;
                   `b:B->bool`] MODULE_ENDOMORPHISM_MATRIX_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`;
                   `b:B->bool`; `a:B->B->A`] MODULE_DET_BASIS) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff 0 (module_charpoly r (G:B group,e:A->B->B) f) =
    module_det r (G,e) f /\
    coeff 1 (module_charpoly r (G,e) f) = ring_neg r (module_trace r (G,e) f) /\
    coeff 2 (module_charpoly r (G,e) f) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`;
                   `b:B->bool`] MODULE_CHARPOLY_DIM_2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_SUB; COEFF_POLY_VARPOW;
                 COEFF_POLY_MUL_VAR; RING_POWERSERIES_CONST;
                  COEFF_POLY_CONST] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[RING_SUB_LZERO; RING_SUB_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
                 RING_NEG_0; RING_0; RING_1; RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN group_carrier G ==> (f:B->B) y IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `module_homomorphism r ((G:B group,e:A->B->B),(G,e)) f` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ITER 0 f x = x /\ ITER 1 f x = (f:B->B) x /\ ITER 2 f x = f(f x)`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[TWO; ONE; ITER]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(G:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`]
    MODULE_CHARPOLY_CAYLEY_HAMILTON) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!X:num->B. X 0 IN group_carrier G /\ X 1 IN group_carrier G /\
               X 2 IN group_carrier G
               ==> group_sum G (0..2) X =
                   group_mul G (X 0) (group_mul G (X 1) (X 2))`
   (fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o lhand o snd))
  THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[NUMSEG_CONV `0..2`] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT; FINITE_INSERT;
                 FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
    ASM_REWRITE_TAC[CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS)] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[MODULE_SMUL; RING_NEG; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(e:A->B->B) (ring_1 r) (f(f x)) = f(f x)` SUBST1_TAC THENL
   [ASM_SMT_TAC[MODULE_1_SMUL]; REWRITE_TAC[]]);;

let MODULE_TRACE_DET_QUADRATIC_DIM_2 =
  let lemma1 = prove
 (`!G a b c d z:B.
        a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G /\
        d IN group_carrier G /\ z IN group_carrier G /\
        group_mul G (group_div G z b) d = group_id G /\
        group_mul G (group_mul G c z) (group_inv G a) = group_id G
        ==> group_div G a b = group_div G c d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `a:B`; `c:B`; `z:B`] (GROUP_RULE
   `!G a c z:B.
        a IN group_carrier G /\ c IN group_carrier G /\ z IN group_carrier G
        ==> (group_mul G (group_mul G c z) (group_inv G a) = group_id G <=>
             c = group_mul G a (group_inv G z))`)) THEN
  MP_TAC(ISPECL [`G:B group`; `b:B`; `d:B`; `z:B`] (GROUP_RULE
   `!G b d z:B.
        b IN group_carrier G /\ d IN group_carrier G /\ z IN group_carrier G
        ==> (group_mul G (group_div G z b) d = group_id G <=>
             d = group_mul G b (group_inv G z))`)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC(GROUP_RULE
   `!G a b z:B.
        a IN group_carrier G /\ b IN group_carrier G /\ z IN group_carrier G
        ==> group_div G a b =
            group_div G (group_mul G a (group_inv G z))
                        (group_mul G b (group_inv G z))`) THEN
  ASM_REWRITE_TAC[]) in
  let lemma2 = prove
 (`!G a b c d z:B.
        abelian_group G /\
        a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G /\
        d IN group_carrier G /\ z IN group_carrier G /\
        group_mul G (group_div G z b) d = group_id G /\
        group_mul G c (group_mul G (group_inv G a) z) = group_id G
        ==> group_div G a b = group_div G c d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC lemma1 THEN
  EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `group_mul (G:B group) c (group_mul G (group_inv G a) z) = group_id G` THEN
  SUBGOAL_THEN
    `group_mul G (group_inv G a) z = group_mul G z (group_inv G (a:B))`
  SUBST1_TAC THENL [ASM_MESON_TAC[abelian_group; GROUP_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV]) in
  prove
 (`!r (M:B group#(A->B->B)) f b t n.
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE b /\ module_basis r M b /\ CARD b = 2 /\
        t IN ring_carrier r /\ n IN ring_carrier r /\
        (!x. x IN group_carrier(FST M)
             ==> group_mul (FST M)
                  (group_div (FST M) (f(f x)) (SND M t (f x)))
                  (SND M n x) = group_id(FST M))
        ==> !x. x IN group_carrier(FST M)
                ==> SND M (ring_sub r (module_trace r M f) t) (f x) =
                    SND M (ring_sub r (module_det r M f) n) x`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`;
    `t:A`; `n:A`] THEN
  STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_trace r (G:B group,e:A->B->B) f IN ring_carrier r /\
    module_det r (G,e) f IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[MODULE_TRACE]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_basis]) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`;
                   `b:B->bool`] MODULE_ENDOMORPHISM_MATRIX_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`;
                   `b:B->bool`; `a:B->B->A`] MODULE_DET_BASIS) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(G:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`]
    MODULE_CAYLEY_HAMILTON_DIM_2) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!y. y IN group_carrier G ==> (f:B->B) y IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `module_homomorphism r ((G:B group,e:A->B->B),(G,e)) f` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_SUB_SMUL; MODULE_NEG_SMUL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma2 THEN
  EXISTS_TAC `(f:B->B)(f x)` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN ASM_SMT_TAC[MODULE_SMUL]);;

let MODULE_BASIS_SMUL_EQ_ID = prove
 (`!r (M:B group#(A->B->B)) b p c.
        integral_domain r /\ module r M /\ FINITE b /\ module_basis r M b /\
        p IN b /\ c IN ring_carrier r /\ SND M c p = group_id(FST M)
        ==> c = ring_0 r`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`; `p:B`; `c:A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_BASIS_TORSION_FREE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [module_basis]) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`]
    MODULE_INDEPENDENT_NONZERO) THEN
  ASM_REWRITE_TAC[FST; TRIVIAL_RING_10] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[INTEGRAL_DOMAIN_NONTRIVIAL]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_SING; module_torsion; IN_ELIM_THM] THEN
  ASM_MESON_TAC[SUBSET]);;

let MODULE_TRACE_EQ_QUADRATIC_DET_DIM_2 = prove
 (`!r (M:B group#(A->B->B)) f b a d.
        integral_domain r /\ module r M /\ module_homomorphism r (M,M) f /\
        FINITE b /\ module_basis r M b /\ CARD b = 2 /\
        a IN ring_carrier r /\ module_det r M f = d /\ ~(d = ring_0 r) /\
        (!x. x IN group_carrier(FST M)
             ==> group_mul (FST M)
                  (group_div (FST M) (f(f x)) (SND M a (f x)))
                  (SND M d x) = group_id(FST M))
        ==> module_trace r M f = a`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`;
    `a:A`; `d:A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun mth ->
  let ths = map (fun th -> MATCH_MP th mth)
    [MODULE_MUL_SMUL; MODULE_SMUL_MUL; MODULE_SMUL_DIV; MODULE_SMUL_ID;
     MODULE_0_SMUL; MODULE_SMUL] in
  SUBGOAL_THEN
   `module_trace r (G:B group,e:A->B->B) f IN ring_carrier r /\
    module_det r (G,e) f IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[MODULE_TRACE]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_basis]) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`;
                   `b:B->bool`] MODULE_ENDOMORPHISM_MATRIX_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`;
                   `b:B->bool`; `a:B->B->A`] MODULE_DET_BASIS) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`;
                 `a:A`; `d:A`] MODULE_TRACE_DET_QUADRATIC_DIM_2) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ASM_SIMP_TAC[RING_SUB_REFL; MATCH_MP MODULE_0_SMUL mth] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub r (module_trace r (G:B group,e:A->B->B) f) a = ring_0 r`
  MP_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_SUB_EQ_0]] THEN
  ABBREV_TAC `u = ring_sub r (module_trace r (G:B group,e:A->B->B) f) a` THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_SUB]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `u:A`; `d:A`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `?p:B. p IN b` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY] THEN DISCH_TAC THEN
    UNDISCH_TAC `CARD(b:B->bool) = 2` THEN
    ASM_REWRITE_TAC[CARD_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[FST; SND] (ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`; `p:B`]
    MODULE_BASIS_SMUL_EQ_ID)) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(p:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_BASIS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN group_carrier G ==> (f:B->B) y IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `module_homomorphism r ((G:B group,e:A->B->B),(G,e)) f` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP MODULE_SMUL mth) THEN
  SUBGOAL_THEN
   `(f:B->B) p IN group_carrier G /\ f (f p) IN group_carrier G /\
    (e:A->B->B) a (f p) IN group_carrier G /\ e d p IN group_carrier G /\
    group_div G (f (f p)) (e a (f p)) IN group_carrier G /\
    e u (e d p) IN group_carrier G /\ e u (f (f p)) IN group_carrier G /\
    e u (e a (f p)) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_SMT_TAC[GROUP_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->B->B) u (e a (f(p:B))) = group_id G` ASSUME_TAC THENL
   [MP_TAC(SPECL [`u:A`; `a:A`; `(f:B->B) p`]
      (MATCH_MP MODULE_SMUL_SMUL_SYM mth)) THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID mth];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(e:A->B->B) u (group_mul G (group_div G ((f:B->B)(f p)) (e a (f p)))
                               (e d p))` THEN
  CONJ_TAC THENL
   [ASSUM_LIST(fun asl -> SIMP_TAC(ths @
      [GROUP_MUL; GROUP_DIV; GROUP_DIV_REFL; GROUP_MUL_LID; GROUP_ID] @
      filter (fun th -> not(free_in `group_mul (G:B group)` (concl th))) asl));
    ASM_SIMP_TAC[] THEN ASM_SIMP_TAC ths]));;
