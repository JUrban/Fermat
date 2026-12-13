(* ========================================================================= *)
(* Archimedean Casimir identities                                            *)
(*                                                                           *)
(* SPLIT_TRANSFORM_LOCAL_CASIMIR_REAL (GL2(R)): for F smooth with            *)
(* compact support and invariant under SO(2) conjugation, and a1 * a2        *)
(* nonzero,                                                                  *)
(*   split_transform (local_casimir_real F) a1 a2 =                          *)
(*   1/4 split_transform F a1 a2 -                                           *)
(*   1/4 torus_euler_sq (split_transform F) a1 a2.                           *)
(* Route: coordinates z in real^4 for ring_mat2 z1 z2 z3 z4; the Casimir     *)
(* along ring_mat2 as first and second Frechet derivatives along the fields  *)
(* H, E and F; its invariance under SO(2) conjugation (second derivatives    *)
(* expanded in higher partials, symmetric by the Schwarz estimate); then     *)
(* integration along the slices vector[a1; u; 0; a2], where the E-field part *)
(* integrates to 0 and the H-field parts give torus_euler_sq.                *)
(*                                                                           *)
(* RT2_K5_IV_TWISTED_CASIMIR (GL2(C)): for phi smooth with compact support   *)
(* on GL2(C) and SU(2) bi-invariant, and 0 < a1, 0 < a2,                     *)
(*   twisted_split_transform (local_casimir_hol phi) a1 a2 =                 *)
(*   1/4 twisted_split_transform phi a1 a2 -                                 *)
(*   1/4 torus_euler_sq (twisted_split_transform phi) a1 a2.                 *)
(* Route: coordinates in real^8; the transform as an integral over the       *)
(* slice ring_mat2 (Cx(sqrt a1)) v (Cx(&0)) (Cx(sqrt a2)) of the average     *)
(* psi of phi over the central circle, which commutes with the Casimir; for  *)
(* the SU(2) bi-invariant psi the Casimir on the slice is                    *)
(* -1/16 Dh(Dh G) + 1/4 Dh G (the right diagonal field kills the rest and    *)
(* the half-Wirtinger part integrates to 0); the Euler field identity on     *)
(* the slice and the square-root chain give torus_euler_sq.                  *)
(*                                                                           *)
(* RT2_K5_I_PAIRING_ZERO (GL2(C)): for phi as in RT2_K5_IV_TWISTED_CASIMIR,  *)
(* 2 <= k and 0 < r, the discrete series                                     *)
(* pairing of twisted_split_transform phi and twisted_elliptic_transform phi *)
(* at r is 0.  Route: phi is replaced by its central circle average psi; on  *)
(* the matrices of determinant r (and, after the scalar -i, of determinant   *)
(* -r) psi is c(inv_frob_sq g) for a continuous compactly supported profile  *)
(* c (SU(2) x SU(2) orbits of upper triangular and diagonal matrices), and   *)
(* for such monomial inputs the transforms are the fibre sides of the        *)
(* definitions below, whose pairing is 0.                                    *)
(*                                                                           *)
(* Definitions:                                                              *)
(*   fibre_monomial_factor                                                   *)
(*   fibre_arc_integral                                                      *)
(*   elliptic_arc_length                                                     *)
(*   elliptic_fibre_term                                                     *)
(*   split_fibre_term                                                        *)
(*   inv_frob_sq                                                             *)
(*   split_fibre_side                                                        *)
(*   elliptic_fibre_side                                                     *)
(*                                                                           *)
(* Helpers shared by two or more top-level theorems are top-level theorems;  *)
(* all other helpers are local lets.                                         *)
(* ========================================================================= *)

needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_ring.ml";;
needs "FLT/archgl2.ml";;

(* ------------------------------------------------------------------------- *)
(* Smoothness and derivative helpers used by both Casimir identities.        *)
(* ------------------------------------------------------------------------- *)

let HAS_VECTOR_DERIVATIVE_LINE_HIGHER_PARTIAL = prove
 (`!(f:real^M->real^N) (y:real^M) (i:num) (t:real^1).
     f differentiable (at (y + drop t % basis i))
     ==> ((\s:real^1. f(y + drop s % basis i)) has_vector_derivative
          higher_partial [i] f (y + drop t % basis i)) (at t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[higher_partial; has_vector_derivative]
    THEN
  SUBGOAL_THEN
   `(\x:real^1. drop x % frechet_derivative (f:real^M->real^N)
                 (at (y + drop t % basis i)) (basis i)) =
    frechet_derivative f (at (y + drop t % basis i)) o (\x. drop x % basis i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LINEAR_CMUL THEN
    MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\s:real^1. (f:real^M->real^N)(y + drop s % basis i)) =
    f o (\s. y + drop s % basis i)` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\s:real^1. y:real^M`; `\h:real^1. vec 0:real^M`;
                   `\s:real^1. drop s % basis i:real^M`;
                   `\s:real^1. drop s % basis i:real^M`; `at (t:real^1)`]
           HAS_DERIVATIVE_ADD) THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST; VECTOR_ADD_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]]);;

let SMOOTH_ON_UNIV_OF_COMPACT_SUPPORT_OPEN = prove
 (`!(g:real^M->real^N) u k.
     open u /\ smooth_on u g /\ compact k /\ k SUBSET u /\
     (!x. ~(x IN k) ==> g x = vec 0)
     ==> smooth_on (:real^M) g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_on] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:real^M. higher_partial l (g:real^M->real^N) differentiable (at x) /\
               higher_partial l g continuous (at x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^M` THEN ASM_CASES_TAC `(x:real^M) IN u` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o GEN_REWRITE_RULE I
       [smooth_on]) THEN
      ASM_SIMP_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT;
                   CONTINUOUS_ON_EQ_CONTINUOUS_AT];
      SUBGOAL_THEN `~((x:real^M) IN k)` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`g:real^M->real^N`; `(:real^M) DIFF k`; `l:num list`]
        HIGHER_PARTIAL_EQ_0_ON_OPEN) THEN
      ASM_SIMP_TAC[OPEN_DIFF; OPEN_UNIV; COMPACT_IMP_CLOSED; IN_DIFF; IN_UNIV]
        THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `?d. &0 < d /\ !y:real^M. dist(y,x) < d ==> ~(y IN k)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPEC `(:real^M) DIFF k` OPEN_CONTAINS_BALL) THEN
        ASM_SIMP_TAC[OPEN_DIFF; OPEN_UNIV; COMPACT_IMP_CLOSED] THEN
        DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN
        ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; SUBSET; IN_BALL] THEN
        MESON_TAC[DIST_SYM];
        CONJ_TAC THENL
         [MATCH_MP_TAC DIFFERENTIABLE_TRANSFORM_AT THEN
          MAP_EVERY EXISTS_TAC [`(\y. vec 0):real^M->real^N`; `d:real`] THEN
          ASM_SIMP_TAC[DIFFERENTIABLE_CONST];
          MATCH_MP_TAC CONTINUOUS_TRANSFORM_AT THEN
          MAP_EVERY EXISTS_TAC [`(\y. vec 0):real^M->real^N`; `d:real`] THEN
          ASM_SIMP_TAC[CONTINUOUS_CONST]]]];
    ASM_SIMP_TAC[DIFFERENTIABLE_AT_IMP_DIFFERENTIABLE_ON;
                 CONTINUOUS_AT_IMP_CONTINUOUS_ON]]);;

let SMOOTH_ON_CMUL_UNIV = prove
 (`!(f:real^M->real^N) (c:real).
     smooth_on (:real^M) f ==> smooth_on (:real^M) (\x. c % f x)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY THEN
  EXISTS_TAC `\g:real^M->real^N. ?h. smooth_on (:real^M) h /\ g = (\x. c % h
    x)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL [EXISTS_TAC `f:real^M->real^N` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN CONJ_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `h:real^M->real^N` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN
    MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^M)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `h:real^M->real^N`
      STRIP_ASSUME_TAC)
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `higher_partial [i] (h:real^M->real^N)` THEN
    ASM_SIMP_TAC[SMOOTH_ON_HIGHER_PARTIAL; ALL] THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; higher_partial] THEN X_GEN_TAC `x:real^M` THEN
    SUBGOAL_THEN `(h:real^M->real^N) differentiable (at x)` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^M)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `frechet_derivative (\x. c % (h:real^M->real^N) x) (at x) =
                  (\v. c % frechet_derivative h (at x) v)` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
      MATCH_MP_TAC HAS_DERIVATIVE_CMUL THEN
      REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
      REWRITE_TAC[]]]);;

let SMOOTH_ON_COMPONENT_MUL_UNIV = prove
 (`!(h:real^M->real^N) (k:num).
     smooth_on (:real^M) h ==> smooth_on (:real^M) (\y. y$k % h y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!g:real^M->real^N. smooth_on (:real^M) g ==> !x. g
    differentiable (at x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^M)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]; ALL_TAC]
      THEN
  SUBGOAL_THEN `!(h1:real^M->real^N) (h0:real^M->real^N) (x:real^M).
     smooth_on (:real^M) h1 /\ smooth_on (:real^M) h0
     ==> ((\y. y$k % h1 y + h0 y) has_derivative
          (\v. x$k % frechet_derivative h1 (at x) v + v$k % h1 x +
               frechet_derivative h0 (at x) v)) (at x)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\v:real^M. x$k % frechet_derivative (h1:real^M->real^N) (at
      x) v +
                     v$k % h1 x + frechet_derivative (h0:real^M->real^N) (at
                       x) v) =
                  (\v. (x$k % frechet_derivative h1 (at x) v + v$k % h1 x) +
                       frechet_derivative h0 (at x) v)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; VECTOR_ADD_ASSOC]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\y:real^M. y$k`; `\y:real^M. y$k`; `h1:real^M->real^N`;
        `frechet_derivative (h1:real^M->real^N) (at x)`; `x:real^M`]
        HAS_DERIVATIVE_MUL_AT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
       (CONJ_TAC THENL
         [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
          REWRITE_TAC[LINEAR_LIFT_COMPONENT];
          REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN ASM_SIMP_TAC[]]);
      REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY THEN
  EXISTS_TAC `\g:real^M->real^N. ?h1 h0. smooth_on (:real^M) h1 /\
     smooth_on (:real^M) h0 /\ g = (\y. y$k % h1 y + h0 y)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`h:real^M->real^N`; `\y:real^M. vec 0:real^N`] THEN
    ASM_SIMP_TAC[SMOOTH_ON_CONST; OPEN_UNIV; VECTOR_ADD_RID; ETA_AX];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[differentiable] THEN
    EXISTS_TAC `\v:real^M. (x:real^M)$k % frechet_derivative
      (h1:real^M->real^N) (at x) v +
                v$k % h1 x + frechet_derivative (h0:real^M->real^N) (at x) v`
                  THEN
    ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `h1:real^M->real^N`
      (X_CHOOSE_THEN `h0:real^M->real^N` STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC)
        THEN
    MAP_EVERY EXISTS_TAC [`higher_partial [i] (h1:real^M->real^N)`;
      `\y:real^M. (basis i:real^M)$k % (h1:real^M->real^N) y +
                  higher_partial [i] (h0:real^M->real^N) y`] THEN
    ASM_SIMP_TAC[SMOOTH_ON_HIGHER_PARTIAL; ALL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN
      ASM_SIMP_TAC[SMOOTH_ON_CMUL_UNIV; SMOOTH_ON_HIGHER_PARTIAL; ALL;
        ETA_AX];
      ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM; higher_partial] THEN X_GEN_TAC `x:real^M` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`h1:real^M->real^N`; `h0:real^M->real^N`;
      `x:real^M`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    REWRITE_TAC[] THEN VECTOR_ARITH_TAC]);;

let VECTOR_DERIVATIVE_LOCAL_EQ = prove
 (`!(f:real^1->complex) (g:real^1->complex) (x:real^1) (e:real).
     &0 < e /\ (!y:real^1. dist(y,x) < e ==> f y = g y)
     ==> vector_derivative f (at x) = vector_derivative g (at x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[vector_derivative] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:complex` THEN
  EQ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT
    THENL
   [EXISTS_TAC `f:real^1->complex`; EXISTS_TAC `g:real^1->complex`] THEN
  EXISTS_TAC `e:real` THEN ASM_MESON_TAC[]);;

let HIGHER_PARTIAL_SWAP =
  let LINE_INCREMENT_BOUND = prove
   (`!(g:real^1->real^N) g' (c:real^N) (h:real) (B:real).
       &0 <= h /\
       (!t. t IN interval[vec 0,lift h] ==> (g has_vector_derivative g' t) (at
         t)) /\
       (!t. t IN interval[vec 0,lift h] ==> norm(g' t - c) <= B)
       ==> norm(g(lift h) - g(vec 0) - h % c) <= B * h`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\t:real^1. (g:real^1->real^N) t - drop t % c`;
                   `\t:real^1. (g':real^1->real^N) t - c`;
                   `interval[vec 0:real^1,lift h]`; `B:real`]
           VECTOR_DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[CONVEX_INTERVAL] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[has_vector_derivative] THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR
        THEN
      REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
      DISCH_THEN(MP_TAC o SPECL [`lift h`; `vec 0:real^1`]) THEN
      ASM_REWRITE_TAC[ENDS_IN_INTERVAL; INTERVAL_NE_EMPTY_1; LIFT_DROP;
        DROP_VEC] THEN
      REWRITE_TAC[VECTOR_SUB_RZERO; NORM_LIFT; VECTOR_MUL_LZERO] THEN
      ASM_SIMP_TAC[real_abs] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN VECTOR_ARITH_TAC]) in
  let SCHWARZ_ESTIMATE = prove
   (`!s (f:real^M->real^N) x i j e.
       open s /\ x IN s /\ &0 < e /\
       1 <= i /\ i <= dimindex(:M) /\ 1 <= j /\ j <= dimindex(:M) /\
       (!y. y IN s ==> f differentiable (at y)) /\
       (!y. y IN s ==> higher_partial [i] f differentiable (at y)) /\
       higher_partial [j;i] f continuous (at x)
       ==> ?d. &0 < d /\
               !h. &0 < h /\ h < d
                   ==> norm(f(x + h % basis i + h % basis j) - f(x + h % basis
                     i) -
                            (f(x + h % basis j) - f x) -
                            (h * h) % higher_partial [j;i] f x) <= e * h * h`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o GEN_REWRITE_RULE I [continuous_at])
      THEN
    ASM_REWRITE_TAC[dist] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:real^M` o GEN_REWRITE_RULE I
      [OPEN_CONTAINS_BALL]) THEN
    ASM_REWRITE_TAC[SUBSET; IN_BALL; dist] THEN
    DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min d1 d2 / &3` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `h:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!a b. &0 <= a /\ a <= h /\ &0 <= b /\ b <= h
            ==> (x + a % basis i + b % basis j:real^M) IN s /\
                norm(higher_partial [j;i] (f:real^M->real^N)
                       (x + a % basis i + b % basis j) -
                     higher_partial [j;i] f x) < e`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `norm(x - (x + a % basis i + b % basis j:real^M)) < min d1
        d2`
      ASSUME_TAC THENL
       [REWRITE_TAC[VECTOR_ARITH `x - (x + a + b):real^N = --(a + b)`; NORM_NEG]
         THEN
        MATCH_MP_TAC REAL_LET_TRANS THEN
        EXISTS_TAC `norm(a % basis i:real^M) + norm(b % basis j:real^M)` THEN
        REWRITE_TAC[NORM_TRIANGLE; NORM_MUL] THEN ASM_SIMP_TAC[NORM_BASIS] THEN
        ASM_REAL_ARITH_TAC;
        CONJ_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
          FIRST_X_ASSUM MATCH_MP_TAC THEN
          ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b. &0 <= a /\ a <= h /\ &0 <= b /\ b <= h
            ==> (f:real^M->real^N) differentiable (at (x + a % basis i + b %
              basis j)) /\
                higher_partial [i] f differentiable (at (x + a % basis i + b %
                  basis j))`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. t IN interval[vec 0,lift h]
          ==> norm((higher_partial [i] (f:real^M->real^N)
                      ((x + h % basis j) + drop t % basis i) -
                    higher_partial [i] f (x + drop t % basis i)) -
                   h % higher_partial [j;i] f x) <= e * h`
    ASSUME_TAC THENL
     [X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP]
       THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`\r:real^1. higher_partial [i] (f:real^M->real^N)
                      ((x + drop t % basis i) + drop r % basis j)`;
        `\r:real^1. higher_partial [j;i] (f:real^M->real^N)
                      ((x + drop t % basis i) + drop r % basis j)`;
        `higher_partial [j;i] (f:real^M->real^N) x`; `h:real`; `e:real`]
       LINE_INCREMENT_BOUND) THEN
      REWRITE_TAC[LIFT_DROP; DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REWRITE_TAC[IN_INTERVAL_1; DROP_VEC;
         LIFT_DROP] THEN
        CONJ_TAC THEN X_GEN_TAC `r:real^1` THEN STRIP_TAC THENL
         [MP_TAC(ISPECL [`higher_partial [i] (f:real^M->real^N)`;
                         `x + drop t % basis i:real^M`; `j:num`; `r:real^1`]
                 HAS_VECTOR_DERIVATIVE_LINE_HIGHER_PARTIAL) THEN
          REWRITE_TAC[higher_partial] THEN DISCH_THEN MATCH_MP_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPECL [`drop t`; `drop r`]) THEN
          ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          REWRITE_TAC[higher_partial; VECTOR_ADD_ASSOC] THEN SIMP_TAC[];
          UNDISCH_THEN
           `!a b. &0 <= a /\ a <= h /\ &0 <= b /\ b <= h
                  ==> (x + a % basis i + b % basis j:real^M) IN s /\
                      norm(higher_partial [j;i] (f:real^M->real^N)
                             (x + a % basis i + b % basis j) -
                           higher_partial [j;i] f x) < e`
           (MP_TAC o SPECL [`drop t`; `drop r`]) THEN
          ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          REWRITE_TAC[VECTOR_ADD_ASSOC] THEN REAL_ARITH_TAC];
        REWRITE_TAC[VECTOR_ARITH `(x + h % basis j) + drop t % basis i:real^M =
                                  (x + drop t % basis i) + h % basis j`] THEN
        SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\t:real^1. (f:real^M->real^N)((x + h % basis j) + drop t % basis i) -
                  f(x + drop t % basis i)`;
      `\t:real^1. higher_partial [i] (f:real^M->real^N)
                    ((x + h % basis j) + drop t % basis i) -
                  higher_partial [i] f (x + drop t % basis i)`;
      `h % higher_partial [j;i] (f:real^M->real^N) x`; `h:real`; `e * h:real`]
     LINE_INCREMENT_BOUND) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REWRITE_TAC[LIFT_DROP; DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP]
       THEN
      STRIP_TAC THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_LINE_HIGHER_PARTIAL THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL [`drop t`; `h:real`]);
        FIRST_X_ASSUM(MP_TAC o SPECL [`drop t`; `&0:real`])] THEN
      (ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN MATCH_MP_TAC EQ_IMP THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN VECTOR_ARITH_TAC;
      REWRITE_TAC[VECTOR_MUL_ASSOC; REAL_MUL_ASSOC;
                  VECTOR_ARITH `(x + b) + a:real^N = x + a + b`]]) in
  prove
   (`!s (f:real^M->real^N) x i j.
       open s /\ smooth_on s f /\ x IN s /\
       1 <= i /\ i <= dimindex(:M) /\ 1 <= j /\ j <= dimindex(:M)
       ==> higher_partial [i;j] f x = higher_partial [j;i] f x`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [smooth_on]) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `[]:num list` th) THEN MP_TAC(SPEC `[i]:num list` th) THEN
      MP_TAC(SPEC `[j]:num list` th) THEN MP_TAC(SPEC `[j;i]:num list` th) THEN
      MP_TAC(SPEC `[i;j]:num list` th)) THEN
    ASM_SIMP_TAC[ALL; DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT;
                 CONTINUOUS_ON_EQ_CONTINUOUS_AT] THEN
    REWRITE_TAC[CONJUNCT1 higher_partial] THEN REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[GSYM VECTOR_SUB_EQ] THEN REWRITE_TAC[GSYM NORM_EQ_0] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ ~(&0 < x) ==> x = &0`) THEN
    REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
    ABBREV_TAC `e = norm(higher_partial [i;j] (f:real^M->real^N) x -
                         higher_partial [j;i] f x) / &4` THEN
    SUBGOAL_THEN `&0 < (e:real)` ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`s:real^M->bool`; `f:real^M->real^N`; `x:real^M`;
                   `j:num`; `i:num`; `e:real`] SCHWARZ_ESTIMATE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`s:real^M->bool`; `f:real^M->real^N`; `x:real^M`;
                   `i:num`; `j:num`; `e:real`] SCHWARZ_ESTIMATE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `k = min d1 d2 / &2` THEN
    SUBGOAL_THEN `&0 < k /\ k < (d1:real) /\ k < d2` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC
      THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC
      THEN
    SUBGOAL_THEN
     `norm((k * k) % higher_partial [i;j] (f:real^M->real^N) x -
           (k * k) % higher_partial [j;i] f x) <= e * k * k + e * k * k`
    MP_TAC THENL
     [POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
      SUBST1_TAC(VECTOR_ARITH `x + k % basis j + k % basis i:real^M =
                               x + k % basis i + k % basis j`) THEN
      SPEC_TAC(`(e:real) * (k:real) * (k:real)`,`cc:real`) THEN
      SPEC_TAC(`(k * k) % higher_partial [i;j] (f:real^M->real^N)
        x`,`w1:real^N`) THEN
      SPEC_TAC(`(k * k) % higher_partial [j;i] (f:real^M->real^N)
        x`,`z1:real^N`) THEN
      SPEC_TAC(`(f:real^M->real^N)(x + k % basis i + k % basis j)`,`q1:real^N`)
        THEN
      SPEC_TAC(`(f:real^M->real^N)(x + k % basis i)`,`q2:real^N`) THEN
      SPEC_TAC(`(f:real^M->real^N)(x + k % basis j)`,`q3:real^N`) THEN
      SPEC_TAC(`(f:real^M->real^N) x`,`q4:real^N`) THEN
      CONV_TAC NORM_ARITH;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM VECTOR_SUB_LDISTRIB; NORM_MUL] THEN
    SUBGOAL_THEN `norm(higher_partial [i;j] (f:real^M->real^N) x -
                       higher_partial [j;i] f x) = &4 * e` SUBST1_TAC THENL
     [EXPAND_TAC "e" THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < ((k:real) * k) * e` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < (k:real) ==> abs k = k`] THEN
    REAL_ARITH_TAC);;

let SPLIT_TRANSFORM_SO2_CONJ_INVARIANT = prove
 (`!(f:real^2^2->complex) (a1:real) (a2:real).
     so2_conj_invariant f /\ ~(a1 * a2 = &0)
     ==> split_transform f a1 a2 =
         integral (:real^1) (\u:real^1. f(ring_mat2 a1 (drop u) (&0) a2))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[split_transform] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[so2_conj_invariant]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INTEGRAL_CONST] THEN
  SIMP_TAC[CONTENT_1; LIFT_DROP; REAL_LE_MUL; REAL_POS; PI_POS_LE] THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  SUBGOAL_THEN `&1 / (&2 * pi) * (&2 * pi - &0) = &1` SUBST1_TAC THENL
   [MP_TAC PI_POS THEN CONV_TAC REAL_FIELD; REWRITE_TAC[COMPLEX_MUL_LID]]);;

let SMOOTH_COMPACT_GL2R_UNIV =
  let OPEN_GL2R_COORDS = prove
   (`open {x:real^4 | ~(det(ring_mat2 (x$1) (x$2) (x$3) (x$4):real^2^2) = &0)}`,
    REWRITE_TAC[DET_2; RING_MAT2_COMPONENT] THEN
    MP_TAC(ISPECL [`\x:real^4. lift(x$1 * x$4 - x$2 * x$3)`;
                   `(:real^1) DIFF {vec 0}`] CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
    REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING; GSYM DROP_EQ; DROP_VEC; LIFT_DROP]
      THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING] THEN
    GEN_TAC THEN REWRITE_TAC[LIFT_SUB; LIFT_CMUL] THEN
    MATCH_MP_TAC CONTINUOUS_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MUL THEN
    SIMP_TAC[o_DEF; CONTINUOUS_AT_LIFT_COMPONENT; DIMINDEX_4; ARITH]) in
  prove
   (`!F:real^2^2->complex.
       smooth_compact_gl2r F
       ==> smooth_on (:real^4)
             (\x:real^4. F(ring_mat2 (x$1) (x$2) (x$3) (x$4))) /\
           compact(closure
             {x:real^4 | ~(F(ring_mat2 (x$1) (x$2) (x$3) (x$4)) = Cx(&0))})`,
    GEN_TAC THEN REWRITE_TAC[smooth_compact_gl2r] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `k:real^4->bool` STRIP_ASSUME_TAC)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_UNIV_OF_COMPACT_SUPPORT_OPEN THEN
      MAP_EVERY EXISTS_TAC
       [`{x:real^4 | ~(det(ring_mat2 (x$1) (x$2) (x$3) (x$4):real^2^2) = &0)}`;
        `k:real^4->bool`] THEN
      ASM_REWRITE_TAC[OPEN_GL2R_COORDS; COMPLEX_VEC_0] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      REWRITE_TAC[COMPACT_CLOSURE] THEN MATCH_MP_TAC BOUNDED_SUBSET THEN
      EXISTS_TAC `k:real^4->bool` THEN ASM_SIMP_TAC[COMPACT_IMP_BOUNDED] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let RING_MAT2_MUL_REAL = prove
 (`!a b c d e f g h:real.
     (ring_mat2 a b c d ** ring_mat2 e f g h:real^2^2) =
     ring_mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d *
       h)`,
  SIMP_TAC[CART_EQ; matrix_mul; LAMBDA_BETA; DIMINDEX_2; FORALL_2; SUM_2;
           RING_MAT2_COMPONENT; ARITH]);;

let SMOOTH_COMPACT_LINEAR_FIELD_4 = prove
 (`!(Q:real^4->complex) (a1:real) (a2:real) (a3:real) (a4:real)
    (p1:num) (p2:num) (p3:num) (p4:num).
     smooth_on (:real^4) Q /\ compact(closure{x:real^4 | ~(Q x = Cx(&0))})
     ==> smooth_on (:real^4) (\y. frechet_derivative Q (at y)
            (vector[a1 * y$p1; a2 * y$p2; a3 * y$p3; a4 * y$p4])) /\
         compact(closure{y:real^4 | ~(frechet_derivative Q (at y)
            (vector[a1 * y$p1; a2 * y$p2; a3 * y$p3; a4 * y$p4]) = Cx(&0))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y:real^4. frechet_derivative (Q:real^4->complex) (at y)
            (vector[a1 * y$p1; a2 * y$p2; a3 * y$p3; a4 * y$p4]) =
     y$p1 % (a1 % higher_partial [1] Q y) + y$p2 % (a2 % higher_partial [2] Q
       y) +
     y$p3 % (a3 % higher_partial [3] Q y) + y$p4 % (a4 % higher_partial [4] Q
       y)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(Q:real^4->complex) differentiable (at y)` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^4)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ASM_SIMP_TAC[FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL]] THEN
    REWRITE_TAC[DIMINDEX_4; NUMSEG_CONV `1..4`] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
    REWRITE_TAC[VECTOR_4; VECTOR_ADD_RID] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC SMOOTH_ON_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN
     CONJ_TAC) THEN
    MATCH_MP_TAC SMOOTH_ON_COMPONENT_MUL_UNIV THEN
    MATCH_MP_TAC SMOOTH_ON_CMUL_UNIV THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
    ASM_REWRITE_TAC[ALL; DIMINDEX_4] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [COMPACT_CLOSURE]) THEN
  REWRITE_TAC[COMPACT_CLOSURE] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BOUNDED_CLOSURE) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] BOUNDED_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:real^4` THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Q:real^4->complex`]
    HIGHER_PARTIAL_EQ_0_OUTSIDE_CLOSURE_SUPPORT) THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `~((y:real^4) IN closure {x |
      ~((Q:real^4->complex) x = Cx(&0))})`)]) THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VECTOR_MUL_RZERO; VECTOR_ADD_LID]);;

let INTEGRABLE_LINE_HIGHER_PARTIAL = prove
 (`!(Q:real^4->complex) (y:real^4) (j:num) (l:num list).
     smooth_on (:real^4) Q /\ compact(closure{x:real^4 | ~(Q x = Cx(&0))}) /\
     1 <= j /\ j <= 4 /\ ALL (\i:num. 1 <= i /\ i <= dimindex(:4)) l
     ==> (\u:real^1. higher_partial l Q (y + drop u % basis j)) integrable_on
       (:real^1) /\
         (\u:real^1. drop u % higher_partial l Q (y + drop u % basis j))
         integrable_on (:real^1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `B = R + norm(y:real^4) + &1` THEN
  SUBGOAL_THEN `!u:real^1.
     ~(u IN interval[lift(--B),lift B])
     ==> higher_partial l (Q:real^4->complex) (y + drop u % basis j) = vec 0`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; DE_MORGAN_THM;
     REAL_NOT_LE] THEN
    DISCH_TAC THEN MATCH_MP_TAC HIGHER_PARTIAL_EQ_0_OUTSIDE_CLOSURE_SUPPORT
      THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y + drop u % basis j:real^4`) THEN
    ASM_REWRITE_TAC[REAL_NOT_LE] THEN
    MP_TAC(ISPECL [`y + drop u % basis j:real^4`; `j:num`] COMPONENT_LE_NORM)
      THEN
    MP_TAC(ISPECL [`y:real^4`; `j:num`] COMPONENT_LE_NORM) THEN
    ASM_SIMP_TAC[DIMINDEX_4; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
      BASIS_COMPONENT] THEN
    UNDISCH_TAC `drop(u:real^1) < --B \/ B < drop u` THEN
    EXPAND_TAC "B" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\u:real^1. higher_partial l (Q:real^4->complex) (y + drop u %
    basis j))
         continuous_on (:real^1)` ASSUME_TAC THENL
   [SUBGOAL_THEN `higher_partial l (Q:real^4->complex) continuous_on
     (:real^4)` MP_TAC THENL
     [ASM_SMT_TAC[smooth_on]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(\u:real^1. higher_partial l (Q:real^4->complex) (y + drop u
      % basis j)) =
                  higher_partial l Q o (\u. y + drop u % basis j)` SUBST1_TAC
                    THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [ALL_TAC; ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]] THEN
    MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_VMUL THEN REWRITE_TAC[o_DEF; LIFT_DROP;
      CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_ON_SUPERSET THEN
  EXISTS_TAC `interval[lift(--B),lift B]` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  ASM_SIMP_TAC[VECTOR_MUL_RZERO] THEN
  MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  TRY(MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[o_DEF; LIFT_DROP;
    CONTINUOUS_ON_ID]) THEN
  ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]);;

let LOCAL_CASIMIR_REAL_RING_MAT2 =
  let DD_RING_MAT2_CURVE = prove
   (`!(q:real^2^2->complex) (Q:real^4->complex) (m:real->real^2^2) (y:real^4)
      (c:real^1->real^4) (v:real^4).
       (!z:real^4. q(ring_mat2 (z$1) (z$2) (z$3) (z$4)) = Q z) /\
       (!t:real^1. ring_mat2 (y$1) (y$2) (y$3) (y$4) ** m(drop t) =
                   ring_mat2 ((c t)$1) ((c t)$2) ((c t)$3) ((c t)$4)) /\
       c(lift(&0)) = y /\ (c has_vector_derivative v) (at (lift(&0))) /\
       Q differentiable (at y)
       ==> (if (\t:real^1. q(ring_mat2 (y$1) (y$2) (y$3) (y$4) ** m(drop t)))
               differentiable (at (lift(&0)))
            then vector_derivative
                   (\t:real^1. q(ring_mat2 (y$1) (y$2) (y$3) (y$4) ** m(drop
                     t)))
                   (at (lift(&0)))
            else Cx(&0)) = frechet_derivative Q (at y) v`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `((\t:real^1. (Q:real^4->complex)((c:real^1->real^4) t))
       has_vector_derivative
       frechet_derivative Q (at (y:real^4)) (v:real^4)) (at (lift(&0)))`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[has_vector_derivative]) THEN
      REWRITE_TAC[has_vector_derivative] THEN
      FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [FRECHET_DERIVATIVE_WORKS])
        THEN
      MP_TAC(ISPECL [`c:real^1->real^4`; `Q:real^4->complex`;
        `\h:real^1. drop h % (v:real^4)`;
        `frechet_derivative (Q:real^4->complex) (at (y:real^4))`;
        `lift(&0)`] DIFF_CHAIN_AT) THEN
      ASM_SIMP_TAC[o_DEF; LINEAR_CMUL; LINEAR_FRECHET_DERIVATIVE];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE)
      THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
    ASM_REWRITE_TAC[]) in
  let LIFT_VD_TAC : tactic = fun (asl,w) ->
    let f = rand(rator(rator w)) and f' = rand(rator w) and net = rand w in
    let x,body = dest_abs f in
    let s = mk_var("s",`:real`) in
    let e = subst [s,mk_comb(`drop`,x)] (rand body) in
    let th = INST [mk_abs(s,e),`f:real->real`; rand f',`f':real`;
                   rand(rand net),`x:real`] HAS_REAL_VECTOR_DERIVATIVE_AT in
    (MP_TAC th THEN REWRITE_TAC[o_DEF] THEN
     DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
     REAL_DIFF_TAC THEN REWRITE_TAC[REAL_EXP_0; REAL_NEG_0] THEN
     REAL_ARITH_TAC) (asl,w) in
  let DD_RING_MAT2_H = prove
   (`!(q:real^2^2->complex) (Q:real^4->complex) (y:real^4).
       (!z:real^4. q(ring_mat2 (z$1) (z$2) (z$3) (z$4)) = Q z) /\
       Q differentiable (at y)
       ==> (if (\t:real^1. q(ring_mat2 (y$1) (y$2) (y$3) (y$4) **
                  ring_mat2 (exp(drop t)) (&0) (&0) (exp(--(drop t)))))
               differentiable (at (lift(&0)))
            then vector_derivative
                   (\t:real^1. q(ring_mat2 (y$1) (y$2) (y$3) (y$4) **
                      ring_mat2 (exp(drop t)) (&0) (&0) (exp(--(drop t)))))
                   (at (lift(&0)))
            else Cx(&0)) =
           frechet_derivative Q (at y) (vector[y$1; --(y$2); y$3; --(y$4)])`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`q:real^2^2->complex`; `Q:real^4->complex`;
      `\t:real. ring_mat2 (exp t) (&0) (&0) (exp(--t)):real^2^2`; `y:real^4`;
      `\t:real^1. vector[(y:real^4)$1 * exp(drop t); y$2 * exp(--(drop t));
                         y$3 * exp(drop t); y$4 * exp(--(drop t))]:real^4`;
      `vector[(y:real^4)$1; --(y$2); y$3; --(y$4)]:real^4`]
      DD_RING_MAT2_CURVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_MAT2_MUL_REAL; VECTOR_4; DROP_VEC; LIFT_DROP] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_MAT2_EQ; REAL_MUL_RZERO; REAL_ADD_RID; REAL_ADD_LID];
      SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; LIFT_NUM; DROP_VEC;
               REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID];
      ONCE_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPONENTWISE_AT] THEN
      REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4] THEN
      REPEAT CONJ_TAC THEN LIFT_VD_TAC]) in
  let DD_CURVE_TAC m c v =
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`q:real^2^2->complex`; `Q:real^4->complex`; m; `y:real^4`;
                   c; v] DD_RING_MAT2_CURVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_MAT2_MUL_REAL; VECTOR_4; DROP_VEC; LIFT_DROP] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_MAT2_EQ; REAL_MUL_RZERO; REAL_MUL_RID; REAL_ADD_RID;
                  REAL_ADD_LID];
      SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; LIFT_NUM; DROP_VEC;
               REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID; REAL_MUL_RZERO;
               REAL_ADD_LID; REAL_ADD_RID];
      ONCE_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPONENTWISE_AT] THEN
      REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4] THEN
      REPEAT CONJ_TAC THEN LIFT_VD_TAC] in
  let DD_RING_MAT2_E = prove
   (`!(q:real^2^2->complex) (Q:real^4->complex) (y:real^4).
       (!z:real^4. q(ring_mat2 (z$1) (z$2) (z$3) (z$4)) = Q z) /\
       Q differentiable (at y)
       ==> (if (\t:real^1. q(ring_mat2 (y$1) (y$2) (y$3) (y$4) **
                  ring_mat2 (&1) (drop t) (&0) (&1)))
               differentiable (at (lift(&0)))
            then vector_derivative
                   (\t:real^1. q(ring_mat2 (y$1) (y$2) (y$3) (y$4) **
                      ring_mat2 (&1) (drop t) (&0) (&1)))
                   (at (lift(&0)))
            else Cx(&0)) =
           frechet_derivative Q (at y) (vector[&0; y$1; &0; y$3])`,
    DD_CURVE_TAC `\t:real. ring_mat2 (&1) t (&0) (&1):real^2^2`
     `\t:real^1. vector[(y:real^4)$1; y$1 * drop t + y$2;
                        y$3; y$3 * drop t + y$4]:real^4`
     `vector[&0; (y:real^4)$1; &0; y$3]:real^4`) in
  let DD_RING_MAT2_F = prove
   (`!(q:real^2^2->complex) (Q:real^4->complex) (y:real^4).
       (!z:real^4. q(ring_mat2 (z$1) (z$2) (z$3) (z$4)) = Q z) /\
       Q differentiable (at y)
       ==> (if (\t:real^1. q(ring_mat2 (y$1) (y$2) (y$3) (y$4) **
                  ring_mat2 (&1) (&0) (drop t) (&1)))
               differentiable (at (lift(&0)))
            then vector_derivative
                   (\t:real^1. q(ring_mat2 (y$1) (y$2) (y$3) (y$4) **
                      ring_mat2 (&1) (&0) (drop t) (&1)))
                   (at (lift(&0)))
            else Cx(&0)) =
           frechet_derivative Q (at y) (vector[y$2; &0; y$4; &0])`,
    DD_CURVE_TAC `\t:real. ring_mat2 (&1) (&0) t (&1):real^2^2`
     `\t:real^1. vector[(y:real^4)$1 + y$2 * drop t; y$2;
                        y$3 + y$4 * drop t; y$4]:real^4`
     `vector[(y:real^4)$2; &0; y$4; &0]:real^4`) in
  prove
   (`!(f:real^2^2->complex) (G:real^4->complex) (VH:real^4->complex)
      (VHH:real^4->complex) (VF:real^4->complex) (VEF:real^4->complex)
      (y:real^4).
       (!z:real^4. f(ring_mat2 (z$1) (z$2) (z$3) (z$4)) = G z) /\
       smooth_on (:real^4) G /\ compact(closure{x:real^4 | ~(G x = Cx(&0))}) /\
       (!z:real^4. VH z = frechet_derivative G (at z)
                            (vector[z$1; --(z$2); z$3; --(z$4)])) /\
       (!z:real^4. VHH z = frechet_derivative VH (at z)
                             (vector[z$1; --(z$2); z$3; --(z$4)])) /\
       (!z:real^4. VF z = frechet_derivative G (at z)
                            (vector[z$2; &0; z$4; &0])) /\
       (!z:real^4. VEF z = frechet_derivative VF (at z)
                             (vector[&0; z$1; &0; z$3]))
       ==> local_casimir_real f (ring_mat2 (y$1) (y$2) (y$3) (y$4)) =
           --((Cx(&1 / &4) * VHH y - Cx(&1 / &2) * VH y) + VEF y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `smooth_on (:real^4) (VH:real^4->complex)` ASSUME_TAC THENL
     [SUBGOAL_THEN `VH = (\z:real^4. frechet_derivative (G:real^4->complex) (at
       z)
                            (vector[z$1; --(z$2); z$3; --(z$4)]))` SUBST1_TAC
                              THENL
       [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
      MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG]
       (ISPECL [`G:real^4->complex`; `&1:real`; `--(&1):real`; `&1:real`;
         `--(&1):real`;
                `1:num`; `2:num`; `3:num`; `4:num`]
                  SMOOTH_COMPACT_LINEAR_FIELD_4)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `smooth_on (:real^4) (VF:real^4->complex)` ASSUME_TAC THENL
     [SUBGOAL_THEN `VF = (\z:real^4. frechet_derivative (G:real^4->complex) (at
       z)
                            (vector[z$2; &0; z$4; &0]))` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
      MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LZERO]
       (ISPECL [`G:real^4->complex`; `&1:real`; `&0:real`; `&1:real`; `&0:real`;
                `2:num`; `1:num`; `4:num`; `1:num`]
                  SMOOTH_COMPACT_LINEAR_FIELD_4)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!z:real^4. (G:real^4->complex) differentiable (at z) /\
                  (VH:real^4->complex) differentiable (at z) /\
                  (VF:real^4->complex) differentiable (at z)` ASSUME_TAC THENL
     [GEN_TAC THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC(ISPEC `(:real^4)` SMOOTH_ON_IMP_DIFFERENTIABLE_AT) THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:real^4.
        (if (\t:real^1. f(ring_mat2 (z$1) (z$2) (z$3) (z$4) **
               ring_mat2 (exp(drop t)) (&0) (&0) (exp(--(drop t)))))
            differentiable (at (lift(&0)))
         then vector_derivative
                (\t:real^1. f(ring_mat2 (z$1) (z$2) (z$3) (z$4) **
                   ring_mat2 (exp(drop t)) (&0) (&0) (exp(--(drop t)))))
                (at (lift(&0)))
         else Cx(&0)) = (VH:real^4->complex) z`
    ASSUME_TAC THENL
     [GEN_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DD_RING_MAT2_H THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:real^4.
        (if (\t:real^1. f(ring_mat2 (z$1) (z$2) (z$3) (z$4) **
               ring_mat2 (&1) (&0) (drop t) (&1)))
            differentiable (at (lift(&0)))
         then vector_derivative
                (\t:real^1. f(ring_mat2 (z$1) (z$2) (z$3) (z$4) **
                   ring_mat2 (&1) (&0) (drop t) (&1)))
                (at (lift(&0)))
         else Cx(&0)) = (VF:real^4->complex) z`
    ASSUME_TAC THENL
     [GEN_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DD_RING_MAT2_F THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`\x:real^2^2. if (\t:real^1. f(x ** ring_mat2 (exp(drop t)) (&0) (&0)
                                        (exp(--(drop t)))))
                       differentiable (at (lift(&0)))
                    then vector_derivative
                           (\t:real^1. f(x ** ring_mat2 (exp(drop t)) (&0) (&0)
                                           (exp(--(drop t)))))
                           (at (lift(&0)))
                    else Cx(&0)`;
      `VH:real^4->complex`; `y:real^4`] DD_RING_MAT2_H)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`\x:real^2^2. if (\t:real^1. f(x ** ring_mat2 (&1) (&0) (drop t) (&1)))
                       differentiable (at (lift(&0)))
                    then vector_derivative
                           (\t:real^1. f(x ** ring_mat2 (&1) (&0) (drop t)
                             (&1)))
                           (at (lift(&0)))
                    else Cx(&0)`;
      `VF:real^4->complex`; `y:real^4`] DD_RING_MAT2_E)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    REWRITE_TAC[local_casimir_real; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[]);;

let SO2_CONJ_INVARIANT_LOCAL_CASIMIR_REAL =
  let FRECHET_DERIVATIVE_COMPOSE_LINEAR_AT = prove
   (`!(Q:real^4->complex) (L:real^4->real^4) (z:real^4) (w:real^4).
       linear L /\ Q differentiable (at (L z))
       ==> frechet_derivative (\x:real^4. Q(L x)) (at z) w =
           frechet_derivative Q (at (L z)) (L w)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `((\x:real^4. (Q:real^4->complex)(L x)) has_derivative
                   (frechet_derivative Q (at ((L:real^4->real^4) z)) o L)) (at
                     z)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(\x:real^4. (Q:real^4->complex)(L x)) = Q o
       (L:real^4->real^4)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC DIFF_CHAIN_AT THEN
      ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR; GSYM FRECHET_DERIVATIVE_WORKS];
      FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
      REWRITE_TAC[o_THM]]) in
  let FRECHET_DERIVATIVE_LINEAR_FIELD_AT = prove
   (`!(G:real^4->complex) (L:real^4->real^4) (y:real^4) (w:real^4).
       smooth_on (:real^4) G /\ linear L
       ==> frechet_derivative
             (\z:real^4. frechet_derivative G (at z) (L z)) (at y) w =
           frechet_derivative
             (\z:real^4. frechet_derivative G (at z) (L y)) (at y) w +
           frechet_derivative G (at y) (L w)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!l. ALL (\i. 1 <= i /\ i <= dimindex(:4)) l
                      ==> !z:real^4. higher_partial l (G:real^4->complex)
                                       differentiable (at z)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^4)` THEN
      ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; SMOOTH_ON_HIGHER_PARTIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `!(z:real^4) (v:real^4).
                    frechet_derivative (G:real^4->complex) (at z) v =
                    vsum(1..4) (\j. v$j % higher_partial [j] G z)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM DIMINDEX_4] THEN
      MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN
      REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `((\z:real^4. vsum(1..4) (\j. ((L:real^4->real^4) z)$j %
                                   higher_partial [j] (G:real^4->complex) z))
       has_derivative
       (\h. vsum(1..4) (\j. (L y)$j %
                            frechet_derivative (higher_partial [j] G) (at y) h +
                            (L h)$j % higher_partial [j] G y))) (at y)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`\z:real^4. ((L:real^4->real^4) z)$j`;
                     `\h:real^4. ((L:real^4->real^4) h)$j`;
                     `higher_partial [j] (G:real^4->complex)`;
                     `frechet_derivative (higher_partial [j]
                       (G:real^4->complex))
                        (at y)`; `y:real^4`] HAS_DERIVATIVE_MUL_AT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
        MP_TAC(ISPECL [`L:real^4->real^4`; `\x:real^4. lift(x$j)`]
          LINEAR_COMPOSE) THEN
        ASM_REWRITE_TAC[LINEAR_LIFT_COMPONENT; o_DEF];
        REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
        ASM_SIMP_TAC[ALL; DIMINDEX_4]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((\z:real^4. vsum(1..4) (\j. ((L:real^4->real^4) y)$j %
                                   higher_partial [j] (G:real^4->complex) z))
       has_derivative
       (\h. vsum(1..4) (\j. (L y)$j %
                            frechet_derivative (higher_partial [j] G) (at y)
                              h)))
      (at y)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_DERIVATIVE_CMUL THEN
      REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS] THEN
      ASM_SIMP_TAC[ALL; DIMINDEX_4];
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT))
      THEN
    SIMP_TAC[VSUM_ADD; FINITE_NUMSEG]) in
  let FRECHET_DERIVATIVE_SECOND_VSUM = prove
   (`!(G:real^4->complex) (y:real^4) (v:real^4) (w:real^4).
       smooth_on (:real^4) G
       ==> frechet_derivative (\z:real^4. frechet_derivative G (at z) v)
             (at y) w =
           vsum(1..4) (\i. vsum(1..4) (\j. (v$i * w$j) %
                                           higher_partial [j;i] G y))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!l. ALL (\i. 1 <= i /\ i <= dimindex(:4)) l
                      ==> !z:real^4. higher_partial l (G:real^4->complex)
                                       differentiable (at z)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^4)` THEN
      ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; SMOOTH_ON_HIGHER_PARTIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `!(z:real^4) (u:real^4).
                    frechet_derivative (G:real^4->complex) (at z) u =
                    vsum(1..4) (\j. u$j % higher_partial [j] G z)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM DIMINDEX_4] THEN
      MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN
      REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. 1 <= i /\ i <= 4
                      ==> !(z:real^4) (u:real^4).
                            frechet_derivative
                              (higher_partial [i] (G:real^4->complex)) (at z) u
                                =
                            vsum(1..4) (\j. u$j % higher_partial [j;i] G z)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM DIMINDEX_4] THEN
      SUBGOAL_THEN `!j. higher_partial [j;i] (G:real^4->complex) =
                        higher_partial [j] (higher_partial [i] G)`
        (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN REWRITE_TAC[GSYM HIGHER_PARTIAL_APPEND; APPEND];
        ALL_TAC] THEN
      MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
      ASM_SIMP_TAC[ALL; DIMINDEX_4];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `((\z:real^4. vsum(1..4) (\i. (v:real^4)$i %
                                   higher_partial [i] (G:real^4->complex) z))
       has_derivative
       (\h. vsum(1..4) (\i. v$i %
                            frechet_derivative (higher_partial [i] G) (at y)
                              h)))
      (at y)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_DERIVATIVE_CMUL THEN
      REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS] THEN
      ASM_SIMP_TAC[ALL; DIMINDEX_4];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM VSUM_LMUL; FINITE_NUMSEG; VECTOR_MUL_ASSOC]) in
  let FRECHET_DERIVATIVE_LINEAR_INVARIANT = prove
   (`!(G:real^4->complex) (L:real^4->real^4).
       smooth_on (:real^4) G /\ linear L /\ (!z:real^4. G(L z) = G z)
       ==> (!(z:real^4) (v:real^4).
              frechet_derivative G (at z) v =
              frechet_derivative G (at (L z)) (L v)) /\
           (!(z:real^4) (v:real^4) (w:real^4).
              frechet_derivative (\x:real^4. frechet_derivative G (at x) v)
                (at z) w =
              frechet_derivative (\x:real^4. frechet_derivative G (at x) (L v))
                (at (L z)) (L w))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!l. ALL (\i. 1 <= i /\ i <= dimindex(:4)) l
                      ==> !z:real^4. higher_partial l (G:real^4->complex)
                                       differentiable (at z)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^4)` THEN
      ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; SMOOTH_ON_HIGHER_PARTIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `!z:real^4. (G:real^4->complex) differentiable (at z)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN
      REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!(a:real^4) (z:real^4).
                    (\u:real^4. frechet_derivative (G:real^4->complex) (at u) a)
                    differentiable (at z)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      SUBGOAL_THEN `!u:real^4. frechet_derivative (G:real^4->complex) (at u) a =
                               vsum(1..4) (\j. a$j % higher_partial [j] G u)`
        (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN REWRITE_TAC[GSYM DIMINDEX_4] THEN
        MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC DIFFERENTIABLE_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[ALL; DIMINDEX_4];
      ALL_TAC] THEN
    SUBGOAL_THEN `!(z:real^4) (v:real^4).
                    frechet_derivative (G:real^4->complex) (at z) v =
                    frechet_derivative G (at ((L:real^4->real^4) z)) (L v)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      SUBGOAL_THEN `G = (\x:real^4. (G:real^4->complex)((L:real^4->real^4) x))`
        (fun th -> GEN_REWRITE_TAC
                     (LAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV) [th])
                       THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FRECHET_DERIVATIVE_COMPOSE_LINEAR_AT THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `(\x:real^4. frechet_derivative (G:real^4->complex) (at x) v) =
      (\x. (\u:real^4. frechet_derivative G (at u) ((L:real^4->real^4) v))
           (L x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC FRECHET_DERIVATIVE_COMPOSE_LINEAR_AT THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM MATCH_ACCEPT_TAC]) in
  let LOCAL_CASIMIR_REAL_RING_MAT2_SECOND = prove
   (`!(f:real^2^2->complex) (G:real^4->complex) (y:real^4).
       (!z:real^4. f(ring_mat2 (z$1) (z$2) (z$3) (z$4)) = G z) /\
       smooth_on (:real^4) G /\ compact(closure{x:real^4 | ~(G x = Cx(&0))})
       ==> local_casimir_real f (ring_mat2 (y$1) (y$2) (y$3) (y$4)) =
           --((Cx(&1 / &4) *
               (frechet_derivative (\z:real^4. frechet_derivative G (at z)
                   (vector[y$1; --(y$2); y$3; --(y$4)])) (at y)
                   (vector[y$1; --(y$2); y$3; --(y$4)]) +
                frechet_derivative G (at y) y) -
               Cx(&1 / &2) * frechet_derivative G (at y)
                   (vector[y$1; --(y$2); y$3; --(y$4)])) +
              (frechet_derivative (\z:real^4. frechet_derivative G (at z)
                   (vector[y$2; &0; y$4; &0])) (at y) (vector[&0; y$1; &0; y$3])
                     +
               frechet_derivative G (at y) (vector[y$1; &0; y$3; &0])))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`f:real^2^2->complex`; `G:real^4->complex`;
      `\z:real^4. frechet_derivative (G:real^4->complex) (at z)
                    (vector[z$1; --(z$2); z$3; --(z$4)])`;
      `\z:real^4. frechet_derivative
                    (\x:real^4. frechet_derivative (G:real^4->complex) (at x)
                       (vector[x$1; --(x$2); x$3; --(x$4)]))
                    (at z) (vector[z$1; --(z$2); z$3; --(z$4)])`;
      `\z:real^4. frechet_derivative (G:real^4->complex) (at z)
                    (vector[z$2; &0; z$4; &0])`;
      `\z:real^4. frechet_derivative
                    (\x:real^4. frechet_derivative (G:real^4->complex) (at x)
                       (vector[x$2; &0; x$4; &0]))
                    (at z) (vector[&0; z$1; &0; z$3])`;
      `y:real^4`] LOCAL_CASIMIR_REAL_RING_MAT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `linear (\x:real^4. vector[x$1; --(x$2); x$3; --(x$4)]:real^4)
      /\
                  linear (\x:real^4. vector[x$2; &0; x$4; &0]:real^4)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[linear; CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4;
                  VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`G:real^4->complex`;
      `\x:real^4. vector[x$1; --(x$2); x$3; --(x$4)]:real^4`; `y:real^4`;
      `vector[(y:real^4)$1; --(y$2); y$3; --(y$4)]:real^4`]
     FRECHET_DERIVATIVE_LINEAR_FIELD_AT)) THEN
    MP_TAC(BETA_RULE(ISPECL
     [`G:real^4->complex`;
      `\x:real^4. vector[x$2; &0; x$4; &0]:real^4`; `y:real^4`;
      `vector[&0; (y:real^4)$1; &0; y$3]:real^4`]
     FRECHET_DERIVATIVE_LINEAR_FIELD_AT)) THEN
    ASM_REWRITE_TAC[VECTOR_4; REAL_NEG_NEG] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    SUBGOAL_THEN `vector[(y:real^4)$1; y$2; y$3; y$4]:real^4 = y` SUBST1_TAC
      THENL
     [REWRITE_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4]; REFL_TAC]) in
  prove
   (`!(f:real^2^2->complex) (G:real^4->complex).
       (!z:real^4. f(ring_mat2 (z$1) (z$2) (z$3) (z$4)) = G z) /\
       smooth_on (:real^4) G /\ compact(closure{x:real^4 | ~(G x = Cx(&0))}) /\
       so2_conj_invariant f
       ==> so2_conj_invariant (local_casimir_real f)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[so2_conj_invariant] THEN
    MAP_EVERY X_GEN_TAC [`t:real`; `g:real^2^2`] THEN
    SUBGOAL_THEN `?y:real^4. g = ring_mat2 (y$1) (y$2) (y$3) (y$4)`
      (CHOOSE_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `vector[(g:real^2^2)$1$1; g$1$2; g$2$1; g$2$2]:real^4` THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RING_MAT2_COMPONENT; VECTOR_4];
      ALL_TAC] THEN
    ABBREV_TAC
     `L = \x:real^4.
            vector[cos t * (cos t * x$1 + sin t * x$2) +
                   sin t * (cos t * x$3 + sin t * x$4);
                   cos t * (cos t * x$2 - sin t * x$1) +
                   sin t * (cos t * x$4 - sin t * x$3);
                   cos t * (cos t * x$3 + sin t * x$4) -
                   sin t * (cos t * x$1 + sin t * x$2);
                   cos t * (cos t * x$4 - sin t * x$3) -
                   sin t * (cos t * x$2 - sin t * x$1)]:real^4` THEN
    SUBGOAL_THEN
     `!x:real^4.
        ((L:real^4->real^4) x)$1 = cos t * (cos t * x$1 + sin t * x$2) +
                  sin t * (cos t * x$3 + sin t * x$4) /\
        (L x)$2 = cos t * (cos t * x$2 - sin t * x$1) +
                  sin t * (cos t * x$4 - sin t * x$3) /\
        (L x)$3 = cos t * (cos t * x$3 + sin t * x$4) -
                  sin t * (cos t * x$1 + sin t * x$2) /\
        (L x)$4 = cos t * (cos t * x$4 - sin t * x$3) -
                  sin t * (cos t * x$2 - sin t * x$1)`
    (LABEL_TAC "lc") THENL
     [EXPAND_TAC "L" THEN REWRITE_TAC[VECTOR_4]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:real^4. ring_mat2 (cos t) (sin t) (--(sin t)) (cos t) **
                 ring_mat2 (z$1) (z$2) (z$3) (z$4) **
                 ring_mat2 (cos t) (--(sin t)) (sin t) (cos t) =
                 ring_mat2 (((L:real^4->real^4) z)$1) ((L z)$2) ((L z)$3)
                           ((L z)$4)`
    (LABEL_TAC "M") THENL
     [GEN_TAC THEN USE_THEN "lc" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[RING_MAT2_MUL_REAL] THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RING_MAT2_COMPONENT] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `linear (L:real^4->real^4)` ASSUME_TAC THENL
     [REWRITE_TAC[linear; CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_ADD_COMPONENT;
                  VECTOR_MUL_COMPONENT] THEN
      USE_THEN "lc" (fun th -> REWRITE_TAC[th; VECTOR_ADD_COMPONENT;
                                           VECTOR_MUL_COMPONENT]) THEN
      REPEAT STRIP_TAC THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `!z:real^4. (G:real^4->complex)((L:real^4->real^4) z) = G z`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN
       `(G:real^4->complex)((L:real^4->real^4) z) =
        f(ring_mat2 ((L z)$1) ((L z)$2) ((L z)$3) ((L z)$4)) /\
        G z = f(ring_mat2 ((z:real^4)$1) (z$2) (z$3) (z$4))`
      (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "M" (fun th -> REWRITE_TAC[GSYM th]) THEN
      UNDISCH_TAC `so2_conj_invariant (f:real^2^2->complex)` THEN
      REWRITE_TAC[so2_conj_invariant] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN `!z:real^4. (G:real^4->complex) differentiable (at z)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^4)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:real^4->complex`; `L:real^4->real^4`]
      FRECHET_DERIVATIVE_LINEAR_INVARIANT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i" o SPEC `y:real^4`)
                               (LABEL_TAC "ii" o SPEC `y:real^4`)) THEN
    USE_THEN "M" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`f:real^2^2->complex`; `G:real^4->complex`;
                   `(L:real^4->real^4) y`] LOCAL_CASIMIR_REAL_RING_MAT2_SECOND)
                     THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`f:real^2^2->complex`; `G:real^4->complex`; `y:real^4`]
      LOCAL_CASIMIR_REAL_RING_MAT2_SECOND) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ii" (fun th -> REWRITE_TAC[ASSUME(concl th)]) THEN
    USE_THEN "i" (fun th -> REWRITE_TAC[ASSUME(concl th)]) THEN
    SIMP_TAC[FRECHET_DERIVATIVE_SECOND_VSUM;
             ASSUME `smooth_on (:real^4) (G:real^4->complex)`] THEN
    SIMP_TAC[FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL;
             ASSUME `!z:real^4. (G:real^4->complex) differentiable (at z)`] THEN
    REWRITE_TAC[DIMINDEX_4; VSUM_4] THEN
    USE_THEN "lc" (fun th -> REWRITE_TAC[th; VECTOR_4]) THEN
    SUBGOAL_THEN
     `higher_partial [2;1] (G:real^4->complex) ((L:real^4->real^4) (y:real^4)) =
       higher_partial [1;2] G (L y) /\
      higher_partial [3;1] G (L y) = higher_partial [1;3] G (L y) /\
      higher_partial [4;1] G (L y) = higher_partial [1;4] G (L y) /\
      higher_partial [3;2] G (L y) = higher_partial [2;3] G (L y) /\
      higher_partial [4;2] G (L y) = higher_partial [2;4] G (L y) /\
      higher_partial [4;3] G (L y) = higher_partial [3;4] G (L y)`
    MP_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC HIGHER_PARTIAL_SWAP THEN
      EXISTS_TAC `(:real^4)` THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV; DIMINDEX_4; ARITH];
      ALL_TAC] THEN
    SUBGOAL_THEN `Cx(&4) * Cx(&1 / &4) = Cx(&1) /\ Cx(&2) * Cx(&1 / &2) =
      Cx(&1)`
    MP_TAC THENL
     [REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(AP_TERM `Cx` (SPEC `t:real` SIN_CIRCLE)) THEN
    REWRITE_TAC[COMPLEX_CMUL; CX_MUL; CX_ADD; CX_SUB; CX_NEG; CX_POW] THEN
    CONV_TAC COMPLEX_RING);;

let SLICE_INTEGRABLE_SMOOTH_COMPACT_4 = prove
 (`!(Q:real^4->complex) (b1:real) (b2:real).
     smooth_on (:real^4) Q /\ compact(closure{x:real^4 | ~(Q x = Cx(&0))})
     ==> (\u:real^1. Q(vector[b1; drop u; &0; b2])) integrable_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!(c:real) (d:real) (x:real).
                  vector[c;&0;&0;d] + x % basis 2:real^4 = vector[c; x; &0;
                    d]`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; VECTOR_ADD_COMPONENT;
             VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH] THEN
               REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Q:real^4->complex`; `vector[b1;&0;&0;b2]:real^4`; `2:num`;
                 `[]:num list`] INTEGRABLE_LINE_HIGHER_PARTIAL) THEN
  ASM_REWRITE_TAC[ALL; higher_partial; ARITH] THEN SIMP_TAC[]);;

let SPLIT_TRANSFORM_LOCAL_CASIMIR_REAL =
  let INTEGRAL_DERIVATIVE_BOUNDED_SUPPORT_LINE = prove
   (`!(P:real^1->complex) (P':real^1->complex) (R:real).
       (!u:real^1. (P has_vector_derivative P' u) (at u)) /\
       (!u:real^1. R < norm u ==> P u = Cx(&0))
       ==> integral (:real^1) P' = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `B = abs(R:real) + &1` THEN
    SUBGOAL_THEN `!u:real^1. ~(u IN interval[lift(--B),lift B]) ==>
      (P':real^1->complex) u = vec 0`
    ASSUME_TAC THENL
     [X_GEN_TAC `u:real^1` THEN
      REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; REAL_NOT_LE; DE_MORGAN_THM] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `R < norm(u:real^1)` ASSUME_TAC THENL
       [REWRITE_TAC[NORM_REAL; GSYM drop] THEN
        UNDISCH_TAC `abs(R:real) + &1 = B` THEN UNDISCH_TAC `drop(u:real^1) <
          --B \/ B < drop u` THEN
        REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
      MAP_EVERY EXISTS_TAC [`P:real^1->complex`; `u:real^1`] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
      MAP_EVERY EXISTS_TAC [`\x:real^1. vec 0:complex`; `norm(u:real^1) - R`]
        THEN
      REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST] THEN
      ASM_REWRITE_TAC[REAL_SUB_LT] THEN X_GEN_TAC `w:real^1` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_VEC_0] THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`u:real^1`; `w:real^1`] NORM_TRIANGLE_SUB) THEN
      UNDISCH_TAC `dist(w:real^1,u) < norm u - R` THEN
      REWRITE_TAC[dist; NORM_SUB] THEN NORM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`P:real^1->complex`; `P':real^1->complex`; `lift(--B)`; `lift
      B`]
      FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [EXPAND_TAC "B" THEN REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(P:real^1->complex)(lift B) = Cx(&0) /\ P(lift(--B)) = Cx(&0)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[NORM_LIFT] THEN EXPAND_TAC "B" THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`P':real^1->complex`; `lift(--B)`; `lift B`]
      INTEGRAL_UNIV_EQ_INTERVAL_OF_VANISHING) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[integrable_on] THEN
      EXISTS_TAC `Cx(&0)` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
      ASM_REWRITE_TAC[]]) in
  let HAS_VECTOR_DERIVATIVE_INTEGRAL_LINE_PARAMETER = prove
   (`!(Q:real^4->complex) (y:real^4) (i:num) (j:num) (t:real^1).
       smooth_on (:real^4) Q /\ compact(closure{x:real^4 | ~(Q x = Cx(&0))}) /\
       1 <= i /\ i <= 4 /\ 1 <= j /\ j <= 4 /\ ~(i = j)
       ==> ((\s:real^1. integral (:real^1)
               (\u:real^1. Q((y + drop u % basis j) + drop s % basis i)))
            has_vector_derivative
            integral (:real^1)
               (\u:real^1. higher_partial [i] Q ((y + drop u % basis j) + drop t
                 % basis i)))
           (at t)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `B = R + norm(y:real^4) + &1` THEN
    SUBGOAL_THEN `!(l:num list) (s:real^1) (u:real^1).
       ~(u IN interval[lift(--B),lift B])
       ==> higher_partial l (Q:real^4->complex) ((y + drop u % basis j) + drop s
         % basis i) = vec 0`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; DE_MORGAN_THM;
       REAL_NOT_LE] THEN
      DISCH_TAC THEN MATCH_MP_TAC HIGHER_PARTIAL_EQ_0_OUTSIDE_CLOSURE_SUPPORT
        THEN
      REWRITE_TAC[COMPLEX_VEC_0] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(y + drop u % basis j) + drop s % basis
        i:real^4`) THEN
      ASM_REWRITE_TAC[REAL_NOT_LE] THEN
      MP_TAC(ISPECL [`(y + drop u % basis j) + drop s % basis i:real^4`;
        `j:num`]
        COMPONENT_LE_NORM) THEN
      MP_TAC(ISPECL [`y:real^4`; `j:num`] COMPONENT_LE_NORM) THEN
      ASM_SIMP_TAC[DIMINDEX_4; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
        BASIS_COMPONENT] THEN
      UNDISCH_TAC `drop(u:real^1) < --B \/ B < drop u` THEN
      EXPAND_TAC "B" THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!(l:num list). ALL (\i:num. 1 <= i /\ i <= dimindex(:4)) l
       ==> !(s:real^1) (a:real) (b:real). (\u:real^1. higher_partial l
         (Q:real^4->complex)
               ((y + drop u % basis j) + drop s % basis i)) integrable_on
                 interval[lift a,lift b]`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      SUBGOAL_THEN `higher_partial l (Q:real^4->complex) continuous_on
        (:real^4)` MP_TAC THENL
       [ASM_SMT_TAC[smooth_on]; ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(\u:real^1. higher_partial l (Q:real^4->complex)
                      ((y + drop u % basis j) + drop s % basis i)) =
                    higher_partial l Q o (\u. (y + drop u % basis j) + drop s %
                      basis i)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [ALL_TAC; ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]] THEN
      MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_ON_VMUL THEN REWRITE_TAC[o_DEF; LIFT_DROP;
        CONTINUOUS_ON_ID];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASSUME_TAC(REWRITE_RULE[ALL; higher_partial] (SPEC
      `[]:num list` th)) THEN
      ASSUME_TAC(REWRITE_RULE[ALL; DIMINDEX_4; ASSUME `1 <= i`; ASSUME `i <= 4`]
        (SPEC `[i]:num list` th))) THEN
    MP_TAC(ISPECL [`\(u:real^1) (s:real^1). (Q:real^4->complex)((y + drop u %
      basis j) + drop s % basis i)`;
      `\(u:real^1) (s:real^1) (h:real^1). drop h % higher_partial [i]
        (Q:real^4->complex)
          ((y + drop u % basis j) + drop s % basis i)`;
      `lift(--(B:real))`; `lift B`] HAS_DERIVATIVE_INTEGRAL_INTERVAL_PARAMETER)
        THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`Q:real^4->complex`; `y + drop x % basis j:real^4`;
          `i:num`; `p:real^1`]
          HAS_VECTOR_DERIVATIVE_LINE_HIGHER_PARTIAL) THEN
        REWRITE_TAC[has_vector_derivative] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN EXISTS_TAC `(:real^4)`
          THEN
        ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
        ASM_REWRITE_TAC[];
        REPEAT GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `e:real` THEN DISCH_TAC THEN
        MP_TAC(ISPEC `Q:real^4->complex` FRECHET_DERIVATIVE_UNIFORM_SMOOTH_ON)
          THEN
        ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
        DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[higher_partial; GSYM VECTOR_SUB_LDISTRIB; NORM_MUL] THEN
        REWRITE_TAC[NORM_REAL; GSYM drop] THEN
        GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
        SUBGOAL_THEN `norm(basis i:real^4) = &1` ASSUME_TAC THENL
         [ASM_SIMP_TAC[NORM_BASIS; DIMINDEX_4]; ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`(y + drop x % basis j) + drop p % basis
          i:real^4`;
          `(y + drop x % basis j) + drop q % basis i:real^4`; `basis i:real^4`])
            THEN
        ASM_REWRITE_TAC[REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[dist; VECTOR_ARITH `((a:real^4) + b % x) - (a + c % x) = (b
          - c) % x`] THEN
        ASM_REWRITE_TAC[NORM_MUL; REAL_MUL_RID; GSYM DROP_SUB; GSYM NORM_REAL;
          GSYM drop] THEN
        ASM_REWRITE_TAC[GSYM NORM_1]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `t:real^1`) THEN
    REWRITE_TAC[has_vector_derivative] THEN
    SUBGOAL_THEN `!(l:num list) (s:real^1). ALL (\i:num. 1 <= i /\ i <=
      dimindex(:4)) l
       ==> integral (:real^1) (\u:real^1. higher_partial l (Q:real^4->complex)
              ((y + drop u % basis j) + drop s % basis i)) =
           integral (interval[lift(--B),lift B]) (\u. higher_partial l Q
              ((y + drop u % basis j) + drop s % basis i))` MP_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_UNIV_EQ_INTERVAL_OF_VANISHING
       THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE[ALL; higher_partial] (SPEC
      `[]:num list` th)] THEN
      REWRITE_TAC[REWRITE_RULE[ALL; DIMINDEX_4; ASSUME `1 <= i`; ASSUME `i <=
        4`]
        (SPEC `[i]:num list` th)]) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC INTEGRAL_CMUL THEN ASM_REWRITE_TAC[]) in
  let INTEGRAL_LINE_HIGHER_PARTIAL_ZERO = prove
   (`!(Q:real^4->complex) (y:real^4) (j:num).
       smooth_on (:real^4) Q /\ compact(closure{x:real^4 | ~(Q x = Cx(&0))}) /\
       1 <= j /\ j <= 4
       ==> integral (:real^1) (\u:real^1. higher_partial [j] Q (y + drop u %
         basis j)) = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC INTEGRAL_DERIVATIVE_BOUNDED_SUPPORT_LINE THEN
    EXISTS_TAC `\u:real^1. (Q:real^4->complex)(y + drop u % basis j)` THEN
    EXISTS_TAC `R + norm(y:real^4)` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `u:real^1` THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_LINE_HIGHER_PARTIAL THEN
      MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN EXISTS_TAC `(:real^4)`
        THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y + drop u % basis j:real^4`) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`drop u % basis j:real^4`; `y:real^4`]
        (NORM_ARITH `!a y:real^4. norm a <= norm(y + a) + norm y`)) THEN
      REWRITE_TAC[NORM_MUL] THEN
      SUBGOAL_THEN `norm(basis j:real^4) = &1` SUBST1_TAC THENL
       [ASM_SIMP_TAC[NORM_BASIS; DIMINDEX_4]; ALL_TAC] THEN
      UNDISCH_TAC `R + norm(y:real^4) < norm(u:real^1)` THEN
      REWRITE_TAC[NORM_1] THEN REAL_ARITH_TAC]) in
  let INTEGRAL_LINE_COORD_MUL_HIGHER_PARTIAL = prove
   (`!(Q:real^4->complex) (y:real^4) (j:num).
       smooth_on (:real^4) Q /\ compact(closure{x:real^4 | ~(Q x = Cx(&0))}) /\
       1 <= j /\ j <= 4
       ==> integral (:real^1)
             (\u:real^1. drop u % higher_partial [j] Q (y + drop u % basis j)) =
           --(integral (:real^1) (\u:real^1. Q(y + drop u % basis j)))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `B = R + norm(y:real^4) + &1` THEN
    SUBGOAL_THEN `!(l:num list) (u:real^1).
       ~(u IN interval[lift(--B),lift B])
       ==> higher_partial l (Q:real^4->complex) (y + drop u % basis j) = vec 0`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; DE_MORGAN_THM;
       REAL_NOT_LE] THEN
      DISCH_TAC THEN MATCH_MP_TAC HIGHER_PARTIAL_EQ_0_OUTSIDE_CLOSURE_SUPPORT
        THEN
      REWRITE_TAC[COMPLEX_VEC_0] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y + drop u % basis j:real^4`) THEN
      ASM_REWRITE_TAC[REAL_NOT_LE] THEN
      MP_TAC(ISPECL [`y + drop u % basis j:real^4`; `j:num`] COMPONENT_LE_NORM)
        THEN
      MP_TAC(ISPECL [`y:real^4`; `j:num`] COMPONENT_LE_NORM) THEN
      ASM_SIMP_TAC[DIMINDEX_4; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
        BASIS_COMPONENT] THEN
      UNDISCH_TAC `drop(u:real^1) < --B \/ B < drop u` THEN
      EXPAND_TAC "B" THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> ASSUME_TAC(REWRITE_RULE[higher_partial] (SPEC
      `[]:num list` th)) THEN
      ASSUME_TAC(SPEC `[j]:num list` th)) THEN
    SUBGOAL_THEN `!(l:num list). ALL (\i:num. 1 <= i /\ i <= dimindex(:4)) l
       ==> (\u:real^1. higher_partial l (Q:real^4->complex) (y + drop u % basis
         j))
           continuous_on (:real^1)` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `higher_partial l (Q:real^4->complex) continuous_on
        (:real^4)` MP_TAC THENL
       [ASM_SMT_TAC[smooth_on]; ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(\u:real^1. higher_partial l (Q:real^4->complex) (y + drop u
        % basis j)) =
                    higher_partial l Q o (\u. y + drop u % basis j)` SUBST1_TAC
                      THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [ALL_TAC; ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]] THEN
      MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_ON_VMUL THEN REWRITE_TAC[o_DEF; LIFT_DROP;
        CONTINUOUS_ON_ID];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> ASSUME_TAC(REWRITE_RULE[ALL; higher_partial] (SPEC
      `[]:num list` th)) THEN
      ASSUME_TAC(REWRITE_RULE[ALL; DIMINDEX_4; ASSUME `1 <= j`; ASSUME `j <= 4`]
        (SPEC `[j]:num list` th))) THEN
    SUBGOAL_THEN `(\u:real^1. (Q:real^4->complex)(y + drop u % basis j))
      integrable_on (:real^1) /\
                  (\u:real^1. drop u % higher_partial [j] (Q:real^4->complex) (y
                    + drop u % basis j))
                  integrable_on (:real^1)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_ON_SUPERSET THEN
      EXISTS_TAC `interval[lift(--B),lift B]` THEN REWRITE_TAC[SUBSET_UNIV] THEN
      ASM_SIMP_TAC[VECTOR_MUL_RZERO] THEN
      MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      TRY(MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[o_DEF; LIFT_DROP;
        CONTINUOUS_ON_ID]) THEN
      ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\u:real^1. drop u % (Q:real^4->complex)(y + drop u % basis
      j)`;
       `\u:real^1. drop u % higher_partial [j] (Q:real^4->complex) (y + drop u %
         basis j) +
                   Q(y + drop u % basis j)`; `B:real`]
      INTEGRAL_DERIVATIVE_BOUNDED_SUPPORT_LINE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `u:real^1` THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`\(x:real^1) (z:complex). drop x % z`; `\u:real^1. u`;
          `\s:real^1. (Q:real^4->complex)(y + drop s % basis j)`; `vec
            1:real^1`;
          `higher_partial [j] (Q:real^4->complex) (y + drop u % basis j)`;
            `u:real^1`]
          HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
        REWRITE_TAC[BILINEAR_DROP_MUL; HAS_VECTOR_DERIVATIVE_ID; DROP_VEC;
          VECTOR_MUL_LID] THEN
        ANTS_TAC THENL
         [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_LINE_HIGHER_PARTIAL THEN
          MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN EXISTS_TAC
            `(:real^4)` THEN
          ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
          DISCH_THEN(fun th -> REWRITE_TAC[th])];
        X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `~(u IN interval[lift(--B),lift B])` ASSUME_TAC THENL
         [REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
          UNDISCH_TAC `B < norm(u:real^1)` THEN REWRITE_TAC[NORM_1] THEN
            REAL_ARITH_TAC;
          ASM_SIMP_TAC[VECTOR_MUL_RZERO; GSYM COMPLEX_VEC_0]]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\u:real^1. drop u % higher_partial [j] (Q:real^4->complex)
      (y + drop u % basis j)`;
                   `\u:real^1. (Q:real^4->complex)(y + drop u % basis j)`;
                     `(:real^1)`] INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN VECTOR_ARITH_TAC) in
  let SLICE_TORUS_EULER_STEP = prove
   (`!(Q:real^4->complex) (H:real^4->complex) (b1:real) (b2:real).
       smooth_on (:real^4) Q /\ compact(closure{x:real^4 | ~(Q x = Cx(&0))}) /\
       (!y:real^4. H y = frechet_derivative Q (at y) (vector[y$1; --(y$2); y$3;
         --(y$4)]) - Q y)
       ==> Cx b1 * vector_derivative
                     (\t:real^1. integral (:real^1) (\u:real^1. Q(vector[drop t;
                       drop u; &0; b2])))
                     (at (lift b1)) -
           Cx b2 * vector_derivative
                     (\t:real^1. integral (:real^1) (\u:real^1. Q(vector[b1;
                       drop u; &0; drop t])))
                     (at (lift b2)) =
           integral (:real^1) (\u:real^1. H(vector[b1; drop u; &0; b2]))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(!(c:real) (x:real) (t:real).
         (vector[&0;&0;&0;c] + x % basis 2) + t % basis 1:real^4 = vector[t; x;
           &0; c]) /\
      (!(c:real) (x:real) (t:real).
         (vector[c;&0;&0;&0] + x % basis 2) + t % basis 4:real^4 = vector[c; x;
           &0; t])`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT GEN_TAC THEN
      SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; VECTOR_ADD_COMPONENT;
               VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH] THEN
                 REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Q:real^4->complex`; `vector[&0;&0;&0;b2]:real^4`; `1:num`;
      `2:num`; `lift b1`]
      HAS_VECTOR_DERIVATIVE_INTEGRAL_LINE_PARAMETER) THEN
    MP_TAC(ISPECL [`Q:real^4->complex`; `vector[b1;&0;&0;&0]:real^4`; `4:num`;
      `2:num`; `lift b2`]
      HAS_VECTOR_DERIVATIVE_INTEGRAL_LINE_PARAMETER) THEN
    ASM_REWRITE_TAC[ARITH; LIFT_DROP] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP VECTOR_DERIVATIVE_AT) THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP VECTOR_DERIVATIVE_AT) THEN
    SUBGOAL_THEN `!z:real^4. (Q:real^4->complex) differentiable (at z)`
      ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN EXISTS_TAC
       `(:real^4)` THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL; VECTOR_4] THEN
    REWRITE_TAC[DIMINDEX_4; NUMSEG_CONV `1..4`] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
    REWRITE_TAC[VECTOR_4; VECTOR_ADD_RID; VECTOR_MUL_LZERO; VECTOR_ADD_LID;
      VECTOR_MUL_LNEG] THEN
    SUBGOAL_THEN `!(c:real) (d:real) (x:real).
                    vector[c;&0;&0;d] + x % basis 2:real^4 = vector[c; x; &0;
                      d]` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; VECTOR_ADD_COMPONENT;
               VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH] THEN
                 REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[ALL; higher_partial] (ISPECL [`Q:real^4->complex`;
      `vector[b1;&0;&0;b2]:real^4`;
       `2:num`; `[]:num list`] INTEGRABLE_LINE_HIGHER_PARTIAL)) THEN
    MAP_EVERY (fun l -> MP_TAC(ISPECL [`Q:real^4->complex`;
      `vector[b1;&0;&0;b2]:real^4`; `2:num`; l]
        INTEGRABLE_LINE_HIGHER_PARTIAL)) [`[1]:num list`; `[2]:num list`;
          `[4]:num list`] THEN
    MP_TAC(ISPECL [`Q:real^4->complex`; `vector[b1;&0;&0;b2]:real^4`; `2:num`]
      INTEGRAL_LINE_COORD_MUL_HIGHER_PARTIAL) THEN
    ASM_REWRITE_TAC[ALL; DIMINDEX_4; ARITH] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\u:real^1. b1 % higher_partial [1] (Q:real^4->complex) (vector [b1; drop
       u; &0; b2])) integrable_on (:real^1) /\
      (\u:real^1. --(drop u % higher_partial [2] (Q:real^4->complex) (vector
        [b1; drop u; &0; b2]))) integrable_on (:real^1) /\
      (\u:real^1. --(b2 % higher_partial [4] (Q:real^4->complex) (vector [b1;
        drop u; &0; b2]))) integrable_on (:real^1)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[INTEGRABLE_CMUL; INTEGRABLE_NEG];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\u:real^1. --(drop u % higher_partial [2] (Q:real^4->complex) (vector
       [b1; drop u; &0; b2])) +
                  --(b2 % higher_partial [4] (Q:real^4->complex) (vector [b1;
                    drop u; &0; b2]))) integrable_on (:real^1)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[INTEGRABLE_ADD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\u:real^1. b1 % higher_partial [1] (Q:real^4->complex) (vector [b1; drop
       u; &0; b2]) +
                  --(drop u % higher_partial [2] (Q:real^4->complex) (vector
                    [b1; drop u; &0; b2])) +
                  --(b2 % higher_partial [4] (Q:real^4->complex) (vector [b1;
                    drop u; &0; b2]))) integrable_on (:real^1)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[INTEGRABLE_ADD]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRAL_SUB; INTEGRAL_NEG; INTEGRAL_CMUL;
      INTEGRABLE_CMUL] THEN
    REWRITE_TAC[GSYM COMPLEX_CMUL] THEN VECTOR_ARITH_TAC) in
  let SLICE_INTEGRAL_E_FIELD_ZERO = prove
   (`!(Q:real^4->complex) (E:real^4->complex) (b1:real) (b2:real).
       smooth_on (:real^4) Q /\ compact(closure{x:real^4 | ~(Q x = Cx(&0))}) /\
       (!y:real^4. E y = frechet_derivative Q (at y) (vector[&0; y$1; &0; y$3]))
       ==> integral (:real^1) (\u:real^1. E(vector[b1; drop u; &0; b2])) =
         Cx(&0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!z:real^4. (Q:real^4->complex) differentiable (at z)`
      ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN EXISTS_TAC
       `(:real^4)` THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL; VECTOR_4] THEN
    REWRITE_TAC[DIMINDEX_4; NUMSEG_CONV `1..4`] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
    REWRITE_TAC[VECTOR_4; VECTOR_ADD_RID; VECTOR_MUL_LZERO; VECTOR_ADD_LID] THEN
    SUBGOAL_THEN `!(c:real) (d:real) (x:real).
                    vector[c;&0;&0;d] + x % basis 2:real^4 = vector[c; x; &0;
                      d]` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; VECTOR_ADD_COMPONENT;
               VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH] THEN
                 REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Q:real^4->complex`; `vector[b1;&0;&0;b2]:real^4`; `2:num`;
      `[2]:num list`]
        INTEGRABLE_LINE_HIGHER_PARTIAL) THEN
    MP_TAC(ISPECL [`Q:real^4->complex`; `vector[b1;&0;&0;b2]:real^4`; `2:num`]
      INTEGRAL_LINE_HIGHER_PARTIAL_ZERO) THEN
    ASM_REWRITE_TAC[ALL; DIMINDEX_4; ARITH] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_CMUL; GSYM COMPLEX_VEC_0; VECTOR_MUL_RZERO]) in
  let TORUS_EULER_SQ_LOCAL = prove
   (`!(g:real->real->complex) (h:real->real->complex) (a1:real) (a2:real).
       (!b1 b2. ~(b1 * b2 = &0) ==> g b1 b2 = h b1 b2) /\ ~(a1 * a2 = &0)
       ==> torus_euler_sq g a1 a2 = torus_euler_sq h a1 a2`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `DD = \(q:real->real->complex) (b1:real) (b2:real).
       Cx b1 * vector_derivative (\t:real^1. q (drop t) b2) (at (lift b1)) -
       Cx b2 * vector_derivative (\t:real^1. q b1 (drop t)) (at (lift b2))` THEN
    SUBGOAL_THEN `!q:real->real->complex. torus_euler_sq q a1 a2 =
      (DD:(real->real->complex)->real->real->complex) (DD q) a1 a2`
      (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "DD" THEN REWRITE_TAC[torus_euler_sq; LET_DEF; LET_END_DEF];
       ALL_TAC] THEN
    SUBGOAL_THEN `!(g:real->real->complex) (h:real->real->complex).
        (!b1 b2. ~(b1 * b2 = &0) ==> g b1 b2 = h b1 b2)
        ==> (!b1 b2. ~(b1 * b2 = &0) ==>
          (DD:(real->real->complex)->real->real->complex) g b1 b2 = DD h b1 b2)`
      (fun th -> FIRST_ASSUM(fun gh -> MP_TAC(SPECL [`a1:real`; `a2:real`]
         (MATCH_MP th (MATCH_MP th gh)))) THEN ASM_REWRITE_TAC[ETA_AX]) THEN
    REPEAT STRIP_TAC THEN EXPAND_TAC "DD" THEN REWRITE_TAC[] THEN
    BINOP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC VECTOR_DERIVATIVE_LOCAL_EQ
      THENL
     [EXISTS_TAC `abs(b1:real)`; EXISTS_TAC `abs(b2:real)`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[REAL_ENTIRE; DE_MORGAN_THM]) THEN
    ASM_REWRITE_TAC[GSYM REAL_ABS_NZ] THEN
    X_GEN_TAC `y:real^1` THEN REWRITE_TAC[DIST_REAL; GSYM drop; LIFT_DROP] THEN
      DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN REAL_ARITH_TAC) in
  let SLICE_TORUS_EULER_SQ = prove
   (`!(Q:real^4->complex) (H1:real^4->complex) (H2:real^4->complex) (a1:real)
     (a2:real).
       smooth_on (:real^4) Q /\ compact(closure{x:real^4 | ~(Q x = Cx(&0))}) /\
       smooth_on (:real^4) H1 /\ compact(closure{x:real^4 | ~(H1 x = Cx(&0))})
         /\
       (!y:real^4. H1 y = frechet_derivative Q (at y) (vector[y$1; --(y$2); y$3;
         --(y$4)]) - Q y) /\
       (!y:real^4. H2 y = frechet_derivative H1 (at y) (vector[y$1; --(y$2);
         y$3; --(y$4)]) - H1 y)
       ==> torus_euler_sq
             (\b1 b2. integral (:real^1) (\u:real^1. Q(vector[b1; drop u; &0;
               b2]))) a1 a2 =
           integral (:real^1) (\u:real^1. H2(vector[a1; drop u; &0; a2]))`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[torus_euler_sq; LET_DEF; LET_END_DEF] THEN
    MP_TAC(REWRITE_RULE[RIGHT_FORALL_IMP_THM]
     (ISPECL [`Q:real^4->complex`; `H1:real^4->complex`]
       SLICE_TORUS_EULER_STEP)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])]
      THEN
    MP_TAC(REWRITE_RULE[RIGHT_FORALL_IMP_THM]
     (ISPECL [`H1:real^4->complex`; `H2:real^4->complex`]
       SLICE_TORUS_EULER_STEP)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])])
      in
  let SMOOTH_COMPACT_TORUS_H_STEP = prove
   (`!(Q:real^4->complex).
       smooth_on (:real^4) Q /\ compact(closure{x:real^4 | ~(Q x = Cx(&0))})
       ==> smooth_on (:real^4)
             (\y:real^4. frechet_derivative Q (at y) (vector[y$1; --(y$2); y$3;
               --(y$4)]) - Q y) /\
           compact(closure{y:real^4 | ~(frechet_derivative Q (at y)
                      (vector[y$1; --(y$2); y$3; --(y$4)]) - Q y = Cx(&0))})`,
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG]
     (ISPECL [`Q:real^4->complex`; `&1:real`; `--(&1):real`; `&1:real`;
       `--(&1):real`;
              `1:num`; `2:num`; `3:num`; `4:num`]
                SMOOTH_COMPACT_LINEAR_FIELD_4)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\y:real^4. frechet_derivative (Q:real^4->complex) (at y)
           (vector[y$1; --(y$2); y$3; --(y$4)]) - Q y) =
        (\y. frechet_derivative Q (at y) (vector[y$1; --(y$2); y$3; --(y$4)]) +
             --(&1) % Q y)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_ON_ADD THEN ASM_REWRITE_TAC[OPEN_UNIV] THEN
      MATCH_MP_TAC SMOOTH_ON_CMUL_UNIV THEN ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[COMPACT_CLOSURE]) THEN
        REWRITE_TAC[COMPACT_CLOSURE] THEN
      MATCH_MP_TAC BOUNDED_SUBSET THEN
      EXISTS_TAC `{y:real^4 | ~(frechet_derivative (Q:real^4->complex) (at y)
                      (vector[y$1; --(y$2); y$3; --(y$4)]) = Cx(&0))} UNION
                  {y:real^4 | ~(Q y = Cx(&0))}` THEN
      ASM_REWRITE_TAC[BOUNDED_UNION] THEN
      REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN GEN_TAC THEN
      REWRITE_TAC[GSYM DE_MORGAN_THM; CONTRAPOS_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_SUB_REFL]]) in
  let FRECHET_DERIVATIVE_SUB_AT = prove
   (`!(A:real^4->complex) (B:real^4->complex) (y:real^4) (v:real^4).
       A differentiable (at y) /\ B differentiable (at y)
       ==> frechet_derivative (\z. A z - B z) (at y) v =
           frechet_derivative A (at y) v - frechet_derivative B (at y) v`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`A:real^4->complex`; `frechet_derivative (A:real^4->complex)
      (at y)`;
                   `B:real^4->complex`; `frechet_derivative (B:real^4->complex)
                     (at y)`;
                   `at (y:real^4)`] HAS_DERIVATIVE_SUB) THEN
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])) in
  let SLICE_TORUS_EULER_SQ_EXPAND = prove
   (`!(Q:real^4->complex) (VH:real^4->complex) (VHH:real^4->complex) (a1:real)
     (a2:real).
       smooth_on (:real^4) Q /\ compact(closure{x:real^4 | ~(Q x = Cx(&0))}) /\
       VH = (\y:real^4. frechet_derivative Q (at y) (vector[y$1; --(y$2); y$3;
         --(y$4)])) /\
       VHH = (\y:real^4. frechet_derivative VH (at y) (vector[y$1; --(y$2); y$3;
         --(y$4)]))
       ==> torus_euler_sq
             (\b1 b2. integral (:real^1) (\u:real^1. Q(vector[b1; drop u; &0;
               b2]))) a1 a2 =
           (integral (:real^1) (\u:real^1. VHH(vector[a1; drop u; &0; a2])) -
            Cx(&2) * integral (:real^1) (\u:real^1. VH(vector[a1; drop u; &0;
              a2]))) +
           integral (:real^1) (\u:real^1. Q(vector[a1; drop u; &0; a2]))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG]
     (ISPECL [`Q:real^4->complex`; `&1:real`; `--(&1):real`; `&1:real`;
       `--(&1):real`;
              `1:num`; `2:num`; `3:num`; `4:num`]
                SMOOTH_COMPACT_LINEAR_FIELD_4)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG]
     (ISPECL [`(\y:real^4. frechet_derivative (Q:real^4->complex) (at y)
       (vector[y$1; --(y$2); y$3; --(y$4)]))`; `&1:real`; `--(&1):real`;
         `&1:real`;
         `--(&1):real`;
              `1:num`; `2:num`; `3:num`; `4:num`]
                SMOOTH_COMPACT_LINEAR_FIELD_4)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Q:real^4->complex`;
      `\y:real^4. frechet_derivative (Q:real^4->complex) (at y) (vector[y$1;
        --(y$2); y$3; --(y$4)]) - Q y`;
      `\y:real^4. frechet_derivative (\z:real^4. frechet_derivative
        (Q:real^4->complex) (at z)
          (vector[z$1; --(z$2); z$3; --(z$4)]) - Q z) (at y) (vector[y$1;
            --(y$2); y$3; --(y$4)]) -
          (frechet_derivative Q (at y) (vector[y$1; --(y$2); y$3; --(y$4)]) - Q
            y)`;
      `a1:real`; `a2:real`] SLICE_TORUS_EULER_SQ) THEN
    MP_TAC(ISPEC `Q:real^4->complex` SMOOTH_COMPACT_TORUS_H_STEP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN
      SUBST1_TAC THEN
    SUBGOAL_THEN `!y:real^4. frechet_derivative (\z:real^4. frechet_derivative
      (Q:real^4->complex) (at z)
          (vector[z$1; --(z$2); z$3; --(z$4)]) - Q z) (at y) (vector[y$1;
            --(y$2); y$3; --(y$4)]) =
          frechet_derivative (\y:real^4. frechet_derivative (Q:real^4->complex)
            (at y) (vector[y$1; --(y$2); y$3; --(y$4)])) (at y) (vector[y$1;
              --(y$2); y$3; --(y$4)]) -
          frechet_derivative Q (at y) (vector[y$1; --(y$2); y$3; --(y$4)])`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC FRECHET_DERIVATIVE_SUB_AT THEN
      CONJ_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^4)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `!(c:real) (d:real) (x:real).
                    vector[c;&0;&0;d] + x % basis 2:real^4 = vector[c; x; &0;
                      d]` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; VECTOR_ADD_COMPONENT;
               VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH] THEN
                 REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY (fun f -> MP_TAC(REWRITE_RULE[ALL; higher_partial] (ISPECL [f;
      `vector[a1;&0;&0;a2]:real^4`;
       `2:num`; `[]:num list`] INTEGRABLE_LINE_HIGHER_PARTIAL)))
     [`Q:real^4->complex`; `(\y:real^4. frechet_derivative (Q:real^4->complex)
       (at y) (vector[y$1; --(y$2); y$3; --(y$4)]))`;
      `\y:real^4. frechet_derivative (\y:real^4. frechet_derivative
        (Q:real^4->complex) (at y) (vector[y$1; --(y$2); y$3; --(y$4)])) (at y)
          (vector[y$1; --(y$2); y$3; --(y$4)])`] THEN
    ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_SUB; INTEGRABLE_SUB] THEN
    REWRITE_TAC[GSYM COMPLEX_CMUL] THEN VECTOR_ARITH_TAC) in
  prove
   (`!F:real^2^2->complex.
       smooth_compact_gl2r F /\ so2_conj_invariant F
       ==> !a1 a2. ~(a1 * a2 = &0)
                   ==> split_transform (local_casimir_real F) a1 a2 =
                       Cx(&1 / &4) * split_transform F a1 a2 -
                       Cx(&1 / &4) * torus_euler_sq (split_transform F) a1 a2`,
    X_GEN_TAC `f:real^2^2->complex` THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`] THEN DISCH_TAC THEN
    ABBREV_TAC `G = \x:real^4. (f:real^2^2->complex)
                                 (ring_mat2 (x$1) (x$2) (x$3) (x$4))` THEN
    SUBGOAL_THEN
     `(!z:real^4. (f:real^2^2->complex)(ring_mat2 (z$1) (z$2) (z$3) (z$4)) =
                  G z) /\
      (!(b1:real) (x:real) (b2:real).
          f(ring_mat2 b1 x (&0) b2) = G(vector[b1; x; &0; b2]:real^4)) /\
      smooth_on (:real^4) (G:real^4->complex) /\
      compact(closure{x:real^4 | ~(G x = Cx(&0))})`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN ASM_SIMP_TAC[SMOOTH_COMPACT_GL2R_UNIV; VECTOR_4];
      ALL_TAC] THEN
    ABBREV_TAC `VH = \y:real^4. frechet_derivative (G:real^4->complex) (at y)
                       (vector[y$1; --(y$2); y$3; --(y$4)])` THEN
    ABBREV_TAC `VHH = \y:real^4. frechet_derivative (VH:real^4->complex) (at y)
                        (vector[y$1; --(y$2); y$3; --(y$4)])` THEN
    ABBREV_TAC `VF = \y:real^4. frechet_derivative (G:real^4->complex) (at y)
                       (vector[y$2; &0; y$4; &0])` THEN
    ABBREV_TAC `VEF = \y:real^4. frechet_derivative (VF:real^4->complex) (at y)
                        (vector[&0; y$1; &0; y$3])` THEN
    SUBGOAL_THEN
     `smooth_on (:real^4) (VH:real^4->complex) /\
      compact(closure{x:real^4 | ~(VH x = Cx(&0))})` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "VH" THEN
      MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG]
       (ISPECL [`G:real^4->complex`; `&1:real`; `--(&1):real`; `&1:real`;
         `--(&1):real`;
                `1:num`; `2:num`; `3:num`; `4:num`]
               SMOOTH_COMPACT_LINEAR_FIELD_4)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `smooth_on (:real^4) (VHH:real^4->complex) /\
      compact(closure{x:real^4 | ~(VHH x = Cx(&0))})` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "VHH" THEN
      MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG]
       (ISPECL [`VH:real^4->complex`; `&1:real`; `--(&1):real`; `&1:real`;
         `--(&1):real`;
                `1:num`; `2:num`; `3:num`; `4:num`]
               SMOOTH_COMPACT_LINEAR_FIELD_4)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `smooth_on (:real^4) (VF:real^4->complex) /\
      compact(closure{x:real^4 | ~(VF x = Cx(&0))})` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "VF" THEN
      MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LZERO]
       (ISPECL [`G:real^4->complex`; `&1:real`; `&0:real`; `&1:real`; `&0:real`;
                `2:num`; `1:num`; `4:num`; `1:num`]
               SMOOTH_COMPACT_LINEAR_FIELD_4)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `smooth_on (:real^4) (VEF:real^4->complex) /\
      compact(closure{x:real^4 | ~(VEF x = Cx(&0))})` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "VEF" THEN
      MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LZERO]
       (ISPECL [`VF:real^4->complex`; `&0:real`; `&1:real`; `&0:real`;
         `&1:real`;
                `1:num`; `1:num`; `1:num`; `3:num`]
               SMOOTH_COMPACT_LINEAR_FIELD_4)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:real. local_casimir_real (f:real^2^2->complex)
                 (ring_mat2 a1 x (&0) a2) =
               --((Cx(&1 / &4) * (VHH:real^4->complex)(vector[a1; x; &0; a2]) -
                   Cx(&1 / &2) * (VH:real^4->complex)(vector[a1; x; &0; a2])) +
                  (VEF:real^4->complex)(vector[a1; x; &0; a2]))`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`f:real^2^2->complex`; `G:real^4->complex`;
                     `VH:real^4->complex`; `VHH:real^4->complex`;
                     `VF:real^4->complex`; `VEF:real^4->complex`;
                     `vector[a1; x; &0; a2]:real^4`]
                    LOCAL_CASIMIR_REAL_RING_MAT2) THEN
      REWRITE_TAC[VECTOR_4] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXPAND_TAC ["VEF"; "VF"; "VHH"; "VH"] THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`local_casimir_real (f:real^2^2->complex)`; `a1:real`;
                   `a2:real`] SPLIT_TRANSFORM_SO2_CONJ_INVARIANT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SO2_CONJ_INVARIANT_LOCAL_CASIMIR_REAL THEN
      EXISTS_TAC `G:real^4->complex` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`f:real^2^2->complex`; `a1:real`; `a2:real`]
      SPLIT_TRANSFORM_SO2_CONJ_INVARIANT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`split_transform (f:real^2^2->complex)`;
                   `\(b1:real) (b2:real). integral (:real^1)
                      (\u:real^1. (G:real^4->complex)
                                    (vector[b1; drop u; &0; b2]))`;
                   `a1:real`; `a2:real`] TORUS_EULER_SQ_LOCAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[SPLIT_TRANSFORM_SO2_CONJ_INVARIANT];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`G:real^4->complex`; `VH:real^4->complex`;
                   `VHH:real^4->complex`; `a1:real`; `a2:real`]
                  SLICE_TORUS_EULER_SQ_EXPAND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["VHH"; "VH"] THEN
      REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `(\u:real^1. (VHH:real^4->complex)(vector[a1; drop u; &0; a2]))
        integrable_on (:real^1) /\
      (\u:real^1. (VH:real^4->complex)(vector[a1; drop u; &0; a2]))
        integrable_on (:real^1) /\
      (\u:real^1. (VEF:real^4->complex)(vector[a1; drop u; &0; a2]))
        integrable_on (:real^1)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC SLICE_INTEGRABLE_SMOOTH_COMPACT_4 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral (:real^1)
        (\u:real^1. (VEF:real^4->complex)(vector[a1; drop u; &0; a2])) =
      Cx(&0)` ASSUME_TAC THENL
     [MATCH_MP_TAC SLICE_INTEGRAL_E_FIELD_ZERO THEN
      EXISTS_TAC `VF:real^4->complex` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "VEF" THEN REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `Cx(&1 / &2) = Cx(&1 / &4) * Cx(&2)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `integral (:real^1)
        (\u:real^1.
           --((Cx(&1 / &4) * (VHH:real^4->complex)(vector[a1; drop u; &0; a2]) -
               (Cx(&1 / &4) * Cx(&2)) *
               (VH:real^4->complex)(vector[a1; drop u; &0; a2])) +
              (VEF:real^4->complex)(vector[a1; drop u; &0; a2]))) =
      --((Cx(&1 / &4) *
          integral (:real^1) (\u:real^1. VHH(vector[a1; drop u; &0; a2])) -
          (Cx(&1 / &4) * Cx(&2)) *
          integral (:real^1) (\u:real^1. VH(vector[a1; drop u; &0; a2]))) +
         integral (:real^1) (\u:real^1. VEF(vector[a1; drop u; &0; a2])))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INTEGRAL_UNIQUE THEN MATCH_MP_TAC HAS_INTEGRAL_NEG THEN
      MATCH_MP_TAC HAS_INTEGRAL_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THEN
        MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
        REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Helpers shared by K5(iv) and K5(i): the SU(2) twisted average, the        *)
(* central circle average and its smoothness (moved out of K5(iv)).          *)
(* ------------------------------------------------------------------------- *)

let SU2_AVERAGE_TWISTED_BI_INVARIANT =
  let HAS_INTEGRAL_SIN_COS_HALF_PI = prove
   (`((\et:real^1. Cx(sin(drop et) * cos(drop et))) has_integral Cx(&1 / &2))
     (interval[lift(&0),lift(pi / &2)])`,
    MP_TAC(ISPECL [`\t:real^1. Cx(sin(drop t) pow 2 / &2)`;
                   `\t:real^1. Cx(sin(drop t) * cos(drop t))`;
                   `lift(&0)`; `lift(pi / &2)`]
           FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    REWRITE_TAC[LIFT_DROP; SIN_PI2; SIN_0] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
      ONCE_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPONENTWISE_AT] THEN
      REWRITE_TAC[DIMINDEX_2; FORALL_2; GSYM RE_DEF; GSYM IM_DEF;
                  RE_CX; IM_CX] THEN
      REWRITE_TAC[LIFT_NUM; HAS_VECTOR_DERIVATIVE_CONST] THEN
      SUBGOAL_THEN
       `((\t:real. sin t pow 2 / &2) has_real_derivative
         (sin(drop x) * cos(drop x))) (atreal(drop x))`
      MP_TAC THENL
       [REAL_DIFF_TAC THEN REWRITE_TAC[ARITH_RULE `2 - 1 = 1`; REAL_POW_1] THEN
        REAL_ARITH_TAC;
        REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; o_DEF; LIFT_DROP]];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[GSYM CX_SUB; CX_INJ] THEN REAL_ARITH_TAC]) in

  let TWISTED_CONJ_U2_MAT2 = prove
   (`!e a b p q r s:complex.
       ~(e = Cx(&0)) /\ cnj e = inv e /\ a * cnj a + b * cnj b = Cx(&1)
       ==> ring_matrix_mul complex_ring
             (ring_matrix_mul complex_ring
                (ring_matrix_inv complex_ring
                   (ring_mat2 (e * a) (e * b) (e * --(cnj b)) (e * cnj a)))
                (ring_mat2 p q r s))
             (ring_matrix_map cnj
                (ring_mat2 (e * a) (e * b) (e * --(cnj b)) (e * cnj a))) =
           ring_matrix_mul complex_ring
             (ring_matrix_mul complex_ring (ring_mat2 (cnj a) (--b) (cnj b) a)
                (ring_mat2 (inv e pow 2 * p) (inv e pow 2 * q)
                           (inv e pow 2 * r) (inv e pow 2 * s)))
             (ring_mat2 (cnj a) (cnj b) (--b) a)`,
    REPEAT STRIP_TAC THEN
    SIMP_TAC[RING_MATRIX_INV_MAT2; RING_MATRIX_MUL_MAT2; RING_MATRIX_MAP_MAT2;
             COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB; COMPLEX_RING_INV; IN_UNIV;
             CNJ_MUL; CNJ_NEG; CNJ_CNJ] THEN
    SUBGOAL_THEN
     `(e * a) * (e * cnj a) - (e * b) * (e * --(cnj b)) = e pow 2`
    SUBST1_TAC THENL
     [UNDISCH_TAC `a * cnj a + b * cnj b = Cx(&1)` THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN UNDISCH_TAC `~(e = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD) in

  prove
   (`!(f:complex^2^2->complex) (p:complex) (q:complex) (r:complex) (s:complex).
       su2_bi_invariant f /\
       (\ps:real^1. f(ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * p)
                                (inv(cexp(Cx(drop ps) * ii)) pow 2 * q)
                                (inv(cexp(Cx(drop ps) * ii)) pow 2 * r)
                                (inv(cexp(Cx(drop ps) * ii)) pow 2 * s)))
       integrable_on interval[lift(&0),lift(&2 * pi)]
       ==> su2_average
             (\k:complex^2^2.
                f(ring_matrix_mul complex_ring
                    (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring
                      k)
                       (ring_mat2 p q r s))
                    (ring_matrix_map cnj k))) =
           Cx(&1 / (&2 * pi)) *
           integral (interval[lift(&0),lift(&2 * pi)])
             (\ps:real^1. f(ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * p)
                                      (inv(cexp(Cx(drop ps) * ii)) pow 2 * q)
                                      (inv(cexp(Cx(drop ps) * ii)) pow 2 * r)
                                      (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                                        s)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!e a b:complex.
        ~(e = Cx(&0)) /\ cnj e = inv e /\ a * cnj a + b * cnj b = Cx(&1)
        ==> (f:complex^2^2->complex)
              (ring_matrix_mul complex_ring
                (ring_matrix_mul complex_ring
                  (ring_matrix_inv complex_ring
                    (ring_mat2 (e * a) (e * b) (e * --(cnj b)) (e * cnj a)))
                  (ring_mat2 p q r s))
                (ring_matrix_map cnj
                  (ring_mat2 (e * a) (e * b) (e * --(cnj b)) (e * cnj a)))) =
            f(ring_mat2 (inv e pow 2 * p) (inv e pow 2 * q)
                        (inv e pow 2 * r) (inv e pow 2 * s))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TWISTED_CONJ_U2_MAT2] THEN
      SUBGOAL_THEN `norm(a:complex) pow 2 + norm(b:complex) pow 2 = &1`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_POW; COMPLEX_NORM_POW_2];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`cnj a`; `--b:complex`; `cnj a`; `cnj b`;
        `ring_mat2 (inv e pow 2 * p) (inv e pow 2 * q) (inv e pow 2 * r)
                   (inv e pow 2 * s):complex^2^2`] o
        REWRITE_RULE[su2_bi_invariant]) THEN
      ASM_REWRITE_TAC[CNJ_NEG; CNJ_CNJ; COMPLEX_NEG_NEG; NORM_NEG;
                      COMPLEX_NORM_CNJ];
      ALL_TAC] THEN
    REWRITE_TAC[su2_average] THEN
    SUBGOAL_THEN `!c x:real. Cx c * cexp(--(Cx x * ii)) =
                             cnj(Cx c * cexp(Cx x * ii))`
      (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[CNJ_MUL; CNJ_CX; CNJ_CEXP; CNJ_II; COMPLEX_MUL_RNEG];
      ALL_TAC] THEN
    SUBGOAL_THEN `!t:real. cnj(cexp(Cx t * ii)) = inv(cexp(Cx t * ii))`
      ASSUME_TAC THENL
     [REWRITE_TAC[CNJ_CEXP; CNJ_MUL; CNJ_CX; CNJ_II; COMPLEX_MUL_RNEG;
                  CEXP_NEG];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t x y:real.
        (Cx(cos t) * cexp(Cx x * ii)) * cnj(Cx(cos t) * cexp(Cx x * ii)) +
        (Cx(sin t) * cexp(Cx y * ii)) * cnj(Cx(sin t) * cexp(Cx y * ii)) =
        Cx(&1)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      REWRITE_TAC[CNJ_MUL; CNJ_CX; CNJ_CEXP; CNJ_II; COMPLEX_MUL_RNEG] THEN
      SUBGOAL_THEN `!z. cexp z * cexp(--z) = Cx(&1)`
        (fun th -> MP_TAC(SPEC `Cx x * ii` th) THEN MP_TAC(SPEC `Cx y * ii` th))
      THENL [REWRITE_TAC[GSYM CEXP_ADD; COMPLEX_ADD_RINV; CEXP_0]; ALL_TAC] THEN
      MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN
      REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_POW] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    ASM_SIMP_TAC[CEXP_NZ] THEN
    SUBGOAL_THEN
     `!c:complex.
        integral (interval[lift(&0),lift(pi / &2)]) (\et:real^1.
          integral (interval[lift(&0),lift(&2 * pi)]) (\x1:real^1.
            integral (interval[lift(&0),lift(&2 * pi)]) (\x2:real^1.
              Cx(sin(drop et) * cos(drop et)) * c))) =
        Cx(&2 * pi pow 2) * c`
      (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[INTEGRAL_CONST] THEN
      SIMP_TAC[CONTENT_1; LIFT_DROP; REAL_LE_MUL; REAL_POS; PI_POS_LE] THEN
      REWRITE_TAC[COMPLEX_CMUL] THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
      MP_TAC(SPEC `Cx((&2 * pi - &0) * (&2 * pi - &0)) * c`
        (MATCH_MP HAS_INTEGRAL_COMPLEX_RMUL HAS_INTEGRAL_SIN_COS_HALF_PI)) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; CX_MUL] THEN CONV_TAC COMPLEX_RING;
        REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC REAL_RING];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_COMPLEX_LMUL] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MP_TAC PI_POS THEN CONV_TAC REAL_FIELD);;

let SMOOTH_COMPACT_GL2C_UNIV =
  let OPEN_GL2C_COORDS = prove
   (`open {x:real^8 | ~(ring_matrix_det complex_ring
                          (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                   (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2) =
                     Cx(&0))}`,
    SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB;
             IN_UNIV] THEN
    SUBGOAL_THEN `!i j. (\x:real^8. complex(x$i,x$j)) continuous_on (:real^8)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[linear; COMPLEX_EQ; RE; IM; VECTOR_ADD_COMPONENT;
                  VECTOR_MUL_COMPONENT; RE_ADD; IM_ADD; COMPLEX_CMUL; RE_MUL_CX;
                  IM_MUL_CX] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\x:real^8. complex(x$1,x$2) * complex(x$7,x$8) -
                                complex(x$3,x$4) * complex(x$5,x$6)`;
                   `(:complex) DIFF {Cx(&0)}`] CONTINUOUS_OPEN_PREIMAGE_UNIV)
                     THEN
    REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUS_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN CONJ_TAC THEN
    ASM_MESON_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]) in

  prove
   (`!phi:complex^2^2->complex.
       smooth_compact_gl2c phi
       ==> smooth_on (:real^8) (\x:real^8. phi(ring_mat2 (complex(x$1,x$2))
         (complex(x$3,x$4))
                   (complex(x$5,x$6)) (complex(x$7,x$8)))) /\
           compact(closure {x:real^8 | ~(phi(ring_mat2 (complex(x$1,x$2))
             (complex(x$3,x$4))
                   (complex(x$5,x$6)) (complex(x$7,x$8))) = Cx(&0))})`,
    GEN_TAC THEN REWRITE_TAC[smooth_compact_gl2c] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV)
      THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `k:real^8->bool` STRIP_ASSUME_TAC)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_UNIV_OF_COMPACT_SUPPORT_OPEN THEN
      MAP_EVERY EXISTS_TAC
       [`{x:real^8 | ~(ring_matrix_det complex_ring
                        (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                   (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2) =
                     Cx(&0))}`;
        `k:real^8->bool`] THEN
      ASM_REWRITE_TAC[OPEN_GL2C_COORDS; COMPLEX_VEC_0] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      REWRITE_TAC[COMPACT_CLOSURE] THEN MATCH_MP_TAC BOUNDED_SUBSET THEN
      EXISTS_TAC `k:real^8->bool` THEN ASM_SIMP_TAC[COMPACT_IMP_BOUNDED] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

let SMOOTH_ON_COMPLEX_LMUL_UNIV = prove
 (`!(f:real^M->complex) (c:complex).
     smooth_on (:real^M) f ==> smooth_on (:real^M) (\x. c * f x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!(h:real^M->complex) (x:real^M).
      h differentiable (at x)
      ==> ((\y. c * h y) has_derivative
           (\v. c * frechet_derivative h (at x) v)) (at x)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[FRECHET_DERIVATIVE_WORKS] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real^M->complex`; `\z:complex. c * z`;
                   `frechet_derivative (h:real^M->complex) (at x)`;
                   `\z:complex. c * z`; `x:real^M`] DIFF_CHAIN_AT) THEN
    ASM_REWRITE_TAC[HAS_DERIVATIVE_COMPLEX_CMUL; o_DEF];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY THEN
  EXISTS_TAC `\g:real^M->complex. ?h. smooth_on (:real^M) h /\
                                      g = (\x. c * h x)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `f:real^M->complex` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:real^M->complex. smooth_on (:real^M) h ==> !x. h differentiable (at x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^M)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `h:real^M->complex` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN REWRITE_TAC[differentiable] THEN
    ASM_MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `h:real^M->complex`
      STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `higher_partial [i] (h:real^M->complex)` THEN
    ASM_SIMP_TAC[SMOOTH_ON_HIGHER_PARTIAL; ALL] THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; higher_partial] THEN X_GEN_TAC `x:real^M` THEN
    SUBGOAL_THEN
     `frechet_derivative (\x. c * (h:real^M->complex) x) (at x) =
      (\v. c * frechet_derivative h (at x) v)` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[]]]);;

let SMOOTH_ON_VSUM_UNIV = prove
 (`!(f:A->real^M->real^N) s.
     FINITE s /\ (!i. i IN s ==> smooth_on (:real^M) (f i))
     ==> smooth_on (:real^M) (\x. vsum s (\i. f i x))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; SMOOTH_ON_CONST; OPEN_UNIV; IN_INSERT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_ADD THEN
  REWRITE_TAC[OPEN_UNIV; ETA_AX] THEN ASM_SIMP_TAC[]);;

let SMOOTH_COMPACT_LINEAR_FIELD_GEN = prove
 (`!(H:real^M->real^N) (L:real^M->real^M).
     smooth_on (:real^M) H /\ compact(closure{x | ~(H x = vec 0)}) /\ linear L
     ==> smooth_on (:real^M) (\z. frechet_derivative H (at z) (L z)) /\
         compact(closure{z | ~(frechet_derivative H (at z) (L z) = vec 0)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z:real^M. frechet_derivative (H:real^M->real^N) (at z) (L z) =
      vsum(1..dimindex(:M)) (\j. vsum(1..dimindex(:M))
        (\k. (matrix L:real^M^M)$j$k % (z$k % higher_partial [j] H z)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(H:real^M->real^N) differentiable (at z)` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^M)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ASM_SIMP_TAC[FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL]] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(L:real^M->real^M) z = matrix L ** z` SUBST1_TAC THENL
     [ASM_SIMP_TAC[MATRIX_WORKS]; ALL_TAC] THEN
    ASM_SIMP_TAC[MATRIX_VECTOR_MUL_COMPONENT; dot; GSYM VSUM_RMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[VECTOR_MUL_ASSOC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_VSUM_UNIV THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    MATCH_MP_TAC SMOOTH_ON_VSUM_UNIV THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SMOOTH_ON_CMUL_UNIV THEN
    MATCH_MP_TAC SMOOTH_ON_COMPONENT_MUL_UNIV THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
    ASM_REWRITE_TAC[ALL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [COMPACT_CLOSURE] o
    check (is_comb o concl)) THEN
  REWRITE_TAC[COMPACT_CLOSURE] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BOUNDED_CLOSURE) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] BOUNDED_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:real^M` THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`H:real^M->real^N`]
    HIGHER_PARTIAL_EQ_0_OUTSIDE_CLOSURE_SUPPORT) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `~((y:real^M) IN
    closure {x | ~((H:real^M->real^N) x = vec 0)})`)]) THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; VSUM_0]);;

let SMOOTH_ON_COMPOSE_AFFINE_UNIV = prove
 (`!(H:real^N->real^P) (L:real^M->real^N) (a:real^N).
     smooth_on (:real^N) H /\ linear L
     ==> smooth_on (:real^M) (\x. H(a + L x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:real^M. ((\x. a + (L:real^M->real^N) x) has_derivative L) (at x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(L:real^M->real^N) = (\h. vec 0 + L h)`
     (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL
     [REWRITE_TAC[FUN_EQ_THM; VECTOR_ADD_LID]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN
    ASM_SIMP_TAC[HAS_DERIVATIVE_CONST; HAS_DERIVATIVE_LINEAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!K:real^N->real^P. smooth_on (:real^N) K ==> !y. K differentiable (at y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^N)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(K:real^N->real^P) (v:real^N). smooth_on (:real^N) K
      ==> smooth_on (:real^N) (\y. frechet_derivative K (at y) v)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\y. frechet_derivative (K:real^N->real^P) (at y) v) =
      (\y. vsum(1..dimindex(:N)) (\j. v$j % higher_partial [j] K y))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN
      ASM_SMT_TAC[FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL];
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_ON_VSUM_UNIV THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    MATCH_MP_TAC SMOOTH_ON_CMUL_UNIV THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[ALL];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY THEN
  EXISTS_TAC `\g:real^M->real^P. ?K. smooth_on (:real^N) K /\
                                     g = (\x. K(a + (L:real^M->real^N) x))`
                                       THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `H:real^N->real^P` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `K:real^N->real^P` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN SUBGOAL_THEN
     `(\x. (K:real^N->real^P)(a + (L:real^M->real^N) x)) =
      K o (\x. a + L x)` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN CONJ_TAC THENL
     [REWRITE_TAC[differentiable] THEN EXISTS_TAC `L:real^M->real^N` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `K:real^N->real^P`
      STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\y:real^N. frechet_derivative (K:real^N->real^P) (at y)
                             ((L:real^M->real^N)(basis i))` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^M` THEN
    SUBGOAL_THEN
     `frechet_derivative (\x. (K:real^N->real^P)(a + (L:real^M->real^N) x))
        (at x) = frechet_derivative K (at (a + L x)) o L`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
      SUBGOAL_THEN
     `(\x. (K:real^N->real^P)(a + (L:real^M->real^N) x)) =
      K o (\x. a + L x)` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN MATCH_MP_TAC DIFF_CHAIN_AT THEN
      ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
      REWRITE_TAC[o_THM]]]);;

let HAS_DERIVATIVE_INTEGRAL_ROTATION_AVERAGE = prove
 (`!(H:real^(M,N)finite_sum->real^E) (m:real^1->real^M)
    (R:real^1->real^N->real^N) (a:real^1) (b:real^1).
     smooth_on (:real^(M,N)finite_sum) H /\
     compact(closure{z | ~(H z = vec 0)}) /\
     m continuous_on interval[a,b] /\
     (!x. (\ps. R ps x) continuous_on interval[a,b]) /\
     (!ps. linear(R ps)) /\ (!ps x. norm(R ps x) = norm x)
     ==> !x. ((\x. integral (interval[a,b])
                     (\ps. H(pastecart (m ps) (R ps x)))) has_derivative
              (\u. integral (interval[a,b])
                     (\ps. frechet_derivative H (at (pastecart (m ps) (R ps
                       x)))
                             (pastecart (vec 0) (R ps u))))) (at x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. (H:real^(M,N)finite_sum->real^E) differentiable (at z)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^(M,N)finite_sum)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:real^(M,N)finite_sum->real^E.
      smooth_on (:real^(M,N)finite_sum) g
      ==> g continuous_on (:real^(M,N)finite_sum)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_ON THEN
    MATCH_MP_TAC DIFFERENTIABLE_AT_IMP_DIFFERENTIABLE_ON THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^(M,N)finite_sum)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:real^(M,N)finite_sum->real^E) (x:real^N).
      g continuous_on (:real^(M,N)finite_sum)
      ==> (\ps. g(pastecart ((m:real^1->real^M) ps)
                            ((R:real^1->real^N->real^N) ps x)))
          continuous_on interval[a,b]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\ps. (g:real^(M,N)finite_sum->real^E)
              (pastecart ((m:real^1->real^M) ps)
                         ((R:real^1->real^N->real^N) ps x))) =
      g o (\ps. pastecart (m ps) (R ps x))` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(ps:real^1) (x:real^N). (H:real^(M,N)finite_sum->real^E)
       (pastecart ((m:real^1->real^M) ps) ((R:real^1->real^N->real^N) ps x))`;
    `\(ps:real^1) (x:real^N) (u:real^N). frechet_derivative
       (H:real^(M,N)finite_sum->real^E)
       (at (pastecart ((m:real^1->real^M) ps)
                      ((R:real^1->real^N->real^N) ps x)))
       (pastecart (vec 0) (R ps u))`;
    `a:real^1`; `b:real^1`] HAS_DERIVATIVE_INTEGRAL_INTERVAL_PARAMETER) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`ps:real^1`; `x:real^N`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\u. frechet_derivative (H:real^(M,N)finite_sum->real^E)
             (at (pastecart ((m:real^1->real^M) ps)
                            ((R:real^1->real^N->real^N) ps x)))
             (pastecart (vec 0) (R ps u))) =
      frechet_derivative H (at (pastecart (m ps) (R ps x))) o
      (\u. pastecart (vec 0) (R ps u))` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\x. (H:real^(M,N)finite_sum->real^E)
             (pastecart ((m:real^1->real^M) ps)
                        ((R:real^1->real^N->real^N) ps x))) =
      H o (\x. pastecart (m ps) (R ps x))` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL
       [`at (x:real^N)`; `\x:real^N. (m:real^1->real^M) ps`;
        `\x:real^N. (R:real^1->real^N->real^N) ps x`;
        `\h:real^N. vec 0:real^M`;
        `\h:real^N. (R:real^1->real^N->real^N) ps h`]
       HAS_DERIVATIVE_PASTECART)) THEN
      REWRITE_TAC[HAS_DERIVATIVE_CONST; ETA_AX] THEN
      ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR];
      REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN ASM_REWRITE_TAC[]];
    GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:real^N`; `u:real^N`] THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    SUBGOAL_THEN
     `(\ps. frechet_derivative (H:real^(M,N)finite_sum->real^E)
              (at (pastecart ((m:real^1->real^M) ps)
                             ((R:real^1->real^N->real^N) ps x)))
              (pastecart (vec 0) (R ps u))) =
      (\ps. vsum(1..dimindex(:(M,N)finite_sum))
              (\j. (pastecart (vec 0:real^M) (R ps u))$j %
                   higher_partial [j] H (pastecart (m ps) (R ps x))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN
      ASM_SIMP_TAC[FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
     [REWRITE_TAC[o_DEF] THEN
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN
      MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      ASM_REWRITE_TAC[CONTINUOUS_ON_CONST];
      FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN ASM_REWRITE_TAC[ALL]];
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `H:real^(M,N)finite_sum->real^E`
      FRECHET_DERIVATIVE_UNIFORM_SMOOTH_ON) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`ps:real^1`; `p:real^N`; `q:real^N`; `u:real^N`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`pastecart ((m:real^1->real^M) ps) ((R:real^1->real^N->real^N) ps p)`;
      `pastecart ((m:real^1->real^M) ps) ((R:real^1->real^N->real^N) ps q)`;
      `pastecart (vec 0:real^M) ((R:real^1->real^N->real^N) ps u)`]) THEN
    REWRITE_TAC[dist; PASTECART_SUB; VECTOR_SUB_REFL; NORM_PASTECART_0] THEN
    ASM_SIMP_TAC[GSYM LINEAR_SUB]]);;

let ZC_UNIT_CONTINUOUS = prove
 (`(!ps:real^1. norm(inv(cexp(Cx(drop ps) * ii)) pow 2) = &1) /\
   (!s. (\ps:real^1. inv(cexp(Cx(drop ps) * ii)) pow 2) continuous_on s)`,
  CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_INV; NORM_CEXP; RE_MUL_II;
                IM_CX; REAL_NEG_0; REAL_EXP_0; REAL_INV_1; REAL_POW_ONE];
    GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_INV THEN
    REWRITE_TAC[CEXP_NZ] THEN
    SUBGOAL_THEN `(\ps:real^1. cexp(Cx(drop ps) * ii)) =
                  cexp o (\ps. Cx(drop ps) * ii)` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN REWRITE_TAC[CONTINUOUS_ON_CEXP]
      THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID]]);;

let SMOOTH_ON_DROP_MUL_UNIV = prove
 (`!(u:real^M->real^1) (f:real^M->real^N).
     smooth_on (:real^M) u /\ smooth_on (:real^M) f
     ==> smooth_on (:real^M) (\x. drop(u x) % f x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n (uu:num->real^M->real^1) (vv:num->real^M->real^N) (x:real^M).
      (!k:num. smooth_on (:real^M) (uu k) /\ smooth_on (:real^M) (vv k))
      ==> ((\y. vsum(0..n) (\k. drop(uu k y) % vv k y)) has_derivative
           (\h. vsum(0..n)
                 (\k. drop(uu k x) % frechet_derivative (vv k) (at x) h +
                      drop(frechet_derivative (uu k) (at x) h) % vv k x)))
          (at x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(INST
     [`\k:num h:real^M.
         drop((uu:num->real^M->real^1) k x) %
         frechet_derivative ((vv:num->real^M->real^N) k) (at x) h +
         drop(frechet_derivative (uu k) (at x) h) % vv k x`,
      `f':num->real^M->real^N`]
     (ISPECL
     [`\k:num y:real^M. drop((uu:num->real^M->real^1) k y) %
                        (vv:num->real^M->real^N) k y`;
      `at (x:real^M)`; `0..n`] HAS_DERIVATIVE_VSUM))) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\y:real^M. drop((uu:num->real^M->real^1) k y)`;
      `\h:real^M. drop(frechet_derivative ((uu:num->real^M->real^1) k)
                         (at x) h)`;
      `(vv:num->real^M->real^N) k`;
      `frechet_derivative ((vv:num->real^M->real^N) k) (at x)`;
      `x:real^M`] HAS_DERIVATIVE_MUL_AT) THEN
    REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
    ASM_MESON_TAC[SMOOTH_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY THEN
  EXISTS_TAC
   `\g:real^M->real^N. ?n (uu:num->real^M->real^1) (vv:num->real^M->real^N).
       (!k:num. smooth_on (:real^M) (uu k) /\ smooth_on (:real^M) (vv k)) /\
       g = (\y. vsum(0..n) (\k. drop(uu k y) % vv k y))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`0`; `\k:num. (u:real^M->real^1)`; `\k:num. (f:real^M->real^N)`] THEN
    ASM_REWRITE_TAC[VSUM_SING_NUMSEG];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[differentiable] THEN
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`g:real^M->real^N`; `i:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN
      `uu:num->real^M->real^1` (X_CHOOSE_THEN `vv:num->real^M->real^N`
      STRIP_ASSUME_TAC))) STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`2 * n + 1`;
      `\j. if EVEN j then (uu:num->real^M->real^1)(j DIV 2)
           else higher_partial [i] (uu(j DIV 2))`;
      `\j. if EVEN j then higher_partial [i] ((vv:num->real^M->real^N)(j DIV
        2))
           else vv(j DIV 2)`] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
      ASM_REWRITE_TAC[ALL];
      ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^M` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `uu:num->real^M->real^1`;
      `vv:num->real^M->real^N`; `x:real^M`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    MP_TAC(ISPECL
     [`\j. drop((if EVEN j then (uu:num->real^M->real^1)(j DIV 2)
                 else higher_partial [i] (uu(j DIV 2))) (x:real^M)) %
           (if EVEN j
            then higher_partial [i] ((vv:num->real^M->real^N)(j DIV 2))
            else vv(j DIV 2)) x`;
      `0`; `n:num`] VSUM_PAIR) THEN
    REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH_EVEN] THEN
    REWRITE_TAC[ARITH_RULE `(2 * k) DIV 2 = k /\ (2 * k + 1) DIV 2 = k`] THEN
    REWRITE_TAC[higher_partial]]);;

let SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV = prove
 (`!(f:real^M->real^N) (L:real^N->real^P).
     smooth_on (:real^M) f /\ linear L
     ==> smooth_on (:real^M) (\x. L(f x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!(h:real^M->real^N) (x:real^M).
      smooth_on (:real^M) h
      ==> ((\y. (L:real^N->real^P)(h y)) has_derivative
           (\v. L(frechet_derivative h (at x) v))) (at x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\y. (L:real^N->real^P)((h:real^M->real^N) y)) = L o h /\
      (\v. L(frechet_derivative h (at x) v)) =
      L o frechet_derivative h (at (x:real^M))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR] THEN
    REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
    ASM_MESON_TAC[SMOOTH_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY THEN
  EXISTS_TAC
   `\g:real^M->real^P. ?h:real^M->real^N.
       smooth_on (:real^M) h /\ g = (\y. L(h y))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `f:real^M->real^N` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[differentiable] THEN
    ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`g:real^M->real^P`; `i:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `h:real^M->real^N`
      STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `higher_partial [i] (h:real^M->real^N)` THEN
    ASM_SIMP_TAC[SMOOTH_ON_HIGHER_PARTIAL; ALL] THEN
    REWRITE_TAC[FUN_EQ_THM; higher_partial] THEN X_GEN_TAC `x:real^M` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`h:real^M->real^N`; `x:real^M`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    REWRITE_TAC[]]);;

let DIMINDEX_8_LOCAL = prove
 (`dimindex(:8) = 8`,
  ACCEPT_TAC(DIMINDEX_CONV `dimindex(:8)`));;

let FORALL_8_LOCAL = prove
 (`!P. (!i. 1 <= i /\ i <= 8 ==> P i) <=>
       P 1 /\ P 2 /\ P 3 /\ P 4 /\ P 5 /\ P 6 /\ P 7 /\ P 8`,
  GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 8 <=>
    i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8`]
      THEN
  MESON_TAC[]);;

let VECTOR_8_LOCAL = prove
 (`!(a1:A) a2 a3 a4 a5 a6 a7 a8.
     (vector[a1;a2;a3;a4;a5;a6;a7;a8]:A^8)$1 = a1 /\
     (vector[a1;a2;a3;a4;a5;a6;a7;a8]:A^8)$2 = a2 /\
     (vector[a1;a2;a3;a4;a5;a6;a7;a8]:A^8)$3 = a3 /\
     (vector[a1;a2;a3;a4;a5;a6;a7;a8]:A^8)$4 = a4 /\
     (vector[a1;a2;a3;a4;a5;a6;a7;a8]:A^8)$5 = a5 /\
     (vector[a1;a2;a3;a4;a5;a6;a7;a8]:A^8)$6 = a6 /\
     (vector[a1;a2;a3;a4;a5;a6;a7;a8]:A^8)$7 = a7 /\
     (vector[a1;a2;a3;a4;a5;a6;a7;a8]:A^8)$8 = a8`,
  SIMP_TAC[vector; LAMBDA_BETA; DIMINDEX_8_LOCAL; ARITH; LENGTH; EL] THEN
  REWRITE_TAC[num_CONV `7`; num_CONV `6`; num_CONV `5`; num_CONV `4`;
              num_CONV `3`; num_CONV `2`; num_CONV `1`; HD; TL; EL]);;

let ROT8_EXISTS =



  let ROT8_LINEAR_NORM = prove
   (`(!w:complex. linear (\y:real^8.
        vector[Re(w * complex(y$1,y$2)); Im(w * complex(y$1,y$2));
               Re(w * complex(y$3,y$4)); Im(w * complex(y$3,y$4));
               Re(w * complex(y$5,y$6)); Im(w * complex(y$5,y$6));
               Re(w * complex(y$7,y$8)); Im(w * complex(y$7,y$8))]:real^8)) /\
     (!y:real^8. linear (\w:complex.
        vector[Re(w * complex(y$1,y$2)); Im(w * complex(y$1,y$2));
               Re(w * complex(y$3,y$4)); Im(w * complex(y$3,y$4));
               Re(w * complex(y$5,y$6)); Im(w * complex(y$5,y$6));
               Re(w * complex(y$7,y$8)); Im(w * complex(y$7,y$8))]:real^8)) /\
     (!(w:complex) (y:real^8).
        norm(vector[Re(w * complex(y$1,y$2)); Im(w * complex(y$1,y$2));
                    Re(w * complex(y$3,y$4)); Im(w * complex(y$3,y$4));
                    Re(w * complex(y$5,y$6)); Im(w * complex(y$5,y$6));
                    Re(w * complex(y$7,y$8)); Im(w * complex(y$7,y$8))]:real^8)
                      =
        norm w * norm y)`,
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[linear; CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
                VECTOR_8_LOCAL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                complex_mul; RE; IM; RE_ADD; IM_ADD; RE_CMUL; IM_CMUL] THEN
    TRY(REPEAT GEN_TAC THEN REAL_ARITH_TAC) THEN
    SIMP_TAC[NORM_EQ_SQUARE; NORM_POS_LE; REAL_LE_MUL] THEN
    REWRITE_TAC[REAL_POW_MUL; NORM_POW_2; dot; DIMINDEX_8_LOCAL; DIMINDEX_2]
      THEN
    REWRITE_TAC[NUMSEG_CONV `1..8`; NUMSEG_CONV `1..2`] THEN
    SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
    REWRITE_TAC[VECTOR_8_LOCAL; complex_mul; RE; IM; RE_DEF; IM_DEF] THEN
    REAL_ARITH_TAC) in

  let ROT8_COMPLEX_PROPS = prove
   (`!rr:complex->real^8->real^8.
       (!w y. rr w y =
          vector[Re(w * complex(y$1,y$2)); Im(w * complex(y$1,y$2));
                 Re(w * complex(y$3,y$4)); Im(w * complex(y$3,y$4));
                 Re(w * complex(y$5,y$6)); Im(w * complex(y$5,y$6));
                 Re(w * complex(y$7,y$8)); Im(w * complex(y$7,y$8))])
       ==> (!w y. complex((rr w y)$1,(rr w y)$2) = w * complex(y$1,y$2) /\
                  complex((rr w y)$3,(rr w y)$4) = w * complex(y$3,y$4) /\
                  complex((rr w y)$5,(rr w y)$6) = w * complex(y$5,y$6) /\
                  complex((rr w y)$7,(rr w y)$8) = w * complex(y$7,y$8)) /\
           (!w w' y. rr w (rr w' y) = rr (w * w') y)`,
    GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[VECTOR_8_LOCAL] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_EQ; RE; IM];
      REWRITE_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
                  VECTOR_8_LOCAL] THEN
      REWRITE_TAC[complex_mul; RE; IM] THEN REPEAT GEN_TAC THEN
      REPEAT CONJ_TAC THEN REAL_ARITH_TAC]) in

  prove
   (`?rr:complex->real^8->real^8.
       (!w y. complex((rr w y)$1,(rr w y)$2) = w * complex(y$1,y$2) /\
              complex((rr w y)$3,(rr w y)$4) = w * complex(y$3,y$4) /\
              complex((rr w y)$5,(rr w y)$6) = w * complex(y$5,y$6) /\
              complex((rr w y)$7,(rr w y)$8) = w * complex(y$7,y$8)) /\
       (!w w' y. rr w (rr w' y) = rr (w * w') y) /\
       (!w. linear(rr w)) /\ (!y. linear(\w. rr w y)) /\
       (!w y. norm(rr w y) = norm w * norm y) /\
       (!y. rr (Cx(&1)) y = y)`,
    MP_TAC(ISPEC
     `\(w:complex) (y:real^8).
        vector[Re(w * complex(y$1,y$2)); Im(w * complex(y$1,y$2));
               Re(w * complex(y$3,y$4)); Im(w * complex(y$3,y$4));
               Re(w * complex(y$5,y$6)); Im(w * complex(y$5,y$6));
               Re(w * complex(y$7,y$8)); Im(w * complex(y$7,y$8))]:real^8`
     ROT8_COMPLEX_PROPS) THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC
     `\(w:complex) (y:real^8).
        vector[Re(w * complex(y$1,y$2)); Im(w * complex(y$1,y$2));
               Re(w * complex(y$3,y$4)); Im(w * complex(y$3,y$4));
               Re(w * complex(y$5,y$6)); Im(w * complex(y$5,y$6));
               Re(w * complex(y$7,y$8)); Im(w * complex(y$7,y$8))]:real^8` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ROT8_LINEAR_NORM] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
                COMPLEX_MUL_LID; RE; IM]);;

let SMOOTH_COMPACT_GL2C_CENTRAL_AVERAGE =
  let SMOOTH_ON_ROTATION_AVERAGE = prove
   (`!(H:real^(M,N)finite_sum->real^E) (m:real^1->real^M)
      (rr:real^M->real^N->real^N) (a:real^1) (b:real^1).
       smooth_on (:real^(M,N)finite_sum) H /\
       compact(closure{z | ~(H z = vec 0)}) /\
       m continuous_on interval[a,b] /\
       (!y. linear(\w. rr w y)) /\ (!w. linear(rr w)) /\
       (!ps x. norm(rr (m ps) x) = norm x)
       ==> smooth_on (:real^N)
             (\x. integral (interval[a,b])
                    (\ps. H(pastecart (m ps) (rr (m ps) x))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!K:real^(M,N)finite_sum->real^E.
        smooth_on (:real^(M,N)finite_sum) K /\
        compact(closure{z | ~(K z = vec 0)})
        ==> !x. ((\x. integral (interval[a,b])
                        (\ps. K(pastecart ((m:real^1->real^M) ps)
                                          ((rr:real^M->real^N->real^N) (m ps)
                                            x))))
                 has_derivative
                 (\u. integral (interval[a,b])
                        (\ps. frechet_derivative K
                                (at (pastecart (m ps) (rr (m ps) x)))
                                (pastecart (vec 0) (rr (m ps) u))))) (at x)`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(BETA_RULE(ISPECL
       [`K:real^(M,N)finite_sum->real^E`; `m:real^1->real^M`;
        `\ps:real^1. (rr:real^M->real^N->real^N) ((m:real^1->real^M) ps)`;
        `a:real^1`; `b:real^1`] HAS_DERIVATIVE_INTEGRAL_ROTATION_AVERAGE)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:real^N` THEN
      SUBGOAL_THEN
       `(\ps. (rr:real^M->real^N->real^N) ((m:real^1->real^M) ps) x) =
        (\w. rr w x) o m` SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY THEN
    EXISTS_TAC
     `\g:real^N->real^E. ?K:real^(M,N)finite_sum->real^E.
        smooth_on (:real^(M,N)finite_sum) K /\
        compact(closure{z | ~(K z = vec 0)}) /\
        g = (\x. integral (interval[a,b])
                   (\ps. K(pastecart ((m:real^1->real^M) ps)
                                     ((rr:real^M->real^N->real^N) (m ps) x))))`
                                       THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `H:real^(M,N)finite_sum->real^E` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THEN REPEAT GEN_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `K:real^(M,N)finite_sum->real^E`
        STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN REWRITE_TAC[differentiable] THEN
      ASM_SMT_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `K:real^(M,N)finite_sum->real^E`
        STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `\z. frechet_derivative (K:real^(M,N)finite_sum->real^E) (at z)
              (pastecart (vec 0)
                ((rr:real^M->real^N->real^N) (fstcart z) (basis i)))` THEN
      MP_TAC(BETA_RULE(ISPECL
       [`K:real^(M,N)finite_sum->real^E`;
        `\z:real^(M,N)finite_sum. pastecart (vec 0:real^M)
           ((rr:real^M->real^N->real^N) (fstcart z) (basis i))`]
       SMOOTH_COMPACT_LINEAR_FIELD_GEN)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LINEAR_PASTECART THEN
        REWRITE_TAC[LINEAR_ZERO] THEN
        SUBGOAL_THEN
         `(\z:real^(M,N)finite_sum. (rr:real^M->real^N->real^N) (fstcart z)
             (basis i)) = (\w. rr w (basis i)) o fstcart` SUBST1_TAC THENL
         [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC LINEAR_COMPOSE THEN ASM_REWRITE_TAC[LINEAR_FSTCART];
        STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
      ASM_REWRITE_TAC[FUN_EQ_THM; FSTCART_PASTECART] THEN
      X_GEN_TAC `x:real^N` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `K:real^(M,N)finite_sum->real^E`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:real^N`) THEN
      DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
      REWRITE_TAC[]]) in

  let SMOOTH_ON_ROTATION_AVERAGE_COMPACT = prove
   (`!(G:real^N->real^E) (m:real^1->real^M)
      (rr:real^M->real^N->real^N) (a:real^1) (b:real^1).
       smooth_on (:real^N) G /\ compact(closure{y | ~(G y = vec 0)}) /\
       m continuous_on interval[a,b] /\ (!ps. norm(m ps) <= &1) /\
       (!y. linear(\w. rr w y)) /\ (!w. linear(rr w)) /\
       (!ps x. norm(rr (m ps) x) = norm x)
       ==> smooth_on (:real^N)
             (\x. integral (interval[a,b]) (\ps. G(rr (m ps) x)))`,
    REPEAT STRIP_TAC THEN
    X_CHOOSE_THEN `g:real^M->complex` STRIP_ASSUME_TAC
      (INST_TYPE [`:M`,`:N`]
        EXISTS_HAS_COMPACT_SUPPORT_RE_NONNEG_APPLY_EQ_ONE_OF_NORM_LE_ONE) THEN
    MP_TAC(ISPECL
     [`\z:real^(M,N)finite_sum.
         drop(lift(Re((g:real^M->complex)(fstcart z)))) %
         (G:real^N->real^E)(sndcart z)`;
      `m:real^1->real^M`; `rr:real^M->real^N->real^N`;
      `a:real^1`; `b:real^1`] SMOOTH_ON_ROTATION_AVERAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_ON_DROP_MUL_UNIV THEN CONJ_TAC THENL
         [MP_TAC(ISPECL
           [`\z:real^(M,N)finite_sum. (g:real^M->complex)(fstcart z)`;
            `\w:complex. lift(w$1)`] SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV) THEN
          REWRITE_TAC[RE_DEF; LINEAR_LIFT_COMPONENT] THEN
          DISCH_THEN MATCH_MP_TAC THEN
          MP_TAC(ISPECL [`g:real^M->complex`;
            `fstcart:real^(M,N)finite_sum->real^M`;
             `vec 0:real^M`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
          ASM_REWRITE_TAC[LINEAR_FSTCART; VECTOR_ADD_LID];
          MP_TAC(ISPECL [`G:real^N->real^E`;
            `sndcart:real^(M,N)finite_sum->real^N`;
             `vec 0:real^N`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
          ASM_REWRITE_TAC[LINEAR_SNDCART; VECTOR_ADD_LID]];
        REWRITE_TAC[COMPACT_CLOSURE] THEN MATCH_MP_TAC BOUNDED_SUBSET THEN
        EXISTS_TAC
         `closure{w | ~((g:real^M->complex) w = Cx(&0))} PCROSS
          closure{y | ~((G:real^N->real^E) y = vec 0)}` THEN
        ASM_SIMP_TAC[COMPACT_IMP_BOUNDED; COMPACT_PCROSS] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_PASTECART;
          PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART] THEN
        MAP_EVERY X_GEN_TAC [`w:real^M`; `y:real^N`] THEN
        REWRITE_TAC[LIFT_DROP; VECTOR_MUL_EQ_0; DE_MORGAN_THM] THEN
        STRIP_TAC THEN CONJ_TAC THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[RE_CX]];
      REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
      ASM_SIMP_TAC[RE_CX; VECTOR_MUL_LID; ETA_AX]]) in

  let SMOOTH_ON_CENTRAL_AVERAGE_COORDS = prove
   (`!f:complex^2^2->complex.
       smooth_compact_gl2c f
       ==> smooth_on (:real^8)
            (\x. Cx(&1 / (&2 * pi)) *
                 integral (interval[lift(&0),lift(&2 * pi)])
                  (\ps. f(ring_mat2
                           (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                             complex(x$1,x$2))
                           (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                             complex(x$3,x$4))
                           (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                             complex(x$5,x$6))
                           (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                            complex(x$7,x$8)))))`,
    GEN_TAC THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP SMOOTH_COMPACT_GL2C_UNIV) THEN
    X_CHOOSE_THEN `rr:complex->real^8->real^8` STRIP_ASSUME_TAC ROT8_EXISTS THEN
    MATCH_MP_TAC SMOOTH_ON_COMPLEX_LMUL_UNIV THEN
    MP_TAC(ISPECL
     [`\y:real^8. (f:complex^2^2->complex)
         (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                    (complex(y$5,y$6)) (complex(y$7,y$8)))`;
      `\ps:real^1. inv(cexp(Cx(drop ps) * ii)) pow 2`;
      `rr:complex->real^8->real^8`; `lift(&0)`; `lift(&2 * pi)`]
     SMOOTH_ON_ROTATION_AVERAGE_COMPACT) THEN
    ASM_REWRITE_TAC[ZC_UNIT_CONTINUOUS; REAL_MUL_LID; REAL_LE_REFL;
                    COMPLEX_VEC_0] THEN
    DISCH_THEN MATCH_ACCEPT_TAC) in

  prove
   (`!f:complex^2^2->complex.
       smooth_compact_gl2c f
       ==> smooth_compact_gl2c
            (\g. Cx(&1 / (&2 * pi)) *
                 integral (interval[lift(&0),lift(&2 * pi)])
                  (\ps. f(ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$1)
                                    (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$2)
                                    (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$2$1)
                                    (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                                     g$2$2))))`,
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SMOOTH_ON_CENTRAL_AVERAGE_COORDS) THEN
    UNDISCH_TAC `smooth_compact_gl2c (f:complex^2^2->complex)` THEN
    REWRITE_TAC[smooth_compact_gl2c] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[RING_MAT2_COMPONENT]
      THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `k:real^8->bool` STRIP_ASSUME_TAC)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      ALL_TAC] THEN
    X_CHOOSE_THEN `rr:complex->real^8->real^8` STRIP_ASSUME_TAC ROT8_EXISTS THEN
    EXISTS_TAC
     `IMAGE (\p:real^(1,8)finite_sum.
               (rr:complex->real^8->real^8)
                 (inv(cexp(Cx(drop(fstcart p)) * ii)) pow 2) (sndcart p))
            (interval[--lift(&2 * pi),lift(&0)] PCROSS k)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
      ASM_SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL] THEN
      MP_TAC(ISPECL
       [`\p:real^(1,8)finite_sum. inv(cexp(Cx(drop(fstcart p)) * ii)) pow 2`;
        `sndcart:real^(1,8)finite_sum->real^8`; `rr:complex->real^8->real^8`;
        `interval[--lift(&2 * pi),lift(&0)] PCROSS (k:real^8->bool)`]
       BILINEAR_CONTINUOUS_ON_COMPOSE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`fstcart:real^(1,8)finite_sum->real^1`;
          `\ps:real^1. inv(cexp(Cx(drop ps) * ii)) pow 2`;
          `interval[--lift(&2 * pi),lift(&0)] PCROSS (k:real^8->bool)`]
         CONTINUOUS_ON_COMPOSE) THEN
        SIMP_TAC[o_DEF; LINEAR_CONTINUOUS_ON; LINEAR_FSTCART;
                 ZC_UNIT_CONTINUOUS];
        SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART];
        ASM_REWRITE_TAC[bilinear; ETA_AX]];
      REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PASTECART; PASTECART_IN_PCROSS;
                  FSTCART_PASTECART; SNDCART_PASTECART] THEN
      MAP_EVERY X_GEN_TAC [`t:real^1`; `y:real^8`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(inv(cexp(Cx(drop t) * ii)) pow 2 = Cx(&0))` ASSUME_TAC
      THENL
       [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO; ZC_UNIT_CONTINUOUS] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(y:real^8) IN k`)) THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB;
               IN_UNIV] THEN
      UNDISCH_TAC `~(inv(cexp(Cx(drop t) * ii)) pow 2 = Cx(&0))` THEN
      SPEC_TAC(`inv(cexp(Cx(drop t) * ii)) pow 2`,`w:complex`) THEN
      CONV_TAC COMPLEX_RING;
      X_GEN_TAC `x:real^8` THEN
      REWRITE_TAC[IN_IMAGE; EXISTS_PASTECART; PASTECART_IN_PCROSS;
                  FSTCART_PASTECART; SNDCART_PASTECART; NOT_EXISTS_THM] THEN
      DISCH_TAC THEN
      MATCH_MP_TAC(COMPLEX_RING `z = Cx(&0) ==> c * z = Cx(&0)`) THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC INTEGRAL_EQ_0 THEN
      X_GEN_TAC `ps:real^1` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
      FIRST_ASSUM(REWRITE_TAC o (fun th -> [GSYM th]) o check
        (fun th -> can (find_term ((=) `(rr:complex->real^8->real^8) w y$1`))
          (concl th))) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `inv(cexp(Cx(drop(--ps)) * ii)) pow 2 *
        inv(cexp(Cx(drop ps) * ii)) pow 2 = Cx(&1)`
      ASSUME_TAC THENL
       [REWRITE_TAC[DROP_NEG; CX_NEG; COMPLEX_MUL_LNEG; CEXP_NEG;
                    COMPLEX_INV_INV; GSYM COMPLEX_POW_MUL] THEN
        SIMP_TAC[COMPLEX_MUL_RINV; CEXP_NZ; COMPLEX_POW_ONE];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`--ps:real^1`;
        `(rr:complex->real^8->real^8) (inv(cexp(Cx(drop ps) * ii)) pow 2) x`])
      THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ps IN interval[lift(&0),lift(&2 * pi)]` THEN
      REWRITE_TAC[IN_INTERVAL_1; DROP_NEG; LIFT_DROP] THEN REAL_ARITH_TAC]);;

let SU2_BI_INVARIANT_CENTRAL_AVERAGE =
  let CENTRAL_SCALAR_MAT2_COMMUTE = prove
   (`!(w:complex) (A:complex^2^2) (m:complex^2^2) (B:complex^2^2).
       ring_mat2
        (w * (ring_matrix_mul complex_ring
               (ring_matrix_mul complex_ring A m) B)$1$1)
        (w * (ring_matrix_mul complex_ring
               (ring_matrix_mul complex_ring A m) B)$1$2)
        (w * (ring_matrix_mul complex_ring
               (ring_matrix_mul complex_ring A m) B)$2$1)
        (w * (ring_matrix_mul complex_ring
               (ring_matrix_mul complex_ring A m) B)$2$2) =
       ring_matrix_mul complex_ring
        (ring_matrix_mul complex_ring A
          (ring_mat2 (w * m$1$1) (w * m$1$2) (w * m$2$1) (w * m$2$2))) B`,
    GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
             RING_MAT2_COMPONENT; RING_MAT2_EQ] THEN
    REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING) in

  prove
   (`!f:complex^2^2->complex.
       su2_bi_invariant f
       ==> su2_bi_invariant
            (\g. Cx(&1 / (&2 * pi)) *
                 integral (interval[lift(&0),lift(&2 * pi)])
                  (\ps. f(ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$1)
                                    (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$2)
                                    (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$2$1)
                                    (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                                     g$2$2))))`,
    GEN_TAC THEN REWRITE_TAC[su2_bi_invariant] THEN DISCH_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[CENTRAL_SCALAR_MAT2_COMMUTE] THEN ASM_SIMP_TAC[]);;

let SMOOTH_COMPACT_LINEAR_FIELD_8 = prove
 (`!(Q:real^8->complex) (a1:real) (a2:real) (a3:real) (a4:real) (a5:real)
   (a6:real) (a7:real) (a8:real) (p1:num) (p2:num) (p3:num) (p4:num) (p5:num)
     (p6:num) (p7:num) (p8:num).
     smooth_on (:real^8) Q /\ compact(closure{x:real^8 | ~(Q x = Cx(&0))})
     ==> smooth_on (:real^8) (\y. frechet_derivative Q (at y)
            (vector[a1 * y$p1; a2 * y$p2; a3 * y$p3; a4 * y$p4; a5 * y$p5; a6
              * y$p6; a7 * y$p7; a8 * y$p8])) /\
         compact(closure{y:real^8 | ~(frechet_derivative Q (at y)
            (vector[a1 * y$p1; a2 * y$p2; a3 * y$p3; a4 * y$p4; a5 * y$p5; a6
              * y$p6; a7 * y$p7; a8 * y$p8]) = Cx(&0))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y:real^8. frechet_derivative (Q:real^8->complex) (at y)
     (vector[a1 * y$p1; a2 * y$p2; a3 * y$p3; a4 * y$p4; a5 * y$p5; a6 * y$p6;
       a7 * y$p7; a8 * y$p8]) =
       y$p1 % (a1 % higher_partial [1] Q y) +
       y$p2 % (a2 % higher_partial [2] Q y) +
       y$p3 % (a3 % higher_partial [3] Q y) +
       y$p4 % (a4 % higher_partial [4] Q y) +
       y$p5 % (a5 % higher_partial [5] Q y) +
       y$p6 % (a6 % higher_partial [6] Q y) +
       y$p7 % (a7 % higher_partial [7] Q y) +
       y$p8 % (a8 % higher_partial [8] Q y)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(Q:real^8->complex) differentiable (at y)` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^8)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ASM_SIMP_TAC[FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL]] THEN
    REWRITE_TAC[DIMINDEX_8_LOCAL; NUMSEG_CONV `1..8`] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
    REWRITE_TAC[VECTOR_8_LOCAL; VECTOR_ADD_RID] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC SMOOTH_ON_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN
     CONJ_TAC) THEN
    MATCH_MP_TAC SMOOTH_ON_COMPONENT_MUL_UNIV THEN
    MATCH_MP_TAC SMOOTH_ON_CMUL_UNIV THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
    ASM_REWRITE_TAC[ALL; DIMINDEX_8_LOCAL] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [COMPACT_CLOSURE]) THEN
  REWRITE_TAC[COMPACT_CLOSURE] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BOUNDED_CLOSURE) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] BOUNDED_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:real^8` THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Q:real^8->complex`]
    HIGHER_PARTIAL_EQ_0_OUTSIDE_CLOSURE_SUPPORT) THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `~((y:real^8) IN closure {x |
      ~((Q:real^8->complex) x = Cx(&0))})`)]) THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VECTOR_MUL_RZERO; VECTOR_ADD_LID]);;

let LOCAL_CASIMIR_HOL_SMOOTH_COORDS =
  let DD_CURVE_GENERIC = prove
   (`!(q:A->complex) (Q:real^N->complex) (cc:real^N->A) (P:real^1->A)
      (y:real^N) (c:real^1->real^N) (v:real^N).
       (!z:real^N. q(cc z) = Q z) /\ (!t:real^1. P t = cc(c t)) /\
       c(lift(&0)) = y /\ (c has_vector_derivative v) (at (lift(&0))) /\
       Q differentiable (at y)
       ==> (if (\t:real^1. q(P t)) differentiable (at (lift(&0)))
            then vector_derivative (\t:real^1. q(P t)) (at (lift(&0)))
            else Cx(&0)) = frechet_derivative Q (at y) v`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `((\t:real^1. (Q:real^N->complex)((c:real^1->real^N) t))
       has_vector_derivative
       frechet_derivative Q (at (y:real^N)) (v:real^N)) (at (lift(&0)))`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[has_vector_derivative]) THEN
      REWRITE_TAC[has_vector_derivative] THEN
      FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [FRECHET_DERIVATIVE_WORKS])
        THEN
      MP_TAC(ISPECL [`c:real^1->real^N`; `Q:real^N->complex`;
        `\h:real^1. drop h % (v:real^N)`;
        `frechet_derivative (Q:real^N->complex) (at (y:real^N))`;
        `lift(&0)`] DIFF_CHAIN_AT) THEN
      ASM_SIMP_TAC[o_DEF; LINEAR_CMUL; LINEAR_FRECHET_DERIVATIVE];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE)
      THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
    ASM_REWRITE_TAC[]) in
  let CEXP_COMPLEX_FORMS = prove
   (`!s. cexp(Cx s) = complex(exp s,&0) /\ cexp(--Cx s) = complex(exp(--s),&0)
     /\
         cexp(Cx s * ii) = complex(cos s,sin s) /\
         cexp(--(Cx s * ii)) = complex(cos s,--(sin s))`,
    GEN_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM CX_EXP; CX_DEF];
      REWRITE_TAC[GSYM CX_NEG] THEN REWRITE_TAC[GSYM CX_EXP] THEN
      REWRITE_TAC[CX_DEF];
      REWRITE_TAC[COMPLEX_RING `Cx s * ii = ii * Cx s`; CEXP_EULER;
                  GSYM CX_COS; GSYM CX_SIN];
      REWRITE_TAC[COMPLEX_RING `--(Cx s * ii) = ii * --Cx s`] THEN
      REWRITE_TAC[GSYM CX_NEG; CEXP_EULER; GSYM CX_COS; GSYM CX_SIN;
                  COS_NEG; SIN_NEG]] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II; RE; IM] THEN REAL_ARITH_TAC) in
  let LIFT_VD8_TAC : tactic = fun (asl,w) ->
    let f = rand(rator(rator w)) and f' = rand(rator w) and net = rand w in
    let x,body = dest_abs f in
    let s = mk_var("s",`:real`) in
    let e = subst [s,mk_comb(`drop`,x)] (rand body) in
    let th = INST [mk_abs(s,e),`f:real->real`; rand f',`f':real`;
                   rand(rand net),`x:real`] HAS_REAL_VECTOR_DERIVATIVE_AT in
    (MP_TAC th THEN REWRITE_TAC[o_DEF] THEN
     DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
     REAL_DIFF_TAC THEN
     REWRITE_TAC[REAL_EXP_0; REAL_NEG_0; SIN_0; COS_0] THEN
     REAL_ARITH_TAC) (asl,w) in
  let DD8_TAC p c v =
    MP_TAC(ISPECL [`q:complex^2^2->complex`; `Q:real^8->complex`;
      `\z:real^8. ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
          (complex(z$5,z$6)) (complex(z$7,z$8)):complex^2^2`; p; `y:real^8`; c;
            v] DD_CURVE_GENERIC) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN
      SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
               VECTOR_8_LOCAL] THEN
      REWRITE_TAC[CEXP_COMPLEX_FORMS] THEN
      REWRITE_TAC[CX_DEF; ii; complex_mul; complex_add; RE; IM] THEN
      REWRITE_TAC[RING_MAT2_EQ; COMPLEX_EQ; RE; IM] THEN
      REPEAT CONJ_TAC THEN REAL_ARITH_TAC;
      SIMP_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
               LIFT_DROP] THEN
      REWRITE_TAC[REAL_EXP_0; REAL_NEG_0; SIN_0; COS_0] THEN
      REPEAT CONJ_TAC THEN REAL_ARITH_TAC;
      ONCE_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPONENTWISE_AT] THEN
      REWRITE_TAC[DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL] THEN
      REPEAT CONJ_TAC THEN LIFT_VD8_TAC] in
  let DD_GL2C_FIELDS = prove
   (`!(q:complex^2^2->complex) (Q:real^8->complex) (y:real^8).
       (!z:real^8. q(ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                               (complex(z$5,z$6)) (complex(z$7,z$8))) = Q z) /\
       Q differentiable (at y)
       ==> (if (\t:real^1. q(ring_matrix_mul complex_ring
                   (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                     (complex(y$5,y$6))
                    (complex(y$7,y$8)))
                   (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0))
                     (cexp(--Cx(drop t))))))
           differentiable (at (lift(&0)))
         then vector_derivative (\t:real^1. q(ring_matrix_mul complex_ring
                   (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                     (complex(y$5,y$6))
                    (complex(y$7,y$8)))
                   (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0))
                     (cexp(--Cx(drop t))))))
                (at (lift(&0)))
         else Cx(&0)) =
        frechet_derivative Q (at y) (vector[y$1;y$2;--(y$3);--(y$4);y$5;y$6;
          --(y$7);--(y$8)]:real^8) /\
        (if (\t:real^1. q(ring_matrix_mul complex_ring
                   (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                     (complex(y$5,y$6))
                    (complex(y$7,y$8)))
                   (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
                      (cexp(--(Cx(drop t) * ii))))))
           differentiable (at (lift(&0)))
         then vector_derivative (\t:real^1. q(ring_matrix_mul complex_ring
                   (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                     (complex(y$5,y$6))
                    (complex(y$7,y$8)))
                   (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
                      (cexp(--(Cx(drop t) * ii))))))
                (at (lift(&0)))
         else Cx(&0)) =
        frechet_derivative Q (at y) (vector[--(y$2);y$1;y$4;--(y$3);--(y$6);y$5;
          y$8;--(y$7)]:real^8) /\
        (if (\t:real^1. q(ring_matrix_mul complex_ring
                   (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                     (complex(y$5,y$6))
                    (complex(y$7,y$8)))
                   (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1)))))
           differentiable (at (lift(&0)))
         then vector_derivative (\t:real^1. q(ring_matrix_mul complex_ring
                   (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                     (complex(y$5,y$6))
                    (complex(y$7,y$8)))
                   (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1)))))
                (at (lift(&0)))
         else Cx(&0)) =
        frechet_derivative Q (at y) (vector[&0;&0;y$1;y$2;&0;&0;y$5;y$6]:real^8)
          /\
        (if (\t:real^1. q(ring_matrix_mul complex_ring
                   (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                     (complex(y$5,y$6))
                    (complex(y$7,y$8)))
                   (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0)) (Cx(&1)))))
           differentiable (at (lift(&0)))
         then vector_derivative (\t:real^1. q(ring_matrix_mul complex_ring
                   (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                     (complex(y$5,y$6))
                    (complex(y$7,y$8)))
                   (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0)) (Cx(&1)))))
                (at (lift(&0)))
         else Cx(&0)) =
        frechet_derivative Q (at y) (vector[&0;&0;--(y$2);y$1;&0;&0;--(y$6);
          y$5]:real^8) /\
        (if (\t:real^1. q(ring_matrix_mul complex_ring
                   (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                     (complex(y$5,y$6))
                    (complex(y$7,y$8)))
                   (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1)))))
           differentiable (at (lift(&0)))
         then vector_derivative (\t:real^1. q(ring_matrix_mul complex_ring
                   (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                     (complex(y$5,y$6))
                    (complex(y$7,y$8)))
                   (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1)))))
                (at (lift(&0)))
         else Cx(&0)) =
        frechet_derivative Q (at y) (vector[y$3;y$4;&0;&0;y$7;y$8;&0;&0]:real^8)
          /\
        (if (\t:real^1. q(ring_matrix_mul complex_ring
                   (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                     (complex(y$5,y$6))
                    (complex(y$7,y$8)))
                   (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1)))))
           differentiable (at (lift(&0)))
         then vector_derivative (\t:real^1. q(ring_matrix_mul complex_ring
                   (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                     (complex(y$5,y$6))
                    (complex(y$7,y$8)))
                   (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1)))))
                (at (lift(&0)))
         else Cx(&0)) =
        frechet_derivative Q (at y) (vector[--(y$4);y$3;&0;&0;--(y$8);y$7;&0;
          &0]:real^8)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [DD8_TAC
       `\t:real^1. ring_matrix_mul complex_ring
          (ring_mat2 (complex((y:real^8)$1,(y:real^8)$2))
            (complex((y:real^8)$3,(y:real^8)$4))
              (complex((y:real^8)$5,(y:real^8)$6))
                    (complex((y:real^8)$7,(y:real^8)$8)))
          (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t))))`
       `\t:real^1. vector[(y:real^8)$1 * exp(drop t); (y:real^8)$2 * exp(drop
         t); (y:real^8)$3 * exp(--(drop t)); (y:real^8)$4 * exp(--(drop t));
           (y:real^8)$5 * exp(drop t); (y:real^8)$6 * exp(drop t); (y:real^8)$7
             * exp(--(drop t)); (y:real^8)$8 * exp(--(drop t))]:real^8`
       `vector[(y:real^8)$1;(y:real^8)$2;--((y:real^8)$3);--((y:real^8)$4);
         (y:real^8)$5;(y:real^8)$6;--((y:real^8)$7);--((y:real^8)$8)]:real^8`;
      DD8_TAC
       `\t:real^1. ring_matrix_mul complex_ring
          (ring_mat2 (complex((y:real^8)$1,(y:real^8)$2))
            (complex((y:real^8)$3,(y:real^8)$4))
              (complex((y:real^8)$5,(y:real^8)$6))
                    (complex((y:real^8)$7,(y:real^8)$8)))
          (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
                      (cexp(--(Cx(drop t) * ii))))`
       `\t:real^1. vector[(y:real^8)$1 * cos(drop t) - (y:real^8)$2 * sin(drop
         t); (y:real^8)$1 * sin(drop t) + (y:real^8)$2 * cos(drop t);
           (y:real^8)$3 * cos(drop t) + (y:real^8)$4 * sin(drop t); (y:real^8)$4
             * cos(drop t) - (y:real^8)$3 * sin(drop t); (y:real^8)$5 * cos(drop
               t) - (y:real^8)$6 * sin(drop t); (y:real^8)$5 * sin(drop t) +
                 (y:real^8)$6 * cos(drop t); (y:real^8)$7 * cos(drop t) +
                   (y:real^8)$8 * sin(drop t); (y:real^8)$8 * cos(drop t) -
                     (y:real^8)$7 * sin(drop t)]:real^8`
       `vector[--((y:real^8)$2);(y:real^8)$1;(y:real^8)$4;--((y:real^8)$3);
         --((y:real^8)$6);(y:real^8)$5;(y:real^8)$8;--((y:real^8)$7)]:real^8`;
      DD8_TAC
       `\t:real^1. ring_matrix_mul complex_ring
          (ring_mat2 (complex((y:real^8)$1,(y:real^8)$2))
            (complex((y:real^8)$3,(y:real^8)$4))
              (complex((y:real^8)$5,(y:real^8)$6))
                    (complex((y:real^8)$7,(y:real^8)$8)))
          (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1)))`
       `\t:real^1. vector[(y:real^8)$1; (y:real^8)$2; (y:real^8)$1 * drop t +
         (y:real^8)$3; (y:real^8)$2 * drop t + (y:real^8)$4; (y:real^8)$5;
           (y:real^8)$6; (y:real^8)$5 * drop t + (y:real^8)$7; (y:real^8)$6 *
             drop t + (y:real^8)$8]:real^8`
       `vector[&0;&0;(y:real^8)$1;(y:real^8)$2;&0;&0;(y:real^8)$5;
         (y:real^8)$6]:real^8`;
      DD8_TAC
       `\t:real^1. ring_matrix_mul complex_ring
          (ring_mat2 (complex((y:real^8)$1,(y:real^8)$2))
            (complex((y:real^8)$3,(y:real^8)$4))
              (complex((y:real^8)$5,(y:real^8)$6))
                    (complex((y:real^8)$7,(y:real^8)$8)))
          (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0)) (Cx(&1)))`
       `\t:real^1. vector[(y:real^8)$1; (y:real^8)$2; (y:real^8)$3 -
         (y:real^8)$2 * drop t; (y:real^8)$4 + (y:real^8)$1 * drop t;
           (y:real^8)$5; (y:real^8)$6; (y:real^8)$7 - (y:real^8)$6 * drop t;
             (y:real^8)$8 + (y:real^8)$5 * drop t]:real^8`
       `vector[&0;&0;--((y:real^8)$2);(y:real^8)$1;&0;&0;--((y:real^8)$6);
         (y:real^8)$5]:real^8`;
      DD8_TAC
       `\t:real^1. ring_matrix_mul complex_ring
          (ring_mat2 (complex((y:real^8)$1,(y:real^8)$2))
            (complex((y:real^8)$3,(y:real^8)$4))
              (complex((y:real^8)$5,(y:real^8)$6))
                    (complex((y:real^8)$7,(y:real^8)$8)))
          (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1)))`
       `\t:real^1. vector[(y:real^8)$1 + (y:real^8)$3 * drop t; (y:real^8)$2 +
         (y:real^8)$4 * drop t; (y:real^8)$3; (y:real^8)$4; (y:real^8)$5 +
           (y:real^8)$7 * drop t; (y:real^8)$6 + (y:real^8)$8 * drop t;
             (y:real^8)$7; (y:real^8)$8]:real^8`
       `vector[(y:real^8)$3;(y:real^8)$4;&0;&0;(y:real^8)$7;(y:real^8)$8;&0;
         &0]:real^8`;
      DD8_TAC
       `\t:real^1. ring_matrix_mul complex_ring
          (ring_mat2 (complex((y:real^8)$1,(y:real^8)$2))
            (complex((y:real^8)$3,(y:real^8)$4))
              (complex((y:real^8)$5,(y:real^8)$6))
                    (complex((y:real^8)$7,(y:real^8)$8)))
          (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1)))`
       `\t:real^1. vector[(y:real^8)$1 - (y:real^8)$4 * drop t; (y:real^8)$2 +
         (y:real^8)$3 * drop t; (y:real^8)$3; (y:real^8)$4; (y:real^8)$5 -
           (y:real^8)$8 * drop t; (y:real^8)$6 + (y:real^8)$7 * drop t;
             (y:real^8)$7; (y:real^8)$8]:real^8`
       `vector[--((y:real^8)$4);(y:real^8)$3;&0;&0;--((y:real^8)$8);
         (y:real^8)$7;&0;&0]:real^8`]) in
  let LOCAL_CASIMIR_HOL_RING_MAT2 = prove
   (`!(w:complex^2^2->complex) (G:real^8->complex) (VH:real^8->complex)
      (VF:real^8->complex) (y:real^8).
     (!z:real^8. w(ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
         (complex(z$5,z$6)) (complex(z$7,z$8))) = G z) /\
     (!z:real^8. G differentiable (at z)) /\
     (!z:real^8. VH z = Cx(&1 / &2) *
     (frechet_derivative G (at z) (vector[z$1;z$2;--(z$3);--(z$4);z$5;z$6;
       --(z$7);--(z$8)]:real^8) -
      ii * frechet_derivative G (at z) (vector[--(z$2);z$1;z$4;--(z$3);--(z$6);
        z$5;z$8;--(z$7)]:real^8))) /\
     (!z:real^8. VF z = Cx(&1 / &2) *
     (frechet_derivative G (at z) (vector[z$3;z$4;&0;&0;z$7;z$8;&0;&0]:real^8) -
      ii * frechet_derivative G (at z) (vector[--(z$4);z$3;&0;&0;--(z$8);z$7;&0;
        &0]:real^8))) /\
     VH differentiable (at y) /\ VF differentiable (at y)
     ==> local_casimir_hol w (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
         (complex(y$5,y$6)) (complex(y$7,y$8))) =
         --(Cx(&1 / &4) * (Cx(&1 / &2) *
     (frechet_derivative VH (at y) (vector[y$1;y$2;--(y$3);--(y$4);y$5;y$6;
       --(y$7);--(y$8)]:real^8) -
      ii * frechet_derivative VH (at y) (vector[--(y$2);y$1;y$4;--(y$3);--(y$6);
        y$5;y$8;--(y$7)]:real^8))) - Cx(&1 / &2) * VH y +
            Cx(&1 / &2) *
     (frechet_derivative VF (at y) (vector[&0;&0;y$1;y$2;&0;&0;y$5;y$6]:real^8)
       -
      ii * frechet_derivative VF (at y) (vector[&0;&0;--(y$2);y$1;&0;&0;--(y$6);
        y$5]:real^8)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z:real^8. Cx(&1 / &2) *
     ((if (\t:real^1. w(ring_matrix_mul complex_ring
          ((ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
         (complex(z$5,z$6)) (complex(z$7,z$8))))
          (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop
            t))))))
        differentiable (at (lift(&0)))
      then vector_derivative (\t:real^1. w(ring_matrix_mul complex_ring
          ((ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
         (complex(z$5,z$6)) (complex(z$7,z$8))))
          (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop
            t))))))
           (at (lift(&0)))
      else Cx(&0)) -
      ii * (if (\t:real^1. w(ring_matrix_mul complex_ring
          ((ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
         (complex(z$5,z$6)) (complex(z$7,z$8))))
          (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
            (cexp(--(Cx(drop t) * ii))))))
        differentiable (at (lift(&0)))
      then vector_derivative (\t:real^1. w(ring_matrix_mul complex_ring
          ((ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
         (complex(z$5,z$6)) (complex(z$7,z$8))))
          (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
            (cexp(--(Cx(drop t) * ii))))))
           (at (lift(&0)))
      else Cx(&0))) = VH z /\
     Cx(&1 / &2) *
     ((if (\t:real^1. w(ring_matrix_mul complex_ring
          ((ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
         (complex(z$5,z$6)) (complex(z$7,z$8))))
          (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1)))))
        differentiable (at (lift(&0)))
      then vector_derivative (\t:real^1. w(ring_matrix_mul complex_ring
          ((ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
         (complex(z$5,z$6)) (complex(z$7,z$8))))
          (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1)))))
           (at (lift(&0)))
      else Cx(&0)) -
      ii * (if (\t:real^1. w(ring_matrix_mul complex_ring
          ((ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
         (complex(z$5,z$6)) (complex(z$7,z$8))))
          (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1)))))
        differentiable (at (lift(&0)))
      then vector_derivative (\t:real^1. w(ring_matrix_mul complex_ring
          ((ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
         (complex(z$5,z$6)) (complex(z$7,z$8))))
          (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1)))))
           (at (lift(&0)))
      else Cx(&0))) = VF z`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`w:complex^2^2->complex`; `G:real^8->complex`; `z:real^8`]
        DD_GL2C_FIELDS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\x:complex^2^2. Cx(&1 / &2) *
     ((if (\t:real^1. w(ring_matrix_mul complex_ring
          (x)
          (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop
            t))))))
        differentiable (at (lift(&0)))
      then vector_derivative (\t:real^1. w(ring_matrix_mul complex_ring
          (x)
          (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop
            t))))))
           (at (lift(&0)))
      else Cx(&0)) -
      ii * (if (\t:real^1. w(ring_matrix_mul complex_ring
          (x)
          (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
            (cexp(--(Cx(drop t) * ii))))))
        differentiable (at (lift(&0)))
      then vector_derivative (\t:real^1. w(ring_matrix_mul complex_ring
          (x)
          (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
            (cexp(--(Cx(drop t) * ii))))))
           (at (lift(&0)))
      else Cx(&0)))`; `VH:real^8->complex`; `y:real^8`] DD_GL2C_FIELDS) THEN
    MP_TAC(ISPECL [`\x:complex^2^2. Cx(&1 / &2) *
     ((if (\t:real^1. w(ring_matrix_mul complex_ring
          (x)
          (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1)))))
        differentiable (at (lift(&0)))
      then vector_derivative (\t:real^1. w(ring_matrix_mul complex_ring
          (x)
          (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1)))))
           (at (lift(&0)))
      else Cx(&0)) -
      ii * (if (\t:real^1. w(ring_matrix_mul complex_ring
          (x)
          (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1)))))
        differentiable (at (lift(&0)))
      then vector_derivative (\t:real^1. w(ring_matrix_mul complex_ring
          (x)
          (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1)))))
           (at (lift(&0)))
      else Cx(&0)))`; `VF:real^8->complex`; `y:real^8`] DD_GL2C_FIELDS) THEN
    MP_TAC(ISPECL [`w:complex^2^2->complex`; `G:real^8->complex`; `y:real^8`]
      DD_GL2C_FIELDS) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[local_casimir_hol] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING) in
  prove
   (`!(w:complex^2^2->complex) (G:real^8->complex) (VH:real^8->complex)
      (VF:real^8->complex).
     smooth_compact_gl2c w /\
     (!z:real^8. w(ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
         (complex(z$5,z$6)) (complex(z$7,z$8))) = G z) /\
     (!z:real^8. VH z = Cx(&1 / &2) *
     (frechet_derivative G (at z) (vector[z$1;z$2;--(z$3);--(z$4);z$5;z$6;
       --(z$7);--(z$8)]:real^8) -
      ii * frechet_derivative G (at z) (vector[--(z$2);z$1;z$4;--(z$3);--(z$6);
        z$5;z$8;--(z$7)]:real^8))) /\
     (!z:real^8. VF z = Cx(&1 / &2) *
     (frechet_derivative G (at z) (vector[z$3;z$4;&0;&0;z$7;z$8;&0;&0]:real^8) -
      ii * frechet_derivative G (at z) (vector[--(z$4);z$3;&0;&0;--(z$8);z$7;&0;
        &0]:real^8)))
     ==> smooth_on (:real^8) G /\ smooth_on (:real^8) VH /\
         smooth_on (:real^8) VF /\
         !y:real^8. local_casimir_hol w (ring_mat2 (complex(y$1,y$2))
           (complex(y$3,y$4))
         (complex(y$5,y$6)) (complex(y$7,y$8))) =
         --(Cx(&1 / &4) * (Cx(&1 / &2) *
     (frechet_derivative VH (at y) (vector[y$1;y$2;--(y$3);--(y$4);y$5;y$6;
       --(y$7);--(y$8)]:real^8) -
      ii * frechet_derivative VH (at y) (vector[--(y$2);y$1;y$4;--(y$3);--(y$6);
        y$5;y$8;--(y$7)]:real^8))) - Cx(&1 / &2) * VH y +
            Cx(&1 / &2) *
     (frechet_derivative VF (at y) (vector[&0;&0;y$1;y$2;&0;&0;y$5;y$6]:real^8)
       -
      ii * frechet_derivative VF (at y) (vector[&0;&0;--(y$2);y$1;&0;&0;--(y$6);
        y$5]:real^8)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `w:complex^2^2->complex` SMOOTH_COMPACT_GL2C_UNIV) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\z:real^8. (w:complex^2^2->complex)(ring_mat2
      (complex(z$1,z$2)) (complex(z$3,z$4))
         (complex(z$5,z$6)) (complex(z$7,z$8)))) = G`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; STRIP_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN
    SUBGOAL_THEN `smooth_on (:real^8) (VH:real^8->complex)` ASSUME_TAC THENL
     [SUBGOAL_THEN `VH = (\z:real^8. Cx(&1 / &2) *
          ((\z. frechet_derivative (G:real^8->complex) (at z) (vector[z$1;z$2;
            --(z$3);--(z$4);z$5;z$6;--(z$7);--(z$8)]:real^8)) z +
           --ii * (\z. frechet_derivative G (at z) (vector[--(z$2);z$1;z$4;
             --(z$3);--(z$6);z$5;z$8;--(z$7)]:real^8)) z))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
        CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_ON_COMPLEX_LMUL_UNIV THEN
      MATCH_MP_TAC SMOOTH_ON_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN MP_TAC(REWRITE_RULE[REAL_MUL_LID;
         REAL_MUL_LNEG; REAL_MUL_LZERO]
         (ISPECL [`G:real^8->complex`; `&1:real`; `&1:real`; `--(&1):real`;
           `--(&1):real`; `&1:real`; `&1:real`; `--(&1):real`; `--(&1):real`;
                  `1:num`; `2:num`; `3:num`; `4:num`; `5:num`; `6:num`; `7:num`;
                    `8:num`] SMOOTH_COMPACT_LINEAR_FIELD_8)) THEN
                      ASM_SIMP_TAC[];
        MATCH_MP_TAC SMOOTH_ON_COMPLEX_LMUL_UNIV THEN REWRITE_TAC[ETA_AX] THEN
        MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG; REAL_MUL_LZERO]
         (ISPECL [`G:real^8->complex`; `--(&1):real`; `&1:real`; `&1:real`;
           `--(&1):real`; `--(&1):real`; `&1:real`; `&1:real`; `--(&1):real`;
                  `2:num`; `1:num`; `4:num`; `3:num`; `6:num`; `5:num`; `8:num`;
                    `7:num`] SMOOTH_COMPACT_LINEAR_FIELD_8)) THEN
                      ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `smooth_on (:real^8) (VF:real^8->complex)` ASSUME_TAC THENL
     [SUBGOAL_THEN `VF = (\z:real^8. Cx(&1 / &2) *
          ((\z. frechet_derivative (G:real^8->complex) (at z) (vector[z$3;z$4;
            &0;&0;z$7;z$8;&0;&0]:real^8)) z +
           --ii * (\z. frechet_derivative G (at z) (vector[--(z$4);z$3;&0;&0;
             --(z$8);z$7;&0;&0]:real^8)) z))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
        CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_ON_COMPLEX_LMUL_UNIV THEN
      MATCH_MP_TAC SMOOTH_ON_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN MP_TAC(REWRITE_RULE[REAL_MUL_LID;
         REAL_MUL_LNEG; REAL_MUL_LZERO]
         (ISPECL [`G:real^8->complex`; `&1:real`; `&1:real`; `&0:real`;
           `&0:real`; `&1:real`; `&1:real`; `&0:real`; `&0:real`;
                  `3:num`; `4:num`; `1:num`; `1:num`; `7:num`; `8:num`; `1:num`;
                    `1:num`] SMOOTH_COMPACT_LINEAR_FIELD_8)) THEN
                      ASM_SIMP_TAC[];
        MATCH_MP_TAC SMOOTH_ON_COMPLEX_LMUL_UNIV THEN REWRITE_TAC[ETA_AX] THEN
        MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG; REAL_MUL_LZERO]
         (ISPECL [`G:real^8->complex`; `--(&1):real`; `&1:real`; `&0:real`;
           `&0:real`; `--(&1):real`; `&1:real`; `&0:real`; `&0:real`;
                  `4:num`; `3:num`; `1:num`; `1:num`; `8:num`; `7:num`; `1:num`;
                    `1:num`] SMOOTH_COMPACT_LINEAR_FIELD_8)) THEN
                      ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!f:real^8->complex. smooth_on (:real^8) f ==>
                    !y. f differentiable (at y)` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^8)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN GEN_TAC THEN
    MP_TAC(SPECL [`w:complex^2^2->complex`; `G:real^8->complex`;
                  `VH:real^8->complex`; `VF:real^8->complex`; `y:real^8`]
                 LOCAL_CASIMIR_HOL_RING_MAT2) THEN
    ASM_SIMP_TAC[]);;

let FRECHET_DERIVATIVE_LINEAR_INVARIANT_GEN =
  let FRECHET_DERIVATIVE_COMPOSE_LINEAR_AT_GEN = prove
   (`!(Q:real^N->complex) (L:real^N->real^N) (z:real^N) (w:real^N).
       linear L /\ Q differentiable (at (L z))
       ==> frechet_derivative (\x:real^N. Q(L x)) (at z) w =
           frechet_derivative Q (at (L z)) (L w)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `((\x:real^N. (Q:real^N->complex)(L x)) has_derivative
                   (frechet_derivative Q (at ((L:real^N->real^N) z)) o L)) (at
                     z)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(\x:real^N. (Q:real^N->complex)(L x)) = Q o
       (L:real^N->real^N)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC DIFF_CHAIN_AT THEN
      ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR; GSYM FRECHET_DERIVATIVE_WORKS];
      FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
      REWRITE_TAC[o_THM]]) in
  prove
   (`!(G:real^N->complex) (L:real^N->real^N).
       smooth_on (:real^N) G /\ linear L /\ (!z:real^N. G(L z) = G z)
       ==> (!(z:real^N) (v:real^N).
              frechet_derivative G (at z) v =
              frechet_derivative G (at (L z)) (L v)) /\
           (!(z:real^N) (v:real^N) (w:real^N).
              frechet_derivative (\x:real^N. frechet_derivative G (at x) v)
                (at z) w =
              frechet_derivative (\x:real^N. frechet_derivative G (at x) (L v))
                (at (L z)) (L w))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!l. ALL (\i. 1 <= i /\ i <= dimindex(:N)) l
                      ==> !z:real^N. higher_partial l (G:real^N->complex)
                                       differentiable (at z)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^N)` THEN
      ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; SMOOTH_ON_HIGHER_PARTIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `!z:real^N. (G:real^N->complex) differentiable (at z)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN
      REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!(a:real^N) (z:real^N).
                    (\u:real^N. frechet_derivative (G:real^N->complex) (at u) a)
                    differentiable (at z)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      SUBGOAL_THEN `!u:real^N. frechet_derivative (G:real^N->complex) (at u) a =
                               vsum(1..dimindex(:N)) (\j. a$j % higher_partial
                                 [j] G u)`
        (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN
        MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC DIFFERENTIABLE_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[ALL];
      ALL_TAC] THEN
    SUBGOAL_THEN `!(z:real^N) (v:real^N).
                    frechet_derivative (G:real^N->complex) (at z) v =
                    frechet_derivative G (at ((L:real^N->real^N) z)) (L v)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      SUBGOAL_THEN `G = (\x:real^N. (G:real^N->complex)((L:real^N->real^N) x))`
        (fun th -> GEN_REWRITE_TAC
                     (LAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV) [th])
                       THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FRECHET_DERIVATIVE_COMPOSE_LINEAR_AT_GEN THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `(\x:real^N. frechet_derivative (G:real^N->complex) (at x) v) =
      (\x. (\u:real^N. frechet_derivative G (at u) ((L:real^N->real^N) v))
           (L x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC FRECHET_DERIVATIVE_COMPOSE_LINEAR_AT_GEN THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM MATCH_ACCEPT_TAC]);;

let LOCAL_CASIMIR_HOL_SU2_BI_INVARIANT =
  let CR_MATRIX_MUL_ASSOC_2 = prove
   (`!(m1:complex^2^2) (m2:complex^2^2) (m3:complex^2^2).
       ring_matrix_mul complex_ring m1 (ring_matrix_mul complex_ring m2 m3) =
       ring_matrix_mul complex_ring (ring_matrix_mul complex_ring m1 m2) m3`,
    REPEAT GEN_TAC THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
    REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]) in
  let LOCAL_CASIMIR_HOL_LEFT_TRANSLATE = prove
   (`!(w:complex^2^2->complex) (A:complex^2^2) (g:complex^2^2).
       local_casimir_hol (\x. w(ring_matrix_mul complex_ring A x)) g =
       local_casimir_hol w (ring_matrix_mul complex_ring A g)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[local_casimir_hol] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[CR_MATRIX_MUL_ASSOC_2]) in
  let FRECHET_DERIVATIVE_LINEAR_FIELD_AT_GEN = prove
   (`!(G:real^N->complex) (L:real^N->real^N) (y:real^N) (w:real^N).
       smooth_on (:real^N) G /\ linear L
       ==> frechet_derivative
             (\z:real^N. frechet_derivative G (at z) (L z)) (at y) w =
           frechet_derivative
             (\z:real^N. frechet_derivative G (at z) (L y)) (at y) w +
           frechet_derivative G (at y) (L w)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!l. ALL (\i. 1 <= i /\ i <= dimindex(:N)) l
                      ==> !z:real^N. higher_partial l (G:real^N->complex)
                                       differentiable (at z)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^N)` THEN
      ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; SMOOTH_ON_HIGHER_PARTIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `!(z:real^N) (v:real^N).
                    frechet_derivative (G:real^N->complex) (at z) v =
                    vsum(1..dimindex(:N)) (\j. v$j % higher_partial [j] G z)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN
      REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `((\z:real^N. vsum(1..dimindex(:N)) (\j. ((L:real^N->real^N) z)$j %
                                   higher_partial [j] (G:real^N->complex) z))
       has_derivative
       (\h. vsum(1..dimindex(:N)) (\j. (L y)$j %
                            frechet_derivative (higher_partial [j] G) (at y) h +
                            (L h)$j % higher_partial [j] G y))) (at y)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`\z:real^N. ((L:real^N->real^N) z)$j`;
                     `\h:real^N. ((L:real^N->real^N) h)$j`;
                     `higher_partial [j] (G:real^N->complex)`;
                     `frechet_derivative (higher_partial [j]
                       (G:real^N->complex))
                        (at y)`; `y:real^N`] HAS_DERIVATIVE_MUL_AT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
        MP_TAC(ISPECL [`L:real^N->real^N`; `\x:real^N. lift(x$j)`]
          LINEAR_COMPOSE) THEN
        ASM_REWRITE_TAC[LINEAR_LIFT_COMPONENT; o_DEF];
        REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
        ASM_SIMP_TAC[ALL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((\z:real^N. vsum(1..dimindex(:N)) (\j. ((L:real^N->real^N) y)$j %
                                   higher_partial [j] (G:real^N->complex) z))
       has_derivative
       (\h. vsum(1..dimindex(:N)) (\j. (L y)$j %
                            frechet_derivative (higher_partial [j] G) (at y)
                              h)))
      (at y)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_DERIVATIVE_CMUL THEN
      REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS] THEN
      ASM_SIMP_TAC[ALL];
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT))
      THEN
    SIMP_TAC[VSUM_ADD; FINITE_NUMSEG]) in
  let FRECHET_DERIVATIVE_SECOND_VSUM_GEN = prove
   (`!(G:real^N->complex) (y:real^N) (v:real^N) (w:real^N).
       smooth_on (:real^N) G
       ==> frechet_derivative (\z:real^N. frechet_derivative G (at z) v)
             (at y) w =
           vsum(1..dimindex(:N)) (\i. vsum(1..dimindex(:N)) (\j. (v$i * w$j) %
                                           higher_partial [j;i] G y))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!l. ALL (\i. 1 <= i /\ i <= dimindex(:N)) l
                      ==> !z:real^N. higher_partial l (G:real^N->complex)
                                       differentiable (at z)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^N)` THEN
      ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; SMOOTH_ON_HIGHER_PARTIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `!(z:real^N) (u:real^N).
                    frechet_derivative (G:real^N->complex) (at z) u =
                    vsum(1..dimindex(:N)) (\j. u$j % higher_partial [j] G z)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN
      REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. 1 <= i /\ i <= dimindex(:N)
                      ==> !(z:real^N) (u:real^N).
                            frechet_derivative
                              (higher_partial [i] (G:real^N->complex)) (at z) u
                                =
                            vsum(1..dimindex(:N)) (\j. u$j % higher_partial [j;
                              i] G z)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `!j. higher_partial [j;i] (G:real^N->complex) =
                        higher_partial [j] (higher_partial [i] G)`
        (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN REWRITE_TAC[GSYM HIGHER_PARTIAL_APPEND; APPEND];
        ALL_TAC] THEN
      MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
      ASM_SIMP_TAC[ALL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `((\z:real^N. vsum(1..dimindex(:N)) (\i. (v:real^N)$i %
                                   higher_partial [i] (G:real^N->complex) z))
       has_derivative
       (\h. vsum(1..dimindex(:N)) (\i. v$i %
                            frechet_derivative (higher_partial [i] G) (at y)
                              h)))
      (at y)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_DERIVATIVE_CMUL THEN
      REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS] THEN
      ASM_SIMP_TAC[ALL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM VSUM_LMUL; FINITE_NUMSEG; VECTOR_MUL_ASSOC]) in
  let FRECHET_DERIVATIVE_HALF_WIRTINGER_AT = prove
   (`!(A:real^N->complex) (B:real^N->complex) (y:real^N) (v:real^N).
       A differentiable (at y) /\ B differentiable (at y)
       ==> frechet_derivative (\z. Cx(&1 / &2) * (A z - ii * B z)) (at y) v =
           Cx(&1 / &2) *
           (frechet_derivative A (at y) v - ii * frechet_derivative B (at y)
             v)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!(c:complex) (h:real^N->complex).
        h differentiable (at y)
        ==> ((\z. c * h z) has_derivative
             (\v. c * frechet_derivative h (at y) v)) (at y)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[FRECHET_DERIVATIVE_WORKS] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`h:real^N->complex`; `\z:complex. c * z`;
                     `frechet_derivative (h:real^N->complex) (at y)`;
                     `\z:complex. c * z`; `y:real^N`] DIFF_CHAIN_AT) THEN
      ASM_REWRITE_TAC[HAS_DERIVATIVE_COMPLEX_CMUL; o_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((\z:real^N. A z - ii * (B:real^N->complex) z) has_derivative
       (\v. frechet_derivative A (at y) v - ii * frechet_derivative B (at y) v))
      (at y)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_SUB THEN
      ASM_SIMP_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((\z:real^N. Cx(&1 / &2) * (A z - ii * (B:real^N->complex) z))
       has_derivative
       (\v. Cx(&1 / &2) *
            (frechet_derivative A (at y) v - ii * frechet_derivative B (at y)
              v)))
      (at y)`
    (fun th -> REWRITE_TAC[SYM(MATCH_MP FRECHET_DERIVATIVE_AT th)] THEN
                BETA_TAC THEN REFL_TAC) THEN
    MP_TAC(ISPECL [`\z:real^N. A z - ii * (B:real^N->complex) z`;
                   `\z:complex. Cx(&1 / &2) * z`;
                   `\v:real^N. frechet_derivative (A:real^N->complex) (at y) v -
                               ii * frechet_derivative B (at y) v`;
                   `\z:complex. Cx(&1 / &2) * z`; `y:real^N`] DIFF_CHAIN_AT)
                     THEN
    ASM_REWRITE_TAC[HAS_DERIVATIVE_COMPLEX_CMUL; o_DEF]) in
  let LOCAL_CASIMIR_HOL_SECOND = prove
   (`!(w:complex^2^2->complex) (G:real^8->complex) (y:real^8).
   smooth_compact_gl2c w /\
   (!z:real^8. w(ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                           (complex(z$5,z$6)) (complex(z$7,z$8))) = G z)
   ==> local_casimir_hol w
         (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                    (complex(y$5,y$6)) (complex(y$7,y$8))) =
       --(Cx(&1 / &16) *
          (frechet_derivative (\z:real^8. frechet_derivative G (at z)
             (vector[y$1;y$2;--(y$3);--(y$4);y$5;y$6;--(y$7);--(y$8)]:real^8))
             (at y)
             (vector[y$1;y$2;--(y$3);--(y$4);y$5;y$6;--(y$7);--(y$8)]:real^8) -
           ii * frechet_derivative (\z:real^8. frechet_derivative G (at z)
             (vector[--(y$2);y$1;y$4;--(y$3);--(y$6);y$5;y$8;--(y$7)]:real^8))
             (at y)
             (vector[y$1;y$2;--(y$3);--(y$4);y$5;y$6;--(y$7);--(y$8)]:real^8) -
           ii * frechet_derivative (\z:real^8. frechet_derivative G (at z)
             (vector[y$1;y$2;--(y$3);--(y$4);y$5;y$6;--(y$7);--(y$8)]:real^8))
             (at y)
             (vector[--(y$2);y$1;y$4;--(y$3);--(y$6);y$5;y$8;--(y$7)]:real^8) -
           frechet_derivative (\z:real^8. frechet_derivative G (at z)
             (vector[--(y$2);y$1;y$4;--(y$3);--(y$6);y$5;y$8;--(y$7)]:real^8))
             (at y)
             (vector[--(y$2);y$1;y$4;--(y$3);--(y$6);y$5;y$8;--(y$7)]:real^8)) +
          Cx(&1 / &4) *
          (frechet_derivative (\z:real^8. frechet_derivative G (at z)
             (vector[y$3;y$4;&0;&0;y$7;y$8;&0;&0]:real^8))
             (at y)
             (vector[&0;&0;y$1;y$2;&0;&0;y$5;y$6]:real^8) -
           ii * frechet_derivative (\z:real^8. frechet_derivative G (at z)
             (vector[--(y$4);y$3;&0;&0;--(y$8);y$7;&0;&0]:real^8))
             (at y)
             (vector[&0;&0;y$1;y$2;&0;&0;y$5;y$6]:real^8) -
           ii * frechet_derivative (\z:real^8. frechet_derivative G (at z)
             (vector[y$3;y$4;&0;&0;y$7;y$8;&0;&0]:real^8))
             (at y)
             (vector[&0;&0;--(y$2);y$1;&0;&0;--(y$6);y$5]:real^8) -
           frechet_derivative (\z:real^8. frechet_derivative G (at z)
             (vector[--(y$4);y$3;&0;&0;--(y$8);y$7;&0;&0]:real^8))
             (at y)
             (vector[&0;&0;--(y$2);y$1;&0;&0;--(y$6);y$5]:real^8)) +
          Cx(&3 / &8) *
          (frechet_derivative G (at y) y -
           ii * frechet_derivative G (at y)
                  (vector[--(y$2);y$1;--(y$4);y$3;--(y$6);y$5;--(y$8);
                    y$7]:real^8)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `w:complex^2^2->complex` SMOOTH_COMPACT_GL2C_UNIV) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\z:real^8. (w:complex^2^2->complex)
         (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                    (complex(z$5,z$6)) (complex(z$7,z$8)))) = G`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; STRIP_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN
    SUBGOAL_THEN
     `!(f:real^8->complex) (z:real^8).
        smooth_on (:real^8) f ==> f differentiable (at z)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^8)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ALL_TAC] THEN
    ABBREV_TAC
     `LH = \z:real^8. vector[z$1;z$2;--(z$3);--(z$4);z$5;z$6;--(z$7);--(z$8)]
                      :real^8` THEN
    ABBREV_TAC
     `LIH = \z:real^8. vector[--(z$2);z$1;z$4;--(z$3);--(z$6);z$5;z$8;--(z$7)]
                       :real^8` THEN
    ABBREV_TAC
     `LF = \z:real^8. vector[z$3;z$4;&0;&0;z$7;z$8;&0;&0]:real^8` THEN
    ABBREV_TAC
     `LIF = \z:real^8. vector[--(z$4);z$3;&0;&0;--(z$8);z$7;&0;&0]:real^8` THEN
    SUBGOAL_THEN
     `linear (LH:real^8->real^8) /\ linear (LIH:real^8->real^8) /\
      linear (LF:real^8->real^8) /\ linear (LIF:real^8->real^8)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["LH"; "LIH"; "LF"; "LIF"] THEN
      REWRITE_TAC[linear; CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
                  VECTOR_8_LOCAL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT]
                    THEN
      REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:real^8.
        (\z. frechet_derivative (G:real^8->complex) (at z) (LH z))
          differentiable (at z) /\
        (\z. frechet_derivative G (at z) (LIH z)) differentiable (at z) /\
        (\z. frechet_derivative G (at z) (LF z)) differentiable (at z) /\
        (\z. frechet_derivative G (at z) (LIF z)) differentiable (at z)`
    ASSUME_TAC THENL
     [GEN_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXPAND_TAC ["LH"; "LIH"; "LF"; "LIF"] THENL
       [MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG; REAL_MUL_LZERO]
         (ISPECL [`G:real^8->complex`; `&1:real`; `&1:real`; `--(&1):real`;
                  `--(&1):real`; `&1:real`; `&1:real`; `--(&1):real`;
                  `--(&1):real`; `1:num`; `2:num`; `3:num`; `4:num`; `5:num`;
                  `6:num`; `7:num`; `8:num`] SMOOTH_COMPACT_LINEAR_FIELD_8));
        MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG; REAL_MUL_LZERO]
         (ISPECL [`G:real^8->complex`; `--(&1):real`; `&1:real`; `&1:real`;
                  `--(&1):real`; `--(&1):real`; `&1:real`; `&1:real`;
                  `--(&1):real`; `2:num`; `1:num`; `4:num`; `3:num`; `6:num`;
                  `5:num`; `8:num`; `7:num`] SMOOTH_COMPACT_LINEAR_FIELD_8));
        MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG; REAL_MUL_LZERO]
         (ISPECL [`G:real^8->complex`; `&1:real`; `&1:real`; `&0:real`;
                  `&0:real`; `&1:real`; `&1:real`; `&0:real`; `&0:real`;
                  `3:num`; `4:num`; `1:num`; `1:num`; `7:num`; `8:num`;
                  `1:num`; `1:num`] SMOOTH_COMPACT_LINEAR_FIELD_8));
        MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG; REAL_MUL_LZERO]
         (ISPECL [`G:real^8->complex`; `--(&1):real`; `&1:real`; `&0:real`;
                  `&0:real`; `--(&1):real`; `&1:real`; `&0:real`; `&0:real`;
                  `4:num`; `3:num`; `1:num`; `1:num`; `8:num`; `7:num`;
                  `1:num`; `1:num`] SMOOTH_COMPACT_LINEAR_FIELD_8))] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`w:complex^2^2->complex`; `G:real^8->complex`;
      `\z:real^8. Cx(&1 / &2) *
                  (frechet_derivative (G:real^8->complex) (at z) (LH z) -
                   ii * frechet_derivative G (at z) (LIH z))`;
      `\z:real^8. Cx(&1 / &2) *
                  (frechet_derivative (G:real^8->complex) (at z) (LF z) -
                   ii * frechet_derivative G (at z) (LIF z))`]
     LOCAL_CASIMIR_HOL_SMOOTH_COORDS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["LH"; "LIH"; "LF"; "LIF"]
       THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:real^8` o last o CONJUNCTS) THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FRECHET_DERIVATIVE_HALF_WIRTINGER_AT] THEN
    ASM_SIMP_TAC[FRECHET_DERIVATIVE_LINEAR_FIELD_AT_GEN] THEN
    MAP_EVERY EXPAND_TAC ["LH"; "LIH"; "LF"; "LIF"] THEN
    REWRITE_TAC[VECTOR_8_LOCAL; REAL_NEG_NEG; REAL_NEG_0] THEN
    SUBGOAL_THEN
     `!v:real^8. frechet_derivative (G:real^8->complex) (at y) v =
        v$1 % higher_partial [1] G y + v$2 % higher_partial [2] G y +
        v$3 % higher_partial [3] G y + v$4 % higher_partial [4] G y +
        v$5 % higher_partial [5] G y + v$6 % higher_partial [6] G y +
        v$7 % higher_partial [7] G y + v$8 % higher_partial [8] G y`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `(G:real^8->complex) differentiable (at y)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ASM_SIMP_TAC[FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL]]
      THEN
      REWRITE_TAC[DIMINDEX_8_LOCAL; NUMSEG_CONV `1..8`] THEN
      SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
      REWRITE_TAC[VECTOR_ADD_RID] THEN VECTOR_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX_CMUL; CX_NEG] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING) in
  let VSUM_8_LOCAL = prove
   (`!f:num->real^N. vsum(1..8) f = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f
     8`,
    GEN_TAC THEN REWRITE_TAC[NUMSEG_CONV `1..8`] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
    REWRITE_TAC[VECTOR_ADD_RID]) in
  let WIRTINGER_SECOND_EXPAND_8 = prove
   (`!(G:real^8->complex) (y:real^8) (h:real^8) (k:real^8).
       smooth_on (:real^8) G
       ==> frechet_derivative (\z:real^8. frechet_derivative G (at z) k)
             (at y) h -
           ii * frechet_derivative (\z:real^8. frechet_derivative G (at z)
                  (vector[--(k$2);k$1;--(k$4);k$3;--(k$6);k$5;--(k$8);k$7]))
                  (at y) h -
           ii * frechet_derivative (\z:real^8. frechet_derivative G (at z) k)
                  (at y)
                  (vector[--(h$2);h$1;--(h$4);h$3;--(h$6);h$5;--(h$8);h$7]) -
           frechet_derivative (\z:real^8. frechet_derivative G (at z)
             (vector[--(k$2);k$1;--(k$4);k$3;--(k$6);k$5;--(k$8);k$7]))
             (at y)
             (vector[--(h$2);h$1;--(h$4);h$3;--(h$6);h$5;--(h$8);h$7]) =
           vsum(1..4) (\a. vsum(1..4) (\b.
             (complex(h$(2 * a - 1),h$(2 * a)) *
              complex(k$(2 * b - 1),k$(2 * b))) *
             (higher_partial [2 * a - 1; 2 * b - 1] G y -
              ii * higher_partial [2 * a - 1; 2 * b] G y -
              ii * higher_partial [2 * a; 2 * b - 1] G y -
              higher_partial [2 * a; 2 * b] G y)))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[FRECHET_DERIVATIVE_SECOND_VSUM_GEN] THEN
    REWRITE_TAC[DIMINDEX_8_LOCAL; VSUM_4; VSUM_8_LOCAL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[VECTOR_8_LOCAL] THEN
    REWRITE_TAC[COMPLEX_CMUL; COMPLEX_TRAD; CX_NEG; CX_MUL] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING) in
  let LOCAL_CASIMIR_HOL_SECOND_ROT = prove
   (`!(w:complex^2^2->complex) (G:real^8->complex) (y:real^8) (h:real^8)
     (e:real^8) (f:real^8).
     smooth_compact_gl2c w /\
     (!z:real^8. w(ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                             (complex(z$5,z$6)) (complex(z$7,z$8))) = G z) /\
     h = vector[y$1;y$2;--(y$3);--(y$4);y$5;y$6;--(y$7);--(y$8)] /\
     e = vector[&0;&0;y$1;y$2;&0;&0;y$5;y$6] /\
     f = vector[y$3;y$4;&0;&0;y$7;y$8;&0;&0]
     ==> local_casimir_hol w
           (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                      (complex(y$5,y$6)) (complex(y$7,y$8))) =
         --(Cx(&1 / &16) *
            (frechet_derivative (\z:real^8. frechet_derivative G (at z)
               (h))
               (at y) (h) -
             ii * frechet_derivative (\z:real^8. frechet_derivative G (at z)
                     (vector[--(h$2);h$1;--(h$4);h$3;--(h$6);h$5;--(h$8);h$7]))
                     (at y) (h) -
             ii * frechet_derivative (\z:real^8. frechet_derivative G (at z)
                     (h))
                     (at y) (vector[--(h$2);h$1;--(h$4);h$3;--(h$6);h$5;--(h$8);
                       h$7]) -
             frechet_derivative (\z:real^8. frechet_derivative G (at z)
                (vector[--(h$2);h$1;--(h$4);h$3;--(h$6);h$5;--(h$8);h$7]))
                (at y) (vector[--(h$2);h$1;--(h$4);h$3;--(h$6);h$5;--(h$8);
                  h$7])) +
            Cx(&1 / &4) *
            (frechet_derivative (\z:real^8. frechet_derivative G (at z)
               (f))
               (at y) (e) -
             ii * frechet_derivative (\z:real^8. frechet_derivative G (at z)
                     (vector[--(f$2);f$1;--(f$4);f$3;--(f$6);f$5;--(f$8);f$7]))
                     (at y) (e) -
             ii * frechet_derivative (\z:real^8. frechet_derivative G (at z)
                     (f))
                     (at y) (vector[--(e$2);e$1;--(e$4);e$3;--(e$6);e$5;--(e$8);
                       e$7]) -
             frechet_derivative (\z:real^8. frechet_derivative G (at z)
                (vector[--(f$2);f$1;--(f$4);f$3;--(f$6);f$5;--(f$8);f$7]))
                (at y) (vector[--(e$2);e$1;--(e$4);e$3;--(e$6);e$5;--(e$8);
                  e$7])) +
            Cx(&3 / &8) *
            (frechet_derivative G (at y) y -
             ii * frechet_derivative G (at y) (vector[--(y$2);y$1;--(y$4);y$3;
               --(y$6);y$5;--(y$8);y$7])))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[VECTOR_8_LOCAL; REAL_NEG_NEG; REAL_NEG_0] THEN
    MP_TAC(SPECL [`w:complex^2^2->complex`; `G:real^8->complex`; `y:real^8`]
      LOCAL_CASIMIR_HOL_SECOND) THEN
    ASM_REWRITE_TAC[]) in
  let LOCAL_CASIMIR_HOL_RIGHT_INVARIANT = prove
   (`!(w:complex^2^2->complex) (u:complex^2^2).
       smooth_compact_gl2c w /\
       (!x:complex^2^2. w(ring_matrix_mul complex_ring x u) = w x)
       ==> !g:complex^2^2.
             local_casimir_hol w (ring_matrix_mul complex_ring g u) =
             local_casimir_hol w g`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
    SUBGOAL_THEN `?u1 u2 u3 u4:complex. u = ring_mat2 u1 u2 u3 u4`
      (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC) THENL
     [MAP_EVERY EXISTS_TAC [`(u:complex^2^2)$1$1`; `(u:complex^2^2)$1$2`;
                            `(u:complex^2^2)$2$1`; `(u:complex^2^2)$2$2`] THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RING_MAT2_COMPONENT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?y:real^8. g = ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                               (complex(y$5,y$6)) (complex(y$7,y$8))`
      (CHOOSE_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `vector[Re((g:complex^2^2)$1$1); Im(g$1$1); Re(g$1$2);
                         Im(g$1$2); Re(g$2$1); Im(g$2$1); Re(g$2$2);
                         Im(g$2$2)]:real^8` THEN
      REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX] THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RING_MAT2_COMPONENT];
      ALL_TAC] THEN
    ABBREV_TAC
     `G = \z:real^8. (w:complex^2^2->complex)
            (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                       (complex(z$5,z$6)) (complex(z$7,z$8)))` THEN
    SUBGOAL_THEN
     `!z:real^8. (w:complex^2^2->complex)
         (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                    (complex(z$5,z$6)) (complex(z$7,z$8))) = G z`
    ASSUME_TAC THENL [EXPAND_TAC "G" THEN REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `w:complex^2^2->complex` SMOOTH_COMPACT_GL2C_UNIV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC
     `L = \z:real^8. vector[Re(complex(z$1,z$2) * u1 + complex(z$3,z$4) * u3);
                     Im(complex(z$1,z$2) * u1 + complex(z$3,z$4) * u3);
                     Re(complex(z$1,z$2) * u2 + complex(z$3,z$4) * u4);
                     Im(complex(z$1,z$2) * u2 + complex(z$3,z$4) * u4);
                     Re(complex(z$5,z$6) * u1 + complex(z$7,z$8) * u3);
                     Im(complex(z$5,z$6) * u1 + complex(z$7,z$8) * u3);
                     Re(complex(z$5,z$6) * u2 + complex(z$7,z$8) * u4);
                     Im(complex(z$5,z$6) * u2 + complex(z$7,z$8) * u4)]:real^8`
                       THEN
    SUBGOAL_THEN
     `!z:real^8.
        ring_mat2 (complex(((L:real^8->real^8) z)$1,(L z)$2))
                  (complex((L z)$3,(L z)$4))
                  (complex((L z)$5,(L z)$6)) (complex((L z)$7,(L z)$8)) =
        ring_matrix_mul complex_ring
          (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                     (complex(z$5,z$6)) (complex(z$7,z$8)))
          (ring_mat2 u1 u2 u3 u4)`
    (LABEL_TAC "mult") THENL
     [GEN_TAC THEN EXPAND_TAC "L" THEN REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX] THEN
      SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `linear (L:real^8->real^8)` ASSUME_TAC THENL
     [EXPAND_TAC "L" THEN
      REWRITE_TAC[linear; CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
                  VECTOR_8_LOCAL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT]
                    THEN
      REWRITE_TAC[RE_ADD; IM_ADD; complex_mul; RE; IM] THEN
      REPEAT STRIP_TAC THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:real^8. (L:real^8->real^8)
        (vector[--(v$2);v$1;--(v$4);v$3;--(v$6);v$5;--(v$8);v$7]) =
        vector[--((L v)$2);(L v)$1;--((L v)$4);(L v)$3;--((L v)$6);(L v)$5;--((L
          v)$8);(L v)$7]`
    (LABEL_TAC "rot") THENL
     [GEN_TAC THEN EXPAND_TAC "L" THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL]
        THEN
      REWRITE_TAC[RE_ADD; IM_ADD; complex_mul; RE; IM] THEN
      REPEAT STRIP_TAC THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `!z:real^8. (G:real^8->complex)((L:real^8->real^8) z) = G z`
    ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "G" THEN REWRITE_TAC[] THEN
      USE_THEN "mult" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`w:complex^2^2->complex`; `G:real^8->complex`; `(L:real^8->real^8) y`;
      `vector[((L:real^8->real^8) y)$1;(L y)$2;--((L y)$3);--((L y)$4);(L y)$5;
        (L y)$6;
              --((L y)$7);--((L y)$8)]:real^8`;
      `vector[&0;&0;((L:real^8->real^8) y)$1;(L y)$2;&0;&0;(L y)$5;(L
        y)$6]:real^8`;
      `vector[((L:real^8->real^8) y)$3;(L y)$4;&0;&0;(L y)$7;(L y)$8;&0;
        &0]:real^8`]
     LOCAL_CASIMIR_HOL_SECOND_ROT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`w:complex^2^2->complex`; `G:real^8->complex`; `y:real^8`;
      `vector[(y:real^8)$1;y$2;--(y$3);--(y$4);y$5;y$6;--(y$7);--(y$8)]:real^8`;
      `vector[&0;&0;(y:real^8)$1;y$2;&0;&0;y$5;y$6]:real^8`;
      `vector[(y:real^8)$3;y$4;&0;&0;y$7;y$8;&0;&0]:real^8`]
     LOCAL_CASIMIR_HOL_SECOND_ROT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`G:real^8->complex`; `L:real^8->real^8`]
      FRECHET_DERIVATIVE_LINEAR_INVARIANT_GEN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `y:real^8`)
                               (MP_TAC o SPEC `y:real^8`)) THEN
    DISCH_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "rot" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[WIRTINGER_SECOND_EXPAND_8] THEN
    REWRITE_TAC[VSUM_4] THEN CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `!a b. complex(--a,--b) = --complex(a,b) /\
                        complex(&0,&0) = Cx(&0)`
      (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_NEG; IM_NEG; RE_CX; IM_CX]; ALL_TAC]
       THEN
    EXPAND_TAC "L" THEN REWRITE_TAC[VECTOR_8_LOCAL; REAL_NEG_NEG; REAL_NEG_0]
      THEN
    SUBGOAL_THEN `!a b. complex(--a,--b) = --complex(a,b)`
      (fun th -> REWRITE_TAC[th; COMPLEX]) THENL
     [REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_NEG; IM_NEG]; ALL_TAC] THEN
    SUBGOAL_THEN `complex(&0,&0) = Cx(&0)` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_CX; IM_CX]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:real^8. higher_partial [2;1] (G:real^8->complex) x = higher_partial [1;
       2] G x /\
      higher_partial [3;1] (G:real^8->complex) x = higher_partial [1;3] G x /\
      higher_partial [3;2] (G:real^8->complex) x = higher_partial [2;3] G x /\
      higher_partial [4;1] (G:real^8->complex) x = higher_partial [1;4] G x /\
      higher_partial [4;2] (G:real^8->complex) x = higher_partial [2;4] G x /\
      higher_partial [4;3] (G:real^8->complex) x = higher_partial [3;4] G x /\
      higher_partial [5;1] (G:real^8->complex) x = higher_partial [1;5] G x /\
      higher_partial [5;2] (G:real^8->complex) x = higher_partial [2;5] G x /\
      higher_partial [5;3] (G:real^8->complex) x = higher_partial [3;5] G x /\
      higher_partial [5;4] (G:real^8->complex) x = higher_partial [4;5] G x /\
      higher_partial [6;1] (G:real^8->complex) x = higher_partial [1;6] G x /\
      higher_partial [6;2] (G:real^8->complex) x = higher_partial [2;6] G x /\
      higher_partial [6;3] (G:real^8->complex) x = higher_partial [3;6] G x /\
      higher_partial [6;4] (G:real^8->complex) x = higher_partial [4;6] G x /\
      higher_partial [6;5] (G:real^8->complex) x = higher_partial [5;6] G x /\
      higher_partial [7;1] (G:real^8->complex) x = higher_partial [1;7] G x /\
      higher_partial [7;2] (G:real^8->complex) x = higher_partial [2;7] G x /\
      higher_partial [7;3] (G:real^8->complex) x = higher_partial [3;7] G x /\
      higher_partial [7;4] (G:real^8->complex) x = higher_partial [4;7] G x /\
      higher_partial [7;5] (G:real^8->complex) x = higher_partial [5;7] G x /\
      higher_partial [7;6] (G:real^8->complex) x = higher_partial [6;7] G x /\
      higher_partial [8;1] (G:real^8->complex) x = higher_partial [1;8] G x /\
      higher_partial [8;2] (G:real^8->complex) x = higher_partial [2;8] G x /\
      higher_partial [8;3] (G:real^8->complex) x = higher_partial [3;8] G x /\
      higher_partial [8;4] (G:real^8->complex) x = higher_partial [4;8] G x /\
      higher_partial [8;5] (G:real^8->complex) x = higher_partial [5;8] G x /\
      higher_partial [8;6] (G:real^8->complex) x = higher_partial [6;8] G x /\
      higher_partial [8;7] (G:real^8->complex) x = higher_partial [7;8] G x`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC HIGHER_PARTIAL_SWAP THEN
      EXISTS_TAC `(:real^8)` THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV; DIMINDEX_8_LOCAL] THEN ARITH_TAC;
      ALL_TAC] THEN
    CONV_TAC(BINOP_CONV COMPLEX_POLY_CONV) THEN REFL_TAC) in
  prove
   (`!w:complex^2^2->complex.
       smooth_compact_gl2c w /\ su2_bi_invariant w
       ==> su2_bi_invariant (local_casimir_hol w)`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:complex^2^2.
        ring_matrix_mul complex_ring
          (ring_mat2 (Cx(&1)) (Cx(&0)) (--(cnj(Cx(&0)))) (cnj(Cx(&1)))) x = x /\
        ring_matrix_mul complex_ring x
          (ring_mat2 (Cx(&1)) (Cx(&0)) (--(cnj(Cx(&0)))) (cnj(Cx(&1)))) = x`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `?x1 x2 x3 x4:complex. x = ring_mat2 x1 x2 x3 x4`
        (REPEAT_TCL CHOOSE_THEN SUBST1_TAC) THENL
       [MAP_EVERY EXISTS_TAC [`(x:complex^2^2)$1$1`; `(x:complex^2^2)$1$2`;
                              `(x:complex^2^2)$2$1`; `(x:complex^2^2)$2$2`] THEN
        SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RING_MAT2_COMPONENT];
        ALL_TAC] THEN
      SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV; CNJ_CX;
               COMPLEX_NEG_0; COMPLEX_MUL_LID; COMPLEX_MUL_RID;
                 COMPLEX_MUL_LZERO;
               COMPLEX_MUL_RZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `norm(Cx(&1)) pow 2 + norm(Cx(&0)) pow 2 = &1` ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[su2_bi_invariant] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`w:complex^2^2->complex`;
                   `ring_mat2 (c:complex) d (--(cnj d)) (cnj c)`]
      LOCAL_CASIMIR_HOL_RIGHT_INVARIANT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:complex^2^2` THEN
      MP_TAC(SPECL [`Cx(&1)`; `Cx(&0)`; `c:complex`; `d:complex`;
        `x:complex^2^2`]
        (REWRITE_RULE[su2_bi_invariant]
          (ASSUME `su2_bi_invariant (w:complex^2^2->complex)`))) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    REWRITE_TAC[GSYM LOCAL_CASIMIR_HOL_LEFT_TRANSLATE] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:complex^2^2` THEN
    MP_TAC(SPECL [`a:complex`; `b:complex`; `Cx(&1)`; `Cx(&0)`; `x:complex^2^2`]
      (REWRITE_RULE[su2_bi_invariant]
        (ASSUME `su2_bi_invariant (w:complex^2^2->complex)`))) THEN
    ASM_REWRITE_TAC[]);;

let SMOOTH_COMPACT_HALF_WIRTINGER = prove
 (`!(K:real^8->complex) (X1:real^8->real^8) (X2:real^8->real^8).
     smooth_on (:real^8) K /\ compact(closure{z | ~(K z = Cx(&0))}) /\
     linear X1 /\ linear X2
     ==> smooth_on (:real^8)
           (\z. Cx(&1 / &2) *
                (frechet_derivative K (at z) (X1 z) -
                 ii * frechet_derivative K (at z) (X2 z))) /\
         compact(closure{z | ~(Cx(&1 / &2) *
                               (frechet_derivative K (at z) (X1 z) -
                                ii * frechet_derivative K (at z) (X2 z)) =
                               Cx(&0))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:real^8->complex`; `X1:real^8->real^8`]
    SMOOTH_COMPACT_LINEAR_FIELD_GEN) THEN
  MP_TAC(ISPECL [`K:real^8->complex`; `X2:real^8->real^8`]
    SMOOTH_COMPACT_LINEAR_FIELD_GEN) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_COMPLEX_LMUL_UNIV THEN
    SUBGOAL_THEN
     `!z. frechet_derivative (K:real^8->complex) (at z)
            ((X1:real^8->real^8) z) -
          ii * frechet_derivative K (at z) ((X2:real^8->real^8) z) =
          frechet_derivative K (at z) (X1 z) +
          --ii * frechet_derivative K (at z) (X2 z)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_ON_ADD THEN
    ASM_SIMP_TAC[OPEN_UNIV; SMOOTH_ON_COMPLEX_LMUL_UNIV];
    REWRITE_TAC[COMPACT_CLOSURE] THEN MATCH_MP_TAC BOUNDED_SUBSET THEN
    EXISTS_TAC
     `{z | ~(frechet_derivative (K:real^8->complex) (at z)
               ((X1:real^8->real^8) z) = Cx(&0))} UNION
      {z | ~(frechet_derivative K (at z) ((X2:real^8->real^8) z) =
             Cx(&0))}` THEN
    ASM_SIMP_TAC[BOUNDED_UNION; GSYM COMPACT_CLOSURE] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM; GSYM DE_MORGAN_THM] THEN
    GEN_TAC THEN MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL]]);;

let LOCAL_CASIMIR_HOL_SMOOTH_COORDS_FIELDS = prove
 (`!(w:complex^2^2->complex) (G:real^8->complex) (VH:real^8->complex)
    (VF:real^8->complex) (X1:real^8->real^8) (X2:real^8->real^8)
    (X3:real^8->real^8) (X4:real^8->real^8) (X5:real^8->real^8)
    (X6:real^8->real^8).
     smooth_compact_gl2c w /\
     (!z. w(ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                      (complex(z$5,z$6)) (complex(z$7,z$8))) = G z) /\
     (!z. X1 z = vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
                        --(z$8)]) /\
     (!z. X2 z = vector[--(z$2); z$1; z$4; --(z$3); --(z$6); z$5; z$8;
                        --(z$7)]) /\
     (!z. X3 z = vector[z$3; z$4; &0; &0; z$7; z$8; &0; &0]) /\
     (!z. X4 z = vector[--(z$4); z$3; &0; &0; --(z$8); z$7; &0; &0]) /\
     (!z. X5 z = vector[&0; &0; z$1; z$2; &0; &0; z$5; z$6]) /\
     (!z. X6 z = vector[&0; &0; --(z$2); z$1; &0; &0; --(z$6); z$5]) /\
     (!z. VH z = Cx(&1 / &2) *
                 (frechet_derivative G (at z) (X1 z) -
                  ii * frechet_derivative G (at z) (X2 z))) /\
     (!z. VF z = Cx(&1 / &2) *
                 (frechet_derivative G (at z) (X3 z) -
                  ii * frechet_derivative G (at z) (X4 z)))
     ==> smooth_on (:real^8) G /\ smooth_on (:real^8) VH /\
         smooth_on (:real^8) VF /\
         !y. local_casimir_hol w
               (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                          (complex(y$5,y$6)) (complex(y$7,y$8))) =
             --(Cx(&1 / &4) * Cx(&1 / &2) *
                (frechet_derivative VH (at y) (X1 y) -
                 ii * frechet_derivative VH (at y) (X2 y)) -
                Cx(&1 / &2) * VH y +
                Cx(&1 / &2) *
                (frechet_derivative VF (at y) (X5 y) -
                 ii * frechet_derivative VF (at y) (X6 y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`w:complex^2^2->complex`; `G:real^8->complex`;
                 `VH:real^8->complex`; `VF:real^8->complex`]
    LOCAL_CASIMIR_HOL_SMOOTH_COORDS) THEN
  ASM_REWRITE_TAC[]);;

let SMOOTH_COMPACT_SLICE_INTEGRABLE = prove
 (`!(K:real^N->real^E) (y0:real^N) (J:real^M->real^N).
     smooth_on (:real^N) K /\ compact(closure{y | ~(K y = vec 0)}) /\
     linear J /\ (!v. norm(J v) = norm v)
     ==> (\v. K(y0 + J v)) integrable_on (:real^M)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `B = R + norm(y0:real^N)` THEN
  MATCH_MP_TAC INTEGRABLE_ON_SUPERSET THEN
  EXISTS_TAC `interval[--(B % vec 1:real^M),B % vec 1]` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN CONJ_TAC THENL
   [X_GEN_TAC `v:real^M` THEN
    REWRITE_TAC[IN_INTERVAL; NOT_FORALL_THM; NOT_IMP; VECTOR_NEG_COMPONENT;
                VECTOR_MUL_COMPONENT; VEC_COMPONENT; REAL_MUL_RID] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `B < norm(v:real^M)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`v:real^M`; `i:num`] COMPONENT_LE_NORM) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y0 + (J:real^M->real^N) v` o
      check (is_forall o concl)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      UNDISCH_TAC `!v:real^M. norm((J:real^M->real^N) v) = norm v` THEN
      DISCH_THEN(MP_TAC o SPEC `v:real^M`) THEN
      UNDISCH_TAC `B < norm(v:real^M)` THEN
      UNDISCH_TAC `R + norm(y0:real^N) = B` THEN
      NORM_ARITH_TAC];
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^M)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN
    SUBGOAL_THEN
     `(\v. (K:real^N->real^E)(y0 + J v)) = K o (\v. y0 + (J:real^M->real^N)
       v)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_ADD THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST; ETA_AX] THEN
      ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^N)` THEN
      REWRITE_TAC[SUBSET_UNIV] THEN
      MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
      MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^N)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]]]);;

let SLICE_J8_PROPS = prove
 (`!(s1:real) (s2:real).
     linear (\v:real^2. vector[&0;&0;v$1;v$2;&0;&0;&0;&0]:real^8) /\
     (!v:real^2. norm(vector[&0;&0;v$1;v$2;&0;&0;&0;&0]:real^8) = norm v) /\
     (!(s:real^1) (v:real^2).
        norm(drop s % basis 1 + vector[&0;&0;v$1;v$2;&0;&0;&0;&0]:real^8) =
        norm(pastecart s v)) /\
     (!(s:real^1) (v:real^2).
        norm(drop s % basis 7 + vector[&0;&0;v$1;v$2;&0;&0;&0;&0]:real^8) =
        norm(pastecart s v)) /\
     (!v:real^2. (vector[s1;&0;&0;&0;&0;&0;s2;&0] +
                  vector[&0;&0;v$1;v$2;&0;&0;&0;&0]:real^8)$3 = v$1) /\
     (!v:real^2. (vector[s1;&0;&0;&0;&0;&0;s2;&0] +
                  vector[&0;&0;v$1;v$2;&0;&0;&0;&0]:real^8)$4 = v$2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[linear; CART_EQ; DIMINDEX_8_LOCAL; DIMINDEX_2; FORALL_8_LOCAL;
              FORALL_2; VECTOR_8_LOCAL; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT; NORM_EQ; DOT_PASTECART; DOT_1; drop] THEN
  REWRITE_TAC[dot; DIMINDEX_8_LOCAL; DIMINDEX_2] THEN
  REWRITE_TAC[NUMSEG_CONV `1..8`; NUMSEG_CONV `1..2`] THEN
  SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
  SIMP_TAC[VECTOR_8_LOCAL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
           BASIS_COMPONENT; DIMINDEX_8_LOCAL; ARITH] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* K5(iv): the twisted split transform of the holomorphic local Casimir. *)
(* ------------------------------------------------------------------------- *)

let RT2_K5_IV_TWISTED_CASIMIR =
  let TORUS_EULER_SQ_LOCAL_POS =
    prove
     (`!(g:real->real->complex) (h:real->real->complex) (a1:real) (a2:real).
         (!b1 b2. &0 < b1 /\ &0 < b2 ==> g b1 b2 = h b1 b2) /\
         &0 < a1 /\ &0 < a2
         ==> torus_euler_sq g a1 a2 = torus_euler_sq h a1 a2`,
      REPEAT STRIP_TAC THEN
      ABBREV_TAC `DD = \(q:real->real->complex) (b1:real) (b2:real).
         Cx b1 * vector_derivative (\t:real^1. q (drop t) b2) (at (lift b1)) -
         Cx b2 * vector_derivative (\t:real^1. q b1 (drop t)) (at (lift b2))`
           THEN
      SUBGOAL_THEN `!q:real->real->complex. torus_euler_sq q a1 a2 =
        (DD:(real->real->complex)->real->real->complex) (DD q) a1 a2`
        (fun th -> REWRITE_TAC[th]) THENL
       [EXPAND_TAC "DD" THEN REWRITE_TAC[torus_euler_sq; LET_DEF; LET_END_DEF];
         ALL_TAC] THEN
      SUBGOAL_THEN `!(g:real->real->complex) (h:real->real->complex).
          (!b1 b2. &0 < b1 /\ &0 < b2 ==> g b1 b2 = h b1 b2)
          ==> (!b1 b2. &0 < b1 /\ &0 < b2 ==>
            (DD:(real->real->complex)->real->real->complex) g b1 b2 = DD h b1
              b2)`
        (fun th -> FIRST_ASSUM(fun gh -> MP_TAC(SPECL [`a1:real`; `a2:real`]
           (MATCH_MP th (MATCH_MP th gh)))) THEN ASM_REWRITE_TAC[ETA_AX]) THEN
      REPEAT STRIP_TAC THEN EXPAND_TAC "DD" THEN REWRITE_TAC[] THEN
      BINOP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC VECTOR_DERIVATIVE_LOCAL_EQ
        THENL
       [EXISTS_TAC `b1:real`; EXISTS_TAC `b2:real`] THEN
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:real^1` THEN REWRITE_TAC[DIST_REAL; GSYM drop; LIFT_DROP]
        THEN
        DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      POP_ASSUM MP_TAC THEN REAL_ARITH_TAC) in
  let BUMP_PRODUCT_DERIVATIVE_ZERO_DIR = prove
   (`!(g:real^M->complex) (K:real^N->real^E) w y v.
       smooth_on (:real^M) g /\ smooth_on (:real^N) K /\ g w = Cx(&1)
       ==> frechet_derivative
             (\z:real^(M,N)finite_sum.
                drop(lift(Re(g(fstcart z)))) % K(sndcart z))
             (at (pastecart w y)) (pastecart (vec 0) v) =
           frechet_derivative K (at y) v`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(g:real^M->complex) differentiable (at w) /\
      (K:real^N->real^E) differentiable (at y)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SMOOTH_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\z:real^(M,N)finite_sum. Re((g:real^M->complex)(fstcart z))`;
      `\h:real^(M,N)finite_sum.
         Re(frechet_derivative (g:real^M->complex) (at w) (fstcart h))`;
      `\z:real^(M,N)finite_sum. (K:real^N->real^E)(sndcart z)`;
      `\h:real^(M,N)finite_sum.
         frechet_derivative (K:real^N->real^E) (at y) (sndcart h)`;
      `pastecart (w:real^M) (y:real^N)`] HAS_DERIVATIVE_MUL_AT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN
         `(lift o (\z:real^(M,N)finite_sum. Re((g:real^M->complex)(fstcart z))))
          = (\c:complex. lift(c$1)) o g o fstcart /\
          (lift o (\h:real^(M,N)finite_sum.
                     Re(frechet_derivative g (at w) (fstcart h)))) =
          (\c:complex. lift(c$1)) o frechet_derivative g (at w) o fstcart`
        (CONJUNCTS_THEN SUBST1_TAC) THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM; RE_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
         [MATCH_MP_TAC DIFF_CHAIN_AT THEN REWRITE_TAC[FSTCART_PASTECART] THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_FSTCART];
            ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]];
          MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
          REWRITE_TAC[LINEAR_LIFT_COMPONENT]];
        SUBGOAL_THEN
         `(\z:real^(M,N)finite_sum. (K:real^N->real^E)(sndcart z)) =
          K o sndcart /\
          (\h:real^(M,N)finite_sum. frechet_derivative K (at y) (sndcart h)) =
          frechet_derivative K (at y) o sndcart`
        (CONJUNCTS_THEN SUBST1_TAC) THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC DIFF_CHAIN_AT THEN REWRITE_TAC[SNDCART_PASTECART] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_SNDCART];
          ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]]];
      ALL_TAC] THEN
    REWRITE_TAC[LIFT_DROP] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    ASM_REWRITE_TAC[RE_CX; VECTOR_MUL_LID] THEN
    MP_TAC(ISPEC `frechet_derivative (g:real^M->complex) (at w)` LINEAR_0) THEN
    ASM_SIMP_TAC[LINEAR_FRECHET_DERIVATIVE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0; RE_CX; VECTOR_MUL_LZERO; VECTOR_ADD_RID]) in
  let BUMP_PRODUCT_SMOOTH_COMPACT = prove
   (`!(g:real^M->complex) (K:real^N->real^E).
       smooth_on (:real^M) g /\ compact(closure{w | ~(g w = Cx(&0))}) /\
       smooth_on (:real^N) K /\ compact(closure{y | ~(K y = vec 0)})
       ==> smooth_on (:real^(M,N)finite_sum)
             (\z. drop(lift(Re(g(fstcart z)))) % K(sndcart z)) /\
           compact(closure{z:real^(M,N)finite_sum |
                     ~(drop(lift(Re(g(fstcart z)))) % K(sndcart z) = vec 0)})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_ON_DROP_MUL_UNIV THEN CONJ_TAC THENL
         [MP_TAC(ISPECL
           [`\z:real^(M,N)finite_sum. (g:real^M->complex)(fstcart z)`;
            `\w:complex. lift(w$1)`] SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV) THEN
          REWRITE_TAC[RE_DEF; LINEAR_LIFT_COMPONENT] THEN
          DISCH_THEN MATCH_MP_TAC THEN
          MP_TAC(ISPECL [`g:real^M->complex`;
            `fstcart:real^(M,N)finite_sum->real^M`;
             `vec 0:real^M`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
          ASM_REWRITE_TAC[LINEAR_FSTCART; VECTOR_ADD_LID];
          MP_TAC(ISPECL [`K:real^N->real^E`;
            `sndcart:real^(M,N)finite_sum->real^N`;
             `vec 0:real^N`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
          ASM_REWRITE_TAC[LINEAR_SNDCART; VECTOR_ADD_LID]];
        REWRITE_TAC[COMPACT_CLOSURE] THEN MATCH_MP_TAC BOUNDED_SUBSET THEN
        EXISTS_TAC
         `closure{w | ~((g:real^M->complex) w = Cx(&0))} PCROSS
          closure{y | ~((K:real^N->real^E) y = vec 0)}` THEN
        ASM_SIMP_TAC[COMPACT_IMP_BOUNDED; COMPACT_PCROSS] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_PASTECART;
          PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART] THEN
        MAP_EVERY X_GEN_TAC [`w:real^M`; `y:real^N`] THEN
        REWRITE_TAC[LIFT_DROP; VECTOR_MUL_EQ_0; DE_MORGAN_THM] THEN
        STRIP_TAC THEN CONJ_TAC THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[RE_CX]]) in
  let HAS_DERIVATIVE_ROTATION_AVERAGE_COMPACT = prove
   (`!(K:real^N->real^E) (m:real^1->real^M)
      (rr:real^M->real^N->real^N) (a:real^1) (b:real^1).
       smooth_on (:real^N) K /\ compact(closure{y | ~(K y = vec 0)}) /\
       m continuous_on interval[a,b] /\ (!ps. norm(m ps) <= &1) /\
       (!y. linear(\w. rr w y)) /\ (!w. linear(rr w)) /\
       (!ps x. norm(rr (m ps) x) = norm x)
       ==> !x. ((\x. integral (interval[a,b]) (\ps. K(rr (m ps) x)))
                has_derivative
                (\u. integral (interval[a,b])
                       (\ps. frechet_derivative K (at (rr (m ps) x))
                               (rr (m ps) u)))) (at x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_CHOOSE_THEN `g:real^M->complex` STRIP_ASSUME_TAC
      (INST_TYPE [`:M`,`:N`]
        EXISTS_HAS_COMPACT_SUPPORT_RE_NONNEG_APPLY_EQ_ONE_OF_NORM_LE_ONE) THEN
    MP_TAC(ISPECL [`g:real^M->complex`; `K:real^N->real^E`]
      BUMP_PRODUCT_SMOOTH_COMPACT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!w y v. (g:real^M->complex) w = Cx(&1)
              ==> frechet_derivative
                    (\z:real^(M,N)finite_sum.
                       drop(lift(Re(g(fstcart z)))) %
                       (K:real^N->real^E)(sndcart z))
                    (at (pastecart w y)) (pastecart (vec 0) v) =
                  frechet_derivative K (at y) v`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC BUMP_PRODUCT_DERIVATIVE_ZERO_DIR THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\z:real^(M,N)finite_sum.
         drop(lift(Re((g:real^M->complex)(fstcart z)))) %
         (K:real^N->real^E)(sndcart z)`;
      `m:real^1->real^M`; `\ps:real^1. (rr:real^M->real^N->real^N) (m ps)`;
      `a:real^1`; `b:real^1`] HAS_DERIVATIVE_INTEGRAL_ROTATION_AVERAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^N` THEN
      MP_TAC(ISPECL [`m:real^1->real^M`;
                     `\w:real^M. (rr:real^M->real^N->real^N) w x`;
                     `interval[a:real^1,b]`] CONTINUOUS_ON_COMPOSE) THEN
      ASM_SIMP_TAC[o_DEF; LINEAR_CONTINUOUS_ON];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
    ASM_SIMP_TAC[RE_CX; VECTOR_MUL_LID; ETA_AX]) in
  let FIELD_DERIVATIVE_ROTATION_AVERAGE = prove
   (`!(K:real^N->real^E) (m:real^1->real^M) (rr:real^M->real^N->real^N)
      (X:real^N->real^N) (a:real^1) (b:real^1).
       smooth_on (:real^N) K /\ compact(closure{y | ~(K y = vec 0)}) /\
       m continuous_on interval[a,b] /\ (!ps. norm(m ps) <= &1) /\
       (!y. linear(\w. rr w y)) /\ (!w. linear(rr w)) /\
       (!ps x. norm(rr (m ps) x) = norm x) /\
       (!w y. X(rr w y) = rr w (X y))
       ==> !y. frechet_derivative
                 (\x. integral (interval[a,b]) (\ps. K(rr (m ps) x))) (at y)
                 (X y) =
               integral (interval[a,b])
                 (\ps. frechet_derivative K (at (rr (m ps) y))
                         (X(rr (m ps) y)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:real^N` THEN
    MP_TAC(ISPECL [`K:real^N->real^E`; `m:real^1->real^M`;
                   `rr:real^M->real^N->real^N`; `a:real^1`; `b:real^1`]
      HAS_DERIVATIVE_ROTATION_AVERAGE_COMPACT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:real^N`) THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    ASM_REWRITE_TAC[]) in
  let ROT8_FIELDS_COMMUTE = prove
   (`!rr:complex->real^8->real^8.
       (!w y. complex((rr w y)$1,(rr w y)$2) = w * complex(y$1,y$2) /\
              complex((rr w y)$3,(rr w y)$4) = w * complex(y$3,y$4) /\
              complex((rr w y)$5,(rr w y)$6) = w * complex(y$5,y$6) /\
              complex((rr w y)$7,(rr w y)$8) = w * complex(y$7,y$8))
       ==> !w y.
         (vector[(rr w y)$1;(rr w y)$2;--((rr w y)$3);--((rr w y)$4);
            (rr w y)$5;(rr w y)$6;--((rr w y)$7);--((rr w y)$8)]:real^8) =
         rr w (vector[y$1;y$2;--(y$3);--(y$4);
            y$5;y$6;--(y$7);--(y$8)]:real^8) /\
         (vector[--((rr w y)$2);(rr w y)$1;(rr w y)$4;--((rr w y)$3);
            --((rr w y)$6);(rr w y)$5;(rr w y)$8;--((rr w y)$7)]:real^8) =
         rr w (vector[--(y$2);y$1;y$4;--(y$3);
            --(y$6);y$5;y$8;--(y$7)]:real^8) /\
         (vector[(rr w y)$3;(rr w y)$4;&0;&0;
            (rr w y)$7;(rr w y)$8;&0;&0]:real^8) =
         rr w (vector[y$3;y$4;&0;&0;
            y$7;y$8;&0;&0]:real^8) /\
         (vector[--((rr w y)$4);(rr w y)$3;&0;&0;
            --((rr w y)$8);(rr w y)$7;&0;&0]:real^8) =
         rr w (vector[--(y$4);y$3;&0;&0;
            --(y$8);y$7;&0;&0]:real^8) /\
         (vector[&0;&0;(rr w y)$1;(rr w y)$2;
            &0;&0;(rr w y)$5;(rr w y)$6]:real^8) =
         rr w (vector[&0;&0;y$1;y$2;
            &0;&0;y$5;y$6]:real^8) /\
         (vector[&0;&0;--((rr w y)$2);(rr w y)$1;
            &0;&0;--((rr w y)$6);(rr w y)$5]:real^8) =
         rr w (vector[&0;&0;--(y$2);y$1;
            &0;&0;--(y$6);y$5]:real^8)`,
    GEN_TAC THEN REWRITE_TAC[COMPLEX_EQ; RE; IM] THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN
    ASM_REWRITE_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
                    VECTOR_8_LOCAL] THEN
    REWRITE_TAC[complex_mul; RE; IM] THEN REPEAT CONJ_TAC THEN
    REAL_ARITH_TAC) in
  let FRECHET_DERIVATIVE_COMPLEX_LMUL_AT = prove
   (`!(h:real^M->complex) (c:complex) (x:real^M) (v:real^M).
       h differentiable (at x)
       ==> frechet_derivative (\y. c * h y) (at x) v =
           c * frechet_derivative h (at x) v`,
    REPEAT GEN_TAC THEN REWRITE_TAC[FRECHET_DERIVATIVE_WORKS] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real^M->complex`; `\z:complex. c * z`;
                   `frechet_derivative (h:real^M->complex) (at x)`;
                   `\z:complex. c * z`; `x:real^M`] DIFF_CHAIN_AT) THEN
    ASM_REWRITE_TAC[HAS_DERIVATIVE_COMPLEX_CMUL; o_DEF] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    REWRITE_TAC[]) in
  let HALF_WIRTINGER_ROTATION_AVERAGE = prove
   (`!(K:real^8->complex) (rr:complex->real^8->real^8)
      (X1:real^8->real^8) (X2:real^8->real^8) (y:real^8).
       smooth_on (:real^8) K /\ compact(closure{z | ~(K z = Cx(&0))}) /\
       (!w. linear(rr w)) /\ (!z. linear(\w. rr w z)) /\
       (!w z. norm(rr w z) = norm w * norm z) /\
       linear X1 /\ linear X2 /\
       (!w z. X1(rr w z) = rr w (X1 z)) /\ (!w z. X2(rr w z) = rr w (X2 z))
       ==> Cx(&1 / &2) *
           (frechet_derivative
              (\x. integral (interval[lift(&0),lift(&2 * pi)])
                     (\ps. K(rr (inv(cexp(Cx(drop ps) * ii)) pow 2) x)))
              (at y) (X1 y) -
            ii * frechet_derivative
              (\x. integral (interval[lift(&0),lift(&2 * pi)])
                     (\ps. K(rr (inv(cexp(Cx(drop ps) * ii)) pow 2) x)))
              (at y) (X2 y)) =
           integral (interval[lift(&0),lift(&2 * pi)])
             (\ps. (\z. Cx(&1 / &2) *
                        (frechet_derivative K (at z) (X1 z) -
                         ii * frechet_derivative K (at z) (X2 z)))
                   (rr (inv(cexp(Cx(drop ps) * ii)) pow 2) y))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!h:real^8->complex. smooth_on (:real^8) h ==> h continuous_on (:real^8)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `[]:num list` o REWRITE_RULE[smooth_on]) THEN
      REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!X:real^8->real^8. linear X
        ==> (\ps. frechet_derivative (K:real^8->complex)
                    (at ((rr:complex->real^8->real^8)
                           (inv(cexp(Cx(drop ps) * ii)) pow 2) y))
                    (X (rr (inv(cexp(Cx(drop ps) * ii)) pow 2) y)))
            integrable_on interval[lift(&0),lift(&2 * pi)]`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MP_TAC(ISPECL
       [`\ps:real^1. (rr:complex->real^8->real^8)
                       (inv(cexp(Cx(drop ps) * ii)) pow 2) y`;
        `\z:real^8. frechet_derivative (K:real^8->complex) (at z)
                      ((X:real^8->real^8) z)`;
        `interval[lift(&0),lift(&2 * pi)]`] CONTINUOUS_ON_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`\ps:real^1. inv(cexp(Cx(drop ps) * ii)) pow 2`;
          `\w:complex. (rr:complex->real^8->real^8) w y`;
          `interval[lift(&0),lift(&2 * pi)]`] CONTINUOUS_ON_COMPOSE) THEN
        ASM_SIMP_TAC[o_DEF; LINEAR_CONTINUOUS_ON; ZC_UNIT_CONTINUOUS];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
        REWRITE_TAC[SUBSET_UNIV] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        MP_TAC(ISPECL [`K:real^8->complex`; `X:real^8->real^8`]
          SMOOTH_COMPACT_LINEAR_FIELD_GEN) THEN
        ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K:real^8->complex`;
                   `\ps:real^1. inv(cexp(Cx(drop ps) * ii)) pow 2`;
                   `rr:complex->real^8->real^8`; `X1:real^8->real^8`;
                   `lift(&0)`; `lift(&2 * pi)`]
      FIELD_DERIVATIVE_ROTATION_AVERAGE) THEN
    MP_TAC(ISPECL [`K:real^8->complex`;
                   `\ps:real^1. inv(cexp(Cx(drop ps) * ii)) pow 2`;
                   `rr:complex->real^8->real^8`; `X2:real^8->real^8`;
                   `lift(&0)`; `lift(&2 * pi)`]
      FIELD_DERIVATIVE_ROTATION_AVERAGE) THEN
    ASM_REWRITE_TAC[ZC_UNIT_CONTINUOUS; REAL_MUL_LID; REAL_LE_REFL;
                    COMPLEX_VEC_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `(\ps. frechet_derivative (K:real^8->complex)
             (at ((rr:complex->real^8->real^8)
                    (inv(cexp(Cx(drop ps) * ii)) pow 2) y))
             (rr (inv(cexp(Cx(drop ps) * ii)) pow 2) ((X1:real^8->real^8) y)))
      integrable_on interval[lift(&0),lift(&2 * pi)] /\
      (\ps. frechet_derivative K
             (at (rr (inv(cexp(Cx(drop ps) * ii)) pow 2) y))
             (rr (inv(cexp(Cx(drop ps) * ii)) pow 2) ((X2:real^8->real^8) y)))
      integrable_on interval[lift(&0),lift(&2 * pi)]`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> MP_TAC(MP (SPEC `X1:real^8->real^8` th)
          (ASSUME `linear(X1:real^8->real^8)`))) THEN
        REWRITE_TAC[ASSUME `!w z. (X1:real^8->real^8)
          ((rr:complex->real^8->real^8) w z) = rr w (X1 z)`];
        FIRST_ASSUM(fun th -> MP_TAC(MP (SPEC `X2:real^8->real^8` th)
          (ASSUME `linear(X2:real^8->real^8)`))) THEN
        REWRITE_TAC[ASSUME `!w z. (X2:real^8->real^8)
          ((rr:complex->real^8->real^8) w z) = rr w (X2 z)`]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_COMPLEX_LMUL; INTEGRAL_SUB; INTEGRABLE_COMPLEX_LMUL;
                 INTEGRABLE_SUB]) in
  let ROTATION_AVERAGE_CASIMIR_SHAPE = prove
   (`!(A:real^8->complex) (B:real^8->complex) (C:real^8->complex)
      (rr:complex->real^8->real^8) (a:complex) (b:complex) (y:real^8).
       A continuous_on (:real^8) /\ B continuous_on (:real^8) /\
       C continuous_on (:real^8) /\ (!z. linear(\w. rr w z))
       ==> integral (interval[lift(&0),lift(&2 * pi)])
             (\ps. --(a * A(rr (inv(cexp(Cx(drop ps) * ii)) pow 2) y) -
                      b * B(rr (inv(cexp(Cx(drop ps) * ii)) pow 2) y) +
                      C(rr (inv(cexp(Cx(drop ps) * ii)) pow 2) y))) =
           --(a * integral (interval[lift(&0),lift(&2 * pi)])
                    (\ps. A(rr (inv(cexp(Cx(drop ps) * ii)) pow 2) y)) -
              b * integral (interval[lift(&0),lift(&2 * pi)])
                    (\ps. B(rr (inv(cexp(Cx(drop ps) * ii)) pow 2) y)) +
              integral (interval[lift(&0),lift(&2 * pi)])
                    (\ps. C(rr (inv(cexp(Cx(drop ps) * ii)) pow 2) y)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!h:real^8->complex. h continuous_on (:real^8)
        ==> (\ps. h((rr:complex->real^8->real^8)
                      (inv(cexp(Cx(drop ps) * ii)) pow 2) y))
            integrable_on interval[lift(&0),lift(&2 * pi)]`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MP_TAC(ISPECL
       [`\ps:real^1. (rr:complex->real^8->real^8)
                       (inv(cexp(Cx(drop ps) * ii)) pow 2) y`;
        `h:real^8->complex`;
        `interval[lift(&0),lift(&2 * pi)]`] CONTINUOUS_ON_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`\ps:real^1. inv(cexp(Cx(drop ps) * ii)) pow 2`;
          `\w:complex. (rr:complex->real^8->real^8) w y`;
          `interval[lift(&0),lift(&2 * pi)]`] CONTINUOUS_ON_COMPOSE) THEN
        ASM_SIMP_TAC[o_DEF; LINEAR_CONTINUOUS_ON; ZC_UNIT_CONTINUOUS];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
        ASM_REWRITE_TAC[SUBSET_UNIV]];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_UNIQUE THEN MATCH_MP_TAC HAS_INTEGRAL_NEG THEN
    MATCH_MP_TAC HAS_INTEGRAL_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]) in
  let SCALED_HALF_WIRTINGER_ROTATION_AVERAGE = prove
   (`!(K:real^8->complex) (rr:complex->real^8->real^8)
      (X1:real^8->real^8) (X2:real^8->real^8) (k:complex) (y:real^8).
       smooth_on (:real^8) K /\ compact(closure{z | ~(K z = Cx(&0))}) /\
       (!w. linear(rr w)) /\ (!z. linear(\w. rr w z)) /\
       (!w z. norm(rr w z) = norm w * norm z) /\
       linear X1 /\ linear X2 /\
       (!w z. X1(rr w z) = rr w (X1 z)) /\ (!w z. X2(rr w z) = rr w (X2 z))
       ==> Cx(&1 / &2) *
           (frechet_derivative
              (\x. k * integral (interval[lift(&0),lift(&2 * pi)])
                         (\ps. K(rr (inv(cexp(Cx(drop ps) * ii)) pow 2) x)))
              (at y) (X1 y) -
            ii * frechet_derivative
              (\x. k * integral (interval[lift(&0),lift(&2 * pi)])
                         (\ps. K(rr (inv(cexp(Cx(drop ps) * ii)) pow 2) x)))
              (at y) (X2 y)) =
           k * integral (interval[lift(&0),lift(&2 * pi)])
                 (\ps. Cx(&1 / &2) *
                       (frechet_derivative K
                          (at (rr (inv(cexp(Cx(drop ps) * ii)) pow 2) y))
                          (X1 (rr (inv(cexp(Cx(drop ps) * ii)) pow 2) y)) -
                        ii * frechet_derivative K
                          (at (rr (inv(cexp(Cx(drop ps) * ii)) pow 2) y))
                          (X2 (rr (inv(cexp(Cx(drop ps) * ii)) pow 2) y))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\x. integral (interval[lift(&0),lift(&2 * pi)])
            (\ps. (K:real^8->complex)((rr:complex->real^8->real^8)
                    (inv(cexp(Cx(drop ps) * ii)) pow 2) x)))
      differentiable (at y)`
    (fun th -> SIMP_TAC[th; FRECHET_DERIVATIVE_COMPLEX_LMUL_AT]) THENL
     [REWRITE_TAC[differentiable] THEN
      MP_TAC(ISPECL [`K:real^8->complex`;
                     `\ps:real^1. inv(cexp(Cx(drop ps) * ii)) pow 2`;
                     `rr:complex->real^8->real^8`; `lift(&0)`; `lift(&2 * pi)`]
        HAS_DERIVATIVE_ROTATION_AVERAGE_COMPACT) THEN
      ASM_REWRITE_TAC[ZC_UNIT_CONTINUOUS; REAL_MUL_LID; REAL_LE_REFL;
                      COMPLEX_VEC_0] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K:real^8->complex`; `rr:complex->real^8->real^8`;
                   `X1:real^8->real^8`; `X2:real^8->real^8`; `y:real^8`]
      HALF_WIRTINGER_ROTATION_AVERAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE) THEN
    CONV_TAC COMPLEX_RING) in
  let CENTRAL_AVERAGE_CASIMIR_ABSTRACT = prove
   (`!(f:complex^2^2->complex) (p:complex^2^2->complex) (G:real^8->complex)
      (VH:real^8->complex) (VF:real^8->complex) (rr:complex->real^8->real^8)
      (k:complex) (X1:real^8->real^8) (X2:real^8->real^8) (X3:real^8->real^8)
      (X4:real^8->real^8) (X5:real^8->real^8) (X6:real^8->real^8) (y:real^8).
       (!(u:complex^2^2->complex) (G':real^8->complex) (VH':real^8->complex)
         (VF':real^8->complex).
          smooth_compact_gl2c u /\
          (!z. u(ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                           (complex(z$5,z$6)) (complex(z$7,z$8))) = G' z) /\
          (!z. VH' z = Cx(&1 / &2) *
                       (frechet_derivative G' (at z) (X1 z) -
                        ii * frechet_derivative G' (at z) (X2 z))) /\
          (!z. VF' z = Cx(&1 / &2) *
                       (frechet_derivative G' (at z) (X3 z) -
                        ii * frechet_derivative G' (at z) (X4 z)))
          ==> !y. local_casimir_hol u
                    (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                               (complex(y$5,y$6)) (complex(y$7,y$8))) =
                  --(Cx(&1 / &4) * Cx(&1 / &2) *
                     (frechet_derivative VH' (at y) (X1 y) -
                      ii * frechet_derivative VH' (at y) (X2 y)) -
                     Cx(&1 / &2) * VH' y +
                     Cx(&1 / &2) *
                     (frechet_derivative VF' (at y) (X5 y) -
                      ii * frechet_derivative VF' (at y) (X6 y)))) /\
       smooth_compact_gl2c f /\ smooth_compact_gl2c p /\
       (!z. f(ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                        (complex(z$5,z$6)) (complex(z$7,z$8))) = G z) /\
       (!z. p(ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                        (complex(z$5,z$6)) (complex(z$7,z$8))) =
            k * integral (interval[lift(&0),lift(&2 * pi)])
                  (\ps. G(rr (inv(cexp(Cx(drop ps) * ii)) pow 2) z))) /\
       (!z. VH z = Cx(&1 / &2) *
                   (frechet_derivative G (at z) (X1 z) -
                    ii * frechet_derivative G (at z) (X2 z))) /\
       (!z. VF z = Cx(&1 / &2) *
                   (frechet_derivative G (at z) (X3 z) -
                    ii * frechet_derivative G (at z) (X4 z))) /\
       (!w. linear(rr w)) /\ (!z. linear(\w. rr w z)) /\
       (!w z. norm(rr w z) = norm w * norm z) /\
       linear X1 /\ linear X2 /\ linear X3 /\ linear X4 /\ linear X5 /\
       linear X6 /\
       (!w z. X1(rr w z) = rr w (X1 z)) /\ (!w z. X2(rr w z) = rr w (X2 z)) /\
       (!w z. X3(rr w z) = rr w (X3 z)) /\ (!w z. X4(rr w z) = rr w (X4 z)) /\
       (!w z. X5(rr w z) = rr w (X5 z)) /\ (!w z. X6(rr w z) = rr w (X6 z))
       ==> local_casimir_hol p
             (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                        (complex(y$5,y$6)) (complex(y$7,y$8))) =
           k * integral (interval[lift(&0),lift(&2 * pi)])
                 (\ps. local_casimir_hol f
                         (ring_mat2
                           (complex((rr (inv(cexp(Cx(drop ps) * ii)) pow 2)
                             y)$1,
                                    (rr (inv(cexp(Cx(drop ps) * ii)) pow 2)
                                      y)$2))
                           (complex((rr (inv(cexp(Cx(drop ps) * ii)) pow 2)
                             y)$3,
                                    (rr (inv(cexp(Cx(drop ps) * ii)) pow 2)
                                      y)$4))
                           (complex((rr (inv(cexp(Cx(drop ps) * ii)) pow 2)
                             y)$5,
                                    (rr (inv(cexp(Cx(drop ps) * ii)) pow 2)
                                      y)$6))
                           (complex((rr (inv(cexp(Cx(drop ps) * ii)) pow 2)
                             y)$7,
                                    (rr (inv(cexp(Cx(drop ps) * ii)) pow 2)
                                      y)$8))))`,
    REPEAT GEN_TAC THEN
    INTRO_TAC
      "H5 sf sp fG pG VH VF r1 r2 r3 l1 l2 l3 l4 l5 l6 c1 c2 c3 c4 c5 c6" THEN
    SUBGOAL_THEN
     `!h:real^8->complex. smooth_on (:real^8) h ==> h continuous_on (:real^8)`
    (LABEL_TAC "sc") THENL
     [GEN_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `[]:num list` o REWRITE_RULE[smooth_on]) THEN
      REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `smooth_on (:real^8) G /\
      compact(closure{z | ~((G:real^8->complex) z = Cx(&0))})`
    (DESTRUCT_TAC "sG kG") THENL
     [MP_TAC(ISPEC `f:complex^2^2->complex` SMOOTH_COMPACT_GL2C_UNIV) THEN
      USE_THEN "sf" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "fG" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `smooth_on (:real^8) VH /\
      compact(closure{z | ~((VH:real^8->complex) z = Cx(&0))}) /\
      smooth_on (:real^8) VF /\
      compact(closure{z | ~((VF:real^8->complex) z = Cx(&0))})`
    (DESTRUCT_TAC "sVH kVH sVF kVF") THENL
     [MP_TAC(ISPECL [`G:real^8->complex`; `X1:real^8->real^8`;
                     `X2:real^8->real^8`] SMOOTH_COMPACT_HALF_WIRTINGER) THEN
      MP_TAC(ISPECL [`G:real^8->complex`; `X3:real^8->real^8`;
                     `X4:real^8->real^8`] SMOOTH_COMPACT_HALF_WIRTINGER) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "VH" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "VF" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[ETA_AX] THEN MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "H5" (MP_TAC o ISPECL
     [`p:complex^2^2->complex`;
      `\z:real^8. (k:complex) * integral (interval[lift(&0),lift(&2 * pi)])
         (\ps. (G:real^8->complex)((rr:complex->real^8->real^8)
                 (inv(cexp(Cx(drop ps) * ii)) pow 2) z))`;
      `\z:real^8. (k:complex) * integral (interval[lift(&0),lift(&2 * pi)])
         (\ps. (VH:real^8->complex)((rr:complex->real^8->real^8)
                 (inv(cexp(Cx(drop ps) * ii)) pow 2) z))`;
      `\z:real^8. (k:complex) * integral (interval[lift(&0),lift(&2 * pi)])
         (\ps. (VF:real^8->complex)((rr:complex->real^8->real^8)
                 (inv(cexp(Cx(drop ps) * ii)) pow 2) z))`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [USE_THEN "sp" ACCEPT_TAC;
        USE_THEN "pG" ACCEPT_TAC;
        X_GEN_TAC `z:real^8` THEN USE_THEN "VH" (fun th -> REWRITE_TAC[th]) THEN
        CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC SCALED_HALF_WIRTINGER_ROTATION_AVERAGE THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `z:real^8` THEN USE_THEN "VF" (fun th -> REWRITE_TAC[th]) THEN
        CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC SCALED_HALF_WIRTINGER_ROTATION_AVERAGE THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(LABEL_TAC "Cp")] THEN
    USE_THEN "H5" (MP_TAC o ISPECL
     [`f:complex^2^2->complex`; `G:real^8->complex`; `VH:real^8->complex`;
      `VF:real^8->complex`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "sf" ACCEPT_TAC; USE_THEN "fG" ACCEPT_TAC;
        USE_THEN "VH" ACCEPT_TAC; USE_THEN "VF" ACCEPT_TAC];
      DISCH_THEN(LABEL_TAC "Cf")] THEN
    REMOVE_THEN "VH" (K ALL_TAC) THEN REMOVE_THEN "VF" (K ALL_TAC) THEN
    REMOVE_THEN "H5" (K ALL_TAC) THEN
    USE_THEN "Cp" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "Cf" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`\z:real^8. Cx(&1 / &2) *
         (frechet_derivative (VH:real^8->complex) (at z) ((X1:real^8->real^8) z)
           -
          ii * frechet_derivative VH (at z) ((X2:real^8->real^8) z))`;
      `VH:real^8->complex`;
      `\z:real^8. Cx(&1 / &2) *
         (frechet_derivative (VF:real^8->complex) (at z) ((X5:real^8->real^8) z)
           -
          ii * frechet_derivative VF (at z) ((X6:real^8->real^8) z))`;
      `rr:complex->real^8->real^8`; `Cx(&1 / &4)`; `Cx(&1 / &2)`; `y:real^8`]
     ROTATION_AVERAGE_CASIMIR_SHAPE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN CONJ_TAC THEN USE_THEN "sc" MATCH_MP_TAC THENL
       [MP_TAC(ISPECL [`VH:real^8->complex`; `X1:real^8->real^8`;
                       `X2:real^8->real^8`] SMOOTH_COMPACT_HALF_WIRTINGER);
        MP_TAC(ISPECL [`VF:real^8->complex`; `X5:real^8->real^8`;
                       `X6:real^8->real^8`] SMOOTH_COMPACT_HALF_WIRTINGER)] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[BETA_RULE th])] THEN
    MP_TAC(ISPECL [`VH:real^8->complex`; `rr:complex->real^8->real^8`;
                   `X1:real^8->real^8`; `X2:real^8->real^8`; `k:complex`;
                   `y:real^8`] SCALED_HALF_WIRTINGER_ROTATION_AVERAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`VF:real^8->complex`; `rr:complex->real^8->real^8`;
                   `X5:real^8->real^8`; `X6:real^8->real^8`; `k:complex`;
                   `y:real^8`] SCALED_HALF_WIRTINGER_ROTATION_AVERAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC COMPLEX_RING) in
  let LOCAL_CASIMIR_CENTRAL_AVERAGE_COORDS = prove
   (`!(f:complex^2^2->complex) (y:real^8).
       smooth_compact_gl2c f
       ==> local_casimir_hol
             (\g. Cx(&1 / (&2 * pi)) *
                  integral (interval[lift(&0),lift(&2 * pi)])
                    (\ps. f(ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                      g$1$1)
                                      (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                                        g$1$2)
                                      (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                                        g$2$1)
                                      (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                                       g$2$2))))
             (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                        (complex(y$5,y$6)) (complex(y$7,y$8))) =
           Cx(&1 / (&2 * pi)) *
           integral (interval[lift(&0),lift(&2 * pi)])
             (\ps. local_casimir_hol f
                     (ring_mat2
                        (inv(cexp(Cx(drop ps) * ii)) pow 2 * complex(y$1,y$2))
                        (inv(cexp(Cx(drop ps) * ii)) pow 2 * complex(y$3,y$4))
                        (inv(cexp(Cx(drop ps) * ii)) pow 2 * complex(y$5,y$6))
                        (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                          complex(y$7,y$8))))`,
    REPEAT STRIP_TAC THEN
    X_CHOOSE_THEN `rr:complex->real^8->real^8` STRIP_ASSUME_TAC ROT8_EXISTS THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ROT8_FIELDS_COMMUTE) THEN
    MP_TAC(ISPECL
     [`f:complex^2^2->complex`;
      `\g:complex^2^2. Cx(&1 / (&2 * pi)) *
         integral (interval[lift(&0),lift(&2 * pi)])
           (\ps. (f:complex^2^2->complex)
                   (ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$1)
                              (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$2)
                              (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$2$1)
                              (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$2$2)))`;
      `\x:real^8. (f:complex^2^2->complex)
         (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                    (complex(x$5,x$6)) (complex(x$7,x$8)))`;
      `\z:real^8. Cx(&1 / &2) *
         (frechet_derivative (\x:real^8. (f:complex^2^2->complex)
            (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                       (complex(x$5,x$6)) (complex(x$7,x$8)))) (at z)
            (vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
                    --(z$8)]:real^8) -
          ii * frechet_derivative (\x:real^8. f
            (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                       (complex(x$5,x$6)) (complex(x$7,x$8)))) (at z)
            (vector[--(z$2); z$1; z$4; --(z$3); --(z$6); z$5; z$8;
                    --(z$7)]:real^8))`;
      `\z:real^8. Cx(&1 / &2) *
         (frechet_derivative (\x:real^8. (f:complex^2^2->complex)
            (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                       (complex(x$5,x$6)) (complex(x$7,x$8)))) (at z)
            (vector[z$3; z$4; &0; &0; z$7; z$8; &0; &0]:real^8) -
          ii * frechet_derivative (\x:real^8. f
            (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                       (complex(x$5,x$6)) (complex(x$7,x$8)))) (at z)
            (vector[--(z$4); z$3; &0; &0; --(z$8); z$7; &0; &0]:real^8))`;
      `rr:complex->real^8->real^8`; `Cx(&1 / (&2 * pi))`;
      `\z:real^8. vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
                         --(z$8)]:real^8`;
      `\z:real^8. vector[--(z$2); z$1; z$4; --(z$3); --(z$6); z$5; z$8;
                         --(z$7)]:real^8`;
      `\z:real^8. vector[z$3; z$4; &0; &0; z$7; z$8; &0; &0]:real^8`;
      `\z:real^8. vector[--(z$4); z$3; &0; &0; --(z$8); z$7; &0; &0]:real^8`;
      `\z:real^8. vector[&0; &0; z$1; z$2; &0; &0; z$5; z$6]:real^8`;
      `\z:real^8. vector[&0; &0; --(z$2); z$1; &0; &0; --(z$6); z$5]:real^8`;
      `y:real^8`] CENTRAL_AVERAGE_CASIMIR_ABSTRACT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
        MP_TAC(ISPECL
         [`u:complex^2^2->complex`; `G':real^8->complex`;
          `VH':real^8->complex`; `VF':real^8->complex`;
          `\z:real^8. vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
                             --(z$8)]:real^8`;
          `\z:real^8. vector[--(z$2); z$1; z$4; --(z$3); --(z$6); z$5; z$8;
                             --(z$7)]:real^8`;
          `\z:real^8. vector[z$3; z$4; &0; &0; z$7; z$8; &0; &0]:real^8`;
          `\z:real^8. vector[--(z$4); z$3; &0; &0; --(z$8); z$7; &0;
            &0]:real^8`;
          `\z:real^8. vector[&0; &0; z$1; z$2; &0; &0; z$5; z$6]:real^8`;
          `\z:real^8. vector[&0; &0; --(z$2); z$1; &0; &0; --(z$6);
            z$5]:real^8`]
         LOCAL_CASIMIR_HOL_SMOOTH_COORDS_FIELDS) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[RING_MAT2_COMPONENT] THEN
      ASM_SIMP_TAC[SMOOTH_COMPACT_GL2C_CENTRAL_AVERAGE] THEN
      REWRITE_TAC[linear; CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
                  VECTOR_8_LOCAL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT]
                    THEN
      REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]) in
  let LOCAL_CASIMIR_CENTRAL_AVERAGE = prove
   (`!(f:complex^2^2->complex) (g:complex^2^2).
       smooth_compact_gl2c f
       ==> local_casimir_hol
             (\g. Cx(&1 / (&2 * pi)) *
                  integral (interval[lift(&0),lift(&2 * pi)])
                    (\ps. f(ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                      g$1$1)
                                      (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                                        g$1$2)
                                      (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                                        g$2$1)
                                      (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                                       g$2$2)))) g =
           Cx(&1 / (&2 * pi)) *
           integral (interval[lift(&0),lift(&2 * pi)])
             (\ps. local_casimir_hol f
                     (ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$1)
                                (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$2)
                                (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$2$1)
                                (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$2$2)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`f:complex^2^2->complex`;
      `vector[Re((g:complex^2^2)$1$1); Im(g$1$1); Re(g$1$2); Im(g$1$2);
              Re(g$2$1); Im(g$2$1); Re(g$2$2); Im(g$2$2)]:real^8`]
     LOCAL_CASIMIR_CENTRAL_AVERAGE_COORDS) THEN
    ASM_REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX; GSYM RING_MAT2_EXPAND]) in
  let HAS_VECTOR_DERIVATIVE_SLICE_INTEGRAL = prove
   (`!(K:real^8->complex) (y0:real^8) (e:real^8) (J:real^2->real^8)
      (t:real^1).
       smooth_on (:real^8) K /\ compact(closure{y | ~(K y = Cx(&0))}) /\
       linear J /\ (!s v. norm(drop s % e + J v) = norm(pastecart s v))
       ==> ((\t. integral (:real^2) (\v. K(y0 + drop t % e + J v)))
            has_vector_derivative
            integral (:real^2)
              (\v. frechet_derivative K (at (y0 + drop t % e + J v)) e)) (at
                t)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `L = \z:real^(1,2)finite_sum.
                      drop(fstcart z) % e + (J:real^2->real^8)(sndcart z)` THEN
    SUBGOAL_THEN `linear (L:real^(1,2)finite_sum->real^8)` ASSUME_TAC THENL
     [EXPAND_TAC "L" THEN
      REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL;
                  DROP_ADD; DROP_CMUL] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LINEAR_ADD th;
                                        MATCH_MP LINEAR_CMUL th]) THEN
      CONJ_TAC THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. frechet_derivative (\z. (K:real^8->complex)(y0 +
       (L:real^(1,2)finite_sum->real^8) z)) (at z)
            (basis 1) =
          frechet_derivative K (at (y0 + L z)) e`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN
       `frechet_derivative (\z. (K:real^8->complex)(y0 +
         (L:real^(1,2)finite_sum->real^8) z)) (at z) =
        frechet_derivative K (at (y0 + L z)) o L`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
        SUBGOAL_THEN
         `(\z. (K:real^8->complex)(y0 + (L:real^(1,2)finite_sum->real^8) z)) = K
           o (\z. y0 + L z)`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
         [SUBGOAL_THEN
           `(L:real^(1,2)finite_sum->real^8) = (\h. vec 0 + L h)`
           (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL
           [REWRITE_TAC[FUN_EQ_THM; VECTOR_ADD_LID]; ALL_TAC] THEN
          MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN
          ASM_SIMP_TAC[HAS_DERIVATIVE_CONST; HAS_DERIVATIVE_LINEAR];
          REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
          MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
          EXISTS_TAC `(:real^8)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]];
        ALL_TAC] THEN
      REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
      MP_TAC(ISPEC `lift(&1)`
        (INST_TYPE [`:2`,`:N`] PASTECART_VEC_0_EQ_DROP_MUL_BASIS_1)) THEN
      REWRITE_TAC[LIFT_DROP; VECTOR_MUL_LID] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN EXPAND_TAC "L" THEN
      REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP;
                  VECTOR_MUL_LID] THEN
      REWRITE_TAC[MATCH_MP LINEAR_0 (ASSUME `linear (J:real^2->real^8)`);
                  VECTOR_ADD_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\z:real^(1,2)finite_sum. (K:real^8->complex)(y0 +
      (L:real^(1,2)finite_sum->real^8) z)`;
                   `t:real^1`]
                     HAS_VECTOR_DERIVATIVE_INTEGRAL_PASTECART_SMOOTH_ON) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_ON_COMPOSE_AFFINE_UNIV THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
      REWRITE_TAC[BOUNDED_POS] THEN
      DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
      REWRITE_TAC[COMPACT_CLOSURE; COMPLEX_VEC_0] THEN
      MATCH_MP_TAC BOUNDED_SUBSET THEN
      EXISTS_TAC `{z:real^(1,2)finite_sum | norm z <= B + norm(y0:real^8)}` THEN
      CONJ_TAC THENL [REWRITE_TAC[bounded; IN_ELIM_THM] THEN MESON_TAC[];
                      ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `z:real^(1,2)finite_sum` THEN DISCH_TAC THEN
      SUBGOAL_THEN `norm(y0 + (L:real^(1,2)finite_sum->real^8) z) <= B`
      MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN `norm((L:real^(1,2)finite_sum->real^8) z) = norm z` MP_TAC
      THENL [EXPAND_TAC "L" THEN ASM_REWRITE_TAC[PASTECART_FST_SND];
             ALL_TAC] THEN
      NORM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[higher_partial] THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "L" THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART]) in
  let INTEGRAL_FRECHET_DERIVATIVE_COMPACT_SUPPORT_ZERO = prove
   (`!(f:real^N->real^E) (b:real^N).
       smooth_on (:real^N) f /\ compact(closure{x | ~(f x = vec 0)})
       ==> integral (:real^N) (\x. frechet_derivative f (at x) b) = vec 0`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!y:real^N. (f:real^N->real^E) differentiable (at y)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^N)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!y:real^N. R < norm y ==> (f:real^N->real^E) y = vec 0`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `y:real^N`) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:real^N. R + &1 < norm y
        ==> frechet_derivative (f:real^N->real^E) (at y) = (\h. vec 0)`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
      MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_AT THEN
      MAP_EVERY EXISTS_TAC [`(\x:real^N. vec 0:real^E)`; `&1:real`] THEN
      REWRITE_TAC[HAS_DERIVATIVE_CONST; REAL_LT_01] THEN
      X_GEN_TAC `x:real^N` THEN REWRITE_TAC[dist] THEN DISCH_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`R + &1 < norm(y:real^N)`; `norm(x - y:real^N) < &1`] THEN
      NORM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:real^N->real^E) continuous_on (:real^N)` ASSUME_TAC THENL
     [ASM_SMT_TAC[CONTINUOUS_AT_IMP_CONTINUOUS_ON;
                    DIFFERENTIABLE_IMP_CONTINUOUS_AT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:real^N. (\x. (f:real^N->real^E)(c + x)) continuous_on (:real^N)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `(\x. (f:real^N->real^E)(c + x)) = f o (\x. c + x)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID;
               TRANSLATION_UNIV] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(c:real^N) (v:real^N).
        (\x. frechet_derivative (f:real^N->real^E) (at (c + x)) v)
        continuous_on (:real^N)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      SUBGOAL_THEN
       `(\x. frechet_derivative (f:real^N->real^E) (at (c + x)) v) =
        (\z. frechet_derivative f (at z) v) o (\x. c + x)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID;
               TRANSLATION_UNIV] THEN
      ASM_SIMP_TAC[CONTINUOUS_ON_FRECHET_DERIVATIVE_SMOOTH_ON];
      ALL_TAC] THEN
    ABBREV_TAC `B = R + norm(b:real^N) + &2` THEN
    SUBGOAL_THEN
     `!x:real^N. ~(x IN interval[--(B % vec 1),B % vec 1]) ==> B < norm x`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      REWRITE_TAC[IN_INTERVAL; NOT_FORALL_THM; NOT_IMP; VECTOR_NEG_COMPONENT;
                  VECTOR_MUL_COMPONENT; VEC_COMPONENT; REAL_MUL_RID] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`x:real^N`; `i:num`] COMPONENT_LE_NORM) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\(x:real^N) (p:real^1). (f:real^N->real^E)(drop p % b + x)`;
      `\(x:real^N) (p:real^1) (u:real^1).
         frechet_derivative (f:real^N->real^E) (at (drop p % b + x))
           (drop u % b)`;
      `--(B % vec 1):real^N`; `B % vec 1:real^N`]
     HAS_DERIVATIVE_INTEGRAL_INTERVAL_PARAMETER) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`x:real^N`; `p:real^1`] THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `(\p:real^1. (f:real^N->real^E)(drop p % b + x)) =
          f o (\p. drop p % b + x)`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(\u:real^1. frechet_derivative (f:real^N->real^E)
                        (at (drop p % b + x)) (drop u % b)) =
          frechet_derivative f (at ((\p. drop p % b + x) p)) o
          (\u. drop u % b)`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
         [SUBGOAL_THEN `(\u:real^1. drop u % (b:real^N)) =
                        (\h. drop h % b + vec 0)`
           (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL
           [REWRITE_TAC[FUN_EQ_THM; VECTOR_ADD_RID]; ALL_TAC] THEN
          MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN
          REWRITE_TAC[HAS_DERIVATIVE_CONST] THEN
          MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
          REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN
          CONJ_TAC THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC;
          REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN ASM_REWRITE_TAC[]];
        GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^N)` THEN
        ASM_REWRITE_TAC[SUBSET_UNIV];
        REPEAT GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^N)` THEN
        ASM_REWRITE_TAC[SUBSET_UNIV];
        X_GEN_TAC `e:real` THEN DISCH_TAC THEN
        MP_TAC(ISPEC `f:real^N->real^E` FRECHET_DERIVATIVE_UNIFORM_SMOOTH_ON)
          THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `e / (norm(b:real^N) + &1)`) THEN
        ASM_SIMP_TAC[REAL_LT_DIV; NORM_ARITH `&0 < norm(b:real^N) + &1`] THEN
        DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `d / (norm(b:real^N) + &1)` THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[REAL_LT_DIV; NORM_ARITH `&0 < norm(b:real^N) + &1`];
          ALL_TAC] THEN
        MAP_EVERY X_GEN_TAC [`x:real^N`; `p:real^1`; `q:real^1`; `u:real^1`]
          THEN
        STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL
         [`drop p % b + x:real^N`; `drop q % b + x:real^N`; `drop u %
           b:real^N`]) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[dist; VECTOR_ARITH
           `(c % b + x) - (a % b + x):real^N = (c - a) % b`; NORM_MUL] THEN
          UNDISCH_TAC `norm(q - p:real^1) < d / (norm(b:real^N) + &1)` THEN
          SIMP_TAC[REAL_LT_RDIV_EQ; NORM_ARITH `&0 < norm(b:real^N) + &1`] THEN
          REWRITE_TAC[NORM_1; DROP_SUB] THEN
          MP_TAC(ISPEC `b:real^N` NORM_POS_LE) THEN
          MP_TAC(REAL_ARITH `&0 <= abs(drop q - drop p)`) THEN
          REAL_ARITH_TAC;
          MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> (x:real) <= a ==> x <= b`)
            THEN
          REWRITE_TAC[NORM_MUL; NORM_1] THEN
          SIMP_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
          ONCE_REWRITE_TAC[REAL_ARITH
           `e * i * a * n = (e * a) * (n * i):real`] THEN
          GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
           [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_ABS_POS];
            REWRITE_TAC[GSYM real_div] THEN
            SIMP_TAC[REAL_LE_LDIV_EQ; NORM_ARITH `&0 < norm(b:real^N) + &1`]
              THEN
            REAL_ARITH_TAC]]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `vec 0:real^1`) THEN
    REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_LID] THEN
    DISCH_THEN(LABEL_TAC "D1") THEN
    SUBGOAL_THEN
     `!p:real^1. norm p < &1
        ==> integral (interval[--(B % vec 1),B % vec 1])
              (\x. (f:real^N->real^E)(drop p % b + x)) =
            integral (:real^N) f`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      W(MP_TAC o PART_MATCH (rand o rand) INTEGRAL_UNIV_EQ_INTERVAL_OF_VANISHING
        o lhand o snd) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
          MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^N)` THEN
          ASM_REWRITE_TAC[SUBSET_UNIV];
          X_GEN_TAC `y:real^N` THEN DISCH_TAC THEN BETA_TAC THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `y:real^N`) THEN ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`drop p % b:real^N`; `y:real^N`]
            (NORM_ARITH `!a y:real^N. norm y - norm a <= norm(a + y)`)) THEN
          REWRITE_TAC[NORM_MUL] THEN
          UNDISCH_TAC `norm(p:real^1) < &1` THEN REWRITE_TAC[NORM_1] THEN
          MP_TAC(ISPEC `b:real^N` NORM_POS_LE) THEN
          UNDISCH_TAC `R + norm(b:real^N) + &2 = B` THEN
          REPEAT STRIP_TAC THEN
          SUBGOAL_THEN `abs(drop p) * norm(b:real^N) <= norm b` MP_TAC THENL
           [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
            MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
            ASM_REAL_ARITH_TAC]];
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[INTEGRAL_TRANSLATION; TRANSLATION_UNIV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((\p:real^1. integral (interval[--(B % vec 1),B % vec 1])
                     (\x. (f:real^N->real^E)(drop p % b + x)))
       has_derivative (\u. vec 0)) (at (vec 0))`
    MP_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_AT THEN
      MAP_EVERY EXISTS_TAC
       [`(\p:real^1. integral (:real^N) (f:real^N->real^E))`; `&1:real`] THEN
      REWRITE_TAC[HAS_DERIVATIVE_CONST; REAL_LT_01] THEN
      X_GEN_TAC `p:real^1` THEN REWRITE_TAC[DIST_0] THEN DISCH_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "D1" (fun d1 -> DISCH_THEN(fun d2 ->
      MP_TAC(MATCH_MP FRECHET_DERIVATIVE_UNIQUE_AT (CONJ d1 d2)))) THEN
    DISCH_THEN(MP_TAC o C AP_THM `vec 1:real^1`) THEN
    REWRITE_TAC[DROP_VEC; VECTOR_MUL_LID] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\x:real^N. frechet_derivative (f:real^N->real^E) (at x) b`;
                   `--(B % vec 1):real^N`; `B % vec 1:real^N`]
      INTEGRAL_UNIV_EQ_INTERVAL_OF_VANISHING) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^N)` THEN
        REWRITE_TAC[SUBSET_UNIV] THEN
        ASM_SIMP_TAC[CONTINUOUS_ON_FRECHET_DERIVATIVE_SMOOTH_ON];
        X_GEN_TAC `y:real^N` THEN DISCH_TAC THEN BETA_TAC THEN
        SUBGOAL_THEN `R + &1 < norm(y:real^N)` (fun th -> ASM_SIMP_TAC[th]) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `y:real^N`) THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPEC `b:real^N` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]) in
  let INTEGRAL_SLICE_FRECHET_DERIVATIVE_ZERO = prove
   (`!(K:real^N->complex) (y0:real^N) (J:real^M->real^N) (b:real^M).
       smooth_on (:real^N) K /\ compact(closure{y | ~(K y = Cx(&0))}) /\
       linear J /\ (!v. norm(J v) = norm v)
       ==> integral (:real^M)
             (\v. frechet_derivative K (at (y0 + J v)) (J b)) = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:real^M. frechet_derivative (\v. (K:real^N->complex)(y0 + J v)) (at x) =
                 frechet_derivative K (at (y0 + J x)) o J`
    ASSUME_TAC THENL
     [GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT
       THEN
      SUBGOAL_THEN
       `(\v. (K:real^N->complex)(y0 + J v)) = K o (\v. y0 + (J:real^M->real^N)
         v)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
       [SUBGOAL_THEN `(J:real^M->real^N) = (\h. vec 0 + J h)`
         (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL
         [REWRITE_TAC[FUN_EQ_THM; VECTOR_ADD_LID]; ALL_TAC] THEN
        MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN
        ASM_SIMP_TAC[HAS_DERIVATIVE_CONST; HAS_DERIVATIVE_LINEAR];
        REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
        MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `(:real^N)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\v:real^M. (K:real^N->complex)(y0 + J v)`; `b:real^M`]
      INTEGRAL_FRECHET_DERIVATIVE_COMPACT_SUPPORT_ZERO) THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0; o_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_ON_COMPOSE_AFFINE_UNIV THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[COMPACT_CLOSURE; BOUNDED_POS] THEN
        FIRST_X_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
        REWRITE_TAC[BOUNDED_POS] THEN
        DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `R + norm(y0:real^N)` THEN CONJ_TAC THENL
         [MP_TAC(ISPEC `y0:real^N` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        X_GEN_TAC `v:real^M` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `y0 + (J:real^M->real^N) v`) THEN
        ANTS_TAC THENL
         [MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
          ASM_REWRITE_TAC[IN_ELIM_THM];
          UNDISCH_TAC `!v:real^M. norm((J:real^M->real^N) v) = norm v` THEN
          DISCH_THEN(MP_TAC o SPEC `v:real^M`) THEN NORM_ARITH_TAC]];
      DISCH_THEN ACCEPT_TAC]) in
  let SMOOTH_COMPACT_FRECHET_DERIVATIVE_DIR = prove
   (`!(H:real^M->real^N) (e:real^M).
       smooth_on (:real^M) H /\ compact(closure{x | ~(H x = vec 0)})
       ==> smooth_on (:real^M) (\z. frechet_derivative H (at z) e) /\
           compact(closure{z | ~(frechet_derivative H (at z) e = vec 0)})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z:real^M. frechet_derivative (H:real^M->real^N) (at z) e =
        vsum(1..dimindex(:M)) (\j. e$j % higher_partial [j] H z)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `(H:real^M->real^N) differentiable (at z)` ASSUME_TAC THENL
       [MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `(:real^M)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
        ASM_SIMP_TAC[FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_VSUM_UNIV THEN REWRITE_TAC[FINITE_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      MATCH_MP_TAC SMOOTH_ON_CMUL_UNIV THEN REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
      ASM_REWRITE_TAC[ALL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [COMPACT_CLOSURE] o
      check (is_comb o concl)) THEN
    REWRITE_TAC[COMPACT_CLOSURE] THEN
    DISCH_THEN(MP_TAC o MATCH_MP BOUNDED_CLOSURE) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] BOUNDED_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:real^M` THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`H:real^M->real^N`]
      HIGHER_PARTIAL_EQ_0_OUTSIDE_CLOSURE_SUPPORT) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `~((y:real^M) IN
      closure {x | ~((H:real^M->real^N) x = vec 0)})`)]) THEN
    REWRITE_TAC[VECTOR_MUL_RZERO; VSUM_0]) in
  let INTEGRAL_SLICE_COORD_MUL_DERIVATIVE = prove
   (`!(K:real^N->complex) (y0:real^N) (J:real^M->real^N) i k.
       smooth_on (:real^N) K /\ compact(closure{y | ~(K y = Cx(&0))}) /\
       linear J /\ (!v. norm(J v) = norm v) /\ (!v. (y0 + J v)$k = v$i) /\
       1 <= i /\ i <= dimindex(:M)
       ==> integral (:real^M)
             (\v. v$i % frechet_derivative K (at (y0 + J v)) (J(basis i))) =
           --integral (:real^M) (\v. K(y0 + J v))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(J:real^M->real^N)(basis i)$k = &1` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `basis i:real^M`) THEN
      FIRST_ASSUM(MP_TAC o SPEC `vec 0:real^M`) THEN
      REWRITE_TAC[MATCH_MP LINEAR_0 (ASSUME `linear(J:real^M->real^N)`)] THEN
      SIMP_TAC[VECTOR_ADD_COMPONENT; VEC_COMPONENT; BASIS_COMPONENT;
               VECTOR_ADD_RID; ASSUME `1 <= i`; ASSUME `i <= dimindex(:M)`] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:real^N. frechet_derivative (\y. y$k % (K:real^N->complex) y) (at y) =
                 (\h. y$k % frechet_derivative K (at y) h + h$k % K y)`
    (LABEL_TAC "S2") THENL
     [GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT
       THEN
      MP_TAC(ISPECL [`\y:real^N. y$k`; `\h:real^N. h$k`; `K:real^N->complex`;
                     `frechet_derivative (K:real^N->complex) (at y)`;
                       `y:real^N`]
        HAS_DERIVATIVE_MUL_AT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
        REWRITE_TAC[LINEAR_LIFT_COMPONENT];
        REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
        MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `(:real^N)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `smooth_on (:real^N) (\y. y$k % (K:real^N->complex) y) /\
      compact(closure{y | ~(y$k % (K:real^N->complex) y = Cx(&0))})`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_ON_COMPONENT_MUL_UNIV THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[COMPACT_CLOSURE] THEN
        MATCH_MP_TAC BOUNDED_SUBSET THEN
        EXISTS_TAC `closure{y | ~((K:real^N->complex) y = Cx(&0))}` THEN
        ASM_SIMP_TAC[COMPACT_IMP_BOUNDED] THEN
        MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `{y | ~((K:real^N->complex) y = Cx(&0))}` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
          REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MESON_TAC[VECTOR_MUL_RZERO];
          REWRITE_TAC[CLOSURE_SUBSET]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\v:real^M. v$i % frechet_derivative (K:real^N->complex) (at (y0 + J v))
                           (J(basis i))) =
      (\v. frechet_derivative (\y. y$k % K y) (at (y0 + J v)) (J(basis i)) -
           K(y0 + J v))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      REMOVE_THEN "S2" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[VECTOR_MUL_LID] THEN VECTOR_ARITH_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "S2" (K ALL_TAC) THEN
    MP_TAC(ISPECL [`\y:real^N. y$k % (K:real^N->complex) y`; `y0:real^N`;
                   `J:real^M->real^N`; `basis i:real^M`]
      INTEGRAL_SLICE_FRECHET_DERIVATIVE_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`\v:real^M. frechet_derivative (\y. y$k % (K:real^N->complex) y)
                    (at (y0 + J v)) (J(basis i))`;
      `\v:real^M. (K:real^N->complex)(y0 + J v)`; `(:real^M)`] INTEGRAL_SUB)
        THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`\y:real^N. frechet_derivative (\y. y$k % (K:real^N->complex) y) (at
           y)
                        ((J:real^M->real^N)(basis i))`;
          `y0:real^N`; `J:real^M->real^N`] SMOOTH_COMPACT_SLICE_INTEGRABLE) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`\y:real^N. y$k % (K:real^N->complex) y`;
                       `(J:real^M->real^N)(basis i)`]
          SMOOTH_COMPACT_FRECHET_DERIVATIVE_DIR) THEN
        ASM_REWRITE_TAC[COMPLEX_VEC_0];
        MP_TAC(ISPECL [`K:real^N->complex`; `y0:real^N`; `J:real^M->real^N`]
          SMOOTH_COMPACT_SLICE_INTEGRABLE) THEN
        ASM_REWRITE_TAC[COMPLEX_VEC_0]];
      DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING) in
  let INTEGRAL_SLICE_DIVERGENCE_2 = prove
   (`!(K:real^N->complex) (y0:real^N) (J:real^2->real^N) k1 k2.
       smooth_on (:real^N) K /\ compact(closure{y | ~(K y = Cx(&0))}) /\
       linear J /\ (!v. norm(J v) = norm v) /\
       (!v. (y0 + J v)$k1 = v$1) /\ (!v. (y0 + J v)$k2 = v$2)
       ==> (\v. frechet_derivative K (at (y0 + J v)) (J v))
             integrable_on (:real^2) /\
           integral (:real^2) (\v. frechet_derivative K (at (y0 + J v)) (J v)) =
           --(Cx(&2) * integral (:real^2) (\v. K(y0 + J v)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!(G:real^N->complex) (i:num) (k:num).
        smooth_on (:real^N) G /\ compact(closure{y | ~(G y = Cx(&0))}) /\
        (!v. (y0 + (J:real^2->real^N) v)$k = v$i)
        ==> (\v:real^2. v$i % G(y0 + J v)) integrable_on (:real^2)`
    (LABEL_TAC "HI") THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\v:real^2. v$i % (G:real^N->complex)(y0 + J v)) =
                    (\v. (\y. y$k % G y) (y0 + J v))` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_COMPACT_SLICE_INTEGRABLE THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_ON_COMPONENT_MUL_UNIV THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[COMPACT_CLOSURE] THEN MATCH_MP_TAC BOUNDED_SUBSET THEN
        EXISTS_TAC `closure{y | ~((G:real^N->complex) y = Cx(&0))}` THEN
        ASM_SIMP_TAC[COMPACT_IMP_BOUNDED] THEN
        MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `{y | ~((G:real^N->complex) y = Cx(&0))}` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
          REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MESON_TAC[VECTOR_MUL_RZERO];
          REWRITE_TAC[CLOSURE_SUBSET]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:real^2. (J:real^2->real^N) v = v$1 % J(basis 1) + v$2 % J(basis 2)`
    (LABEL_TAC "JX") THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `v:real^2 = v$1 % basis 1 + v$2 % basis 2`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
                 VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH] THEN
        REAL_ARITH_TAC;
        ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:real^2. frechet_derivative (K:real^N->complex) (at (y0 + J v)) (J v) =
         v$1 % frechet_derivative K (at (y0 + J v)) (J(basis 1)) +
         v$2 % frechet_derivative K (at (y0 + J v)) (J(basis 2))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      REMOVE_THEN "JX" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
        THEN
      SUBGOAL_THEN
       `linear(frechet_derivative (K:real^N->complex) (at (y0 + J(v:real^2))))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN
        MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `(:real^N)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
        ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL]];
      ALL_TAC] THEN
    REMOVE_THEN "JX" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `(\v:real^2. v$1 % frechet_derivative (K:real^N->complex)
                           (at (y0 + J v)) ((J:real^2->real^N)(basis 1)))
        integrable_on (:real^2) /\
      (\v:real^2. v$2 % frechet_derivative (K:real^N->complex)
                           (at (y0 + J v)) ((J:real^2->real^N)(basis 2)))
        integrable_on (:real^2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "HI" (MP_TAC o ISPECL
         [`\y:real^N. frechet_derivative (K:real^N->complex) (at y)
                        ((J:real^2->real^N)(basis 1))`; `1:num`; `k1:num`]) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`K:real^N->complex`; `(J:real^2->real^N)(basis 1)`]
          SMOOTH_COMPACT_FRECHET_DERIVATIVE_DIR) THEN
        ASM_REWRITE_TAC[COMPLEX_VEC_0];
        USE_THEN "HI" (MP_TAC o ISPECL
         [`\y:real^N. frechet_derivative (K:real^N->complex) (at y)
                        ((J:real^2->real^N)(basis 2))`; `2:num`; `k2:num`]) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`K:real^N->complex`; `(J:real^2->real^N)(basis 2)`]
          SMOOTH_COMPACT_FRECHET_DERIVATIVE_DIR) THEN
        ASM_REWRITE_TAC[COMPLEX_VEC_0]];
      ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC]
      THEN
    MP_TAC(ISPECL
     [`\v:real^2. v$1 % frechet_derivative (K:real^N->complex)
                           (at (y0 + J v)) ((J:real^2->real^N)(basis 1))`;
      `\v:real^2. v$2 % frechet_derivative (K:real^N->complex)
                           (at (y0 + J v)) ((J:real^2->real^N)(basis 2))`;
      `(:real^2)`] INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`K:real^N->complex`; `y0:real^N`; `J:real^2->real^N`;
                   `1:num`; `k1:num`] INTEGRAL_SLICE_COORD_MUL_DERIVATIVE) THEN
    MP_TAC(ISPECL [`K:real^N->complex`; `y0:real^N`; `J:real^2->real^N`;
                   `2:num`; `k2:num`] INTEGRAL_SLICE_COORD_MUL_DERIVATIVE) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC COMPLEX_RING) in
  let INTEGRAL_SLICE_EULER_FIELD_2 = prove
   (`!(K:real^N->complex) (y0:real^N) (J:real^2->real^N) (a:real^N) (b:real^N)
      (s1:real) (s2:real) k1 k2.
       smooth_on (:real^N) K /\ compact(closure{y | ~(K y = Cx(&0))}) /\
       linear J /\ (!v. norm(J v) = norm v) /\
       (!v. (y0 + J v)$k1 = v$1) /\ (!v. (y0 + J v)$k2 = v$2)
       ==> integral (:real^2)
             (\v. frechet_derivative K (at (y0 + J v)) (s1 % a - J v - s2 % b))
               =
           Cx s1 * integral (:real^2) (\v. frechet_derivative K (at (y0 + J v))
             a) -
           Cx s2 * integral (:real^2) (\v. frechet_derivative K (at (y0 + J v))
             b) +
           Cx(&2) * integral (:real^2) (\v. K(y0 + J v))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`K:real^N->complex`; `y0:real^N`; `J:real^2->real^N`;
                   `k1:num`; `k2:num`] INTEGRAL_SLICE_DIVERGENCE_2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c:real^N. (\v:real^2. frechet_derivative (K:real^N->complex)
                               (at (y0 + J v)) c) integrable_on (:real^2)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`\y:real^N. frechet_derivative (K:real^N->complex) (at y)
        c`;
                     `y0:real^N`; `J:real^2->real^N`]
        SMOOTH_COMPACT_SLICE_INTEGRABLE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`K:real^N->complex`; `c:real^N`]
        SMOOTH_COMPACT_FRECHET_DERIVATIVE_DIR) THEN
      ASM_REWRITE_TAC[COMPLEX_VEC_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:real^2. frechet_derivative (K:real^N->complex) (at (y0 + J v))
                   (s1 % a - J v - s2 % b) =
                 s1 % frechet_derivative K (at (y0 + J v)) a -
                 frechet_derivative K (at (y0 + J v)) (J v) -
                 s2 % frechet_derivative K (at (y0 + J v)) b`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      SUBGOAL_THEN
       `linear(frechet_derivative (K:real^N->complex) (at (y0 + J(v:real^2))))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN
        MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `(:real^N)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
        ASM_SIMP_TAC[LINEAR_SUB; LINEAR_CMUL]];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    SUBGOAL_THEN
     `Cx s1 * integral (:real^2)
                (\v. frechet_derivative (K:real^N->complex) (at (y0 + J v)) a) -
      Cx s2 * integral (:real^2) (\v. frechet_derivative K (at (y0 + J v)) b) +
      Cx(&2) * integral (:real^2) (\v. K(y0 + J v)) =
      (s1 % integral (:real^2) (\v. frechet_derivative K (at (y0 + J v)) a) -
       integral (:real^2) (\v. frechet_derivative K (at (y0 + J v)) (J v))) -
      s2 % integral (:real^2) (\v. frechet_derivative K (at (y0 + J v)) b)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_CMUL] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_INTEGRAL_CMUL; ALL_TAC];
      MATCH_MP_TAC HAS_INTEGRAL_CMUL] THEN
    REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN ASM_REWRITE_TAC[]) in
  let INTEGRAL_SLICE_HALF_WIRTINGER_ZERO = prove
   (`!(Q:real^N->complex) (y0:real^N) (J:real^M->real^N) (p:real^M) (q:real^M).
       smooth_on (:real^N) Q /\ compact(closure{y | ~(Q y = Cx(&0))}) /\
       linear J /\ (!v. norm(J v) = norm v)
       ==> integral (:real^M)
             (\v. Cx(&1 / &2) *
                  (frechet_derivative Q (at (y0 + J v)) (J p) -
                   ii * frechet_derivative Q (at (y0 + J v)) (J q))) =
           Cx(&0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!c:real^N. (\v:real^M. frechet_derivative (Q:real^N->complex)
                               (at (y0 + J v)) c) integrable_on (:real^M)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`\y:real^N. frechet_derivative (Q:real^N->complex) (at y)
        c`;
                     `y0:real^N`; `J:real^M->real^N`]
        SMOOTH_COMPACT_SLICE_INTEGRABLE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`Q:real^N->complex`; `c:real^N`]
        SMOOTH_COMPACT_FRECHET_DERIVATIVE_DIR) THEN
      ASM_REWRITE_TAC[COMPLEX_VEC_0];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    SUBGOAL_THEN
     `Cx(&0) =
      Cx(&1 / &2) *
      (integral (:real^M)
         (\v. frechet_derivative (Q:real^N->complex) (at (y0 + J v)) (J p)) -
       ii * integral (:real^M)
              (\v. frechet_derivative Q (at (y0 + J v)) ((J:real^M->real^N)
                q)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_SLICE_FRECHET_DERIVATIVE_ZERO] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
    MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL] THEN
    REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN ASM_REWRITE_TAC[]) in
  let SLICE_EULER_DERIVATIVE_8 = prove
   (`!(K:real^8->complex) (X1:real^8->real^8) (s1:real) (s2:real).
       smooth_on (:real^8) K /\ compact(closure{y | ~(K y = Cx(&0))}) /\
       (!z:real^8. X1 z = vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
                                 --(z$8)])
       ==> Cx s1 * vector_derivative
                     (\t:real^1. integral (:real^2)
                        (\v:real^2. K(vector[drop t;&0;v$1;v$2;&0;&0;s2;&0])))
                     (at (lift s1)) -
           Cx s2 * vector_derivative
                     (\t:real^1. integral (:real^2)
                        (\v:real^2. K(vector[s1;&0;v$1;v$2;&0;&0;drop t;&0])))
                     (at (lift s2)) =
           integral (:real^2)
             (\v:real^2. frechet_derivative K
                  (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))
                  (X1(vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))) -
           Cx(&2) * integral (:real^2)
                      (\v:real^2. K(vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (fun th ->
        SUBGOAL_THEN
         `!v:real^2. (X1:real^8->real^8)
                       (vector[s1;&0;v$1;v$2;&0;&0;s2;&0]) =
                     s1 % basis 1 - vector[&0;&0;v$1;v$2;&0;&0;&0;&0] -
                     s2 % (basis 7:real^8)`
        ASSUME_TAC THENL
         [GEN_TAC THEN REWRITE_TAC[th] THEN
          SIMP_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
                   VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                   VECTOR_SUB_COMPONENT; BASIS_COMPONENT; ARITH] THEN
          REAL_ARITH_TAC;
          ALL_TAC]))) THEN
    SUBGOAL_THEN
     `(!(t:real) (v:real^2).
         vector[&0;&0;&0;&0;&0;&0;s2;&0] + t % basis 1 +
         vector[&0;&0;v$1;v$2;&0;&0;&0;&0] =
         vector[t;&0;v$1;v$2;&0;&0;s2;&0]:real^8) /\
      (!(t:real) (v:real^2).
         vector[s1;&0;&0;&0;&0;&0;&0;&0] + t % basis 7 +
         vector[&0;&0;v$1;v$2;&0;&0;&0;&0] =
         vector[s1;&0;v$1;v$2;&0;&0;t;&0]:real^8) /\
      (!v:real^2.
         vector[s1;&0;&0;&0;&0;&0;s2;&0] + vector[&0;&0;v$1;v$2;&0;&0;&0;&0] =
         vector[s1;&0;v$1;v$2;&0;&0;s2;&0]:real^8)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
      SIMP_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
               VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT;
               ARITH] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`s1:real`; `s2:real`] SLICE_J8_PROPS) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `vector_derivative
        (\t:real^1. integral (:real^2)
           (\v:real^2. (K:real^8->complex)
                         (vector[drop t;&0;v$1;v$2;&0;&0;s2;&0])))
        (at (lift s1)) =
      integral (:real^2)
        (\v:real^2. frechet_derivative K
                      (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0])) (basis 1))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
      MP_TAC(ISPECL [`K:real^8->complex`;
                     `vector[&0;&0;&0;&0;&0;&0;s2;&0]:real^8`;
                     `basis 1:real^8`;
                     `\v:real^2. vector[&0;&0;v$1;v$2;&0;&0;&0;&0]:real^8`;
                     `lift s1`] HAS_VECTOR_DERIVATIVE_SLICE_INTEGRAL) THEN
      ASM_SIMP_TAC[LIFT_DROP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `vector_derivative
        (\t:real^1. integral (:real^2)
           (\v:real^2. (K:real^8->complex)
                         (vector[s1;&0;v$1;v$2;&0;&0;drop t;&0])))
        (at (lift s2)) =
      integral (:real^2)
        (\v:real^2. frechet_derivative K
                      (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0])) (basis 7))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
      MP_TAC(ISPECL [`K:real^8->complex`;
                     `vector[s1;&0;&0;&0;&0;&0;&0;&0]:real^8`;
                     `basis 7:real^8`;
                     `\v:real^2. vector[&0;&0;v$1;v$2;&0;&0;&0;&0]:real^8`;
                     `lift s2`] HAS_VECTOR_DERIVATIVE_SLICE_INTEGRAL) THEN
      ASM_SIMP_TAC[LIFT_DROP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K:real^8->complex`;
                   `vector[s1;&0;&0;&0;&0;&0;s2;&0]:real^8`;
                   `\v:real^2. vector[&0;&0;v$1;v$2;&0;&0;&0;&0]:real^8`;
                   `basis 1:real^8`; `basis 7:real^8`; `s1:real`; `s2:real`;
                   `3:num`; `4:num`] INTEGRAL_SLICE_EULER_FIELD_2) THEN
    ASM_SIMP_TAC[VECTOR_8_LOCAL] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONV_TAC COMPLEX_RING) in
  let SQRT_TORUS_EULER_STEP =
    let SQRT_CHAIN_CMUL = prove
     (`!(b:real) (Q:real->complex) (Q':real->complex).
         &0 < b /\
         (!s:real. ((\t:real^1. Q(drop t)) has_vector_derivative Q' s)
                   (at (lift s)))
         ==> Cx b * vector_derivative (\t:real^1. Q(sqrt(drop t))) (at (lift b))
           =
             Cx(&1 / &2) * Cx(sqrt b) * Q'(sqrt b)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `((\t:real^1. (Q:real->complex)(sqrt(drop t))) has_vector_derivative
         (inv(&2 * sqrt b) % (Q':real->complex)(sqrt b))) (at (lift b))`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `(\t:real^1. (Q:real->complex)(sqrt(drop t))) =
          (\t:real^1. Q(drop t)) o (lift o sqrt o drop)`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
        SUBGOAL_THEN `inv(&2 * sqrt b) = drop(lift(inv(&2 * sqrt b)))`
        SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
        MATCH_MP_TAC VECTOR_DIFF_CHAIN_AT THEN CONJ_TAC THENL
         [REWRITE_TAC[GSYM HAS_REAL_VECTOR_DERIVATIVE_AT] THEN
          MATCH_MP_TAC HAS_REAL_DERIVATIVE_SQRT THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[o_THM; LIFT_DROP]];
        ALL_TAC] THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP VECTOR_DERIVATIVE_AT) THEN
      REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC(REAL_FIELD
       `&0 < (s:real) /\ s pow 2 = (b:real) ==> b * inv(&2 * s) = &1 / &2 * s`)
         THEN
      ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]) in
    prove
     (`!(H:real->real->complex) (P1:real->real->complex)
        (P2:real->real->complex) (b1:real) (b2:real).
         (!s1 s2. ((\t:real^1. H (drop t) s2) has_vector_derivative P1 s1 s2)
                  (at (lift s1))) /\
         (!s1 s2. ((\t:real^1. H s1 (drop t)) has_vector_derivative P2 s1 s2)
                  (at (lift s2))) /\
         &0 < b1 /\ &0 < b2
         ==> Cx b1 * vector_derivative (\t:real^1. H (sqrt(drop t)) (sqrt b2))
                       (at (lift b1)) -
             Cx b2 * vector_derivative (\t:real^1. H (sqrt b1) (sqrt(drop t)))
                       (at (lift b2)) =
             Cx(&1 / &2) *
             (Cx(sqrt b1) * P1 (sqrt b1) (sqrt b2) -
              Cx(sqrt b2) * P2 (sqrt b1) (sqrt b2))`,
      REPEAT STRIP_TAC THEN
      MP_TAC(BETA_RULE(ISPECL [`b1:real`; `\s:real. (H:real->real->complex) s
        (sqrt b2)`;
                               `\s:real. (P1:real->real->complex) s (sqrt b2)`]
                        SQRT_CHAIN_CMUL)) THEN
      MP_TAC(BETA_RULE(ISPECL [`b2:real`; `\s:real. (H:real->real->complex)
        (sqrt b1) s`;
                               `\s:real. (P2:real->real->complex) (sqrt b1) s`]
                        SQRT_CHAIN_CMUL)) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT(DISCH_THEN SUBST1_TAC) THEN CONV_TAC COMPLEX_RING) in
  let SQRT_TORUS_EULER_SQ =
    prove
     (`!(H:real->real->complex) (P1:real->real->complex)
        (P2:real->real->complex) (E:real->real->complex)
        (R1:real->real->complex) (R2:real->real->complex) (a1:real) (a2:real).
         (!s1 s2. ((\t:real^1. H (drop t) s2) has_vector_derivative P1 s1 s2)
                  (at (lift s1))) /\
         (!s1 s2. ((\t:real^1. H s1 (drop t)) has_vector_derivative P2 s1 s2)
                  (at (lift s2))) /\
         (!s1 s2. Cx s1 * P1 s1 s2 - Cx s2 * P2 s1 s2 = E s1 s2) /\
         (!s1 s2. ((\t:real^1. E (drop t) s2) has_vector_derivative R1 s1 s2)
                  (at (lift s1))) /\
         (!s1 s2. ((\t:real^1. E s1 (drop t)) has_vector_derivative R2 s1 s2)
                  (at (lift s2))) /\
         &0 < a1 /\ &0 < a2
         ==> torus_euler_sq (\b1 b2. H (sqrt b1) (sqrt b2)) a1 a2 =
             Cx(&1 / &4) *
             (Cx(sqrt a1) * R1 (sqrt a1) (sqrt a2) -
              Cx(sqrt a2) * R2 (sqrt a1) (sqrt a2))`,
      REPEAT STRIP_TAC THEN
      ABBREV_TAC `DD = \(q:real->real->complex) (b1:real) (b2:real).
         Cx b1 * vector_derivative (\t:real^1. q (drop t) b2) (at (lift b1)) -
         Cx b2 * vector_derivative (\t:real^1. q b1 (drop t)) (at (lift b2))`
           THEN
      SUBGOAL_THEN `!q:real->real->complex. torus_euler_sq q a1 a2 =
        (DD:(real->real->complex)->real->real->complex) (DD q) a1 a2`
        (fun th -> REWRITE_TAC[th]) THENL
       [EXPAND_TAC "DD" THEN REWRITE_TAC[torus_euler_sq; LET_DEF; LET_END_DEF];
         ALL_TAC] THEN
      SUBGOAL_THEN `!(g:real->real->complex) (h:real->real->complex).
          (!b1 b2. &0 < b1 /\ &0 < b2 ==> g b1 b2 = h b1 b2)
          ==> (!b1 b2. &0 < b1 /\ &0 < b2 ==>
            (DD:(real->real->complex)->real->real->complex) g b1 b2 = DD h b1
              b2)`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN EXPAND_TAC "DD" THEN REWRITE_TAC[] THEN
        BINOP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC VECTOR_DERIVATIVE_LOCAL_EQ
          THENL
         [EXISTS_TAC `b1:real`; EXISTS_TAC `b2:real`] THEN
        ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `y:real^1` THEN REWRITE_TAC[DIST_REAL; GSYM drop; LIFT_DROP]
          THEN
          DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!b1 b2. &0 < b1 /\ &0 < b2
                ==> (DD:(real->real->complex)->real->real->complex)
                      (\b1 b2. H (sqrt b1) (sqrt b2)) b1 b2 =
                    (\b1 b2. Cx(&1 / &2) * E (sqrt b1) (sqrt b2)) b1 b2`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN EXPAND_TAC "DD" THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`H:real->real->complex`; `P1:real->real->complex`;
                       `P2:real->real->complex`; `b1:real`; `b2:real`]
          SQRT_TORUS_EULER_STEP) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> FIRST_X_ASSUM(fun th1 ->
        MP_TAC(SPECL [`a1:real`; `a2:real`] (MATCH_MP th1 th)))) THEN
      ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
      EXPAND_TAC "DD" THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`\s1 s2. Cx(&1 / &2) * (E:real->real->complex) s1 s2`;
                     `\s1 s2. Cx(&1 / &2) * (R1:real->real->complex) s1 s2`;
                     `\s1 s2. Cx(&1 / &2) * (R2:real->real->complex) s1 s2`;
                     `a1:real`; `a2:real`] SQRT_TORUS_EULER_STEP) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM COMPLEX_CMUL] THEN
        CONJ_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC
          HAS_VECTOR_DERIVATIVE_CMUL THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `Cx(&1 / &4) = Cx(&1 / &2) * Cx(&1 / &2)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM CX_MUL] THEN AP_TERM_TAC THEN
        CONV_TAC REAL_RAT_REDUCE_CONV;
        CONV_TAC COMPLEX_RING]) in
  let FRECHET_DERIVATIVE_CURVE_CONST_ZERO = prove
   (`!(G:real^N->complex) (gam:real^1->real^N) (t0:real^1) (v:real^N).
       smooth_on (:real^N) G /\ (gam has_vector_derivative v) (at t0) /\
       (!t:real^1. G(gam t) = G(gam t0))
       ==> frechet_derivative G (at (gam t0)) v = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(G:real^N->complex) differentiable (at ((gam:real^1->real^N)
      t0))`
    MP_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^N)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ALL_TAC] THEN
    REWRITE_TAC[FRECHET_DERIVATIVE_WORKS] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      (fst(strip_comb(concl th)) =
        `(has_vector_derivative):(real^1->real^N)->real^N->(real^1)net->bool`)))
          THEN
    REWRITE_TAC[has_vector_derivative] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th1 -> FIRST_ASSUM(fun th2 ->
      MP_TAC(MATCH_MP DIFF_CHAIN_AT (CONJ th1 th2)))) THEN
    SUBGOAL_THEN `(G:real^N->complex) o (gam:real^1->real^N) = (\t. G(gam t0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C CONJ
     (ISPECL [`(G:real^N->complex)((gam:real^1->real^N) t0)`; `at(t0:real^1)`]
        HAS_DERIVATIVE_CONST)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP FRECHET_DERIVATIVE_UNIQUE_AT) THEN
    DISCH_THEN(MP_TAC o C AP_THM `lift(&1)`) THEN
    REWRITE_TAC[o_THM; LIFT_DROP; VECTOR_MUL_LID; COMPLEX_VEC_0] THEN
    DISCH_THEN ACCEPT_TAC) in
  let RIGHT_DIAG_INVARIANT_DERIVATIVE_ZERO = prove
   (`!(G:real^8->complex) (rd:complex->real^8->real^8).
       smooth_on (:real^8) G /\
       (!w y. rd w y =
          vector[Re(w * complex(y$1,y$2)); Im(w * complex(y$1,y$2));
                 Re(cnj w * complex(y$3,y$4)); Im(cnj w * complex(y$3,y$4));
                 Re(w * complex(y$5,y$6)); Im(w * complex(y$5,y$6));
                 Re(cnj w * complex(y$7,y$8)); Im(cnj w * complex(y$7,y$8))]) /\
       (!a z. norm a = &1 ==> G(rd a z) = G z)
       ==> !y. frechet_derivative G (at y)
                 (vector[--(y$2); y$1; y$4; --(y$3); --(y$6); y$5; y$8;
                         --(y$7)]) = Cx(&0)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "rd") (LABEL_TAC "inv"))) THEN
    X_GEN_TAC `y:real^8` THEN
    SUBGOAL_THEN
     `(rd:complex->real^8->real^8) (Cx(&1)) y = y /\
      rd ii y = vector[--(y$2); y$1; y$4; --(y$3); --(y$6); y$5; y$8;
                       --(y$7)] /\
      (!c:real. rd (c % ii) y = c % rd ii y) /\
      linear (\w:complex. rd w y)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[linear] THEN BETA_TAC THEN
      REMOVE_THEN "rd" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
                  VECTOR_8_LOCAL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                  complex_mul; RE; IM; RE_ADD; IM_ADD; RE_CMUL; IM_CMUL;
                  RE_CNJ; IM_CNJ; RE_CX; IM_CX; RE_II; IM_II] THEN
      REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REAL_ARITH_TAC;
      REMOVE_THEN "rd" (K ALL_TAC)] THEN
    SUBGOAL_THEN
     `((\t:real^1. cexp(ii * Cx(drop t))) has_vector_derivative ii)
      (at (lift(&0)))`
    ASSUME_TAC THENL
     [MP_TAC(BETA_RULE(INST [`\z:complex. cexp(ii * z)`,`f:complex->complex`;
                             `ii`,`f':complex`; `lift(&0)`,`a:real^1`]
                        HAS_VECTOR_DERIVATIVE_REAL_COMPLEX)) THEN
      DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
      COMPLEX_DIFF_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO; CEXP_0] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((\t:real^1. (rd:complex->real^8->real^8) (cexp(ii * Cx(drop t))) y)
       has_vector_derivative rd ii y) (at (lift(&0)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\t:real^1. cexp(ii * Cx(drop t))`;
                     `\w:complex. (rd:complex->real^8->real^8) w y`;
                     `\x:real^1. drop x % ii`;
                     `\w:complex. (rd:complex->real^8->real^8) w y`;
                     `lift(&0)`] DIFF_CHAIN_AT) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[GSYM has_vector_derivative] THEN FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN FIRST_ASSUM ACCEPT_TAC];
        REWRITE_TAC[has_vector_derivative; o_DEF] THEN BETA_TAC THEN
        REWRITE_TAC[ASSUME `!c:real. (rd:complex->real^8->real^8) (c % ii) y =
                                     c % rd ii y`]];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`G:real^8->complex`;
      `\t:real^1. (rd:complex->real^8->real^8) (cexp(ii * Cx(drop t))) y`;
      `lift(&0)`; `(rd:complex->real^8->real^8) ii y`]
     FRECHET_DERIVATIVE_CURVE_CONST_ZERO)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `t:real^1` THEN
        REWRITE_TAC[LIFT_DROP; COMPLEX_MUL_RZERO; CEXP_0;
                    ASSUME `(rd:complex->real^8->real^8) (Cx(&1)) y = y`] THEN
        REMOVE_THEN "inv" MATCH_MP_TAC THEN REWRITE_TAC[NORM_CEXP_II]];
      REWRITE_TAC[LIFT_DROP; COMPLEX_MUL_RZERO; CEXP_0;
                  ASSUME `(rd:complex->real^8->real^8) (Cx(&1)) y = y`;
                  ASSUME `(rd:complex->real^8->real^8) ii y =
                          vector[--(y$2); y$1; y$4; --(y$3); --(y$6); y$5; y$8;
                                 --(y$7)]`]]) in
  let SU2_RIGHT_DIAG_COORDS_INVARIANT = prove
   (`!(w:complex^2^2->complex) (G:real^8->complex) (rd:complex->real^8->real^8).
       su2_bi_invariant w /\
       (!z. w(ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                        (complex(z$5,z$6)) (complex(z$7,z$8))) = G z) /\
       (!u y. rd u y =
          vector[Re(u * complex(y$1,y$2)); Im(u * complex(y$1,y$2));
                 Re(cnj u * complex(y$3,y$4)); Im(cnj u * complex(y$3,y$4));
                 Re(u * complex(y$5,y$6)); Im(u * complex(y$5,y$6));
                 Re(cnj u * complex(y$7,y$8)); Im(cnj u * complex(y$7,y$8))])
       ==> !a z. norm a = &1 ==> G(rd a z) = G z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC BINOP_CONV [GSYM th]) THEN
    ASM_REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`Cx(&1)`; `Cx(&0)`; `a:complex`; `Cx(&0)`;
      `ring_mat2 (complex((z:real^8)$1,z$2)) (complex(z$3,z$4))
                 (complex(z$5,z$6)) (complex(z$7,z$8))`] o
     REWRITE_RULE[su2_bi_invariant]) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV; CNJ_CX] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN CONV_TAC COMPLEX_RING) in
  let SU2_RIGHT_DIAG_H_DERIVATIVES_ZERO = prove
   (`!(w:complex^2^2->complex) (G:real^8->complex).
       smooth_compact_gl2c w /\ su2_bi_invariant w /\
       (!z. w(ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                        (complex(z$5,z$6)) (complex(z$7,z$8))) = G z)
       ==> (!y. frechet_derivative G (at y)
                  (vector[--(y$2); y$1; y$4; --(y$3); --(y$6); y$5; y$8;
                          --(y$7)]) = Cx(&0)) /\
           (!y. frechet_derivative
                  (\z. frechet_derivative G (at z)
                         (vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
                                 --(z$8)])) (at y)
                  (vector[--(y$2); y$1; y$4; --(y$3); --(y$6); y$5; y$8;
                          --(y$7)]) = Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?rd:complex->real^8->real^8. !u y. rd u y =
          vector[Re(u * complex(y$1,y$2)); Im(u * complex(y$1,y$2));
                 Re(cnj u * complex(y$3,y$4)); Im(cnj u * complex(y$3,y$4));
                 Re(u * complex(y$5,y$6)); Im(u * complex(y$5,y$6));
                 Re(cnj u * complex(y$7,y$8)); Im(cnj u * complex(y$7,y$8))]`
    (X_CHOOSE_THEN `rd:complex->real^8->real^8` (LABEL_TAC "rd")) THENL
     [EXISTS_TAC `\(u:complex) (y:real^8).
          (vector[Re(u * complex(y$1,y$2)); Im(u * complex(y$1,y$2));
                 Re(cnj u * complex(y$3,y$4)); Im(cnj u * complex(y$3,y$4));
                 Re(u * complex(y$5,y$6)); Im(u * complex(y$5,y$6));
                 Re(cnj u * complex(y$7,y$8)); Im(cnj u * complex(y$7,y$8))]
           :real^8)` THEN
      REPEAT GEN_TAC THEN BETA_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPEC `w:complex^2^2->complex` SMOOTH_COMPACT_GL2C_UNIV) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`w:complex^2^2->complex`; `G:real^8->complex`;
                   `rd:complex->real^8->real^8`]
      SU2_RIGHT_DIAG_COORDS_INVARIANT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "inv")]
       THEN
    SUBGOAL_THEN
     `!a:complex. linear((rd:complex->real^8->real^8) a) /\
        (!z:real^8.
           vector[(rd a z)$1; (rd a z)$2; --((rd a z)$3); --((rd a z)$4);
                  (rd a z)$5; (rd a z)$6; --((rd a z)$7); --((rd a z)$8)] =
           rd a (vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
                        --(z$8)]))`
    (LABEL_TAC "lc") THENL
     [GEN_TAC THEN REWRITE_TAC[linear] THEN
      USE_THEN "rd" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
                  VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                  VECTOR_NEG_COMPONENT; complex_mul; RE; IM; RE_CNJ; IM_CNJ]
                    THEN
      REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:real^8->complex`; `rd:complex->real^8->real^8`]
      RIGHT_DIAG_INVARIANT_DERIVATIVE_ZERO) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`G:real^8->complex`;
      `\z:real^8. vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
                         --(z$8)]:real^8`] SMOOTH_COMPACT_LINEAR_FIELD_GEN))
                           THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN REWRITE_TAC[linear] THEN BETA_TAC THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
                  VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                  VECTOR_NEG_COMPONENT] THEN
      REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REAL_ARITH_TAC;
      STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`\z:real^8. frechet_derivative (G:real^8->complex) (at z)
         (vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
           --(z$8)]:real^8)`;
      `rd:complex->real^8->real^8`] RIGHT_DIAG_INVARIANT_DERIVATIVE_ZERO) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        MAP_EVERY X_GEN_TAC [`a:complex`; `z:real^8`] THEN DISCH_TAC THEN
        BETA_TAC THEN
        USE_THEN "lc" (MP_TAC o SPEC `a:complex`) THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
        MP_TAC(ISPECL [`G:real^8->complex`; `(rd:complex->real^8->real^8) a`]
          FRECHET_DERIVATIVE_LINEAR_INVARIANT_GEN) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC;
            X_GEN_TAC `x:real^8` THEN USE_THEN "inv" MATCH_MP_TAC THEN
            FIRST_ASSUM ACCEPT_TAC];
          DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)])]];
      DISCH_TAC] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  let TWISTED_SPLIT_TRANSFORM_CENTRAL_SLICE = prove
   (`!(f:complex^2^2->complex) (a1:real) (a2:real).
       su2_bi_invariant f /\
       (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8))))
       continuous_on (:real^8) /\
       &0 < a1 /\ &0 < a2
       ==> twisted_split_transform f a1 a2 =
           integral (:complex)
             (\v:complex. Cx(&1 / (&2 * pi)) *
                integral (interval[lift(&0),lift(&2 * pi)])
                  (\ps. f(ring_mat2
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * Cx(sqrt a1))
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * v)
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * Cx(&0))
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * Cx(sqrt
                              a2)))))`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[twisted_split_transform] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:complex` THEN
    MATCH_MP_TAC SU2_AVERAGE_TWISTED_BI_INVARIANT THEN ASM_REWRITE_TAC[] THEN
    MP_TAC ROT8_EXISTS THEN
    DISCH_THEN(X_CHOOSE_THEN `rr:complex->real^8->real^8` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!w:complex. (f:complex^2^2->complex)
         (ring_mat2 (w * Cx(sqrt a1)) (w * v) (w * Cx(&0)) (w * Cx(sqrt a2))) =
       (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8))))
       ((rr:complex->real^8->real^8) w
          (vector[sqrt a1; &0; Re v; Im v; &0; &0; sqrt a2; &0]))`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX; GSYM CX_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MP_TAC(ISPECL
     [`\ps:real^1. (rr:complex->real^8->real^8)
                     (inv(cexp(Cx(drop ps) * ii)) pow 2)
                     (vector[sqrt a1; &0; Re v; Im v; &0; &0; sqrt a2; &0])`;
      `\x:real^8. (f:complex^2^2->complex)
                    (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8)))`;
      `interval[lift(&0),lift(&2 * pi)]`] CONTINUOUS_ON_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\ps:real^1. inv(cexp(Cx(drop ps) * ii)) pow 2`;
        `\w:complex. (rr:complex->real^8->real^8) w
                       (vector[sqrt a1; &0; Re v; Im v; &0; &0; sqrt a2; &0])`;
        `interval[lift(&0),lift(&2 * pi)]`] CONTINUOUS_ON_COMPOSE) THEN
      ASM_SIMP_TAC[o_DEF; LINEAR_CONTINUOUS_ON; ZC_UNIT_CONTINUOUS];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV]]) in
  let SLICE_PARTIALS_8 = prove
   (`!(K:real^8->complex).
       smooth_on (:real^8) K /\ compact(closure{y | ~(K y = Cx(&0))})
       ==> (!s1 s2.
              ((\t:real^1. integral (:real^2)
                  (\v:real^2. K(vector[drop t;&0;v$1;v$2;&0;&0;s2;&0])))
               has_vector_derivative
               integral (:real^2)
                 (\v:real^2. frechet_derivative K
                    (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0])) (basis 1)))
              (at (lift s1))) /\
           (!s1 s2.
              ((\t:real^1. integral (:real^2)
                  (\v:real^2. K(vector[s1;&0;v$1;v$2;&0;&0;drop t;&0])))
               has_vector_derivative
               integral (:real^2)
                 (\v:real^2. frechet_derivative K
                    (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0])) (basis 7)))
              (at (lift s2)))`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!(s1:real) (s2:real).
      (!(t:real) (v:real^2).
         vector[&0;&0;&0;&0;&0;&0;s2;&0] + t % basis 1 +
         vector[&0;&0;v$1;v$2;&0;&0;&0;&0] =
         vector[t;&0;v$1;v$2;&0;&0;s2;&0]:real^8) /\
      (!(t:real) (v:real^2).
         vector[s1;&0;&0;&0;&0;&0;&0;&0] + t % basis 7 +
         vector[&0;&0;v$1;v$2;&0;&0;&0;&0] =
         vector[s1;&0;v$1;v$2;&0;&0;t;&0]:real^8)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
      SIMP_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
               VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT;
               ARITH] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    (CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`s1:real`; `s2:real`] THEN
     MP_TAC(SPECL [`s1:real`; `s2:real`] SLICE_J8_PROPS) THEN STRIP_TAC) THENL
     [MP_TAC(ISPECL [`K:real^8->complex`;
                     `vector[&0;&0;&0;&0;&0;&0;s2;&0]:real^8`;
                     `basis 1:real^8`;
                     `\v:real^2. vector[&0;&0;v$1;v$2;&0;&0;&0;&0]:real^8`;
                     `lift s1`] HAS_VECTOR_DERIVATIVE_SLICE_INTEGRAL);
      MP_TAC(ISPECL [`K:real^8->complex`;
                     `vector[s1;&0;&0;&0;&0;&0;&0;&0]:real^8`;
                     `basis 7:real^8`;
                     `\v:real^2. vector[&0;&0;v$1;v$2;&0;&0;&0;&0]:real^8`;
                     `lift s2`] HAS_VECTOR_DERIVATIVE_SLICE_INTEGRAL)] THEN
    ASM_SIMP_TAC[LIFT_DROP]) in
  let SLICE_TORUS_EULER_SQ_8 = prove
   (`!(K:real^8->complex) (X1:real^8->real^8) (a1:real) (a2:real).
       smooth_on (:real^8) K /\ compact(closure{y | ~(K y = Cx(&0))}) /\
       (!z:real^8. X1 z = vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
                                 --(z$8)]) /\
       &0 < a1 /\ &0 < a2
       ==> torus_euler_sq
             (\b1 b2. integral (:real^2)
                (\v:real^2. K(vector[sqrt b1;&0;v$1;v$2;&0;&0;sqrt b2;&0])))
             a1 a2 =
           Cx(&1 / &4) *
           (integral (:real^2)
              (\v:real^2. frechet_derivative
                 (\z. frechet_derivative K (at z) (X1 z))
                 (at (vector[sqrt a1;&0;v$1;v$2;&0;&0;sqrt a2;&0]))
                 (X1(vector[sqrt a1;&0;v$1;v$2;&0;&0;sqrt a2;&0]))) -
            Cx(&4) *
            integral (:real^2)
              (\v:real^2. frechet_derivative K
                 (at (vector[sqrt a1;&0;v$1;v$2;&0;&0;sqrt a2;&0]))
                 (X1(vector[sqrt a1;&0;v$1;v$2;&0;&0;sqrt a2;&0]))) +
            Cx(&4) *
            integral (:real^2)
              (\v:real^2. K(vector[sqrt a1;&0;v$1;v$2;&0;&0;sqrt a2;&0])))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `linear(X1:real^8->real^8)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[linear; CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
                      VECTOR_8_LOCAL; VECTOR_ADD_COMPONENT;
                        VECTOR_MUL_COMPONENT;
                      VECTOR_NEG_COMPONENT] THEN
      REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K:real^8->complex`; `X1:real^8->real^8`]
      SMOOTH_COMPACT_LINEAR_FIELD_GEN) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[COMPLEX_VEC_0] THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[COMPLEX_VEC_0])] THEN
    SUBGOAL_THEN
     `!(Q:real^8->complex).
        smooth_on (:real^8) Q /\ compact(closure{y | ~(Q y = Cx(&0))})
        ==> !s1 s2.
              Cx s1 * integral (:real^2) (\v:real^2. frechet_derivative Q
                        (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0])) (basis 1)) -
              Cx s2 * integral (:real^2) (\v:real^2. frechet_derivative Q
                        (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0])) (basis 7)) =
              integral (:real^2) (\v:real^2. frechet_derivative Q
                        (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))
                        ((X1:real^8->real^8)
                           (vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))) -
              Cx(&2) * integral (:real^2)
                        (\v:real^2. Q(vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))`
    (LABEL_TAC "eul") THENL
     [GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`s1:real`; `s2:real`]
       THEN
      MP_TAC(ISPECL [`Q:real^8->complex`; `X1:real^8->real^8`; `s1:real`;
                     `s2:real`] SLICE_EULER_DERIVATIVE_8) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(ISPEC `Q:real^8->complex` SLICE_PARTIALS_8) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN (fun th -> REWRITE_TAC[MATCH_MP
        VECTOR_DERIVATIVE_AT (SPECL [`s1:real`; `s2:real`] th)]));
      ALL_TAC] THEN
    MP_TAC(ISPEC `K:real^8->complex` SLICE_PARTIALS_8) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(BETA_RULE(ISPEC
     `\z:real^8. frechet_derivative (K:real^8->complex) (at z) (X1 z)`
     SLICE_PARTIALS_8)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`\s1 s2. integral (:real^2)
         (\v:real^2. (K:real^8->complex)(vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))`;
      `\s1 s2. integral (:real^2) (\v:real^2. frechet_derivative
         (K:real^8->complex) (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0])) (basis
           1))`;
      `\s1 s2. integral (:real^2) (\v:real^2. frechet_derivative
         (K:real^8->complex) (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0])) (basis
           7))`;
      `\s1 s2. integral (:real^2) (\v:real^2. frechet_derivative
         (K:real^8->complex) (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))
         ((X1:real^8->real^8)(vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))) -
         Cx(&2) * integral (:real^2)
         (\v:real^2. (K:real^8->complex)(vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))`;
      `\s1 s2. integral (:real^2) (\v:real^2. frechet_derivative
         (\z:real^8. frechet_derivative (K:real^8->complex) (at z)
                       ((X1:real^8->real^8) z))
         (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0])) (basis 1)) -
         Cx(&2) * integral (:real^2) (\v:real^2. frechet_derivative
         (K:real^8->complex) (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0])) (basis
           1))`;
      `\s1 s2. integral (:real^2) (\v:real^2. frechet_derivative
         (\z:real^8. frechet_derivative (K:real^8->complex) (at z)
                       ((X1:real^8->real^8) z))
         (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0])) (basis 7)) -
         Cx(&2) * integral (:real^2) (\v:real^2. frechet_derivative
         (K:real^8->complex) (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0])) (basis
           7))`;
      `a1:real`; `a2:real`] SQRT_TORUS_EULER_SQ)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [USE_THEN "eul" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC; ALL_TAC] THEN
      REPEAT GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_CMUL] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THEN
      TRY(MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_CMUL) THEN
      FIRST_ASSUM MATCH_ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "eul" (MP_TAC o SPECL [`sqrt a1`; `sqrt a2`] o C MATCH_MP
     (CONJ (ASSUME `smooth_on (:real^8) (K:real^8->complex)`)
           (ASSUME `compact(closure{y | ~((K:real^8->complex) y = Cx(&0))})`)))
             THEN
    USE_THEN "eul" (MP_TAC o BETA_RULE o SPECL [`sqrt a1`; `sqrt a2`] o
     C MATCH_MP
     (CONJ (ASSUME `smooth_on (:real^8)
              (\z:real^8. frechet_derivative (K:real^8->complex) (at z)
                            ((X1:real^8->real^8) z))`)
           (ASSUME `compact(closure{z:real^8 | ~(frechet_derivative
              (K:real^8->complex) (at z) ((X1:real^8->real^8) z) = Cx(&0))})`)))
                THEN
    CONV_TAC COMPLEX_RING) in
  let LOCAL_CASIMIR_HOL_COORDS_CONTINUOUS = prove
   (`!(w:complex^2^2->complex) (G:real^8->complex) (VH:real^8->complex)
      (VF:real^8->complex) (X1:real^8->real^8) (X2:real^8->real^8)
      (X3:real^8->real^8) (X4:real^8->real^8) (X5:real^8->real^8)
      (X6:real^8->real^8).
       smooth_compact_gl2c w /\
       (!z. w(ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                        (complex(z$5,z$6)) (complex(z$7,z$8))) = G z) /\
       (!z. X1 z = vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
                          --(z$8)]) /\
       (!z. X2 z = vector[--(z$2); z$1; z$4; --(z$3); --(z$6); z$5; z$8;
                          --(z$7)]) /\
       (!z. X3 z = vector[z$3; z$4; &0; &0; z$7; z$8; &0; &0]) /\
       (!z. X4 z = vector[--(z$4); z$3; &0; &0; --(z$8); z$7; &0; &0]) /\
       (!z. X5 z = vector[&0; &0; z$1; z$2; &0; &0; z$5; z$6]) /\
       (!z. X6 z = vector[&0; &0; --(z$2); z$1; &0; &0; --(z$6); z$5]) /\
       (!z. VH z = Cx(&1 / &2) *
                   (frechet_derivative G (at z) (X1 z) -
                    ii * frechet_derivative G (at z) (X2 z))) /\
       (!z. VF z = Cx(&1 / &2) *
                   (frechet_derivative G (at z) (X3 z) -
                    ii * frechet_derivative G (at z) (X4 z)))
       ==> (\x:real^8. local_casimir_hol w
              (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                         (complex(x$5,x$6)) (complex(x$7,x$8))))
           continuous_on (:real^8)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!h:real^8->complex. smooth_on (:real^8) h ==> h continuous_on (:real^8)`
    (LABEL_TAC "sc") THENL
     [GEN_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `[]:num list` o REWRITE_RULE[smooth_on]) THEN
      REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `linear(X1:real^8->real^8) /\ linear(X2:real^8->real^8) /\
      linear(X3:real^8->real^8) /\ linear(X4:real^8->real^8) /\
      linear(X5:real^8->real^8) /\ linear(X6:real^8->real^8)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[linear; CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
                      VECTOR_8_LOCAL; VECTOR_ADD_COMPONENT;
                        VECTOR_MUL_COMPONENT;
                      VECTOR_NEG_COMPONENT] THEN
      REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`w:complex^2^2->complex`; `G:real^8->complex`;
                   `VH:real^8->complex`; `VF:real^8->complex`;
                   `X1:real^8->real^8`; `X2:real^8->real^8`;
                   `X3:real^8->real^8`; `X4:real^8->real^8`;
                   `X5:real^8->real^8`; `X6:real^8->real^8`]
      LOCAL_CASIMIR_HOL_SMOOTH_COORDS_FIELDS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])))) THEN
    SUBGOAL_THEN
     `compact(closure{z | ~((G:real^8->complex) z = Cx(&0))})`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `w:complex^2^2->complex` SMOOTH_COMPACT_GL2C_UNIV) THEN
      ASM_REWRITE_TAC[ETA_AX] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `compact(closure{z | ~((VH:real^8->complex) z = Cx(&0))}) /\
      compact(closure{z | ~((VF:real^8->complex) z = Cx(&0))})`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:real^8->complex`; `X1:real^8->real^8`;
                     `X2:real^8->real^8`] SMOOTH_COMPACT_HALF_WIRTINGER) THEN
      MP_TAC(ISPECL [`G:real^8->complex`; `X3:real^8->real^8`;
                     `X4:real^8->real^8`] SMOOTH_COMPACT_HALF_WIRTINGER) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]
        THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]
        THEN
      CONJ_TAC THEN FIRST_X_ASSUM(fun th -> MP_TAC th THEN
        MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN GEN_TAC THEN
        ASM_REWRITE_TAC[] THEN NO_TAC);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`VH:real^8->complex`; `X1:real^8->real^8`;
                   `X2:real^8->real^8`] SMOOTH_COMPACT_HALF_WIRTINGER) THEN
    MP_TAC(ISPECL [`VF:real^8->complex`; `X5:real^8->real^8`;
                   `X6:real^8->real^8`] SMOOTH_COMPACT_HALF_WIRTINGER) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_NEG THEN MATCH_MP_TAC CONTINUOUS_ON_ADD THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL;
      ALL_TAC] THEN
    REWRITE_TAC[ETA_AX] THEN USE_THEN "sc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC) in
  let SU2_LOCAL_CASIMIR_HOL_COORDS_REDUCED = prove
   (`!(w:complex^2^2->complex) (G:real^8->complex) (VH:real^8->complex)
      (VF:real^8->complex) (X1:real^8->real^8) (X2:real^8->real^8)
      (X3:real^8->real^8) (X4:real^8->real^8) (X5:real^8->real^8)
      (X6:real^8->real^8).
       smooth_compact_gl2c w /\ su2_bi_invariant w /\
       (!z. w(ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                        (complex(z$5,z$6)) (complex(z$7,z$8))) = G z) /\
       (!z. X1 z = vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
                          --(z$8)]) /\
       (!z. X2 z = vector[--(z$2); z$1; z$4; --(z$3); --(z$6); z$5; z$8;
                          --(z$7)]) /\
       (!z. X3 z = vector[z$3; z$4; &0; &0; z$7; z$8; &0; &0]) /\
       (!z. X4 z = vector[--(z$4); z$3; &0; &0; --(z$8); z$7; &0; &0]) /\
       (!z. X5 z = vector[&0; &0; z$1; z$2; &0; &0; z$5; z$6]) /\
       (!z. X6 z = vector[&0; &0; --(z$2); z$1; &0; &0; --(z$6); z$5]) /\
       (!z. VH z = Cx(&1 / &2) *
                   (frechet_derivative G (at z) (X1 z) -
                    ii * frechet_derivative G (at z) (X2 z))) /\
       (!z. VF z = Cx(&1 / &2) *
                   (frechet_derivative G (at z) (X3 z) -
                    ii * frechet_derivative G (at z) (X4 z)))
       ==> !y. local_casimir_hol w
                 (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                            (complex(y$5,y$6)) (complex(y$7,y$8))) =
               --(Cx(&1 / &16) *
                  frechet_derivative
                    (\z. frechet_derivative G (at z) (X1 z)) (at y) (X1 y) -
                  Cx(&1 / &4) * frechet_derivative G (at y) (X1 y) +
                  Cx(&1 / &2) *
                  (frechet_derivative VF (at y) (X5 y) -
                   ii * frechet_derivative VF (at y) (X6 y)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
      (zip ["sc";"su";"G";"X1";"X2";"X3";"X4";"X5";"X6";"VH";"VF"]
           (CONJUNCTS th))) THEN
    MP_TAC(ISPECL [`w:complex^2^2->complex`; `G:real^8->complex`;
                   `VH:real^8->complex`; `VF:real^8->complex`;
                   `X1:real^8->real^8`; `X2:real^8->real^8`;
                   `X3:real^8->real^8`; `X4:real^8->real^8`;
                   `X5:real^8->real^8`; `X6:real^8->real^8`]
      LOCAL_CASIMIR_HOL_SMOOTH_COORDS_FIELDS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sG") (CONJUNCTS_THEN2
      (LABEL_TAC "sVH") (CONJUNCTS_THEN2 (LABEL_TAC "sVF")
      (LABEL_TAC "lc")))) THEN
    MP_TAC(ISPECL [`w:complex^2^2->complex`; `G:real^8->complex`]
      SU2_RIGHT_DIAG_H_DERIVATIVES_ZERO) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "X1" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "X2" (fun th -> REWRITE_TAC[GSYM th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "z1") (LABEL_TAC "z2")) THEN
    SUBGOAL_THEN
     `VH = (\z:real^8. Cx(&1 / &2) *
                       frechet_derivative G (at z) ((X1:real^8->real^8) z))`
    (LABEL_TAC "VHe") THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:real^8` THEN
      BETA_TAC THEN USE_THEN "VH" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "z1" (fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\z:real^8. frechet_derivative G (at z) ((X1:real^8->real^8) z)) =
      (\z. &2 % (VH:real^8->complex) z)`
    (LABEL_TAC "DhG") THENL
     [REWRITE_TAC[FUN_EQ_THM; COMPLEX_CMUL] THEN X_GEN_TAC `z:real^8` THEN
      USE_THEN "VHe" SUBST1_TAC THEN BETA_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:real^8. frechet_derivative VH (at y) =
        (\h. Cx(&1 / &2) *
             frechet_derivative
              (\z. frechet_derivative G (at z) ((X1:real^8->real^8) z))
              (at y) h)`
    (LABEL_TAC "DVH") THENL
     [X_GEN_TAC `y:real^8` THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
      USE_THEN "VHe"
        (fun th -> GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV) [th]) THEN
      REWRITE_TAC[GSYM COMPLEX_CMUL] THEN MATCH_MP_TAC HAS_DERIVATIVE_CMUL THEN
      REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS] THEN
      USE_THEN "DhG" SUBST1_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN
      REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^8)` THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
      USE_THEN "sVH" ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `y:real^8` THEN
    REMOVE_THEN "lc" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "DVH" (fun th -> REWRITE_TAC[th]) THEN BETA_TAC THEN
    USE_THEN "z2" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "VHe" (fun th -> REWRITE_TAC[th]) THEN BETA_TAC THEN
    CONV_TAC COMPLEX_RING) in
  let SU2_LOCAL_CASIMIR_HOL_SLICE_INTEGRAL = prove
   (`!(w:complex^2^2->complex) (G:real^8->complex) (VH:real^8->complex)
      (VF:real^8->complex) (X1:real^8->real^8) (X2:real^8->real^8)
      (X3:real^8->real^8) (X4:real^8->real^8) (X5:real^8->real^8)
      (X6:real^8->real^8) (s1:real) (s2:real).
       smooth_compact_gl2c w /\ su2_bi_invariant w /\
       (!z. w(ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                        (complex(z$5,z$6)) (complex(z$7,z$8))) = G z) /\
       (!z. X1 z = vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
                          --(z$8)]) /\
       (!z. X2 z = vector[--(z$2); z$1; z$4; --(z$3); --(z$6); z$5; z$8;
                          --(z$7)]) /\
       (!z. X3 z = vector[z$3; z$4; &0; &0; z$7; z$8; &0; &0]) /\
       (!z. X4 z = vector[--(z$4); z$3; &0; &0; --(z$8); z$7; &0; &0]) /\
       (!z. X5 z = vector[&0; &0; z$1; z$2; &0; &0; z$5; z$6]) /\
       (!z. X6 z = vector[&0; &0; --(z$2); z$1; &0; &0; --(z$6); z$5]) /\
       (!z. VH z = Cx(&1 / &2) *
                   (frechet_derivative G (at z) (X1 z) -
                    ii * frechet_derivative G (at z) (X2 z))) /\
       (!z. VF z = Cx(&1 / &2) *
                   (frechet_derivative G (at z) (X3 z) -
                    ii * frechet_derivative G (at z) (X4 z)))
       ==> integral (:real^2)
             (\v. local_casimir_hol w (ring_mat2 (Cx s1) v (Cx(&0)) (Cx s2))) =
           --(Cx(&1 / &16) *
              integral (:real^2)
                (\v:real^2. frechet_derivative
                   (\z. frechet_derivative G (at z) (X1 z))
                   (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))
                   (X1(vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))) -
              Cx(&1 / &4) *
              integral (:real^2)
                (\v:real^2. frechet_derivative G
                   (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))
                   (X1(vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
      (zip ["sc";"su";"G";"X1";"X2";"X3";"X4";"X5";"X6";"VH";"VF"]
           (CONJUNCTS th))) THEN
    MP_TAC(ISPECL [`w:complex^2^2->complex`; `G:real^8->complex`;
                   `VH:real^8->complex`; `VF:real^8->complex`;
                   `X1:real^8->real^8`; `X2:real^8->real^8`;
                   `X3:real^8->real^8`; `X4:real^8->real^8`;
                   `X5:real^8->real^8`; `X6:real^8->real^8`]
      SU2_LOCAL_CASIMIR_HOL_COORDS_REDUCED) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "pt") THEN
    MP_TAC(ISPECL [`w:complex^2^2->complex`; `G:real^8->complex`;
                   `VH:real^8->complex`; `VF:real^8->complex`;
                   `X1:real^8->real^8`; `X2:real^8->real^8`;
                   `X3:real^8->real^8`; `X4:real^8->real^8`;
                   `X5:real^8->real^8`; `X6:real^8->real^8`]
      LOCAL_CASIMIR_HOL_SMOOTH_COORDS_FIELDS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sG") (CONJUNCTS_THEN2
      (LABEL_TAC "sVH") (CONJUNCTS_THEN2 (LABEL_TAC "sVF") (K ALL_TAC)))) THEN
    SUBGOAL_THEN
     `linear(X1:real^8->real^8) /\ linear(X2:real^8->real^8) /\
      linear(X3:real^8->real^8) /\ linear(X4:real^8->real^8) /\
      linear(X5:real^8->real^8) /\ linear(X6:real^8->real^8)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[linear; CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
                      VECTOR_8_LOCAL; VECTOR_ADD_COMPONENT;
                        VECTOR_MUL_COMPONENT;
                      VECTOR_NEG_COMPONENT] THEN
      REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `compact(closure{z | ~((G:real^8->complex) z = Cx(&0))})`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `w:complex^2^2->complex` SMOOTH_COMPACT_GL2C_UNIV) THEN
      ASM_REWRITE_TAC[ETA_AX] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `compact(closure{z | ~((VF:real^8->complex) z = Cx(&0))})`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:real^8->complex`; `X3:real^8->real^8`;
                     `X4:real^8->real^8`] SMOOTH_COMPACT_HALF_WIRTINGER) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]
        THEN
      FIRST_X_ASSUM(fun th -> MP_TAC th THEN
        MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN GEN_TAC THEN
        ASM_REWRITE_TAC[] THEN NO_TAC);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:real^8->complex`; `X1:real^8->real^8`]
      SMOOTH_COMPACT_LINEAR_FIELD_GEN) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[COMPLEX_VEC_0] THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sDh") (LABEL_TAC "cDh")) THEN
    MP_TAC(ISPECL [`\z:real^8. frechet_derivative (G:real^8->complex) (at z)
                                 ((X1:real^8->real^8) z)`;
                   `X1:real^8->real^8`] SMOOTH_COMPACT_LINEAR_FIELD_GEN) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sDDh") (LABEL_TAC "cDDh")) THEN
    MP_TAC(ISPECL [`VF:real^8->complex`; `X5:real^8->real^8`;
                   `X6:real^8->real^8`] SMOOTH_COMPACT_HALF_WIRTINGER) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sHW")
      (LABEL_TAC "cHW" o REWRITE_RULE[GSYM COMPLEX_VEC_0])) THEN
    MP_TAC(SPECL [`s1:real`; `s2:real`] SLICE_J8_PROPS) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lJ") (CONJUNCTS_THEN2
      (LABEL_TAC "nJ") (K ALL_TAC))) THEN
    SUBGOAL_THEN
     `!v:real^2. vector[s1;&0;&0;&0;&0;&0;s2;&0] +
                 vector[&0;&0;v$1;v$2;&0;&0;&0;&0]:real^8 =
                 vector[s1;&0;v$1;v$2;&0;&0;s2;&0]`
    (LABEL_TAC "sl") THENL
     [GEN_TAC THEN
      SIMP_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
               VECTOR_ADD_COMPONENT] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!H:real^8->complex.
        smooth_on (:real^8) H /\ compact(closure{y | ~(H y = vec 0)})
        ==> (\v:real^2. H(vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))
            integrable_on (:real^2)`
    (LABEL_TAC "int") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`H:real^8->complex`;
                     `vector[s1;&0;&0;&0;&0;&0;s2;&0]:real^8`;
                     `\v:real^2. vector[&0;&0;v$1;v$2;&0;&0;&0;&0]:real^8`]
        SMOOTH_COMPACT_SLICE_INTEGRABLE) THEN
      ANTS_TAC THENL
       [BETA_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      BETA_TAC THEN USE_THEN "sl" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral (:real^2)
        (\v:real^2. Cx(&1 / &2) *
           (frechet_derivative VF (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))
              ((X5:real^8->real^8)(vector[s1;&0;v$1;v$2;&0;&0;s2;&0])) -
            ii * frechet_derivative VF (at (vector[s1;&0;v$1;v$2;&0;&0;s2;&0]))
              ((X6:real^8->real^8)(vector[s1;&0;v$1;v$2;&0;&0;s2;&0])))) =
      Cx(&0)`
    (LABEL_TAC "E0") THENL
     [MP_TAC(ISPECL [`VF:real^8->complex`;
                     `vector[s1;&0;&0;&0;&0;&0;s2;&0]:real^8`;
                     `\v:real^2. vector[&0;&0;v$1;v$2;&0;&0;&0;&0]:real^8`;
                     `vector[s1;&0]:real^2`; `vector[&0;s1]:real^2`]
        INTEGRAL_SLICE_HALF_WIRTINGER_ZERO) THEN
      ANTS_TAC THENL
       [BETA_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:real^2` THEN BETA_TAC THEN
      USE_THEN "sl" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "X5" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "X6" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[VECTOR_8_LOCAL; VECTOR_2; REAL_NEG_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:real^2. ring_mat2 (Cx s1) v (Cx(&0)) (Cx s2) =
        ring_mat2
         (complex((vector[s1;&0;v$1;v$2;&0;&0;s2;&0]:real^8)$1,
                  (vector[s1;&0;v$1;v$2;&0;&0;s2;&0]:real^8)$2))
         (complex((vector[s1;&0;v$1;v$2;&0;&0;s2;&0]:real^8)$3,
                  (vector[s1;&0;v$1;v$2;&0;&0;s2;&0]:real^8)$4))
         (complex((vector[s1;&0;v$1;v$2;&0;&0;s2;&0]:real^8)$5,
                  (vector[s1;&0;v$1;v$2;&0;&0;s2;&0]:real^8)$6))
         (complex((vector[s1;&0;v$1;v$2;&0;&0;s2;&0]:real^8)$7,
                  (vector[s1;&0;v$1;v$2;&0;&0;s2;&0]:real^8)$8))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[VECTOR_8_LOCAL; CX_DEF] THEN
      REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; COMPLEX];
      ALL_TAC] THEN
    USE_THEN "pt" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    USE_THEN "E0" (fun th ->
      GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV)
        [GSYM COMPLEX_ADD_RID] THEN
      GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV o RAND_CONV)
        [GSYM th]) THEN
    MATCH_MP_TAC HAS_INTEGRAL_NEG THEN MATCH_MP_TAC HAS_INTEGRAL_ADD THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
    USE_THEN "int" (fun th -> MP_TAC(ISPEC
      `\y:real^8. Cx(&1 / &2) *
         (frechet_derivative (VF:real^8->complex) (at y)
            ((X5:real^8->real^8) y) -
          ii * frechet_derivative VF (at y) ((X6:real^8->real^8) y))` th) THEN
      MP_TAC(ISPEC `\y:real^8. frechet_derivative (G:real^8->complex) (at y)
                      ((X1:real^8->real^8) y)` th) THEN
      MP_TAC(ISPEC `\y:real^8. frechet_derivative
                      (\z. frechet_derivative (G:real^8->complex) (at z)
                             ((X1:real^8->real^8) z))
                      (at y) (X1 y)` th)) THEN
    REWRITE_TAC[] THEN
    REPEAT(ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                           DISCH_TAC]) THEN
    FIRST_ASSUM ACCEPT_TAC) in
  prove
   (`!phi:complex^2^2->complex.
       smooth_compact_gl2c phi /\ su2_bi_invariant phi
       ==> !a1 a2. &0 < a1 /\ &0 < a2
                   ==> twisted_split_transform (local_casimir_hol phi) a1 a2 =
                       Cx(&1 / &4) * twisted_split_transform phi a1 a2 -
                       Cx(&1 / &4) *
                       torus_euler_sq (twisted_split_transform phi) a1 a2`,
    X_GEN_TAC `f:complex^2^2->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "scp") (LABEL_TAC "sup")) THEN
    X_GEN_TAC `a1:real` THEN X_GEN_TAC `a2:real` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1") (LABEL_TAC "a2")) THEN
    ABBREV_TAC
     `psi = \g:complex^2^2. Cx(&1 / (&2 * pi)) *
        integral (interval[lift(&0),lift(&2 * pi)])
         (\ps. (f:complex^2^2->complex)
                 (ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$1)
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$2)
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$2$1)
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$2$2)))` THEN
    POP_ASSUM(LABEL_TAC "psi") THEN
    MP_TAC(ISPEC `f:complex^2^2->complex`
      SMOOTH_COMPACT_GL2C_CENTRAL_AVERAGE) THEN
    MP_TAC(ISPEC `f:complex^2^2->complex`
      SU2_BI_INVARIANT_CENTRAL_AVERAGE) THEN
    MP_TAC(ISPEC `f:complex^2^2->complex`
      LOCAL_CASIMIR_CENTRAL_AVERAGE) THEN
    USE_THEN "psi" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "scp" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sup" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(LABEL_TAC "r7") THEN DISCH_THEN(LABEL_TAC "su1") THEN
    DISCH_THEN(LABEL_TAC "sc1") THEN
    SUBGOAL_THEN
     `!h:real^8->complex. smooth_on (:real^8) h ==> h continuous_on (:real^8)`
    (LABEL_TAC "sc") THENL
     [GEN_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `[]:num list` o REWRITE_RULE[smooth_on]) THEN
      REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?(X1:real^8->real^8) (X2:real^8->real^8) (X3:real^8->real^8)
       (X4:real^8->real^8) (X5:real^8->real^8) (X6:real^8->real^8).
       (!z. X1 z = vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
                          --(z$8)]) /\
       (!z. X2 z = vector[--(z$2); z$1; z$4; --(z$3); --(z$6); z$5; z$8;
                          --(z$7)]) /\
       (!z. X3 z = vector[z$3; z$4; &0; &0; z$7; z$8; &0; &0]) /\
       (!z. X4 z = vector[--(z$4); z$3; &0; &0; --(z$8); z$7; &0; &0]) /\
       (!z. X5 z = vector[&0; &0; z$1; z$2; &0; &0; z$5; z$6]) /\
       (!z. X6 z = vector[&0; &0; --(z$2); z$1; &0; &0; --(z$6); z$5])`
    MP_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`\z:real^8. vector[z$1; z$2; --(z$3); --(z$4); z$5; z$6; --(z$7);
                           --(z$8)]:real^8`;
        `\z:real^8. vector[--(z$2); z$1; z$4; --(z$3); --(z$6); z$5; z$8;
                           --(z$7)]:real^8`;
        `\z:real^8. vector[z$3; z$4; &0; &0; z$7; z$8; &0; &0]:real^8`;
        `\z:real^8. vector[--(z$4); z$3; &0; &0; --(z$8); z$7; &0; &0]:real^8`;
        `\z:real^8. vector[&0; &0; z$1; z$2; &0; &0; z$5; z$6]:real^8`;
        `\z:real^8. vector[&0; &0; --(z$2); z$1; &0; &0; --(z$6); z$5]:real^8`]
      THEN REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`X1:real^8->real^8`; `X2:real^8->real^8`; `X3:real^8->real^8`;
      `X4:real^8->real^8`; `X5:real^8->real^8`; `X6:real^8->real^8`] THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
      (zip ["X1";"X2";"X3";"X4";"X5";"X6"] (CONJUNCTS th))) THEN
    SUBGOAL_THEN
     `!w:complex^2^2->complex. ?(G:real^8->complex) (VH:real^8->complex)
         (VF:real^8->complex).
       (!z. w(ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                        (complex(z$5,z$6)) (complex(z$7,z$8))) = G z) /\
       (!z. VH z = Cx(&1 / &2) *
                   (frechet_derivative G (at z) (X1 z) -
                    ii * frechet_derivative G (at z) (X2 z))) /\
       (!z. VF z = Cx(&1 / &2) *
                   (frechet_derivative G (at z) (X3 z) -
                    ii * frechet_derivative G (at z) (X4 z)))`
    (LABEL_TAC "ex") THENL
     [GEN_TAC THEN
      EXISTS_TAC `\z:real^8. (w:complex^2^2->complex)
        (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                   (complex(z$5,z$6)) (complex(z$7,z$8)))` THEN
      REWRITE_TAC[ETA_AX] THEN
      MAP_EVERY EXISTS_TAC
       [`\z:real^8. Cx(&1 / &2) *
          (frechet_derivative (\z:real^8. (w:complex^2^2->complex)
             (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                        (complex(z$5,z$6)) (complex(z$7,z$8)))) (at z)
             ((X1:real^8->real^8) z) -
           ii * frechet_derivative (\z:real^8. w
             (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                        (complex(z$5,z$6)) (complex(z$7,z$8)))) (at z)
             ((X2:real^8->real^8) z))`;
        `\z:real^8. Cx(&1 / &2) *
          (frechet_derivative (\z:real^8. (w:complex^2^2->complex)
             (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                        (complex(z$5,z$6)) (complex(z$7,z$8)))) (at z)
             ((X3:real^8->real^8) z) -
           ii * frechet_derivative (\z:real^8. w
             (ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                        (complex(z$5,z$6)) (complex(z$7,z$8)))) (at z)
             ((X4:real^8->real^8) z))`] THEN
      BETA_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "ex" (MP_TAC o SPEC `f:complex^2^2->complex`) THEN
    DISCH_THEN(X_CHOOSE_THEN `G0:real^8->complex` (X_CHOOSE_THEN
      `VH0:real^8->complex` (X_CHOOSE_THEN `VF0:real^8->complex`
      (CONJUNCTS_THEN2 (LABEL_TAC "G0") (CONJUNCTS_THEN2 (LABEL_TAC "VH0")
         (LABEL_TAC "VF0")))))) THEN
    USE_THEN "ex" (MP_TAC o SPEC `psi:complex^2^2->complex`) THEN
    DISCH_THEN(X_CHOOSE_THEN `G1:real^8->complex` (X_CHOOSE_THEN
      `VH1:real^8->complex` (X_CHOOSE_THEN `VF1:real^8->complex`
      (CONJUNCTS_THEN2 (LABEL_TAC "G1") (CONJUNCTS_THEN2 (LABEL_TAC "VH1")
         (LABEL_TAC "VF1")))))) THEN
    SUBGOAL_THEN
     `!b1 b2. &0 < b1 /\ &0 < b2
              ==> twisted_split_transform f b1 b2 =
                  integral (:real^2)
                    (\v:real^2. (G1:real^8->complex)
                       (vector[sqrt b1;&0;v$1;v$2;&0;&0;sqrt b2;&0]))`
    (LABEL_TAC "TTb") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`f:complex^2^2->complex`; `b1:real`; `b2:real`]
        TWISTED_SPLIT_TRANSFORM_CENTRAL_SLICE) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        USE_THEN "sc" MATCH_MP_TAC THEN
        MP_TAC(ISPEC `f:complex^2^2->complex` SMOOTH_COMPACT_GL2C_UNIV) THEN
        USE_THEN "scp" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `v:real^2` THEN
      USE_THEN "G1" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[VECTOR_8_LOCAL] THEN
      SUBGOAL_THEN
       `ring_mat2 (complex(sqrt b1,&0)) (complex(v$1,v$2)) (complex(&0,&0))
                  (complex(sqrt b2,&0)) =
        ring_mat2 (Cx(sqrt b1)) v (Cx(&0)) (Cx(sqrt b2))`
      SUBST1_TAC THENL
       [REWRITE_TAC[CX_DEF] THEN REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; COMPLEX];
        ALL_TAC] THEN
      USE_THEN "psi" (fun th -> REWRITE_TAC[GSYM th]) THEN
      BETA_TAC THEN REWRITE_TAC[RING_MAT2_COMPONENT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`local_casimir_hol f`; `a1:real`; `a2:real`]
      TWISTED_SPLIT_TRANSFORM_CENTRAL_SLICE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MATCH_MP_TAC LOCAL_CASIMIR_HOL_SU2_BI_INVARIANT THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(ISPECL [`f:complex^2^2->complex`; `G0:real^8->complex`;
                       `VH0:real^8->complex`; `VF0:real^8->complex`;
                       `X1:real^8->real^8`; `X2:real^8->real^8`;
                       `X3:real^8->real^8`; `X4:real^8->real^8`;
                       `X5:real^8->real^8`; `X6:real^8->real^8`]
          LOCAL_CASIMIR_HOL_COORDS_CONTINUOUS) THEN
        ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                        DISCH_THEN ACCEPT_TAC]];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `!v:complex. Cx(&1 / (&2 * pi)) *
        integral (interval[lift(&0),lift(&2 * pi)])
         (\ps. local_casimir_hol f
                 (ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * Cx(sqrt a1))
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * v)
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * Cx(&0))
                            (inv(cexp(Cx(drop ps) * ii)) pow 2 * Cx(sqrt a2))))
                              =
        local_casimir_hol psi (ring_mat2 (Cx(sqrt a1)) v (Cx(&0)) (Cx(sqrt
          a2)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN USE_THEN "r7" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[RING_MAT2_COMPONENT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`psi:complex^2^2->complex`; `G1:real^8->complex`;
                   `VH1:real^8->complex`; `VF1:real^8->complex`;
                   `X1:real^8->real^8`; `X2:real^8->real^8`;
                   `X3:real^8->real^8`; `X4:real^8->real^8`;
                   `X5:real^8->real^8`; `X6:real^8->real^8`;
                   `sqrt a1`; `sqrt a2`]
      SU2_LOCAL_CASIMIR_HOL_SLICE_INTEGRAL) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`twisted_split_transform f`;
                   `\b1 b2. integral (:real^2)
                      (\v:real^2. (G1:real^8->complex)
                         (vector[sqrt b1;&0;v$1;v$2;&0;&0;sqrt b2;&0]))`;
                   `a1:real`; `a2:real`] TORUS_EULER_SQ_LOCAL_POS) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPEC `psi:complex^2^2->complex` SMOOTH_COMPACT_GL2C_UNIV) THEN
    USE_THEN "sc1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "G1" (fun th -> REWRITE_TAC[th; ETA_AX]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sG1") (LABEL_TAC "cG1")) THEN
    MP_TAC(ISPECL [`G1:real^8->complex`; `X1:real^8->real^8`;
                   `a1:real`; `a2:real`] SLICE_TORUS_EULER_SQ_8) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "TTb" (MP_TAC o SPECL [`a1:real`; `a2:real`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* K5(i): the twisted monomial fibres and the discrete series pairing.       *)
(* ------------------------------------------------------------------------- *)

let fibre_monomial_factor = new_definition
 `fibre_monomial_factor (i:num) (l:num) (lv:real) (d:real) (x:real) =
    (lv - x) pow (i + l) / ((lv + &2 * d) pow i * (lv - &2 * d) pow l)`;;

let fibre_arc_integral = new_definition
 `fibre_arc_integral (i:num) (l:num) (ps:real) =
    if &0 <= ps
    then real_integral (real_interval[--(ps / &2),ps / &2])
           (\x. cos x pow (2 * i) * sin x pow (2 * l))
    else --real_integral (real_interval[ps / &2,--(ps / &2)])
           (\x. cos x pow (2 * i) * sin x pow (2 * l))`;;

let elliptic_arc_length = new_definition
 `elliptic_arc_length (lv:real) (r:real) (th:real) =
    acs((&2 * r - lv * cos th) / (lv - &2 * r * cos th))`;;

let elliptic_fibre_term = new_definition
 `elliptic_fibre_term (i:num) (l:num) (lv:real) (r:real) (th:real) =
    Cx(&4 * pi * sin th / r) *
    Cx(fibre_monomial_factor i l lv r (&2 * r * cos th) *
       fibre_arc_integral i l (elliptic_arc_length lv r th))`;;

let split_fibre_term = new_definition
 `split_fibre_term (i:num) (l:num) (lv:real) (a1:real) (a2:real) =
    Cx(&1 / &2 * fibre_monomial_factor i l lv (sqrt(a1 * a2)) (a1 + a2) *
       fibre_arc_integral i l (&2 * pi))`;;

let FIBRE_HAS_REAL_INTEGRAL_CX = prove
 (`!f k a b. (f has_real_integral k) (real_interval[a,b])
             ==> ((\x:real^1. Cx(f(drop x))) has_integral Cx k)
                 (interval[lift a,lift b])`,
  REWRITE_TAC[has_real_integral; IMAGE_LIFT_REAL_INTERVAL] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPEC `\v:real^1. Cx(drop v)` o
              MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_LINEAR)) THEN
  REWRITE_TAC[o_DEF; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL]);;

let FIBRE_LEVEL_RHO = prove
 (`!r lv a. &0 < r /\ &2 * r <= lv /\
            a = log(lv / (&2 * r) + sqrt((lv / (&2 * r)) pow 2 - &1))
            ==> &0 <= a /\ &0 < exp(--a) /\ exp(--a) <= &1 /\
                lv = r * (exp(--a) + inv(exp(--a))) /\
                (&2 * r < lv ==> exp(--a) < &1) /\
                (lv = &2 * r ==> a = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `x0 = lv / (&2 * r)` THEN
  SUBGOAL_THEN `&1 <= (x0:real)` ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_MUL;
       REAL_OF_NUM_LT;
                                      ARITH] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (x0:real) pow 2 - &1` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&1 <= (x:real) ==> &0 <= x - &1`) THEN
    MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `s0 = sqrt(x0 pow 2 - &1)` THEN
  SUBGOAL_THEN `&0 <= (s0:real) /\ s0 pow 2 = x0 pow 2 - &1` STRIP_ASSUME_TAC
      THENL
   [EXPAND_TAC "s0" THEN ASM_SIMP_TAC[SQRT_POS_LE; SQRT_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= (x0:real) + s0` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
      ALL_TAC]
      THEN
  SUBGOAL_THEN `exp(--a) = inv(x0 + s0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_EXP_NEG] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_INV_INV] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `lv / (&2 * r) = x0` THEN UNDISCH_TAC `&0 < (r:real)` THEN
    UNDISCH_TAC `&1 <= (x0:real) + s0` THEN UNDISCH_TAC `(s0:real) pow 2 = x0
        pow 2 - &1` THEN
    CONV_TAC REAL_FIELD;
    DISCH_TAC THEN MATCH_MP_TAC REAL_INV_LT_1 THEN
    SUBGOAL_THEN `&1 < (x0:real)` MP_TAC THENL
     [EXPAND_TAC "x0" THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_LT_MUL;
                                        REAL_OF_NUM_LT; ARITH] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN `(x0:real) = &1` ASSUME_TAC THENL
     [UNDISCH_TAC `lv / (&2 * r) = x0` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < (r:real)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `(s0:real) = &0` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_RING `(s:real) pow 2 = &0 ==> s = &0`) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ASM_REWRITE_TAC[REAL_ADD_RID; LOG_1]]]);;

let FIBRE_TERMS_ZERO_ZERO = prove
 (`(!lv d x. fibre_monomial_factor 0 0 lv d x = &1) /\
   (!ps. fibre_arc_integral 0 0 ps = ps) /\
   (!lv a1 a2. split_fibre_term 0 0 lv a1 a2 = Cx pi) /\
   (!lv r th. elliptic_fibre_term 0 0 lv r th =
              Cx(&4 * pi * sin th / r * elliptic_arc_length lv r th))`,
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ (a /\ b ==> c /\ d) ==> a /\ b /\ c /\
      d`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[fibre_monomial_factor; ADD_CLAUSES; real_pow; REAL_MUL_LID;
                REAL_DIV_1];
    DISCH_TAC THEN GEN_TAC THEN
    REWRITE_TAC[fibre_arc_integral; MULT_CLAUSES; real_pow; REAL_MUL_LID] THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_INTEGRAL_CONST;
                 REAL_ARITH `&0 <= ps ==> --(ps / &2) <= ps / &2`;
                 REAL_ARITH `~(&0 <= ps) ==> ps / &2 <= --(ps / &2)`] THEN
    REAL_ARITH_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[split_fibre_term; elliptic_fibre_term] THEN
    REWRITE_TAC[GSYM CX_MUL; CX_INJ; REAL_MUL_LID] THEN REAL_ARITH_TAC]);;

let ELLIPTICFIBRETERM_PAIRING_EQ_SPLITFIBRETERM_PAIRING =
  let FIBRE_POISSON_ANTIDERIV = prove
   (`!rho th. &0 <= rho /\ rho < &1
       ==> ((\x. x + &2 * atn(rho * sin x / (&1 - rho * cos x)))
            has_real_derivative
            (&1 - rho pow 2) / (&1 - &2 * rho * cos th + rho pow 2)) (atreal
                th)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < &1 - rho * cos th` ASSUME_TAC THENL
     [MP_TAC(SPEC `th:real` COS_BOUNDS) THEN STRIP_TAC THEN
      SUBGOAL_THEN `rho * cos th <= rho * &1` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REAL_DIFF_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN
    UNDISCH_TAC `&0 < &1 - rho * cos th` THEN
    SPEC_TAC(`sin th`,`s:real`) THEN SPEC_TAC(`cos th`,`c:real`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `&1 - &2 * rho * (c:real) + rho pow 2 =
                  (&1 - rho * c) pow 2 + (rho * s) pow 2` ASSUME_TAC THENL
     [UNDISCH_TAC `(s:real) pow 2 + c pow 2 = &1` THEN CONV_TAC REAL_RING;
         ALL_TAC]
         THEN
    SUBGOAL_THEN `&0 < &1 - &2 * rho * (c:real) + rho pow 2` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LTE_ADD THEN
      ASM_SIMP_TAC[REAL_POW_LT; REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 + (rho * s / (&1 - rho * c)) pow 2 =
                  (&1 - &2 * rho * c + rho pow 2) / (&1 - rho * c) pow 2`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < &1 - (rho:real) * c` THEN UNDISCH_TAC `(s:real) pow 2 +
         c pow 2 = &1`
         THEN
      CONV_TAC REAL_FIELD; ALL_TAC] THEN
    UNDISCH_TAC `&0 < &1 - (rho:real) * c` THEN
    UNDISCH_TAC `&0 < &1 - &2 * rho * (c:real) + rho pow 2` THEN
    UNDISCH_TAC `(s:real) pow 2 + c pow 2 = &1` THEN CONV_TAC REAL_FIELD) in

  let FIBRE_REAL_INTEGRABLE_DIFFERENTIABLE = prove
   (`!(f:real->real) a b.
       (!x. ?d. (f has_real_derivative d) (atreal x))
       ==> f real_integrable_on real_interval[a,b]`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN
    REWRITE_TAC[real_differentiable_on; real_differentiable] THEN
    ASM_MESON_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN]) in

  let FIBRE_POISSON_BASICS = prove
   (`!rho. &0 <= rho /\ rho < &1
       ==> (!x. &0 < &1 - &2 * rho * cos x + rho pow 2) /\
           (!m a b. (\x. cos(&m * x) * (&1 - rho pow 2) /
                         (&1 - &2 * rho * cos x + rho pow 2))
                    real_integrable_on real_interval[a,b])`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x. &0 < &1 - &2 * rho * cos x + rho pow 2` ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(SPEC `x:real` COS_BOUNDS) THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 <= rho * (&1 - cos x)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < (&1 - (rho:real)) pow 2` MP_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REAL_ARITH_TAC;
      ASM_REWRITE_TAC[]] THEN
    REPEAT GEN_TAC THEN MATCH_MP_TAC FIBRE_REAL_INTEGRABLE_DIFFERENTIABLE THEN
    X_GEN_TAC `x:real` THEN
    MP_TAC(DISCH_ALL(REAL_DIFF_CONV
     `((\x. cos(&m * x) * (&1 - rho pow 2) /
            (&1 - &2 * rho * cos x + rho pow 2)) has_real_derivative f')
      (atreal x)`)) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN MESON_TAC[]) in

  let FIBRE_HAS_REAL_INTEGRAL_COS_SUC = prove
   (`!m. ((\x. cos(&(m + 1) * x)) has_real_integral &0) (real_interval[&0,pi])`,
    GEN_TAC THEN
    MP_TAC(ISPECL [`\x. sin(&(m + 1) * x) / &(m + 1)`; `\x. cos(&(m + 1) * x)`;
                   `(&0:real)`; `pi`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    BETA_TAC THEN REWRITE_TAC[PI_POS_LE; SIN_NPI; REAL_MUL_RZERO; SIN_0] THEN
    REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_SUB_REFL] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    SUBGOAL_THEN `~(&(m + 1) = (&0:real))` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(DISCH_ALL(REAL_DIFF_CONV
     `((\x. sin(&(m + 1) * x) * inv(&(m + 1))) has_real_derivative f')
      (atreal x)`)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC
        THEN
    UNDISCH_TAC `~(&(m + 1) = (&0:real))` THEN CONV_TAC REAL_FIELD) in

  let FIBRE_POISSON_MOMENT = prove
   (`!rho n. &0 <= rho /\ rho < &1
       ==> real_integral (real_interval[&0,pi])
             (\x. cos(&n * x) * (&1 - rho pow 2) /
                  (&1 - &2 * rho * cos x + rho pow 2)) = pi * rho pow n`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIBRE_POISSON_BASICS) THEN
    ABBREV_TAC `M = \n. real_integral (real_interval[&0,pi])
      (\x. cos(&n * x) * (&1 - rho pow 2) / (&1 - &2 * rho * cos x + rho pow
          2))` THEN
    SUBGOAL_THEN `!n. real_integral (real_interval[&0,pi])
      (\x. cos(&n * x) * (&1 - rho pow 2) / (&1 - &2 * rho * cos x + rho pow 2))
          =
      M n` (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "M" THEN REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `M 0 = pi` ASSUME_TAC THENL
     [EXPAND_TAC "M" THEN REWRITE_TAC[REAL_MUL_LZERO; COS_0; REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
      MP_TAC(ISPECL [`\x. x + &2 * atn(rho * sin x / (&1 - rho * cos x))`;
                     `\x. (&1 - rho pow 2) / (&1 - &2 * rho * cos x + rho pow
                         2)`;
                     `(&0:real)`; `pi`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS)
                         THEN
      BETA_TAC THEN
      REWRITE_TAC[PI_POS_LE; SIN_PI; SIN_0; REAL_MUL_RZERO; ATN_0;
                  prove(`!x. &0 / x = &0`,REWRITE_TAC[real_div;
                      REAL_MUL_LZERO]);
                  REAL_ADD_RID; REAL_ADD_LID; REAL_SUB_RZERO] THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      ASM_SIMP_TAC[FIBRE_POISSON_ANTIDERIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `!m. (\x. cos(&(m + 1) * x)) real_integrable_on
                      real_interval[&0,pi] /\
                      real_integral (real_interval[&0,pi])
                        (\x. cos(&(m + 1) * x)) = &0`
    ASSUME_TAC THENL
     [MESON_TAC[FIBRE_HAS_REAL_INTEGRAL_COS_SUC; real_integrable_on;
                REAL_INTEGRAL_UNIQUE];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. (rho:real) * (M(n + 2) + M n) = (&1 + rho pow 2) * M(n +
        1)`
    ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "M" THEN
      SUBGOAL_THEN `(&1 + rho pow 2) *
        real_integral (real_interval[&0,pi])
          (\x. cos(&(n + 1) * x) * (&1 - rho pow 2) /
               (&1 - &2 * rho * cos x + rho pow 2)) =
        (&1 + rho pow 2) *
        real_integral (real_interval[&0,pi])
          (\x. cos(&(n + 1) * x) * (&1 - rho pow 2) /
               (&1 - &2 * rho * cos x + rho pow 2)) -
        (&1 - rho pow 2) *
        real_integral (real_interval[&0,pi]) (\x. cos(&(n + 1) * x))`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM REAL_INTEGRAL_ADD; GSYM REAL_INTEGRAL_LMUL;
                   GSYM REAL_INTEGRAL_SUB; REAL_INTEGRABLE_ADD;
                   REAL_INTEGRABLE_LMUL] THEN
      MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      BETA_TAC THEN
      SUBGOAL_THEN `&(n + 2) * (x:real) = &(n + 1) * x + x /\ &n * x = &(n + 1)
          * x -
          x`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[COS_ADD; COS_SUB] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (is_forall o concl)) THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 * rho * M 1 = (&1 + rho pow 2) * M 0 - (&1 - rho pow 2) *
        pi`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `pi = real_integral (real_interval[&0,pi]) (\x. &1)`
      (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [th]) THENL
       [SIMP_TAC[REAL_INTEGRAL_CONST; PI_POS_LE] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      EXPAND_TAC "M" THEN
      ASM_SIMP_TAC[GSYM REAL_INTEGRAL_LMUL; GSYM REAL_INTEGRAL_SUB;
                   REAL_INTEGRABLE_LMUL; REAL_INTEGRABLE_CONST] THEN
      MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      BETA_TAC THEN REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_LID; COS_0] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (is_forall o concl)) THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. M n = pi * rho pow n /\ M(n + 1) = pi * rho pow (n + 1)`
     (fun th -> REWRITE_TAC[th]) THEN
    INDUCT_TAC THENL
     [ASM_REWRITE_TAC[ADD_CLAUSES; real_pow; REAL_MUL_RID; REAL_POW_1] THEN
      ASM_CASES_TAC `(rho:real) = &0` THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
        REAL_ARITH_TAC;
        UNDISCH_TAC `&2 * rho * M 1 = (&1 + rho pow 2) * M 0 - (&1 - rho pow 2)
            * pi` THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~((rho:real) = &0)` THEN CONV_TAC
            REAL_FIELD];
      ASM_REWRITE_TAC[ARITH_RULE `SUC n + 1 = n + 2`; ADD1] THEN
      ASM_CASES_TAC `(rho:real) = &0` THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `n + 1` o check (is_forall o concl)) THEN
        ASM_REWRITE_TAC[ARITH_RULE `(n + 1) + 1 = n + 2`; REAL_POW_ZERO;
                        ARITH_RULE `~(n + 2 = 0)`; ARITH_RULE `~(n + 1 = 0)`;
                        ARITH_EQ] THEN
        REAL_ARITH_TAC;
        FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (is_forall o concl)) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_POW_ADD] THEN
        UNDISCH_TAC `~((rho:real) = &0)` THEN CONV_TAC REAL_FIELD]]) in

  let FIBRE_ARC_CLOSED_FORM = prove
   (`!rho th. &0 <= rho /\ rho < &1 /\ &0 <= th /\ th <= pi
       ==> acs((&2 * rho - (&1 + rho pow 2) * cos th) /
               (&1 + rho pow 2 - &2 * rho * cos th)) =
           pi - (th + &2 * atn(rho * sin th / (&1 - rho * cos th)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `rho:real` FIBRE_POISSON_BASICS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!x. &0 < &1 - rho * cos x` ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(SPEC `x:real` COS_BOUNDS) THEN STRIP_TAC THEN
      SUBGOAL_THEN `rho * cos x <= rho * &1` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b. a <= b
            ==> (\x. x + &2 * atn(rho * sin x / (&1 - rho * cos x))) a <=
                (\x. x + &2 * atn(rho * sin x / (&1 - rho * cos x))) b`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_INCREASING_IMP THEN
      MAP_EVERY EXISTS_TAC
       [`\x. (&1 - rho pow 2) / (&1 - &2 * rho * cos x + rho pow 2)`;
        `(:real)`] THEN
      ASM_SIMP_TAC[IS_REALINTERVAL_UNIV; IN_UNIV; WITHINREAL_UNIV;
                   FIBRE_POISSON_ANTIDERIV] THEN
      GEN_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_SUB_LE] THEN
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun t -> MP_TAC(SPECL [`(&0:real)`; `th:real`] t) THEN
                        MP_TAC(SPECL [`th:real`; `pi`] t)) THEN
    ASM_REWRITE_TAC[SIN_PI; SIN_0; REAL_MUL_RZERO; ATN_0; REAL_ADD_RID;
                    prove(`!x. &0 / x = &0`,REWRITE_TAC[real_div;
                        REAL_MUL_LZERO])] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `(&2 * rho - (&1 + rho pow 2) * cos th) /
      (&1 + rho pow 2 - &2 * rho * cos th) =
      cos(pi - (th + &2 * atn(rho * sin th / (&1 - rho * cos th))))`
    SUBST1_TAC THENL
     [ALL_TAC; MATCH_MP_TAC ACS_COS THEN ASM_REAL_ARITH_TAC] THEN
    REWRITE_TAC[COS_SUB; COS_PI; SIN_PI; COS_ADD; SIN_ADD; COS_DOUBLE;
                SIN_DOUBLE; SIN_ATN; COS_ATN] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `th:real` o check (is_forall o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `th:real` o check (is_forall o concl)) THEN
    MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN
    SPEC_TAC(`sin th`,`s:real`) THEN SPEC_TAC(`cos th`,`c:real`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    ABBREV_TAC `z = rho * s / (&1 - rho * c)` THEN
    SUBGOAL_THEN `sqrt(&1 + z pow 2) pow 2 = &1 + z pow 2 /\
                  &0 < sqrt(&1 + z pow 2)` MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SQRT_POW_2; MATCH_MP_TAC SQRT_POS_LT] THEN
      MP_TAC(SPEC `z:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`sqrt(&1 + z pow 2)`,`q:real`) THEN GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:real) * (&1 - rho * c) = rho * s` MP_TAC THENL
     [EXPAND_TAC "z" THEN UNDISCH_TAC `&0 < &1 - (rho:real) * c` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    UNDISCH_TAC `&0 < &1 - (rho:real) * c` THEN
    UNDISCH_TAC `&0 < &1 - &2 * rho * (c:real) + rho pow 2` THEN
    UNDISCH_TAC `(s:real) pow 2 + c pow 2 = &1` THEN
    UNDISCH_TAC `(q:real) pow 2 = &1 + z pow 2` THEN UNDISCH_TAC `&0 < (q:real)`
        THEN
    CONV_TAC REAL_FIELD) in

  let FIBRE_ARC_SIN_MOMENT = prove
   (`!rho n. &0 <= rho /\ rho < &1 /\ 1 <= n
       ==> ((\x. sin(&n * x) *
                 (pi - (x + &2 * atn(rho * sin x / (&1 - rho * cos x)))))
            has_real_integral (pi / &n * (&1 - rho pow n)))
           (real_interval[&0,pi])`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `rho:real` FIBRE_POISSON_BASICS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!x. &0 < &1 - rho * cos x` ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(SPEC `x:real` COS_BOUNDS) THEN STRIP_TAC THEN
      SUBGOAL_THEN `rho * cos x <= rho * &1` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(&n = (&0:real))` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(INST [`pi / &n * (&1 - rho pow n)`,`y:real`]
     (ISPECL [`\x. --(cos(&n * x) / &n)`;
              `\x. pi - (x + &2 * atn(rho * sin x / (&1 - rho * cos x)))`;
              `\x. sin(&n * x)`;
              `\x. &0 - (&1 - rho pow 2) / (&1 - &2 * rho * cos x + rho pow 2)`;
              `(&0:real)`; `pi`; `{}:real->bool`] REAL_INTEGRATION_BY_PARTS))
                  THEN
    BETA_TAC THEN REWRITE_TAC[PI_POS_LE; COUNTABLE_EMPTY; DIFF_EMPTY] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN
      REWRITE_TAC[real_differentiable_on; real_differentiable] THEN
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      MP_TAC(DISCH_ALL(REAL_DIFF_CONV
       `((\x. --(cos(&n * x) / &n) *
              (pi - (x + &2 * atn(rho * sin x / (&1 - rho * cos x)))))
         has_real_derivative f') (atreal x)`)) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
      MESON_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN];
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(DISCH_ALL(REAL_DIFF_CONV
         `((\x. --(cos(&n * x) / &n)) has_real_derivative f') (atreal x)`)) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
        AP_TERM_TAC THEN UNDISCH_TAC `~(&n = (&0:real))` THEN CONV_TAC
            REAL_FIELD;
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN
        ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_CONST; FIBRE_POISSON_ANTIDERIV]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`rho:real`; `n:num`] FIBRE_POISSON_MOMENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP REAL_INTEGRABLE_INTEGRAL o
                  SPECL [`n:num`; `(&0:real)`; `pi`] o check (is_forall o
                      concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `inv(&n)` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC[real_div] THEN
      CONV_TAC REAL_RING;
      REWRITE_TAC[SIN_PI; SIN_0; REAL_MUL_RZERO; ATN_0; COS_0;
                  prove(`!x. &0 / x = &0`,REWRITE_TAC[real_div;
                      REAL_MUL_LZERO])] THEN
      REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING]) in

  let FIBRE_HAS_REAL_INTEGRAL_EXP_ABS = prove
   (`!m a. &0 < m /\ &0 <= a
       ==> ((\t. exp(--(m * abs t))) has_real_integral
            (&2 * (&1 - exp(--(m * a))) / m)) (real_interval[--a,a])`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~((m:real) = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
    SUBGOAL_THEN `&2 * (&1 - exp(--(m * a))) / m =
                  (&1 - exp(--(m * a))) / m + (&1 - exp(--(m * a))) / m`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_COMBINE THEN EXISTS_TAC `(&0:real)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC `\t. exp(m * t)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
        AP_TERM_TAC THEN SUBGOAL_THEN `abs (x:real) = --x` SUBST1_TAC THENL
         [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
        MP_TAC(ISPECL [`\t. exp(m * t) / m`; `\t. exp(m * t)`; `--(a:real)`;
            `(&0:real)`]
               REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
        BETA_TAC THEN REWRITE_TAC[REAL_MUL_RZERO; REAL_EXP_0; REAL_MUL_RNEG]
            THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN REPEAT STRIP_TAC
             THEN
          MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
          MP_TAC(DISCH_ALL(REAL_DIFF_CONV
           `((\t. exp(m * t) / m) has_real_derivative f') (atreal x)`)) THEN
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
          AP_TERM_TAC THEN UNDISCH_TAC `~((m:real) = &0)` THEN CONV_TAC
              REAL_FIELD;
          MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
          REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING]];
      MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC `\t. exp(--(m * t))`
          THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
        AP_TERM_TAC THEN SUBGOAL_THEN `abs (x:real) = x` SUBST1_TAC THENL
         [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
        MP_TAC(ISPECL [`\t. --(exp(--(m * t)) / m)`; `\t. exp(--(m * t))`;
                       `(&0:real)`; `a:real`]
                           REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS)
                           THEN
        BETA_TAC THEN REWRITE_TAC[REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0] THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
          MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
          MP_TAC(DISCH_ALL(REAL_DIFF_CONV
           `((\t. --(exp(--(m * t)) / m)) has_real_derivative f') (atreal x)`))
               THEN
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
          AP_TERM_TAC THEN UNDISCH_TAC `~((m:real) = &0)` THEN CONV_TAC
              REAL_FIELD;
          MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
          REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING]]]) in

  let FIBRE_PAIRING_INTEGRAND = prove
   (`!k r lv rho th.
       2 <= k /\ &0 < r /\ &0 < rho /\ rho < &1 /\ lv = r * (rho + inv rho) /\
       &0 <= th /\ th <= pi
       ==> &4 * pi * sin th / r * elliptic_arc_length lv r th *
           (sin((&k - &1) * th) / sin th) =
           &4 * pi / r *
           (sin(&(k - 1) * th) *
            (pi - (th + &2 * atn(rho * sin th / (&1 - rho * cos th)))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(rho = &0) /\ ~(r / rho = &0)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN ASM_SIMP_TAC[REAL_LT_DIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&k:real) - &1 = &(k - 1)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_SUB; ARITH_RULE `2 <= k ==> 1 <= k`]; ALL_TAC]
         THEN
    REWRITE_TAC[elliptic_arc_length] THEN
    SUBGOAL_THEN
     `(&2 * r - lv * cos th) / (lv - &2 * r * cos th) =
      (&2 * rho - (&1 + rho pow 2) * cos th) /
      (&1 + rho pow 2 - &2 * rho * cos th)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `&2 * r - lv * cos th = r / rho * (&2 * rho - (&1 + rho pow 2) * cos th)
           /\
        lv - &2 * r * cos th = r / rho * (&1 + rho pow 2 - &2 * rho * cos th)`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN UNDISCH_TAC `~((rho:real) = &0)`
           THEN
        CONV_TAC REAL_FIELD;
        MATCH_MP_TAC(REAL_FIELD `~(q = &0) ==> (q * x) / (q * y) = x / y`) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FIBRE_ARC_CLOSED_FORM; REAL_LT_IMP_LE] THEN
    ASM_CASES_TAC `sin th = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_LZERO; real_div] THEN
      SUBGOAL_THEN `sin(&(k - 1) * th) = &0`
       (fun t -> REWRITE_TAC[t] THEN REAL_ARITH_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SIN_EQ_0]) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC SIN_INTEGER_PI THEN ASM_SIMP_TAC[INTEGER_CLOSED];
      UNDISCH_TAC `~(sin th = &0)` THEN CONV_TAC REAL_FIELD]) in

  prove
   (`!k r lv. 2 <= k /\ &0 < r /\ &2 * r <= lv
      ==> integral (interval[lift(&0),lift pi])
            (\th:real^1. elliptic_fibre_term 0 0 lv r (drop th) *
                         Cx(sin((&k - &1) * drop th) / sin(drop th))) =
          Cx(&2 * pi / r) *
          integral (interval[lift(--log(lv / (&2 * r) +
                                        sqrt((lv / (&2 * r)) pow 2 - &1))),
                             lift(log(lv / (&2 * r) +
                                      sqrt((lv / (&2 * r)) pow 2 - &1)))])
            (\t:real^1. Cx(exp(--((&k - &1) * abs(drop t)))) *
                        split_fibre_term 0 0 lv (r * exp(drop t))
                                         (r * exp(--(drop t))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `a = log(lv / (&2 * r) + sqrt((lv / (&2 * r)) pow 2 - &1))` THEN
    MP_TAC(SPECL [`r:real`; `lv:real`; `a:real`] FIBRE_LEVEL_RHO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[FIBRE_TERMS_ZERO_ZERO; GSYM CX_MUL] THEN
    SUBGOAL_THEN
     `integral (interval[lift(--a),lift a])
        (\t:real^1. Cx(exp(--((&k - &1) * abs(drop t))) * pi)) =
      Cx((&2 * (&1 - exp(--((&k - &1) * a))) / (&k - &1)) * pi)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INTEGRAL_UNIQUE THEN
      MP_TAC(ISPECL [`\y. exp(--((&k - &1) * abs y)) * pi`;
                     `(&2 * (&1 - exp(--((&k - &1) * a))) / (&k - &1)) * pi`;
                     `--(a:real)`; `a:real`] FIBRE_HAS_REAL_INTEGRAL_CX) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC HAS_REAL_INTEGRAL_RMUL THEN
      MATCH_MP_TAC FIBRE_HAS_REAL_INTEGRAL_EXP_ABS THEN
      ASM_REWRITE_TAC[REAL_SUB_LT; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `(lv:real) = &2 * r` THENL
     [SUBGOAL_THEN `(a:real) = &0` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `integral (interval[lift(&0),lift pi]) (\th:real^1. Cx(&0))`
          THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; CX_INJ] THEN
        X_GEN_TAC `x:real^1` THEN REWRITE_TAC[elliptic_arc_length] THEN
        UNDISCH_TAC `(lv:real) = &2 * r` THEN DISCH_THEN SUBST1_TAC THEN
        ASM_CASES_TAC `sin(drop x) = &0` THENL
         [ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_LZERO; real_div]; ALL_TAC]
             THEN
        SUBGOAL_THEN `(&2 * r - (&2 * r) * cos(drop x)) /
                      (&2 * r - &2 * r * cos(drop x)) = &1`
        SUBST1_TAC THENL
         [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_DIV_REFL THEN
          MP_TAC(SPEC `drop x` SIN_CIRCLE) THEN
          UNDISCH_TAC `~(sin(drop x) = &0)` THEN UNDISCH_TAC `&0 < (r:real)`
              THEN
          CONV_TAC REAL_FIELD;
          REWRITE_TAC[ACS_1; REAL_MUL_LZERO; REAL_MUL_RZERO]];
        REWRITE_TAC[REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0; REAL_SUB_REFL;
                    REAL_MUL_LZERO; real_div; COMPLEX_MUL_RZERO;
                    GSYM COMPLEX_VEC_0; INTEGRAL_0] THEN
        REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]];
      ALL_TAC] THEN
    SUBGOAL_THEN `exp(--a) < &1` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl) o
                    check (fun t -> free_in `exp(--a) < &1` (concl t))) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `integral (interval[lift(&0),lift pi])
        (\th:real^1. Cx(&4 * pi / r *
           (sin(&(k - 1) * drop th) *
            (pi - (drop th + &2 * atn(exp(--a) * sin(drop th) /
                                      (&1 - exp(--a) * cos(drop th))))))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `x:real^1` THEN
      REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN AP_TERM_TAC THEN
      MP_TAC(SPECL [`k:num`; `r:real`; `lv:real`; `exp(--a)`; `drop x`]
             FIBRE_PAIRING_INTEGRAND) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[real_div; REAL_MUL_AC];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    MP_TAC(ISPECL
     [`\y. &4 * pi / r *
           (sin(&(k - 1) * y) *
            (pi - (y + &2 * atn(exp(--a) * sin y / (&1 - exp(--a) * cos y)))))`;
      `&4 * pi / r * (pi / &(k - 1) * (&1 - exp(--a) pow (k - 1)))`;
      `&0:real`; `pi`] FIBRE_HAS_REAL_INTEGRAL_CX) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [REPEAT(MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL) THEN
      MATCH_MP_TAC FIBRE_ARC_SIN_MOMENT THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN
    SUBGOAL_THEN `(&k:real) - &1 = &(k - 1)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_SUB; ARITH_RULE `2 <= k ==> 1 <= k`]; ALL_TAC]
         THEN
    REWRITE_TAC[GSYM REAL_MUL_RNEG; REAL_EXP_N] THEN
    SUBGOAL_THEN `~((&(k - 1):real) = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < (r:real)` THEN CONV_TAC REAL_FIELD);;

let inv_frob_sq = new_definition
 `inv_frob_sq (g:complex^2^2) =
    norm(g$1$1) pow 2 + norm(g$1$2) pow 2 + norm(g$2$1) pow 2 +
    norm(g$2$2) pow 2`;;

let split_fibre_side = new_definition
 `split_fibre_side (i:num) (l:num) (c:real->complex) (a1:real) (a2:real) =
    integral {t:real^1 | a1 + a2 < drop t}
      (\t:real^1. c(drop t) * split_fibre_term i l (drop t) a1 a2)`;;

let elliptic_fibre_side = new_definition
 `elliptic_fibre_side (i:num) (l:num) (c:real->complex) (r:real) (th:real) =
    integral {t:real^1 | &2 * r < drop t}
      (\t:real^1. c(drop t) * elliptic_fibre_term i l (drop t) r th)`;;

let FIBRE_FROB_LEFT = prove
 (`!(a:complex) (b:complex) (g:complex^2^2).
     inv_frob_sq(ring_matrix_mul complex_ring
                   (ring_mat2 a b (--(cnj b)) (cnj a)) g) =
     (norm a pow 2 + norm b pow 2) * inv_frob_sq g`,
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
           inv_frob_sq; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_MUL; CX_POW; COMPLEX_NORM_POW_2;
              CNJ_ADD; CNJ_MUL; CNJ_NEG; CNJ_CNJ; CNJ_SUB] THEN
  CONV_TAC COMPLEX_RING);;

let FIBRE_FROB_RIGHT = prove
 (`!(c:complex) (d:complex) (g:complex^2^2).
     inv_frob_sq(ring_matrix_mul complex_ring g
                   (ring_mat2 c d (--(cnj d)) (cnj c))) =
     (norm c pow 2 + norm d pow 2) * inv_frob_sq g`,
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
           inv_frob_sq; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_MUL; CX_POW; COMPLEX_NORM_POW_2;
              CNJ_ADD; CNJ_MUL; CNJ_NEG; CNJ_CNJ; CNJ_SUB] THEN
  CONV_TAC COMPLEX_RING);;

let FIBRE_FROB_SU2_BI_INVARIANT = prove
 (`!c:real->complex. su2_bi_invariant (\g:complex^2^2. c(inv_frob_sq g))`,
  REWRITE_TAC[su2_bi_invariant] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[FIBRE_FROB_LEFT; FIBRE_FROB_RIGHT; REAL_MUL_LID]);;

let FIBRE_FROB_SCALAR = prove
 (`!(w:complex) (p:complex) (q:complex) (r:complex) (s:complex).
     norm w = &1
     ==> inv_frob_sq(ring_mat2 (w * p) (w * q) (w * r) (w * s)) =
         inv_frob_sq(ring_mat2 p q r s)`,
  SIMP_TAC[inv_frob_sq; RING_MAT2_COMPONENT; COMPLEX_NORM_MUL; REAL_MUL_LID]);;

let FIBRE_FROB_SU2_AVERAGE = prove
 (`!(c:real->complex) (p:complex) (q:complex) (r:complex) (s:complex).
     su2_average
       (\k:complex^2^2.
          c(inv_frob_sq(ring_matrix_mul complex_ring
              (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring k)
                 (ring_mat2 p q r s))
              (ring_matrix_map cnj k)))) =
     c(inv_frob_sq(ring_mat2 p q r s))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\g:complex^2^2. (c:real->complex)(inv_frob_sq g)`;
                 `p:complex`; `q:complex`; `r:complex`; `s:complex`]
         SU2_AVERAGE_TWISTED_BI_INVARIANT) THEN
  REWRITE_TAC[FIBRE_FROB_SU2_BI_INVARIANT] THEN BETA_TAC THEN
  SUBGOAL_THEN `!x:real. norm(inv(cexp(Cx x * ii)) pow 2) = &1` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_INV; NORM_CEXP; RE_MUL_CX;
                RE_II; REAL_MUL_RZERO; REAL_EXP_0; REAL_INV_1; REAL_POW_ONE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIBRE_FROB_SCALAR] THEN
  REWRITE_TAC[INTEGRABLE_CONST; INTEGRAL_CONST] THEN
  SIMP_TAC[CONTENT_1; LIFT_DROP; REAL_LE_MUL; REAL_POS; PI_POS_LE] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  SUBGOAL_THEN `&1 / (&2 * pi) * (&2 * pi - &0) = &1` SUBST1_TAC THENL
   [MP_TAC PI_POS THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID]);;

let FIBRE_SWAP = prove
 (`!(f:real^1->real^1->complex) P R P' R' (a:real^(1,1)finite_sum) b.
     (!x y. P x /\ R x y <=> P' y /\ R' x y) /\
     lebesgue_measurable
       {z:real^(1,1)finite_sum | P(fstcart z) /\ R (fstcart z) (sndcart z)} /\
     (\z. f (fstcart z) (sndcart z)) continuous_on interval[a,b] /\
     (!x y. P x /\ R x y /\ ~(pastecart x y IN interval[a,b])
            ==> f x y = Cx(&0))
     ==> integral {x | P x} (\x. integral {y | R x y} (\y. f x y)) =
         integral {y | P' y} (\y. integral {x | R' x y} (\x. f x y))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `\z:real^(1,1)finite_sum.
                 if P(fstcart z) /\ R (fstcart z) (sndcart z)
                 then (f:real^1->real^1->complex) (fstcart z) (sndcart z)
                 else vec 0` FUBINI_INTEGRAL_SWAP) THEN
  BETA_TAC THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN
     `(\z:real^(1,1)finite_sum.
        if P(fstcart z) /\ R (fstcart z) (sndcart z)
        then (f:real^1->real^1->complex) (fstcart z) (sndcart z)
        else vec 0) =
      (\z. if z IN {z:real^(1,1)finite_sum |
                    P(fstcart z) /\ R (fstcart z) (sndcart z)} INTER
                   interval[a,b]
           then f (fstcart z) (sndcart z) else vec 0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC `z:real^(1,1)finite_sum` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[PASTECART_FST_SND];
      ALL_TAC] THEN
    REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    EXISTS_TAC `interval[a:real^(1,1)finite_sum,b]` THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CONTINUOUS; INTER_SUBSET;
                 LEBESGUE_MEASURABLE_INTER; LEBESGUE_MEASURABLE_INTERVAL];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(l:complex) = l' /\ (B ==> (r:complex) = r')
    ==> l' = r' ==> B ==> l = r`) THEN
  CONJ_TAC THENL [ALL_TAC; DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM INTEGRAL_RESTRICT_UNIV] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM] THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[INTEGRAL_0] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM INTEGRAL_RESTRICT_UNIV] THEN
  BETA_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

let FIBRE_ABS_INT_COMPACT = prove
 (`!(h:real^M->complex) s a b.
     lebesgue_measurable s /\ h continuous_on interval[a,b] /\
     (!x. x IN s /\ ~(x IN interval[a,b]) ==> h x = Cx(&0))
     ==> h absolutely_integrable_on s`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
  SUBGOAL_THEN
   `(\x. if x IN s then (h:real^M->complex) x else vec 0) =
    (\x. if x IN s INTER interval[a,b] then h x else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; IN_INTER] THEN X_GEN_TAC `x:real^M` THEN
    ASM_CASES_TAC `(x:real^M) IN s` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[COMPLEX_VEC_0];
    ALL_TAC] THEN
  REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
  EXISTS_TAC `interval[a:real^M,b]` THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CONTINUOUS; INTER_SUBSET;
               LEBESGUE_MEASURABLE_INTER; LEBESGUE_MEASURABLE_INTERVAL]);;

let FIBRE_CONT_C = prove
 (`!(C:real->complex) (g:real^N->real) s.
     (\t:real^1. C(drop t)) continuous_on (:real^1) /\
     (\z. Cx(g z)) continuous_on s
     ==> (\z. C(g z)) continuous_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z:real^N. (C:real->complex)(g z)) =
                (\t:real^1. C(drop t)) o (\z. lift(g z))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_DEF; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  ASM_SMT_TAC[CONTINUOUS_ON_CX_LIFT; CONTINUOUS_ON_SUBSET; SUBSET_UNIV]);;

let FIBRE_ARC_ZERO_ZERO = prove
 (`!ps:real. fibre_arc_integral 0 0 ps = ps`,
  GEN_TAC THEN
  REWRITE_TAC[fibre_arc_integral; MULT_CLAUSES; real_pow; REAL_MUL_LID] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_CONST;
               REAL_ARITH `&0 <= (ps:real) ==> --(ps / &2) <= ps / &2`;
               REAL_ARITH `~(&0 <= (ps:real)) ==> ps / &2 <= --(ps / &2)`] THEN
  REAL_ARITH_TAC);;

let FIBRE_ABS_INTEGRABLE_BOUNDED_SUPPORT = prove
 (`!(f:real^M->real^N) (B:real).
     f continuous_on (:real^M) /\ (!x. B <= norm x ==> f x = vec 0)
     ==> f absolutely_integrable_on (:real^M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `cball(vec 0:real^M,B)` BOUNDED_SUBSET_CLOSED_INTERVAL) THEN
  REWRITE_TAC[BOUNDED_CBALL; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:real^M`; `b:real^M`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `f = (\x. if x IN interval[a,b] then (f:real^M->real^N) x else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^M` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `~(x IN interval[a:real^M,b])` THEN
    UNDISCH_TAC `cball(vec 0:real^M,B) SUBSET interval[a,b]` THEN
    REWRITE_TAC[SUBSET; IN_CBALL_0] THEN MESON_TAC[REAL_NOT_LE;
        REAL_LT_IMP_LE];
    REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]]);;

let FIBRE_RADIAL_INTEGRAL =
  let FIBRE_RADIAL_SUBST = prove
   (`!(c:real->complex) (A:real) (b:real).
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> c t = Cx(&0))
       ==> (\r:real^1. Cx(&2 * drop r) * c(A + drop r pow 2))
           absolutely_integrable_on {r:real^1 | &0 < drop r} /\
           integral {r:real^1 | &0 < drop r}
             (\r. Cx(&2 * drop r) * c(A + drop r pow 2)) =
           integral {t:real^1 | A < drop t} (\t. c(drop t))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(\t:real^1. (c:real->complex)(drop t)) absolutely_integrable_on
      {t:real^1 | A < drop t}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FIBRE_ABS_INTEGRABLE_BOUNDED_SUPPORT THEN
        EXISTS_TAC `b:real` THEN ASM_SIMP_TAC[NORM_1; COMPLEX_VEC_0];
        MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
        REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\t:real^1. (c:real->complex)(drop t)`;
      `\x:real^1. lift(A + drop x pow 2)`; `\y:real. &2 * y`;
      `{r:real^1 | &0 < drop r}`;
      `integral {t:real^1 | A < drop t} (\t. (c:real->complex)(drop t))`]
     HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1_ALT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
        REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
        MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^1`] THEN
        REWRITE_TAC[IN_ELIM_THM; LIFT_EQ; GSYM DROP_EQ; REAL_EQ_ADD_LCANCEL]
            THEN
        STRIP_TAC THEN
        RULE_ASSUM_TAC(REWRITE_RULE[LIFT_DROP; REAL_EQ_ADD_LCANCEL]) THEN
        SUBGOAL_THEN `abs(drop x) = abs(drop y)` MP_TAC THENL
         [ASM_REWRITE_TAC[REAL_EQ_SQUARE_ABS]; ASM_REAL_ARITH_TAC];
        X_GEN_TAC `y:real` THEN DISCH_TAC THEN
        REWRITE_TAC[o_DEF; LIFT_DROP] THEN
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
        MP_TAC(REAL_DIFF_CONV
          `((\y. A + y pow 2) has_real_derivative f') (atreal y)`) THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (\x:real^1. lift(A + drop x pow 2)) {r:real^1 | &0 < drop r} =
      {t:real^1 | A < drop t}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_IMAGE; LIFT_DROP]
          THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
        MATCH_MP_TAC(REAL_ARITH `&0 < (y:real) ==> (A:real) < A + y`) THEN
        ASM_SIMP_TAC[REAL_POW_LT];
        X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
        EXISTS_TAC `lift(sqrt(drop t - A))` THEN
        ASM_SIMP_TAC[LIFT_DROP; SQRT_POW_2; REAL_SUB_LE; REAL_LT_IMP_LE;
                     SQRT_POS_LT; REAL_SUB_LT] THEN
        REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
    SUBGOAL_THEN
     `!x:real^1. x IN {r:real^1 | &0 < drop r}
                 ==> abs(&2 * drop x) % (c:real->complex)(A + drop x pow 2) =
                     Cx(&2 * drop x) * c(A + drop x pow 2)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; COMPLEX_CMUL] THEN X_GEN_TAC `x:real^1` THEN
      DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
      EXISTS_TAC
       `\x:real^1. abs(&2 * drop x) % (c:real->complex)(A + drop x pow 2)` THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[]]) in
  prove
   (`!(c:real->complex) (A:real) (b:real).
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> c t = Cx(&0))
       ==> integral (:complex) (\v. c(A + norm v pow 2)) =
           Cx pi * integral {t:real^1 | A < drop t} (\t. c(drop t))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:real->complex`; `A:real`; `b:real`] FIBRE_RADIAL_SUBST)
        THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MP_TAC(ISPEC `\v:complex. (c:real->complex)(A + norm v pow 2)`
           FUBINI_POLAR) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FIBRE_ABS_INTEGRABLE_BOUNDED_SUPPORT THEN
      EXISTS_TAC `sqrt(abs b + abs A)` THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\v:complex. (c:real->complex)(A + norm v pow 2)) =
          (\t:real^1. c(drop t)) o (\v. lift(A + norm v pow 2))`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC]
            THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
         [REWRITE_TAC[LIFT_ADD; REAL_POW_2; LIFT_CMUL] THEN
          MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST]
            THEN
          MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
          REWRITE_TAC[CONTINUOUS_ON_LIFT_NORM;
                      REWRITE_RULE[o_DEF] CONTINUOUS_ON_LIFT_NORM];
          MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
          ASM_REWRITE_TAC[SUBSET_UNIV]];
        X_GEN_TAC `v:complex` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0]
            THEN
        FIRST_ASSUM MATCH_MP_TAC THEN
        SUBGOAL_THEN `abs b + abs A <= norm(v:complex) pow 2` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_TRANS THEN
          EXISTS_TAC `sqrt(abs b + abs A) pow 2` THEN CONJ_TAC THENL
           [SIMP_TAC[SQRT_POW_2; REAL_LE_ADD; REAL_ABS_POS; REAL_LE_REFL];
            MATCH_MP_TAC REAL_POW_LE2 THEN
            ASM_SIMP_TAC[SQRT_POS_LE; REAL_LE_ADD; REAL_ABS_POS]];
          REAL_ARITH_TAC]];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN BETA_TAC THEN
    SUBGOAL_THEN
     `!r:real^1. &0 <= drop r
         ==> integral (interval[vec 0,lift(&2 * pi)])
               (\t:real^1. drop r % (c:real->complex)
                  (A + norm(Cx(drop r) * cexp(ii * Cx(drop t))) pow 2)) =
             Cx pi * (Cx(&2 * drop r) * c(A + drop r pow 2))`
    ASSUME_TAC THENL
     [X_GEN_TAC `r:real^1` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; NORM_CEXP_II;
                  REAL_MUL_RID] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= (x:real) ==> abs x = x`] THEN
      REWRITE_TAC[INTEGRAL_CONST] THEN
      SIMP_TAC[CONTENT_1; DROP_VEC; LIFT_DROP; REAL_LE_MUL; REAL_POS;
               PI_POS_LE] THEN
      REWRITE_TAC[COMPLEX_CMUL; REAL_SUB_RZERO; CX_MUL] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `integral {r:real^1 | &0 < drop r}
      (\r. Cx pi * (Cx(&2 * drop r) * (c:real->complex)(A + drop r pow 2)))`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `integral {r:real^1 | &0 <= drop r}
        (\r. Cx pi * (Cx(&2 * drop r) * (c:real->complex)(A + drop r pow 2)))`
      THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
        MATCH_MP_TAC INTEGRAL_SPIKE_SET THEN MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
        EXISTS_TAC `{vec 0:real^1}` THEN
        REWRITE_TAC[NEGLIGIBLE_SING; SUBSET; IN_DIFF; IN_UNION; IN_ELIM_THM;
                    IN_SING] THEN
        REWRITE_TAC[GSYM DROP_EQ; DROP_VEC] THEN REAL_ARITH_TAC];
      MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL THEN
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]]);;

let FIBRE_ELLIPTIC_SIDE_ZERO_ZERO =
  let FIBRE_ELLIPTIC_FROB = prove
   (`!(r:real) (p:real) (u:complex) (t:real).
       &0 < r /\ &0 < p
       ==> inv_frob_sq
             (ring_mat2
               (Cx(sqrt r) * --(u * Cx p * cexp(--(Cx(t / &2) * ii))))
               (Cx(sqrt r) *
                (inv(Cx p) * cexp(Cx(t / &2) * ii) -
                 Cx(norm u pow 2) * Cx p * cexp(--(Cx(t / &2) * ii))))
               (Cx(sqrt r) * (Cx p * cexp(--(Cx(t / &2) * ii))))
               (Cx(sqrt r) * (cnj u * Cx p * cexp(--(Cx(t / &2) * ii))))) =
           r * (p pow 2 * (&1 + norm u pow 2) pow 2 + inv p pow 2 -
                &2 * norm u pow 2 * cos t)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `cexp(Cx(t / &2) * ii) * cexp(--(Cx(t / &2) * ii)) = Cx(&1)`
    MP_TAC THENL
     [REWRITE_TAC[GSYM CEXP_ADD; COMPLEX_ADD_RINV; CEXP_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(cos t) = (cexp(Cx(t / &2) * ii) pow 2 +
                   cexp(--(Cx(t / &2) * ii)) pow 2) / Cx(&2)`
    MP_TAC THENL
     [REWRITE_TAC[GSYM CEXP_N; CX_COS; ccos] THEN
      SUBGOAL_THEN `Cx(&2) * Cx(t / &2) * ii = ii * Cx t`
        (fun th -> REWRITE_TAC[COMPLEX_MUL_RNEG; COMPLEX_MUL_LNEG; th]) THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
      REWRITE_TAC[REAL_ARITH `&2 * (t:real) / &2 = t`] THEN
      MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
      ALL_TAC] THEN
    SUBGOAL_THEN `Cx(sqrt r) pow 2 = Cx r` MP_TAC THENL
     [ASM_SIMP_TAC[GSYM CX_POW; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `Cx p * inv(Cx p) = Cx(&1)` MP_TAC THENL
     [MATCH_MP_TAC COMPLEX_MUL_RINV THEN ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    REWRITE_TAC[inv_frob_sq; RING_MAT2_COMPONENT] THEN
    REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_SUB; CX_MUL; CX_POW; CX_INV;
                COMPLEX_NORM_POW_2] THEN
    REWRITE_TAC[CNJ_MUL; CNJ_SUB; CNJ_NEG; CNJ_CX; CNJ_INV; CNJ_CEXP; CNJ_II;
                CNJ_CNJ; COMPLEX_MUL_RNEG; COMPLEX_NEG_NEG] THEN
    CONV_TAC COMPLEX_RING) in
  let FIBRE_ELLIPTIC_TRANSFORM_ZERO_ZERO = prove
   (`!(c:real->complex) (r:real) (th:real).
       &0 < r
       ==> twisted_elliptic_transform (\g. c(inv_frob_sq g)) r th =
           Cx(&4 * sin th pow 2) *
           integral {p:real^1 | &0 < drop p}
             (\p. integral (:complex)
                (\u. inv(Cx(drop p)) * Cx(&2) *
                     c(r * (drop p pow 2 * (&1 + norm u pow 2) pow 2 +
                            inv(drop p) pow 2 - &2 * norm u pow 2 * cos th))))`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[twisted_elliptic_transform] THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
    REWRITE_TAC[FIBRE_FROB_SU2_AVERAGE] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:real^1` THEN DISCH_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:complex` THEN
    ASM_SIMP_TAC[FIBRE_ELLIPTIC_FROB; COS_NEG] THEN CONV_TAC COMPLEX_RING) in
  let FIBRE_ELLIPTIC_COERCIVE = prove
   (`!(r:real) (p:real) (th:real) (b:real).
       &0 < r /\ &0 < p
       ==> ?B. !x. B <= abs x
                   ==> b <= abs(r * (p pow 2 * (&1 + x) pow 2 + inv p pow 2 -
                                     &2 * x * cos th))`,
    REPEAT STRIP_TAC THEN
      EXISTS_TAC `&2 + (&4 + abs(b:real) / (r:real)) / (p:real) pow 2` THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN ABBREV_TAC `y = abs(x:real) - &1`
        THEN
    ABBREV_TAC `bb = abs(b:real) / (r:real)` THEN
    SUBGOAL_THEN `&0 < (p:real) pow 2` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (bb:real)` ASSUME_TAC THENL
     [EXPAND_TAC "bb" THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (&4 + (bb:real)) / (p:real) pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&4 + (bb:real)) / (p:real) pow 2 <= (y:real) /\ &1 <= y`
      STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&4 + (bb:real) <= (p:real) pow 2 * (y:real)` ASSUME_TAC THENL
     [UNDISCH_TAC `(&4 + (bb:real)) / (p:real) pow 2 <= (y:real)` THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:real) pow 2 <= (&1 + (x:real)) pow 2` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(&4 + (bb:real)) * (y:real) <= (p:real) pow 2 * (&1 +
        (x:real))
      pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
       EXISTS_TAC `((p:real) pow 2 * (y:real)) * y` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_TRANS THEN
          EXISTS_TAC `(p:real) pow 2 * (y:real) pow 2` THEN
        CONJ_TAC THENL
         [REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(bb:real) * &1 <= bb * (y:real)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(x:real) * cos th <= abs x` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `abs(a:real) <= b ==> a <= b`) THEN
      REWRITE_TAC[REAL_ABS_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS; COS_BOUND];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= inv(p:real) pow 2` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(bb:real) <= (p:real) pow 2 * (&1 + (x:real)) pow 2 + inv p pow 2 -
            &2 * x * cos th`
    MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "bb" THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC) in
  let FIBRE_ELLIPTIC_RADIAL = prove
   (`!(c:real->complex) (r:real) (p:real) (th:real).
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\
       (?b. !t. b <= abs t ==> c t = Cx(&0)) /\ &0 < r /\ &0 < p
       ==> integral (:complex)
             (\u. inv(Cx p) * Cx(&2) *
                  c(r * (p pow 2 * (&1 + norm u pow 2) pow 2 + inv p pow 2 -
                         &2 * norm u pow 2 * cos th))) =
           Cx pi *
           integral {s:real^1 | &0 < drop s}
             (\s. inv(Cx p) * Cx(&2) *
                  c(r * (p pow 2 * (&1 + drop s) pow 2 + inv p pow 2 -
                         &2 * drop s * cos th)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`r:real`; `p:real`; `th:real`; `b:real`]
           FIBRE_ELLIPTIC_COERCIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
    MP_TAC(ISPECL
     [`\x:real. inv(Cx p) * Cx(&2) *
                (c:real->complex)(r * (p pow 2 * (&1 + x) pow 2 + inv p pow 2 -
                                       &2 * x * cos th))`;
      `&0:real`; `B:real`] FIBRE_RADIAL_INTEGRAL) THEN
    BETA_TAC THEN REWRITE_TAC[REAL_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
      SUBGOAL_THEN
       `(\t:real^1. (c:real->complex)
           (r * (p pow 2 * (&1 + drop t) pow 2 + inv p pow 2 -
                 &2 * drop t * cos th))) =
        (\t. c(drop t)) o
        (lift o (\x. r * (p pow 2 * (&1 + x) pow 2 + inv p pow 2 -
                          &2 * x * cos th)) o drop)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM IMAGE_LIFT_UNIV; GSYM REAL_CONTINUOUS_ON] THEN
        MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN
        REWRITE_TAC[real_differentiable_on; real_differentiable] THEN
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        MP_TAC(DISCH_ALL(REAL_DIFF_CONV
         `((\x. r * (p pow 2 * (&1 + x) pow 2 + inv p pow 2 -
                     &2 * x * cos th)) has_real_derivative f') (atreal x)`))
                         THEN
        MESON_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
        ASM_REWRITE_TAC[SUBSET_UNIV]];
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(c:real->complex)(r * (p pow 2 * (&1 + t) pow 2 + inv p pow 2 -
                               &2 * t * cos th)) = Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]) in
  let FIBRE_ATN_ANTIDERIV = prove
   (`!(th:real) (q:real).
       &0 < th /\ th < pi
       ==> ((\q. atn((q - cos th) / sin th) / sin th) has_real_derivative
            inv(q pow 2 - &2 * q * cos th + &1)) (atreal q)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < sin th` ASSUME_TAC THENL
     [MATCH_MP_TAC SIN_POS_PI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 + ((q - cos th) / sin th) pow 2 =
                  (q pow 2 - &2 * q * cos th + &1) / sin th pow 2`
    ASSUME_TAC THENL
     [MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN UNDISCH_TAC `&0 < sin th` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < q pow 2 - &2 * q * cos th + &1` ASSUME_TAC THENL
     [MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN
      MP_TAC(SPEC `q - cos th` REAL_LE_POW_2) THEN
      MP_TAC(SPECL [`sin th`; `2`] REAL_POW_LT) THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(DISCH_ALL(REAL_DIFF_CONV
     `((\q. atn((q - cos th) / sin th) / sin th) has_real_derivative f')
      (atreal q)`)) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < q pow 2 - &2 * q * cos th + &1` THEN
    UNDISCH_TAC `&0 < sin th` THEN CONV_TAC REAL_FIELD) in
  let FIBRE_ATN_ACS = prove
   (`!(th:real) (q1:real) (q2:real).
       &0 < th /\ th < pi /\ &0 < q1 /\ q1 <= q2 /\ q1 * q2 = &1
       ==> atn((q2 - cos th) / sin th) - atn((q1 - cos th) / sin th) =
           acs((&2 - (q1 + q2) * cos th) / ((q1 + q2) - &2 * cos th))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < sin th` ASSUME_TAC THENL
     [MATCH_MP_TAC SIN_POS_PI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (q1 + q2) - &2 * cos th` ASSUME_TAC THENL
     [MP_TAC(SPEC `(q2:real) - q1` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `(sin th) pow 2` REAL_LE_POW_2) THEN
      MP_TAC(SPECL [`sin th`; `2`] REAL_POW_LT) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `cos th < &1` MP_TAC THENL
       [MP_TAC(SPEC `cos th - &1` REAL_LE_POW_2) THEN
        MP_TAC(SPECL [`sin th`; `2`] REAL_POW_LT) THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC `th:real` COS_BOUND) THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&2 <= (q1:real) + q2` MP_TAC THENL
       [MP_TAC(SPEC `(q2:real) - q1` REAL_LE_POW_2) THEN
        SUBGOAL_THEN `((q1:real) + q2) pow 2 = (q2 - q1) pow 2 + &4` MP_TAC
            THENL
         [UNDISCH_TAC `(q1:real) * q2 = &1` THEN CONV_TAC REAL_RING;
          ALL_TAC] THEN
        SUBGOAL_THEN `&0 < (q1:real) + q2` MP_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(SPECL [`&2:real`; `(q1:real) + q2`] REAL_LE_SQUARE_ABS) THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `acs(cos(atn((q2 - cos th) / sin th) -
                        atn((q1 - cos th) / sin th)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ACS_COS THEN
      MP_TAC(SPEC `(q2 - cos th) / sin th` ATN_BOUNDS) THEN
      MP_TAC(SPEC `(q1 - cos th) / sin th` ATN_BOUNDS) THEN
      SUBGOAL_THEN `atn((q1 - cos th) / sin th) <= atn((q2 - cos th) / sin th)`
      MP_TAC THENL
       [REWRITE_TAC[ATN_MONO_LE_EQ] THEN ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
        ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      AP_TERM_TAC] THEN
    REWRITE_TAC[COS_SUB; COS_ATN; SIN_ATN] THEN
    SUBGOAL_THEN
     `sqrt(&1 + ((q2 - cos th) / sin th) pow 2) *
      sqrt(&1 + ((q1 - cos th) / sin th) pow 2) =
      ((q1 + q2) - &2 * cos th) / sin th pow 2`
    MP_TAC THENL
     [SIMP_TAC[GSYM SQRT_MUL; REAL_LE_ADD; REAL_POS; REAL_LE_POW_2] THEN
      MATCH_MP_TAC SQRT_UNIQUE THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE;
           REAL_LE_POW_2];
        UNDISCH_TAC `&0 < sin th` THEN UNDISCH_TAC `(q1:real) * q2 = &1` THEN
        UNDISCH_TAC `sin th pow 2 + cos th pow 2 = &1` THEN CONV_TAC
            REAL_FIELD];
      ALL_TAC] THEN
    MP_TAC(SPEC `&1 + ((q2 - cos th) / sin th) pow 2` SQRT_POS_LT) THEN
    MP_TAC(SPEC `&1 + ((q1 - cos th) / sin th) pow 2` SQRT_POS_LT) THEN
    REWRITE_TAC[REAL_ARITH
     `&0 < &1 + (x:real) pow 2 <=> &0 <= x pow 2 \/ &0 < &1 + x pow 2`;
     REAL_LE_POW_2] THEN
    UNDISCH_TAC `&0 < sin th` THEN UNDISCH_TAC `(q1:real) * q2 = &1` THEN
    UNDISCH_TAC `sin th pow 2 + cos th pow 2 = &1` THEN
    UNDISCH_TAC `&0 < (q1 + q2) - &2 * cos th` THEN CONV_TAC REAL_FIELD) in
  let FIBRE_OPEN_REGION = prove
   (`!(g:real^(1,1)finite_sum->real^1).
       g continuous_on {z:real^(1,1)finite_sum | &0 < drop(fstcart z)}
       ==> open {z:real^(1,1)finite_sum |
                 &0 < drop(fstcart z) /\ &0 < drop(g z)}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `open {x:real^1 | &0 < drop x}` ASSUME_TAC THENL
     [REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      ALL_TAC] THEN
    SUBGOAL_THEN `open {z:real^(1,1)finite_sum | &0 < drop(fstcart z)}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`fstcart:real^(1,1)finite_sum->real^1`;
                     `(:real^(1,1)finite_sum)`; `{x:real^1 | &0 < drop x}`]
                    CONTINUOUS_OPEN_PREIMAGE) THEN
      ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; OPEN_UNIV; IN_UNIV;
                   IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`g:real^(1,1)finite_sum->real^1`;
                   `{z:real^(1,1)finite_sum | &0 < drop(fstcart z)}`;
                   `{x:real^1 | &0 < drop x}`] CONTINUOUS_OPEN_PREIMAGE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]) in
  let FIBRE_E_SUBST_A = prove
   (`!(h:real->complex) (a:real) (lo:real) (hi:real).
       &0 < a /\ &0 < lo /\
       (\q:real^1. h(drop q)) continuous_on interval[lift lo,lift hi] /\
       (!q. &0 < q /\ ~(lo <= q /\ q <= hi) ==> h q = Cx(&0))
       ==> integral {p:real^1 | &0 < drop p}
             (\p. inv(Cx(drop p)) * h(a * drop p pow 2)) =
           integral {q:real^1 | &0 < drop q}
             (\q. inv(Cx(&2 * drop q)) * h(drop q))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `lebesgue_measurable {p:real^1 | &0 < drop p}` ASSUME_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\q:real^1. inv(Cx(&2 * drop q)) * (h:real->complex)(drop q))
      absolutely_integrable_on {q:real^1 | &0 < drop q}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FIBRE_ABS_INT_COMPACT THEN
      MAP_EVERY EXISTS_TAC [`lift lo`; `lift hi`] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_INV THEN CONJ_TAC THENL
         [REWRITE_TAC[CX_MUL] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
          REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
          MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID];
          X_GEN_TAC `x:real^1` THEN
          REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; CX_INJ] THEN
              ASM_REAL_ARITH_TAC];
        X_GEN_TAC `x:real^1` THEN
        REWRITE_TAC[IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\q:real^1. inv(Cx(&2 * drop q)) * (h:real->complex)(drop q)`;
      `\x:real^1. lift(a * drop x pow 2)`; `\y:real. &2 * a * y`;
      `{p:real^1 | &0 < drop p}`;
      `integral {q:real^1 | &0 < drop q}
         (\q. inv(Cx(&2 * drop q)) * (h:real->complex)(drop q))`]
     HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1_ALT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^1`] THEN BETA_TAC THEN
        REWRITE_TAC[IN_ELIM_THM; LIFT_EQ; GSYM DROP_EQ] THEN STRIP_TAC THEN
        SUBGOAL_THEN `drop x pow 2 = drop y pow 2` MP_TAC THENL
         [ASM_SMT_TAC[REAL_EQ_MUL_LCANCEL; REAL_LT_IMP_NZ]; ALL_TAC] THEN
        REWRITE_TAC[GSYM REAL_EQ_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
        X_GEN_TAC `y:real` THEN DISCH_TAC THEN
        REWRITE_TAC[o_DEF; LIFT_DROP] THEN
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
        MP_TAC(REAL_DIFF_CONV
          `((\y. a * y pow 2) has_real_derivative f') (atreal y)`) THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (\x:real^1. lift(a * drop x pow 2)) {p:real^1 | &0 < drop p} =
      {q:real^1 | &0 < drop q}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_IMAGE; LIFT_DROP]
          THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_SIMP_TAC[REAL_POW_LT];
        X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
        EXISTS_TAC `lift(sqrt(drop t / a))` THEN
        ASM_SIMP_TAC[LIFT_DROP; SQRT_POW_2; REAL_LE_DIV; REAL_LT_IMP_LE;
                     REAL_LT_DIV; SQRT_POS_LT; REAL_DIV_LMUL; REAL_LT_IMP_NZ]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_CMUL; REAL_ABS_MUL; REAL_ABS_NUM] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) ==> abs x = x`] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM CX_INV; GSYM CX_MUL; CX_INJ] THEN
    UNDISCH_TAC `&0 < drop x` THEN UNDISCH_TAC `&0 < (a:real)` THEN
    CONV_TAC REAL_FIELD) in
  let FIBRE_E_SUBST_B = prove
   (`!(h:real->complex) (M:real) (K:real) (b:real).
       &0 < M /\ (\t:real^1. h(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> h t = Cx(&0))
       ==> integral {s:real^1 | &0 < drop s} (\s. h((&1 + drop s) * M + K)) =
           integral {t:real^1 | M + K < drop t} (\t. inv(Cx M) * h(drop t))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\t:real^1. (h:real->complex)(drop t)) absolutely_integrable_on
      {t:real^1 | M + K < drop t}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FIBRE_ABS_INTEGRABLE_BOUNDED_SUPPORT THEN
        EXISTS_TAC `b:real` THEN ASM_SIMP_TAC[NORM_1; COMPLEX_VEC_0];
        MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
        REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\t:real^1. inv(Cx M) * (h:real->complex)(drop t)`;
      `\x:real^1. lift((&1 + drop x) * M + K)`; `\y:real. (M:real)`;
      `{s:real^1 | &0 < drop s}`;
      `integral {t:real^1 | M + K < drop t}
         (\t. inv(Cx M) * (h:real->complex)(drop t))`]
     HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1_ALT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
        REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
        MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^1`] THEN BETA_TAC THEN
        REWRITE_TAC[IN_ELIM_THM; LIFT_EQ; GSYM DROP_EQ] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(drop x - drop y) * (M:real) = &0` MP_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[REAL_ENTIRE] THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
        REAL_ARITH_TAC;
        X_GEN_TAC `y:real` THEN DISCH_TAC THEN
        REWRITE_TAC[o_DEF; LIFT_DROP] THEN
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
        MP_TAC(REAL_DIFF_CONV
          `((\y. (&1 + y) * M + K) has_real_derivative f') (atreal y)`) THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (\x:real^1. lift((&1 + drop x) * M + K)) {s:real^1 | &0 < drop s} =
      {t:real^1 | M + K < drop t}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_IMAGE; LIFT_DROP]
          THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
        SUBGOAL_THEN `&0 < drop x * (M:real)` MP_TAC THENL
         [ASM_SIMP_TAC[REAL_LT_MUL]; REAL_ARITH_TAC];
        X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
        EXISTS_TAC `lift((drop t - K) / M - &1)` THEN
        REWRITE_TAC[LIFT_DROP; GSYM DROP_EQ] THEN
        ASM_SIMP_TAC[REAL_SUB_LT; REAL_LT_RDIV_EQ; REAL_MUL_LID] THEN
        REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
        UNDISCH_TAC `&0 < (M:real)` THEN CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL] THEN BETA_TAC THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM; COMPLEX_CMUL] THEN
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < (M:real) ==> abs M = M`; COMPLEX_MUL_ASSOC;
                 COMPLEX_MUL_RINV; CX_INJ; REAL_LT_IMP_NZ; COMPLEX_MUL_LID]) in
  let FIBRE_E_QSET = prove
   (`!(t:real) (x:real).
       &2 < t
       ==> (&0 < x /\ x + inv x < t <=>
            (t - sqrt(t pow 2 - &4)) / &2 < x /\
            x < (t + sqrt(t pow 2 - &4)) / &2)`,
    REPEAT STRIP_TAC THEN ABBREV_TAC `w = sqrt(t pow 2 - &4)` THEN
    SUBGOAL_THEN `&0 < (t:real) pow 2 - &4` ASSUME_TAC THENL
     [SUBGOAL_THEN `(t:real) pow 2 - &4 = (t - &2) * (t + &2)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (w:real) /\ w pow 2 = t pow 2 - &4` STRIP_ASSUME_TAC
        THENL
     [EXPAND_TAC "w" THEN ASM_SIMP_TAC[SQRT_POS_LE; SQRT_POW_2; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:real) < t` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `~((t:real) <= w) ==> w < t`) THEN DISCH_TAC THEN
      MP_TAC(SPECL [`(w:real) - t`; `(w:real) + t`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `&0 < (x:real)` THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    SUBGOAL_THEN `(x:real) + inv x = (x pow 2 + &1) / x` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < (x:real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `((x:real) - (t - w) / &2) * (x - (t + w) / &2) < &0`
      ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `(x:real) <= (t - w) / &2` THENL
       [MP_TAC(SPECL [`(t - w) / &2 - (x:real)`; `(t + w) / &2 - (x:real)`]
                     REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_CASES_TAC `(t + w) / &2 <= (x:real)` THENL
       [MP_TAC(SPECL [`(x:real) - (t - w) / &2`; `(x:real) - (t + w) / &2`]
                     REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      STRIP_TAC THEN
      MP_TAC(SPECL [`(x:real) - (t - w) / &2`; `(t + w) / &2 - (x:real)`]
                   REAL_LT_MUL) THEN ASM_REAL_ARITH_TAC]) in
  let FIBRE_E_BOX = prove
   (`!(K:real) (c:real).
       c < &1
       ==> ?S0 pl ph. &0 < pl /\
             !p s. &0 < p /\ &0 <= s /\
                   p pow 2 * (&1 + s) pow 2 + inv p pow 2 - &2 * s * c < K
                   ==> s <= S0 /\ pl <= p /\ p <= ph`,
    REPEAT STRIP_TAC THEN ABBREV_TAC `S0 = abs(K:real) / (&1 - c)` THEN
    SUBGOAL_THEN `&0 <= (S0:real)` ASSUME_TAC THENL
     [EXPAND_TAC "S0" THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`S0:real`; `inv(abs(K:real) + &2 * S0 + &1)`;
                          `abs(K:real) + &1`] THEN
   CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC; ALL_TAC]
       THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC `u = inv(p:real)` THEN
    SUBGOAL_THEN `(p:real) * u = &1 /\ &0 < u` STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "u" THEN ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ;
        REAL_LT_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:real) * p * u = s` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_MUL_RID]; ALL_TAC] THEN
    MP_TAC(SPEC `(p:real) * (&1 + s) - u` REAL_LE_POW_2) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`s:real`; `&1 - (c:real)`] REAL_LE_MUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `(s:real) <= S0` ASSUME_TAC THENL
     [EXPAND_TAC "S0" THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_SUB_LT] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `~((p:real) < x) ==> x <= p`) THEN DISCH_TAC THEN
      SUBGOAL_THEN `abs(K:real) + &2 * S0 + &1 < u` ASSUME_TAC THENL
       [EXPAND_TAC "u" THEN
        MP_TAC(SPECL [`p:real`; `inv(abs(K:real) + &2 * S0 + &1)`]
                      REAL_LT_INV2) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_INV_INV];
        ALL_TAC] THEN
      MP_TAC(SPECL [`u:real`; `(u:real) - &1`] REAL_LE_MUL) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
      MP_TAC(SPEC `(p:real) * (&1 + s)` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `~(x < (p:real)) ==> p <= x`) THEN DISCH_TAC THEN
      MP_TAC(SPECL [`p:real`; `(p:real) - &1`] REAL_LE_MUL) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
      MP_TAC(SPECL [`s:real`; `(p:real) pow 2 - &1`] REAL_LE_MUL) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
      MP_TAC(SPEC `(s:real) * p` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `u:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC]) in
  let FIBRE_E_S1 = prove
   (`!(C:real->complex) (th:real) (b:real).
       &0 < th /\ th < pi /\ (\t:real^1. C(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> C t = Cx(&0))
       ==> integral {p:real^1 | &0 < drop p}
             (\p. integral {s:real^1 | &0 < drop s}
                (\s. inv(Cx(drop p)) *
                     C(drop p pow 2 * (&1 + drop s) pow 2 + inv(drop p) pow 2 -
                       &2 * drop s * cos th))) =
           integral {s:real^1 | &0 < drop s}
             (\s. integral {p:real^1 | &0 < drop p}
                (\p. inv(Cx(drop p)) *
                     C(drop p pow 2 * (&1 + drop s) pow 2 + inv(drop p) pow 2 -
                       &2 * drop s * cos th)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`abs(b:real) + &1`; `cos th`] FIBRE_E_BOX) THEN ANTS_TAC THENL
     [MP_TAC(SPECL [`(&0:real)`; `th:real`] COS_MONO_LT) THEN
      ASM_SIMP_TAC[COS_0; REAL_LE_REFL; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`S0:real`; `pl:real`; `ph:real`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\p s:real^1. inv(Cx(drop p)) *
         (C:real->complex)(drop p pow 2 * (&1 + drop s) pow 2 +
                           inv(drop p) pow 2 - &2 * drop s * cos th)`;
      `\p:real^1. &0 < drop p`; `\(p:real^1) (s:real^1). &0 < drop s`;
      `\s:real^1. &0 < drop s`; `\(p:real^1) (s:real^1). &0 < drop p`;
      `pastecart (lift pl) (lift(&0))`; `pastecart (lift ph) (lift S0)`]
     FIBRE_SWAP) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CONJ_ACI];
      MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      MATCH_MP_TAC FIBRE_OPEN_REGION THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART; ETA_AX];
      REWRITE_TAC[GSYM PCROSS_INTERVAL] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
       [ALL_TAC;
        MATCH_MP_TAC FIBRE_CONT_C THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[CX_ADD; CX_SUB; CX_MUL; CX_POW; CX_INV]] THEN
      REPEAT(FIRST[MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW;
                   MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_INV THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_CX_DROP;
                   MATCH_ACCEPT_TAC CONTINUOUS_ON_CONST]) THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; LINEAR_SNDCART; ETA_AX]
          THEN
      REWRITE_TAC[FORALL_PASTECART; PASTECART_IN_PCROSS; FSTCART_PASTECART;
                  IN_INTERVAL_1; LIFT_DROP; CX_INJ] THEN
      ASM_SMT_TAC[REAL_LT_IMP_NZ; REAL_LTE_TRANS];
      MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^1`] THEN
      REWRITE_TAC[GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS; IN_INTERVAL_1;
                  LIFT_DROP] THEN STRIP_TAC THEN
      MATCH_MP_TAC(COMPLEX_RING `w = Cx(&0) ==> (v:complex) * w = Cx(&0)`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`drop x`; `drop y`]) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]) in
  let FIBRE_E_BOX2 = prove
   (`!(K:real) (c:real).
       c < &1
       ==> ?S0 ql qh. &0 < ql /\
             !q s. &0 < q /\ &0 <= s /\
                   (&1 + s) * (q + inv q - &2 * c) + &2 * c < K
                   ==> s <= S0 /\ ql <= q /\ q <= qh`,
    REPEAT STRIP_TAC THEN ABBREV_TAC `S0 = abs(K:real) / (&1 - c)` THEN
    SUBGOAL_THEN `&0 <= (S0:real)` ASSUME_TAC THENL
     [EXPAND_TAC "S0" THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`S0:real`; `inv(abs(K:real) + &1)`;
                          `abs(K:real) + &1`] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC `u = inv(q:real)` THEN
    SUBGOAL_THEN `(q:real) * u = &1 /\ &0 < u` STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "u" THEN ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ;
        REAL_LT_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `(q:real) * q * u = q` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_MUL_RID]; ALL_TAC] THEN
    MP_TAC(SPECL [`((q:real) - &1) pow 2`; `u:real`] REAL_LE_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_IMP_LE]; DISCH_TAC] THEN
    SUBGOAL_THEN `&2 <= (q:real) + u` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`s:real`; `(q:real) + u - &2`] REAL_LE_MUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(SPECL [`s:real`; `&1 - (c:real)`] REAL_LE_MUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `(s:real) <= S0` ASSUME_TAC THENL
     [EXPAND_TAC "S0" THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_SUB_LT] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `~((q:real) < x) ==> x <= q`) THEN DISCH_TAC THEN
      SUBGOAL_THEN `abs(K:real) + &1 < u` ASSUME_TAC THENL
       [EXPAND_TAC "u" THEN
        MP_TAC(SPECL [`q:real`; `inv(abs(K:real) + &1)`] REAL_LT_INV2) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_INV_INV];
        ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `~(x < (q:real)) ==> q <= x`) THEN DISCH_TAC THEN
      ASM_REAL_ARITH_TAC]) in
  let FIBRE_E_S2 = prove
   (`!(C:real->complex) (th:real) (b:real).
       &0 < th /\ th < pi /\ (\t:real^1. C(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> C t = Cx(&0))
       ==> integral {s:real^1 | &0 < drop s}
             (\s. integral {q:real^1 | &0 < drop q}
                (\q. inv(Cx(&2 * drop q)) *
                     C((&1 + drop s) * (drop q + inv(drop q) - &2 * cos th) +
                       &2 * cos th))) =
           integral {q:real^1 | &0 < drop q}
             (\q. integral {s:real^1 | &0 < drop s}
                (\s. inv(Cx(&2 * drop q)) *
                     C((&1 + drop s) * (drop q + inv(drop q) - &2 * cos th) +
                       &2 * cos th)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`abs(b:real) + &1`; `cos th`] FIBRE_E_BOX2) THEN ANTS_TAC
        THENL
     [MP_TAC(SPECL [`(&0:real)`; `th:real`] COS_MONO_LT) THEN
      ASM_SIMP_TAC[COS_0; REAL_LE_REFL; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`S0:real`; `ql:real`; `qh:real`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\s q:real^1. inv(Cx(&2 * drop q)) *
         (C:real->complex)((&1 + drop s) * (drop q + inv(drop q) - &2 * cos th)
             +
                           &2 * cos th)`;
      `\s:real^1. &0 < drop s`; `\(s:real^1) (q:real^1). &0 < drop q`;
      `\q:real^1. &0 < drop q`; `\(s:real^1) (q:real^1). &0 < drop s`;
      `pastecart (lift(&0)) (lift ql)`; `pastecart (lift S0) (lift qh)`]
     FIBRE_SWAP) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CONJ_ACI];
      MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      MATCH_MP_TAC FIBRE_OPEN_REGION THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART; ETA_AX];
      REWRITE_TAC[GSYM PCROSS_INTERVAL] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
       [REWRITE_TAC[CX_MUL];
        MATCH_MP_TAC FIBRE_CONT_C THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[CX_ADD; CX_SUB; CX_MUL; CX_POW; CX_INV]] THEN
      REPEAT(FIRST[MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW;
                   MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_INV THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_CX_DROP;
                   MATCH_ACCEPT_TAC CONTINUOUS_ON_CONST]) THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; LINEAR_SNDCART; ETA_AX]
          THEN
      REWRITE_TAC[FORALL_PASTECART; PASTECART_IN_PCROSS; FSTCART_PASTECART;
                  SNDCART_PASTECART; IN_INTERVAL_1; LIFT_DROP; CX_INJ;
                  COMPLEX_ENTIRE; REAL_OF_NUM_EQ; ARITH_EQ] THEN
      ASM_SMT_TAC[REAL_LT_IMP_NZ; REAL_LTE_TRANS];
      MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^1`] THEN
      REWRITE_TAC[GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS; IN_INTERVAL_1;
                  LIFT_DROP] THEN STRIP_TAC THEN
      MATCH_MP_TAC(COMPLEX_RING `w = Cx(&0) ==> (v:complex) * w = Cx(&0)`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`drop y`; `drop x`]) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]) in
  let FIBRE_E_S3 = prove
   (`!(C:real->complex) (th:real) (b:real).
       &0 < th /\ th < pi /\ (\t:real^1. C(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> C t = Cx(&0))
       ==> integral {q:real^1 | &0 < drop q}
             (\q. integral {t:real^1 | drop q + inv(drop q) < drop t}
                (\t. inv(Cx(&2 * (drop q pow 2 - &2 * drop q * cos th + &1))) *
                     C(drop t))) =
           integral {t:real^1 | &2 < drop t}
             (\t. integral {q:real^1 | &0 < drop q /\
                                       drop q + inv(drop q) < drop t}
                (\q. inv(Cx(&2 * (drop q pow 2 - &2 * drop q * cos th + &1))) *
                     C(drop t)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!x:real. &0 < x ==> &2 <= x + inv x` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`((x:real) - &1) pow 2`; `inv(x:real)`] REAL_LE_MUL) THEN
      ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
      SUBGOAL_THEN `(x:real) * inv x = &1` ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ]; ALL_TAC] THEN
      SUBGOAL_THEN `(x:real) * x * inv x = x` MP_TAC THENL
       [ASM_REWRITE_TAC[REAL_MUL_RID]; ALL_TAC] THEN
      UNDISCH_TAC `(x:real) * inv x = &1` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\q t:real^1. inv(Cx(&2 * (drop q pow 2 - &2 * drop q * cos th + &1))) *
                    (C:real->complex)(drop t)`;
      `\q:real^1. &0 < drop q`;
      `\(q:real^1) (t:real^1). drop q + inv(drop q) < drop t`;
      `\t:real^1. &2 < drop t`;
      `\(q:real^1) (t:real^1). &0 < drop q /\ drop q + inv(drop q) < drop t`;
      `pastecart (lift(inv(abs(b:real) + &1))) (lift(&0))`;
      `pastecart (lift(abs(b:real) + &1)) (lift(abs(b:real) + &1))`]
     FIBRE_SWAP) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^1`] THEN EQ_TAC THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(MP (SPEC `drop(x:real^1)`
                  (ASSUME `!x:real. &0 < x ==> &2 <= x + inv x`))
                (ASSUME `&0 < drop(x:real^1)`)) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      MP_TAC(ISPEC `\z:real^(1,1)finite_sum.
         lift(drop(sndcart z) - (drop(fstcart z) + inv(drop(fstcart z))))`
        FIBRE_OPEN_REGION) THEN
      BETA_TAC THEN REWRITE_TAC[LIFT_DROP; REAL_SUB_LT] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ONCE_REWRITE_TAC[GSYM CONTINUOUS_ON_CX_LIFT] THEN
      REWRITE_TAC[CX_SUB; CX_ADD; CX_INV] THEN
      REPEAT(FIRST[MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_INV THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_CX_DROP]) THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; LINEAR_SNDCART; ETA_AX]
          THEN
      REWRITE_TAC[IN_ELIM_THM; CX_INJ] THEN MESON_TAC[REAL_LT_IMP_NZ];
      REWRITE_TAC[GSYM PCROSS_INTERVAL] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_INV THEN CONJ_TAC THENL
         [ALL_TAC;
          X_GEN_TAC `z:real^(1,1)finite_sum` THEN DISCH_TAC THEN
          REWRITE_TAC[CX_INJ] THEN
          MP_TAC(SPEC `drop(fstcart(z:real^(1,1)finite_sum)) - cos th`
                      REAL_LE_POW_2) THEN
          MP_TAC(SPECL [`sin th`; `2`] REAL_POW_LT) THEN
          MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN
          ASM_SIMP_TAC[SIN_POS_PI] THEN REAL_ARITH_TAC];
        MATCH_MP_TAC FIBRE_CONT_C THEN ASM_REWRITE_TAC[]] THEN
      REWRITE_TAC[CX_ADD; CX_SUB; CX_MUL; CX_POW] THEN
      REPEAT(FIRST[MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW;
                   MATCH_MP_TAC CONTINUOUS_ON_CX_DROP;
                   MATCH_ACCEPT_TAC CONTINUOUS_ON_CONST]) THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; LINEAR_SNDCART; ETA_AX];
      MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^1`] THEN
      REWRITE_TAC[GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS; IN_INTERVAL_1;
                  LIFT_DROP] THEN STRIP_TAC THEN
      MATCH_MP_TAC(COMPLEX_RING `w = Cx(&0) ==> (v:complex) * w = Cx(&0)`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `&0 < inv(drop(x:real^1))` ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_INV]; ALL_TAC] THEN
      MP_TAC(SPECL [`inv(drop(x:real^1))`; `abs(b:real) + &1`] REAL_LT_INV2)
          THEN
      REWRITE_TAC[REAL_INV_INV] THEN ASM_REAL_ARITH_TAC]) in
  let FIBRE_E_INNER_HAS = prove
   (`!(th:real) (t:real).
       &0 < th /\ th < pi /\ &2 < t
       ==> ((\q:real^1. inv(Cx(&2 * (drop q pow 2 - &2 * drop q * cos th +
           &1))))
            has_integral
            Cx(acs((&2 - t * cos th) / (t - &2 * cos th)) / (&2 * sin th)))
           {q:real^1 | &0 < drop q /\ drop q + inv(drop q) < t}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{q:real^1 | &0 < drop q /\ drop q + inv(drop q) < t} =
      interval(lift((t - sqrt(t pow 2 - &4)) / &2),
               lift((t + sqrt(t pow 2 - &4)) / &2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN
      ASM_SIMP_TAC[FIBRE_E_QSET];
      ALL_TAC] THEN
    REWRITE_TAC[HAS_INTEGRAL_OPEN_INTERVAL] THEN
    ABBREV_TAC `w = sqrt(t pow 2 - &4)` THEN
    SUBGOAL_THEN `&0 < (t:real) pow 2 - &4` ASSUME_TAC THENL
     [SUBGOAL_THEN `(t:real) pow 2 - &4 = (t - &2) * (t + &2)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (w:real) /\ w pow 2 = t pow 2 - &4` STRIP_ASSUME_TAC
        THENL
     [EXPAND_TAC "w" THEN ASM_SIMP_TAC[SQRT_POS_LE; SQRT_POW_2; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:real) < t` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `~((t:real) <= w) ==> w < t`) THEN DISCH_TAC THEN
      MP_TAC(SPECL [`(w:real) - t`; `(w:real) + t`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < sin th` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SIN_POS_PI]; ALL_TAC] THEN
    MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`th:real`; `(t - w) / &2`; `(t + w) / &2`] FIBRE_ATN_ACS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(t - w) / &2 + (t + w) / &2 = (t:real)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "acs") THEN
    MATCH_MP_TAC HAS_INTEGRAL_EQ THEN
    EXISTS_TAC
     `\q:real^1. Cx(inv(&2 * (drop q pow 2 - &2 * drop q * cos th + &1)))` THEN
    CONJ_TAC THENL [REWRITE_TAC[GSYM CX_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`\x. inv(&2 * (x pow 2 - &2 * x * cos th + &1))`;
                   `acs((&2 - t * cos th) / (t - &2 * cos th)) / (&2 * sin th)`;
                   `(t - w) / &2`; `(t + w) / &2`]
                  FIBRE_HAS_REAL_INTEGRAL_CX) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`\q. inv(&2) * (atn((q - cos th) / sin th) / sin th)`;
                   `\x. inv(&2 * (x pow 2 - &2 * x * cos th + &1))`;
                   `(t - w) / &2`; `(t + w) / &2`]
                  REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      REWRITE_TAC[REAL_INV_MUL] THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
      ASM_SIMP_TAC[FIBRE_ATN_ANTIDERIV];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REMOVE_THEN "acs" MP_TAC THEN UNDISCH_TAC `&0 < sin th` THEN
    CONV_TAC REAL_FIELD) in
  let FIBRE_E3_A = prove
   (`!(C:real->complex) (th:real) (b:real) (s:real).
       &0 < th /\ th < pi /\ (\t:real^1. C(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> C t = Cx(&0)) /\ &0 < s
       ==> integral {p:real^1 | &0 < drop p}
             (\p. inv(Cx(drop p)) *
                  C(drop p pow 2 * (&1 + s) pow 2 + inv(drop p) pow 2 -
                    &2 * s * cos th)) =
           integral {q:real^1 | &0 < drop q}
             (\q. inv(Cx(&2 * drop q)) *
                  C((&1 + s) * (drop q + inv(drop q) - &2 * cos th) +
                    &2 * cos th))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`abs(b:real) + &1`; `cos th`] FIBRE_E_BOX2) THEN ANTS_TAC
        THENL
     [MP_TAC(SPECL [`(&0:real)`; `th:real`] COS_MONO_LT) THEN
      ASM_SIMP_TAC[COS_0; REAL_LE_REFL; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`S0:real`; `ql:real`; `qh:real`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\x:real. (C:real->complex)((&1 + s) * (x + inv x - &2 * cos th) +
                                  &2 * cos th)`;
      `&1 + s:real`; `ql:real`; `qh:real`] FIBRE_E_SUBST_A) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC FIBRE_CONT_C THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[CX_ADD; CX_SUB; CX_MUL; CX_INV] THEN
        REPEAT(FIRST[MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC;
                     MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC;
                     MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC;
                     MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_INV THEN CONJ_TAC;
                     MATCH_MP_TAC CONTINUOUS_ON_CX_DROP;
                     MATCH_ACCEPT_TAC CONTINUOUS_ON_CONST]) THEN
        REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; CX_INJ; CONTINUOUS_ON_ID] THEN
        REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
        X_GEN_TAC `q:real` THEN STRIP_TAC THEN
        FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN
        DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`q:real`; `s:real`]) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:real^1` THEN DISCH_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `&0 < &1 + s:real` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < &1 + s:real` THEN UNDISCH_TAC `&0 < drop(p:real^1)` THEN
    CONV_TAC REAL_FIELD) in
  let FIBRE_E3_B = prove
   (`!(C:real->complex) (th:real) (b:real) (q:real).
       &0 < th /\ th < pi /\ (\t:real^1. C(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> C t = Cx(&0)) /\ &0 < q
       ==> integral {s:real^1 | &0 < drop s}
             (\s. inv(Cx(&2 * q)) *
                  C((&1 + drop s) * (q + inv q - &2 * cos th) + &2 * cos th)) =
           integral {t:real^1 | q + inv q < drop t}
             (\t. inv(Cx(&2 * (q pow 2 - &2 * q * cos th + &1))) * C(drop t))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `cos th < &1` ASSUME_TAC THENL
     [MP_TAC(SPECL [`(&0:real)`; `th:real`] COS_MONO_LT) THEN
      ASM_SIMP_TAC[COS_0; REAL_LE_REFL; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 <= (q:real) + inv q` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_FIELD `&0 < (q:real) ==> q + inv q = (q pow 2 + &1) /
         q`;
                   REAL_LE_RDIV_EQ] THEN
      MP_TAC(SPEC `(q:real) - &1` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (q:real) + inv q - &2 * cos th` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\x:real. inv(Cx(&2 * q)) * (C:real->complex) x`;
      `(q:real) + inv q - &2 * cos th`; `&2 * cos th`; `b:real`]
     FIBRE_E_SUBST_B) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
        ASM_REWRITE_TAC[CONTINUOUS_ON_CONST];
        ASM_SIMP_TAC[COMPLEX_MUL_RZERO]];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `((q:real) + inv q - &2 * cos th) + &2 * cos th = q + inv q`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_INV_MUL; GSYM CX_MUL] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < (q:real)` THEN CONV_TAC REAL_FIELD) in
  let FIBRE_E3 = prove
   (`!(C:real->complex) (th:real) (b:real).
       &0 < th /\ th < pi /\ (\t:real^1. C(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> C t = Cx(&0))
       ==> integral {p:real^1 | &0 < drop p}
             (\p. integral {s:real^1 | &0 < drop s}
                (\s. inv(Cx(drop p)) *
                     C(drop p pow 2 * (&1 + drop s) pow 2 + inv(drop p) pow 2 -
                       &2 * drop s * cos th))) =
           integral {t:real^1 | &2 < drop t}
             (\t. C(drop t) *
                  Cx(acs((&2 - drop t * cos th) / (drop t - &2 * cos th)) /
                     (&2 * sin th)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`C:real->complex`; `th:real`; `b:real`] FIBRE_E_S1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `integral {s:real^1 | &0 < drop s}
        (\s. integral {q:real^1 | &0 < drop q}
           (\q. inv(Cx(&2 * drop q)) *
                (C:real->complex)
                ((&1 + drop s) * (drop q + inv(drop q) - &2 * cos th) +
                 &2 * cos th)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
      X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC FIBRE_E3_A THEN EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`C:real->complex`; `th:real`; `b:real`] FIBRE_E_S2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `integral {q:real^1 | &0 < drop q}
        (\q. integral {t:real^1 | drop q + inv(drop q) < drop t}
           (\t. inv(Cx(&2 * (drop q pow 2 - &2 * drop q * cos th + &1))) *
                (C:real->complex)(drop t)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
      X_GEN_TAC `q:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC FIBRE_E3_B THEN EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`C:real->complex`; `th:real`; `b:real`] FIBRE_E_S3) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
    X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`th:real`; `drop(t:real^1)`] FIBRE_E_INNER_HAS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\q:real^1. inv(Cx(&2 * (drop q pow 2 - &2 * drop q * cos th + &1)))`;
      `{q:real^1 | &0 < drop q /\ drop q + inv(drop q) < drop(t:real^1)}`;
      `(C:real->complex)(drop(t:real^1))`] INTEGRAL_COMPLEX_RMUL) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_MESON_TAC[integrable_on]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM) in
  let FIBRE_E_SINT = prove
   (`!(c:real->complex) (r:real) (th:real) (p:real).
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\
       (?b. !t. b <= abs t ==> c t = Cx(&0)) /\
       &0 < r /\ &0 < th /\ th < pi /\ &0 < p
       ==> (\s:real^1. inv(Cx p) * Cx(&2) *
                c(r * (p pow 2 * (&1 + drop s) pow 2 + inv p pow 2 -
                       &2 * drop s * cos th)))
           integrable_on {s:real^1 | &0 < drop s}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`abs(b:real) / r + &1`; `cos th`] FIBRE_E_BOX) THEN
    ANTS_TAC THENL
     [MP_TAC(SPECL [`(&0:real)`; `th:real`] COS_MONO_LT) THEN
      ASM_SIMP_TAC[COS_0; REAL_LE_REFL; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`S0:real`; `pl:real`; `ph:real`] THEN STRIP_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC FIBRE_ABS_INT_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`lift(&0)`; `lift S0`] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC FIBRE_CONT_C THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[CX_ADD; CX_SUB; CX_MUL; CX_POW; CX_INV] THEN
      REPEAT(FIRST[MATCH_ACCEPT_TAC CONTINUOUS_ON_CONST;
                   MATCH_ACCEPT_TAC CONTINUOUS_ON_ID;
                   MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW;
                   MATCH_MP_TAC CONTINUOUS_ON_CX_DROP]);
      REWRITE_TAC[IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN
      X_GEN_TAC `s:real^1` THEN STRIP_TAC THEN
      MATCH_MP_TAC(COMPLEX_RING
       `w = Cx(&0) ==> (u:complex) * v * w = Cx(&0)`) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`p:real`; `drop(s:real^1)`]) THEN
      ANTS_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `(x:real) <= y ==> x < y + &1`) THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC]) in
  let FIBRE_E_TINT = prove
   (`!(C:real->complex) (th:real) (b:real).
       &0 < th /\ th < pi /\ (\t:real^1. C(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> C t = Cx(&0))
       ==> (\t:real^1. C(drop t) *
                Cx(acs((&2 - drop t * cos th) / (drop t - &2 * cos th)) /
                   (&2 * sin th)))
           integrable_on {t:real^1 | &2 < drop t}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `cos th < &1` ASSUME_TAC THENL
     [MP_TAC(SPECL [`(&0:real)`; `th:real`] COS_MONO_LT) THEN
      ASM_SIMP_TAC[COS_0; REAL_LE_REFL; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    MP_TAC(SPEC `th:real` COS_BOUNDS) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:real. &2 <= x ==> abs((&2 - x * cos th) / (x - &2 * cos th)) <= &1`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `&0 < (x:real) - &2 * cos th` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ABS_DIV; REAL_LE_LDIV_EQ;
                   REAL_ARITH `&0 < (y:real) ==> abs y = y`] THEN
      MP_TAC(SPECL [`(x:real) - &2`; `&1 + cos th`] REAL_LE_MUL) THEN
      MP_TAC(SPECL [`(x:real) + &2`; `&1 - cos th`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC FIBRE_ABS_INT_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`lift(&2)`; `lift(abs b + &2)`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
        ASM_REWRITE_TAC[SUBSET_UNIV];
        ALL_TAC] THEN
      REWRITE_TAC[CX_DIV; complex_div] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
      EXISTS_TAC `cacs o (\t:real^1. Cx((&2 - drop t * cos th) /
                                         (drop t - &2 * cos th)))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; o_THM] THEN BETA_TAC THEN
        REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC CX_ACS THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [REWRITE_TAC[CX_DIV; CX_SUB; CX_MUL; complex_div] THEN
        REPEAT(FIRST[MATCH_ACCEPT_TAC CONTINUOUS_ON_CONST;
                     MATCH_ACCEPT_TAC CONTINUOUS_ON_ID;
                     MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC;
                     MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC;
                     MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_INV THEN CONJ_TAC;
                     MATCH_MP_TAC CONTINUOUS_ON_CX_DROP]) THEN
        REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; GSYM CX_MUL; GSYM CX_SUB;
                    CX_INJ] THEN
        REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `{w:complex | real w /\ abs(Re w) <= &1}` THEN
        REWRITE_TAC[CONTINUOUS_ON_CACS_REAL; SUBSET; FORALL_IN_IMAGE;
                    IN_ELIM_THM; REAL_CX; RE_CX; IN_INTERVAL_1; LIFT_DROP] THEN
        REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN
      X_GEN_TAC `t:real^1` THEN STRIP_TAC THEN
      MATCH_MP_TAC(COMPLEX_RING `u = Cx(&0) ==> u * (v:complex) = Cx(&0)`) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]) in
  let FIBRE_HALF_SCALE = prove
   (`!(G:real->complex) (r:real) (a:real) (i:complex).
       &0 < r /\ ((\t:real^1. G(drop t)) has_integral i) {t:real^1 | a < drop t}
       ==> ((\x:real^1. G(inv r * drop x)) has_integral (r % i))
           {x:real^1 | r * a < drop x}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\t:real^1. (G:real->complex)(drop t)`; `i:complex`;
                   `{t:real^1 | a < drop t}`; `inv(r:real)`; `vec 0:real^1`]
                  HAS_INTEGRAL_AFFINITY) THEN
    ASM_SIMP_TAC[REAL_INV_EQ_0; REAL_LT_IMP_NZ; DIMINDEX_1; REAL_POW_1;
                 REAL_INV_INV; VECTOR_ADD_RID; VECTOR_MUL_RZERO; VECTOR_NEG_0;
                 DROP_CMUL; REAL_ABS_INV;
                 REAL_ARITH `&0 < (r:real) ==> abs r = r`] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^1` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:real^1` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[DROP_CMUL; REAL_LT_LMUL_EQ];
      DISCH_TAC THEN EXISTS_TAC `inv r % (y:real^1)` THEN
      ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ;
                   VECTOR_MUL_LID; DROP_CMUL] THEN
      MATCH_MP_TAC REAL_LT_LCANCEL_IMP THEN EXISTS_TAC `r:real` THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ;
                   REAL_MUL_LID]]) in
  let FIBRE_HALF_SCALE_INT = prove
   (`!(G:real->complex) (r:real) (a:real).
       &0 < r /\ (\t:real^1. G(drop t)) integrable_on {t:real^1 | a < drop t}
       ==> (\x:real^1. G(inv r * drop x)) integrable_on
           {x:real^1 | r * a < drop x} /\
           integral {x:real^1 | r * a < drop x} (\x. G(inv r * drop x)) =
           r % integral {t:real^1 | a < drop t} (\t. G(drop t))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o MATCH_MP INTEGRABLE_INTEGRAL)) THEN
    DISCH_THEN(MP_TAC o CONJ (ASSUME `&0 < (r:real)`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP FIBRE_HALF_SCALE) THEN
    SMT_TAC[integrable_on; INTEGRAL_UNIQUE]) in
  prove
   (`!(c:real->complex) (r:real) (th:real).
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\
       (?b. !t. b <= abs t ==> c t = Cx(&0)) /\
       &0 < r /\ &0 < th /\ th < pi
       ==> twisted_elliptic_transform (\g. c(inv_frob_sq g)) r th =
           elliptic_fibre_side 0 0 c r th`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `cos th < &1` ASSUME_TAC THENL
     [MP_TAC(SPECL [`(&0:real)`; `th:real`] COS_MONO_LT) THEN
      ASM_SIMP_TAC[COS_0; REAL_LE_REFL; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < sin th` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SIN_POS_PI]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\t:real^1. Cx(&2 * pi) * (c:real->complex)(r * drop t))
      continuous_on (:real^1)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC FIBRE_CONT_C THEN ASM_REWRITE_TAC[CX_MUL] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:real. abs(b:real) / r <= abs t
               ==> Cx(&2 * pi) * (c:real->complex)(r * t) = Cx(&0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC(COMPLEX_RING `w = Cx(&0) ==> (u:complex) * w = Cx(&0)`) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `abs(b:real) / r <= abs(t:real)` THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ABS_MUL;
                   REAL_ARITH `&0 < (r:real) ==> abs r = r`] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`c:real->complex`; `r:real`; `th:real`]
           FIBRE_ELLIPTIC_TRANSFORM_ZERO_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `Cx(&4 * sin th pow 2) *
      integral {p:real^1 | &0 < drop p}
       (\p. integral {s:real^1 | &0 < drop s}
         (\s. inv(Cx(drop p)) * Cx(&2 * pi) *
              (c:real->complex)
              (r * (drop p pow 2 * (&1 + drop s) pow 2 + inv(drop p) pow 2 -
                    &2 * drop s * cos th))))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN MATCH_MP_TAC INTEGRAL_EQ THEN
      REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
      X_GEN_TAC `p:real^1` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:real->complex`; `r:real`; `drop(p:real^1)`; `th:real`]
             FIBRE_ELLIPTIC_RADIAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(SPECL [`c:real->complex`; `r:real`; `th:real`; `drop(p:real^1)`]
             FIBRE_E_SINT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[];
        DISCH_TAC] THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP INTEGRAL_COMPLEX_LMUL th)]) THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN BETA_TAC THEN
      REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\x:real. Cx(&2 * pi) * (c:real->complex)(r * x)`;
                   `th:real`; `abs(b:real) / r`] FIBRE_E3) THEN
    BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`\x:real. Cx(&2 * pi) * (c:real->complex)(r * x)`;
                   `th:real`; `abs(b:real) / r`] FIBRE_E_TINT) THEN
    BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`\x:real. (Cx(&2 * pi) * (c:real->complex)(r * x)) *
                Cx(acs((&2 - x * cos th) / (x - &2 * cos th)) / (&2 * sin th))`;
      `r:real`; `(&2:real)`] FIBRE_HALF_SCALE_INT) THEN
    BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_CMUL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sint") MP_TAC) THEN
    DISCH_THEN(MP_TAC o AP_TERM `(*) (inv(Cx r)):complex->complex`) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; CX_INJ; REAL_LT_IMP_NZ;
                 COMPLEX_MUL_LID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_ASSOC] THEN
    USE_THEN "sint"
     (fun th -> REWRITE_TAC[GSYM(MATCH_MP INTEGRAL_COMPLEX_LMUL th)]) THEN
    REWRITE_TAC[elliptic_fibre_side] THEN
    SUBGOAL_THEN `(r:real) * &2 = &2 * r` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
    X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[elliptic_fibre_term; fibre_monomial_factor; FIBRE_ARC_ZERO_ZERO;
                elliptic_arc_length; ADD_CLAUSES; real_pow; REAL_MUL_LID;
                REAL_DIV_1] THEN
    SUBGOAL_THEN `(r:real) * (inv r * drop(y:real^1)) = drop y` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < (r:real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < drop(y:real^1) - &2 * r * cos th` ASSUME_TAC THENL
     [MP_TAC(SPECL [`r:real`; `&1 - cos th`] REAL_LT_MUL) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(&2 - (inv(r:real) * drop(y:real^1)) * cos th) /
      (inv r * drop y - &2 * cos th) =
      (&2 * r - drop y * cos th) / (drop y - &2 * r * cos th)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < drop(y:real^1) - &2 * r * cos th` THEN
      UNDISCH_TAC `&0 < (r:real)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC(COMPLEX_RING
     `a * ir * b * d = e * f
      ==> (a * ir) * ((b * u) * d) = (u:complex) * e * f`) THEN
    REWRITE_TAC[GSYM CX_INV; GSYM CX_MUL; CX_INJ] THEN
    UNDISCH_TAC `&0 < sin th` THEN UNDISCH_TAC `&0 < (r:real)` THEN
    CONV_TAC REAL_FIELD);;

let TWISTEDTRANSFORMS_MONOMIALINPUT_EQ_FIBRESIDES =



  let FIBRE_SPLIT_SU2_AVERAGE = prove
   (`!(c:real->complex) (a1:real) (a2:real) (v:complex).
       &0 < a1 /\ &0 < a2
       ==> su2_average
             (\k:complex^2^2.
                c(inv_frob_sq(ring_matrix_mul complex_ring
                    (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring
                        k)
                       (ring_mat2 (Cx(sqrt a1)) v (Cx(&0)) (Cx(sqrt a2))))
                    (ring_matrix_map cnj k)))) =
           c(a1 + a2 + norm v pow 2)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\g:complex^2^2. (c:real->complex)(inv_frob_sq g)`;
                   `Cx(sqrt a1)`; `v:complex`; `Cx(&0)`; `Cx(sqrt a2)`]
           SU2_AVERAGE_TWISTED_BI_INVARIANT) THEN
    REWRITE_TAC[FIBRE_FROB_SU2_BI_INVARIANT] THEN BETA_TAC THEN
    SUBGOAL_THEN `!x:real. norm(inv(cexp(Cx x * ii)) pow 2) = &1` ASSUME_TAC
        THENL
     [REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_INV; NORM_CEXP; RE_MUL_CX;
                  RE_II; REAL_MUL_RZERO; REAL_EXP_0; REAL_INV_1; REAL_POW_ONE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FIBRE_FROB_SCALAR] THEN
    REWRITE_TAC[INTEGRABLE_CONST; INTEGRAL_CONST] THEN
    SIMP_TAC[CONTENT_1; LIFT_DROP; REAL_LE_MUL; REAL_POS; PI_POS_LE] THEN
    REWRITE_TAC[inv_frob_sq; RING_MAT2_COMPONENT; COMPLEX_NORM_CX] THEN
    ASM_SIMP_TAC[REAL_POW2_ABS; SQRT_POW_2; REAL_LT_IMP_LE] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
    SUBGOAL_THEN `&1 / (&2 * pi) * (&2 * pi - &0) = &1` SUBST1_TAC THENL
     [MP_TAC PI_POS THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN AP_TERM_TAC THEN REAL_ARITH_TAC) in

  let FIBRE_SPLIT_SIDE_ZERO_ZERO = prove
   (`!(c:real->complex) (a1:real) (a2:real).
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\
       (?b. !t. b <= abs t ==> c t = Cx(&0)) /\ &0 < a1 /\ &0 < a2
       ==> twisted_split_transform (\g. c(inv_frob_sq g)) a1 a2 =
           split_fibre_side 0 0 c a1 a2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[twisted_split_transform; split_fibre_side;
                    FIBRE_TERMS_ZERO_ZERO] THEN
    BETA_TAC THEN ASM_SIMP_TAC[FIBRE_SPLIT_SU2_AVERAGE] THEN
    MP_TAC(SPECL [`c:real->complex`; `a1 + a2:real`; `b:real`]
           FIBRE_RADIAL_INTEGRAL) THEN
    ASM_REWRITE_TAC[REAL_ADD_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `(\t:real^1. (c:real->complex)(drop t)) integrable_on
      {t:real^1 | a1 + a2 < drop t}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FIBRE_ABS_INTEGRABLE_BOUNDED_SUPPORT THEN
        EXISTS_TAC `b:real` THEN ASM_SIMP_TAC[NORM_1; COMPLEX_VEC_0];
        MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
        REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_COMPLEX_RMUL] THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM)
        in

























  prove
   (`!(c:real->complex) (a1:real) (a2:real) (r:real) (th:real).
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\
       (?b. !t. b <= abs t ==> c t = Cx(&0)) /\
       &0 < a1 /\ &0 < a2 /\ &0 < r /\ &0 < th /\ th < pi
       ==> twisted_split_transform (\g. c(inv_frob_sq g)) a1 a2 =
           split_fibre_side 0 0 c a1 a2 /\
           twisted_elliptic_transform (\g. c(inv_frob_sq g)) r th =
           elliptic_fibre_side 0 0 c r th`,
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC FIBRE_SPLIT_SIDE_ZERO_ZERO;
      MATCH_MP_TAC FIBRE_ELLIPTIC_SIDE_ZERO_ZERO] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[]);;

let FIBRE_C_BOUND = prove
 (`!(c:real->complex) (b:real).
     (\t:real^1. c(drop t)) continuous_on (:real^1) /\
     (!t. b <= abs t ==> c t = Cx(&0))
     ==> ?M. &0 < M /\ !t. norm(c t) <= M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t:real^1. (c:real->complex)(drop t)`;
                 `interval[lift(--abs b),lift(abs b)]`]
         COMPACT_CONTINUOUS_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPACT_INTERVAL] THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_INTERVAL_1; LIFT_DROP] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `M:real` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN
  ASM_CASES_TAC `(b:real) <= abs(t:real)` THENL
   [ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_0; REAL_LT_IMP_LE];
    FIRST_X_ASSUM(MP_TAC o SPEC `lift t`) THEN REWRITE_TAC[LIFT_DROP] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

let FIBRE_ELL_POINT = prove
 (`!(k:num) (r:real) (lv:real) (th:real).
     &0 < r /\ ~(sin th = &0)
     ==> elliptic_fibre_term 0 0 lv r th * Cx(sin((&k - &1) * th) / sin th) =
         Cx(&4 * pi / r * sin((&k - &1) * th) *
            acs((&2 * r - lv * cos th) / (lv - &2 * r * cos th)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FIBRE_TERMS_ZERO_ZERO; elliptic_arc_length; GSYM CX_MUL;
              CX_INJ] THEN
  SUBGOAL_THEN `~((r:real) = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]
      THEN
  UNDISCH_TAC `~(sin th = &0)` THEN
  SPEC_TAC(`acs((&2 * r - lv * cos th) / (lv - &2 * r * cos th))`,`q:real`)
      THEN
  SPEC_TAC(`sin((&(k:num) - &1) * th)`,`s:real`) THEN
  REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD);;

let FIBRE_ELL_ACS_BOUND = prove
 (`!(r:real) (lv:real) (th:real).
     &0 < r /\ &2 * r <= lv /\ &0 < th /\ th < pi
     ==> &0 < lv - &2 * r * cos th /\
         abs((&2 * r - lv * cos th) / (lv - &2 * r * cos th)) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cos th < &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`(&0:real)`; `th:real`] COS_MONO_LT) THEN
    ASM_SIMP_TAC[COS_0; REAL_LE_REFL; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC `th:real` COS_BOUNDS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < lv - &2 * r * cos th` ASSUME_TAC THENL
   [MP_TAC(SPECL [`r:real`; `&1 - cos th`] REAL_LT_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_LE_LDIV_EQ;
               REAL_ARITH `&0 < (y:real) ==> abs y = y`] THEN
  MP_TAC(SPECL [`(lv:real) - &2 * (r:real)`; `&1 + cos th`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`(lv:real) + &2 * (r:real)`; `&1 - cos th`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

let FIBRE_ELL_CONT2 =
  let FIBRE_CSIN_COMPOSE = prove
   (`!(f:real^N->complex) s.
       f continuous_on s ==> (\x. csin(f x)) continuous_on s`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:real^N->complex`; `csin`; `s:real^N->bool`]
           CONTINUOUS_ON_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CONTINUOUS_ON_CSIN]) in
  let FIBRE_CCOS_COMPOSE = prove
   (`!(f:real^N->complex) s.
       f continuous_on s ==> (\x. ccos(f x)) continuous_on s`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:real^N->complex`; `ccos`; `s:real^N->bool`]
           CONTINUOUS_ON_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CONTINUOUS_ON_CCOS]) in
  prove
   (`!(c:real->complex) (k:num) (r:real).
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\ &0 < r
       ==> (\z:real^(1,1)finite_sum.
              c(drop(sndcart z)) *
              Cx(&4 * pi / r * sin((&k - &1) * drop(fstcart z)) *
                 acs((&2 * r - drop(sndcart z) * cos(drop(fstcart z))) /
                     (drop(sndcart z) - &2 * r * cos(drop(fstcart z))))))
           continuous_on
           {z:real^(1,1)finite_sum |
            (&0 < drop(fstcart z) /\ drop(fstcart z) < pi) /\
            &2 * r < drop(sndcart z)}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!z:real^(1,1)finite_sum.
        (&0 < drop(fstcart z) /\ drop(fstcart z) < pi) /\
        &2 * r < drop(sndcart z)
        ==> &0 < drop(sndcart z) - &2 * r * cos(drop(fstcart z)) /\
            abs((&2 * r - drop(sndcart z) * cos(drop(fstcart z))) /
                (drop(sndcart z) - &2 * r * cos(drop(fstcart z)))) <= &1`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC FIBRE_ELL_ACS_BOUND THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `(:real^(1,1)finite_sum)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
      MP_TAC(ISPECL [`c:real->complex`;
                     `\z:real^(1,1)finite_sum. drop(sndcart z)`;
                     `(:real^(1,1)finite_sum)`] FIBRE_CONT_C) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART; ETA_AX];
      ALL_TAC] THEN
    REWRITE_TAC[CX_MUL; CX_SIN] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC FIBRE_CSIN_COMPOSE THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; ETA_AX];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC
     `cacs o (\z:real^(1,1)finite_sum.
                Cx((&2 * r - drop(sndcart z) * cos(drop(fstcart z))) /
                   (drop(sndcart z) - &2 * r * cos(drop(fstcart z)))))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[o_THM; IN_ELIM_THM] THEN BETA_TAC THEN REPEAT STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CX_ACS THEN
      ASM_MESON_TAC[REAL_ABS_BOUNDS];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [REWRITE_TAC[CX_DIV; CX_SUB; CX_MUL; CX_COS; complex_div] THEN
      REPEAT(FIRST[MATCH_ACCEPT_TAC CONTINUOUS_ON_CONST;
                   MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_INV THEN CONJ_TAC;
                   MATCH_MP_TAC FIBRE_CCOS_COMPOSE;
                   MATCH_MP_TAC CONTINUOUS_ON_CX_DROP]) THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; LINEAR_SNDCART; ETA_AX]
          THEN
      REWRITE_TAC[IN_ELIM_THM; GSYM CX_COS; GSYM CX_MUL; GSYM CX_SUB; CX_INJ]
          THEN
      ASM_MESON_TAC[REAL_LT_IMP_NZ];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `{w:complex | real w /\ abs(Re w) <= &1}` THEN
      REWRITE_TAC[CONTINUOUS_ON_CACS_REAL; SUBSET; FORALL_IN_IMAGE;
                  IN_ELIM_THM; REAL_CX; RE_CX] THEN
      ASM_MESON_TAC[]]);;

let FIBRE_ELL_HBOUND = prove
 (`!(k:num) (r:real) (lv:real) (th:real).
     &0 < r /\ &2 * r <= lv /\ &0 < th /\ th < pi
     ==> abs(&4 * pi / r * sin((&k - &1) * th) *
             acs((&2 * r - lv * cos th) / (lv - &2 * r * cos th))) <=
         &4 * pi / r * pi`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `lv:real`; `th:real`] FIBRE_ELL_ACS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `(&2 * r - lv * cos th) / (lv - &2 * r * cos th)` ACS_BOUNDS)
      THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPEC `(&(k:num) - &1) * (th:real)` SIN_BOUND) THEN MP_TAC PI_POS THEN
  SUBGOAL_THEN `&0 < pi / r` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[PI_POS]; ALL_TAC] THEN
  UNDISCH_TAC `&0 <= acs((&2 * r - lv * cos th) / (lv - &2 * r * cos th))`
      THEN
  UNDISCH_TAC `acs((&2 * r - lv * cos th) / (lv - &2 * r * cos th)) <= pi`
      THEN
  SPEC_TAC(`acs((&2 * r - lv * cos th) / (lv - &2 * r * cos th))`,`q:real`)
      THEN
  SPEC_TAC(`sin((&(k:num) - &1) * th)`,`s:real`) THEN
  SPEC_TAC(`pi / r`,`w:real`) THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) ==> abs x = x`;
               REAL_ARITH `&0 <= (x:real) ==> abs x = x`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`abs(s:real)`; `(&1:real)`; `q:real`; `pi`] REAL_LE_MUL2) THEN
  ASM_REWRITE_TAC[REAL_ABS_POS; REAL_MUL_LID]);;

let FIBRE_CENTRAL_ORBIT_CONTINUOUS = prove
 (`!(f:complex^2^2->complex) (p:complex) (q:complex) (r:complex) (s:complex).
     (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                             (complex(x$5,x$6)) (complex(x$7,x$8))))
     continuous_on (:real^8)
     ==> (\ps:real^1. f(ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * p)
                                  (inv(cexp(Cx(drop ps) * ii)) pow 2 * q)
                                  (inv(cexp(Cx(drop ps) * ii)) pow 2 * r)
                                  (inv(cexp(Cx(drop ps) * ii)) pow 2 * s)))
         continuous_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC ROT8_EXISTS THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:complex->real^8->real^8` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w:complex. (f:complex^2^2->complex)
       (ring_mat2 (w * p) (w * q) (w * r) (w * s)) =
     (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                             (complex(x$5,x$6)) (complex(x$7,x$8))))
     ((rr:complex->real^8->real^8) w
        (vector[Re p; Im p; Re q; Im q; Re r; Im r; Re s; Im s]))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\ps:real^1. (rr:complex->real^8->real^8)
                   (inv(cexp(Cx(drop ps) * ii)) pow 2)
                   (vector[Re p; Im p; Re q; Im q; Re r; Im r; Re s; Im s])`;
    `\x:real^8. (f:complex^2^2->complex)
                  (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                             (complex(x$5,x$6)) (complex(x$7,x$8)))`;
    `(:real^1)`] CONTINUOUS_ON_COMPOSE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\ps:real^1. inv(cexp(Cx(drop ps) * ii)) pow 2`;
      `\w:complex. (rr:complex->real^8->real^8) w
                     (vector[Re p; Im p; Re q; Im q; Re r; Im r; Re s; Im
                         s])`;
      `(:real^1)`] CONTINUOUS_ON_COMPOSE) THEN
    ASM_SIMP_TAC[o_DEF; LINEAR_CONTINUOUS_ON; ZC_UNIT_CONTINUOUS];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV]]);;

let FIBRE_PROFILE_CONTINUOUS =
  let FIBRE_DIAG8_CONTINUOUS = prove
   (`!(a:real^1->real) (b:real^1->real) (u:real^1->bool).
       (lift o a) continuous_on u /\ (lift o b) continuous_on u
       ==> (\t. vector[a t; &0; &0; &0; &0; &0; b t; &0]:real^8)
           continuous_on u`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\t. vector[a t; &0; &0; &0; &0; &0; b t; &0]:real^8) =
      (\t. (a:real^1->real) t % basis 1 + (b:real^1->real) t % basis 7)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      SIMP_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
               VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT;
               ARITH] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[CONTINUOUS_ON_CONST]) in
  let FIBRE_PROFILE_SQRT_CONTINUOUS = prove
   (`!D:real.
       (lift o (\t:real^1. (sqrt(drop t + &2 * D) + sqrt(drop t - &2 * D)) /
           &2))
       continuous_on (:real^1) /\
       (lift o (\t:real^1. (sqrt(drop t + &2 * D) - sqrt(drop t - &2 * D)) /
           &2))
       continuous_on (:real^1)`,
    GEN_TAC THEN
    SUBGOAL_THEN
     `!c:real. (\t:real^1. lift(sqrt(drop t + c))) continuous_on (:real^1) /\
               (\t:real^1. lift(sqrt(drop t - c))) continuous_on (:real^1)`
    ASSUME_TAC THENL
     [GEN_TAC THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_SQRT_COMPOSE THEN
      REWRITE_TAC[o_DEF; LIFT_ADD; LIFT_SUB; LIFT_DROP] THENL
       [MATCH_MP_TAC CONTINUOUS_ON_ADD; MATCH_MP_TAC CONTINUOUS_ON_SUB] THEN
      REWRITE_TAC[CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:real. lift((x + y) / &2) = inv(&2) % (lift x + lift y) /\
                 lift((x - y) / &2) = inv(&2) % (lift x - lift y)`
    (fun th -> REWRITE_TAC[o_DEF; th]) THENL
     [REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_SUB; GSYM LIFT_CMUL] THEN
      REPEAT GEN_TAC THEN CONJ_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_CMUL THENL
     [MATCH_MP_TAC CONTINUOUS_ON_ADD; MATCH_MP_TAC CONTINUOUS_ON_SUB] THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!(f:complex^2^2->complex) (D:real).
       (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8))))
       continuous_on (:real^8)
       ==> (\t:real^1.
              f(ring_mat2 (Cx((sqrt(drop t + &2 * D) + sqrt(drop t - &2 * D)) /
                  &2))
                          (Cx(&0)) (Cx(&0))
                          (Cx((sqrt(drop t + &2 * D) - sqrt(drop t - &2 * D)) /
                              &2))))
           continuous_on (:real^1)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!a b:real. (f:complex^2^2->complex)
         (ring_mat2 (Cx a) (Cx(&0)) (Cx(&0)) (Cx b)) =
       (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8))))
       (vector[a; &0; &0; &0; &0; &0; b; &0])`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[VECTOR_8_LOCAL; CX_DEF]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\t:real^1. vector[(sqrt(drop t + &2 * D) + sqrt(drop t - &2 * D)) / &2;
                         &0; &0; &0; &0; &0;
                         (sqrt(drop t + &2 * D) - sqrt(drop t - &2 * D)) / &2;
                         &0]:real^8`;
      `\x:real^8. (f:complex^2^2->complex)
                    (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8)))`;
      `(:real^1)`] CONTINUOUS_ON_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\t:real^1. (sqrt(drop t + &2 * D) + sqrt(drop t - &2 * D)) / &2`;
        `\t:real^1. (sqrt(drop t + &2 * D) - sqrt(drop t - &2 * D)) / &2`;
        `(:real^1)`] FIBRE_DIAG8_CONTINUOUS) THEN
      REWRITE_TAC[FIBRE_PROFILE_SQRT_CONTINUOUS];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV]]);;

let FIBRE_PROFILE_SUPPORT = prove
 (`!(f:complex^2^2->complex) (D:real).
     compact(closure {x:real^8 | ~(f(ring_mat2 (complex(x$1,x$2))
                                  (complex(x$3,x$4)) (complex(x$5,x$6))
                                  (complex(x$7,x$8))) = Cx(&0))})
     ==> ?b. !t:real.
           b <= abs t
           ==> f(ring_mat2 (Cx((sqrt(t + &2 * D) + sqrt(t - &2 * D)) / &2))
                           (Cx(&0)) (Cx(&0))
                           (Cx((sqrt(t + &2 * D) - sqrt(t - &2 * D)) / &2))) =
               Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] BOUNDED_SUBSET)) THEN
  DISCH_THEN(MP_TAC o SPEC
   `{x:real^8 | ~((f:complex^2^2->complex)(ring_mat2 (complex(x$1,x$2))
       (complex(x$3,x$4)) (complex(x$5,x$6)) (complex(x$7,x$8))) = Cx(&0))}`)
           THEN
  REWRITE_TAC[CLOSURE_SUBSET; bounded; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  EXISTS_TAC `&2 * (B:real) pow 2 + &1` THEN X_GEN_TAC `t:real` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `(t:real) + &2 * D` REAL_SQRT_POW_2) THEN
  MP_TAC(SPEC `(t:real) - &2 * D` REAL_SQRT_POW_2) THEN
  ABBREV_TAC `(A:real) = sqrt((t:real) + &2 * D)` THEN
  ABBREV_TAC `(C:real) = sqrt((t:real) - &2 * D)` THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `vector[((A:real) + C) / &2; &0; &0; &0; &0; &0; (A - C) / &2; &0]:real^8`)
       THEN
  REWRITE_TAC[VECTOR_8_LOCAL; GSYM CX_DEF] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`vector[((A:real) + C) / &2; &0; &0; &0; &0; &0; (A - C) / &2;
       &0]:real^8`;
    `1`] COMPONENT_LE_NORM) THEN
  MP_TAC(ISPECL
   [`vector[((A:real) + C) / &2; &0; &0; &0; &0; &0; (A - C) / &2;
       &0]:real^8`;
    `7`] COMPONENT_LE_NORM) THEN
  REWRITE_TAC[VECTOR_8_LOCAL] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(((A:real) + C) / &2) pow 2 <= (B:real) pow 2 /\
                ((A - C) / &2) pow 2 <= B pow 2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC; ALL_TAC]
       THEN
  SUBGOAL_THEN `(((A:real) + C) / &2) pow 2 + ((A - C) / &2) pow 2 =
                (A pow 2 + C pow 2) / &2` MP_TAC THENL
   [CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let FIBRE_TWISTED_AVERAGE_PROFILE =
  let FIBRE_SU2_STEP = prove
   (`!(f:complex^2^2->complex) (a:complex) (b:complex) (c:complex)
      (d:complex) (p:complex) (q:complex) (r:complex) (s:complex).
       su2_bi_invariant f /\ norm a pow 2 + norm b pow 2 = &1 /\
       norm c pow 2 + norm d pow 2 = &1
       ==> f(ring_mat2 p q r s) =
           f(ring_mat2 ((a * p + b * r) * c - (a * q + b * s) * cnj d)
                       ((a * p + b * r) * d + (a * q + b * s) * cnj c)
                       ((cnj a * r - cnj b * p) * c -
                        (cnj a * s - cnj b * q) * cnj d)
                       ((cnj a * r - cnj b * p) * d +
                        (cnj a * s - cnj b * q) * cnj c))`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`a:complex`; `b:complex`; `c:complex`; `d:complex`;
      `ring_mat2 (p:complex) q r s`] o REWRITE_RULE[su2_bi_invariant]) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB;
             IN_UNIV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING)
        in
  let FIBRE_SU2_QR = prove
   (`!(f:complex^2^2->complex) (p:complex) (q:complex) (r:complex)
      (s:complex) (D:real).
       su2_bi_invariant f /\ &0 < D /\ p * s - q * r = Cx D
       ==> f(ring_mat2 p q r s) =
           f(ring_mat2 (Cx(sqrt(norm p pow 2 + norm r pow 2)))
                       ((cnj p * q + cnj r * s) /
                        Cx(sqrt(norm p pow 2 + norm r pow 2)))
                       (Cx(&0))
                       (Cx(D / sqrt(norm p pow 2 + norm r pow 2))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < norm(p:complex) pow 2 + norm(r:complex) pow 2`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `p = Cx(&0)` THENL
       [SUBGOAL_THEN `~(r = Cx(&0))` ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `p * s - q * r = Cx D` THEN
          ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                          COMPLEX_SUB_REFL; CX_INJ] THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC(REAL_ARITH `&0 < (y:real) /\ (x:real) = &0 ==> &0 < x +
              y`) THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC REAL_POW_LT THEN
            ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_VEC_0];
            ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
            CONV_TAC REAL_RAT_REDUCE_CONV]];
        MATCH_MP_TAC(REAL_ARITH `&0 < (x:real) /\ &0 <= (y:real) ==> &0 < x +
            y`) THEN
        REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_POW_LT THEN
        ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_VEC_0]];
      ALL_TAC] THEN
    ABBREV_TAC `n = sqrt(norm(p:complex) pow 2 + norm(r:complex) pow 2)` THEN
    SUBGOAL_THEN `&0 < n /\
                  n pow 2 = norm(p:complex) pow 2 + norm(r:complex) pow 2`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:complex^2^2->complex`; `cnj p / Cx n`; `cnj r / Cx n`;
                   `Cx(&1)`; `Cx(&0)`; `p:complex`; `q:complex`; `r:complex`;
                   `s:complex`] FIBRE_SU2_STEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX;
                      COMPLEX_NORM_0] THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC REAL_RAT_REDUCE_CONV] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < (n:real) ==> abs n = n`] THEN
      UNDISCH_TAC `n pow 2 = norm(p:complex) pow 2 + norm(r:complex) pow 2` THEN
      UNDISCH_TAC `&0 < (n:real)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    REWRITE_TAC[CNJ_DIV; CNJ_CNJ; CNJ_CX; CX_DIV] THEN
    SUBGOAL_THEN `~(Cx n = Cx(&0)) /\
      Cx n pow 2 = Cx(norm(p:complex) pow 2) + Cx(norm(r:complex) pow 2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC;
                      ASM_REWRITE_TAC[GSYM CX_POW; GSYM CX_ADD]];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[GSYM CX_POW] (SPEC `p:complex` COMPLEX_MUL_CNJ)) THEN
    MP_TAC(REWRITE_RULE[GSYM CX_POW] (SPEC `r:complex` COMPLEX_MUL_CNJ)) THEN
    UNDISCH_TAC `p * s - q * r = Cx D` THEN
    UNDISCH_TAC `Cx n pow 2 = Cx(norm(p:complex) pow 2) +
                 Cx(norm(r:complex) pow 2)` THEN
    UNDISCH_TAC `~(Cx n = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD) in
  let FIBRE_SU2_PHASE = prove
   (`!(f:complex^2^2->complex) (n:real) (w:complex) (d:real).
       su2_bi_invariant f
       ==> f(ring_mat2 (Cx n) w (Cx(&0)) (Cx d)) =
           f(ring_mat2 (Cx n) (Cx(norm w)) (Cx(&0)) (Cx d))`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `w = Cx(&0)` THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_0]; ALL_TAC] THEN
    ABBREV_TAC `a = csqrt(Cx(norm(w:complex)) / w)` THEN
    SUBGOAL_THEN `a pow 2 * w = Cx(norm(w:complex)) /\ norm(a:complex) pow 2 =
        &1
        /\
                  cnj a * a = Cx(&1)` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `a pow 2 = Cx(norm(w:complex)) / w` ASSUME_TAC THENL
       [EXPAND_TAC "a" THEN REWRITE_TAC[CSQRT]; ALL_TAC] THEN
      SUBGOAL_THEN `norm(a:complex) pow 2 = &1` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM COMPLEX_NORM_POW] THEN
        ASM_REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NORM] THEN
        ASM_SIMP_TAC[REAL_DIV_REFL; COMPLEX_NORM_ZERO];
        ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_DIV_RMUL] THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:complex^2^2->complex`; `a:complex`; `Cx(&0)`; `cnj a`;
                   `Cx(&0)`; `Cx n`; `w:complex`; `Cx(&0)`; `Cx d`]
                  FIBRE_SU2_STEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_CNJ; COMPLEX_NORM_0] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ; CNJ_CNJ; CNJ_CX] THEN
    UNDISCH_TAC `a pow 2 * w = Cx(norm(w:complex))` THEN
    UNDISCH_TAC `cnj a * a = Cx(&1)` THEN CONV_TAC COMPLEX_RING) in
  let FIBRE_SVD_ANGLE = prove
   (`!(n:real) (w:real) (d:real).
       &0 <= n * w
       ==> ?t. (n * cos t + w * sin t) * (w * cos t - n * sin t) +
               (d * sin t) * (d * cos t) = &0`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\t:real. (n * cos t + w * sin t) * (w * cos t - n * sin t) +
                (d * sin t) * (d * cos t)`; `(&0:real)`; `pi / &2`; `(&0:real)`]
     REAL_IVT_DECREASING) THEN
    REWRITE_TAC[SIN_0; COS_0; SIN_PI2; COS_PI2] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC PI_POS THEN REAL_ARITH_TAC;
        REPEAT(MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD ORELSE
               MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB ORELSE
               MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL ORELSE CONJ_TAC) THEN
        REWRITE_TAC[ETA_AX; REAL_CONTINUOUS_ON_SIN; REAL_CONTINUOUS_ON_COS;
                    REAL_CONTINUOUS_ON_CONST];
        ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      MESON_TAC[]]) in
  let FIBRE_SU2_REAL_DIAG_AT = prove
   (`!(f:complex^2^2->complex) (n:real) (w:real) (d:real) (c:real) (s:real).
       su2_bi_invariant f /\ &0 < n /\ &0 < d /\ c pow 2 + s pow 2 = &1 /\
       (n * c + w * s) * (w * c - n * s) + (d * s) * (d * c) = &0
       ==> ?m1 m2. &0 < m1 /\ &0 < m2 /\ m1 * m2 = n * d /\
                   m1 pow 2 + m2 pow 2 = n pow 2 + w pow 2 + d pow 2 /\
                   f(ring_mat2 (Cx n) (Cx w) (Cx(&0)) (Cx d)) =
                   f(ring_mat2 (Cx m1) (Cx(&0)) (Cx(&0)) (Cx m2))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < ((n:real) * (c:real) + (w:real) * (s:real)) pow 2 +
        ((d:real) * s) pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ ~(x = &0) ==> &0 < x`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `((n:real) * (c:real) + (w:real) * (s:real)) pow 2 = &0 /\
          ((d:real) * s) pow 2 = &0`
      MP_TAC THENL
       [MP_TAC(SPEC `(n:real) * (c:real) + (w:real) * (s:real)` REAL_LE_POW_2)
           THEN
        MP_TAC(SPEC `(d:real) * (s:real)` REAL_LE_POW_2) THEN
            ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(n:real) * (d:real) = &0` MP_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(n:real) * (c:real) + (w:real) * (s:real) = &0`; `(d:real) * (s:real)
             =
             &0`; `(c:real) pow 2 + (s:real) pow 2 = &1`] THEN
        CONV_TAC REAL_RING;
        ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ]];
      ALL_TAC] THEN
    ABBREV_TAC `(m1:real) = sqrt(((n:real) * (c:real) + (w:real) * (s:real)) pow
        2
        + ((d:real) * s) pow 2)` THEN
    SUBGOAL_THEN `&0 < (m1:real) /\ m1 pow 2 = ((n:real) * (c:real) + (w:real) *
        (s:real)) pow 2 + ((d:real) * s) pow 2`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "m1" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2;
         REAL_LT_IMP_LE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:complex^2^2->complex`; `Cx(((n:real) * (c:real) + (w:real)
        *
        (s:real)) / (m1:real))`;
                   `Cx(((d:real) * (s:real)) / (m1:real))`; `Cx (c:real)`;
                       `Cx(--(s:real))`; `Cx (n:real)`; `Cx (w:real)`;
                   `Cx(&0)`; `Cx (d:real)`] FIBRE_SU2_STEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NEG; REAL_POW2_ABS] THEN
      MAP_EVERY UNDISCH_TAC
       [`&0 < (m1:real)`; `(m1:real) pow 2 = ((n:real) * (c:real) + (w:real) *
           (s:real)) pow 2 + ((d:real) * s) pow 2`] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`m1:real`; `(n:real) * (d:real) / (m1:real)`] THEN
    REWRITE_TAC[CNJ_CX; GSYM CX_MUL; GSYM CX_ADD; GSYM CX_SUB; GSYM CX_NEG] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL]; ALL_TAC;
      ALL_TAC; AP_TERM_TAC THEN REWRITE_TAC[RING_MAT2_EQ; CX_INJ] THEN
      REPEAT CONJ_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`((n:real) * (c:real) + (w:real) * (s:real)) * (w * c - n * s) + ((d:real)
         *
         s) * (d * c) = &0`;
      `(c:real) pow 2 + (s:real) pow 2 = &1`; `&0 < (m1:real)`;
      `(m1:real) pow 2 = ((n:real) * (c:real) + (w:real) * (s:real)) pow 2 +
          ((d:real) * s) pow 2`] THEN
    CONV_TAC REAL_FIELD) in
  let FIBRE_SU2_DIAG_NORMAL = prove
   (`!(f:complex^2^2->complex) (m1:real) (m2:real) (D:real) (x:real).
       su2_bi_invariant f /\ &0 < m1 /\ &0 < m2 /\ D = m1 * m2 /\
       x = m1 pow 2 + m2 pow 2
       ==> f(ring_mat2 (Cx m1) (Cx(&0)) (Cx(&0)) (Cx m2)) =
           f(ring_mat2 (Cx((sqrt(x + &2 * D) + sqrt(x - &2 * D)) / &2))
                       (Cx(&0)) (Cx(&0))
                       (Cx((sqrt(x + &2 * D) - sqrt(x - &2 * D)) / &2)))`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `sqrt(((m1:real) pow 2 + (m2:real) pow 2) + &2 * m1 * m2) = m1 + m2 /\
      sqrt((m1 pow 2 + m2 pow 2) - &2 * m1 * m2) = abs(m1 - m2)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC SQRT_UNIQUE THEN
      REWRITE_TAC[REAL_ABS_POS; REAL_POW2_ABS] THEN
      TRY(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    ASM_CASES_TAC `(m2:real) <= m1` THENL
     [SUBGOAL_THEN `(((m1:real) + m2) + abs(m1 - m2)) / &2 = m1 /\
                    ((m1 + m2) - abs(m1 - m2)) / &2 = m2`
      (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_REAL_ARITH_TAC; REFL_TAC];
      SUBGOAL_THEN `(((m1:real) + m2) + abs(m1 - m2)) / &2 = m2 /\
                    ((m1 + m2) - abs(m1 - m2)) / &2 = m1`
      (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`f:complex^2^2->complex`; `Cx(&0)`; `Cx(&1)`; `Cx(&0)`;
                     `--Cx(&1)`; `Cx(m1:real)`; `Cx(&0)`; `Cx(&0)`;
                     `Cx(m2:real)`] FIBRE_SU2_STEP) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_NORM_CX; NORM_NEG; COMPLEX_NORM_0] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV;
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[RING_MAT2_EQ; CNJ_CX; CNJ_NEG] THEN CONV_TAC COMPLEX_RING]) in
  let FIBRE_SU2_ORBIT = prove
   (`!(f:complex^2^2->complex) (p:complex) (q:complex) (r:complex)
      (s:complex) (D:real) (x:real).
       su2_bi_invariant f /\ &0 < D /\ p * s - q * r = Cx D /\
       inv_frob_sq(ring_mat2 p q r s) = x
       ==> f(ring_mat2 p q r s) =
           f(ring_mat2 (Cx((sqrt(x + &2 * D) + sqrt(x - &2 * D)) / &2))
                       (Cx(&0)) (Cx(&0))
                       (Cx((sqrt(x + &2 * D) - sqrt(x - &2 * D)) / &2)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`f:complex^2^2->complex`; `p:complex`; `q:complex`;
                  `r:complex`; `s:complex`; `D:real`] FIBRE_SU2_QR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `&0 < norm(p:complex) pow 2 + norm(r:complex) pow 2`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `p = Cx(&0)` THENL
       [SUBGOAL_THEN `~(r = Cx(&0))` ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `p * s - q * r = Cx D` THEN
          ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                          COMPLEX_SUB_REFL; CX_INJ] THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC(REAL_ARITH `&0 < (y:real) /\ (x:real) = &0 ==> &0 < x +
              y`) THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC REAL_POW_LT THEN
            ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_VEC_0];
            ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
            CONV_TAC REAL_RAT_REDUCE_CONV]];
        MATCH_MP_TAC(REAL_ARITH `&0 < (x:real) /\ &0 <= (y:real) ==> &0 < x +
            y`) THEN
        REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_POW_LT THEN
        ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_VEC_0]];
      ALL_TAC] THEN
    ABBREV_TAC `n = sqrt(norm(p:complex) pow 2 + norm(r:complex) pow 2)` THEN
    SUBGOAL_THEN `&0 < (n:real) /\
                  n pow 2 = norm(p:complex) pow 2 + norm(r:complex) pow 2`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ABBREV_TAC `w = (cnj p * q + cnj r * s) / Cx(n:real)` THEN
    MP_TAC(SPECL [`f:complex^2^2->complex`; `n:real`; `w:complex`;
                  `(D:real) / n`] FIBRE_SU2_PHASE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`n:real`; `norm(w:complex)`; `(D:real) / n`]
                 FIBRE_SVD_ANGLE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `t:real`) THEN
    MP_TAC(SPECL [`f:complex^2^2->complex`; `n:real`; `norm(w:complex)`;
                  `(D:real) / n`; `cos t`; `sin t`] FIBRE_SU2_REAL_DIAG_AT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV] THEN MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:real` (X_CHOOSE_THEN `m2:real`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIBRE_SU2_DIAG_NORMAL THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(m1:real) * m2 = n * D / n` THEN UNDISCH_TAC `&0 < (n:real)`
         THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `norm(w:complex) = norm(cnj p * q + cnj r * s) / n`
    ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN
      ASM_SIMP_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX;
                   REAL_ARITH `&0 < (n:real) ==> abs n = n`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(cnj p * q + cnj r * s) pow 2 + norm(p * s - q * r) pow 2 =
      (norm(p:complex) pow 2 + norm(r:complex) pow 2) *
      (norm(q:complex) pow 2 + norm(s:complex) pow 2)`
    MP_TAC THENL
     [REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_MUL; CX_POW] THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_CNJ] THEN
      REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_SUB; CNJ_CNJ] THEN CONV_TAC
          COMPLEX_RING;
      ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ARITH `&0 < (D:real) ==> abs D = D`] THEN
    EXPAND_TAC "x" THEN REWRITE_TAC[inv_frob_sq; RING_MAT2_COMPONENT] THEN
    MAP_EVERY UNDISCH_TAC
     [`(m1:real) pow 2 + m2 pow 2 = n pow 2 + norm(w:complex) pow 2 + (D / n)
         pow
         2`;
      `norm(w:complex) = norm(cnj p * q + cnj r * s) / n`;
      `(n:real) pow 2 = norm(p:complex) pow 2 + norm(r:complex) pow 2`;
      `&0 < (n:real)`; `&0 < (D:real)`] THEN
    CONV_TAC REAL_FIELD) in
  prove
   (`!(f:complex^2^2->complex) (p:complex) (q:complex) (r:complex)
      (s:complex) (D:real).
       su2_bi_invariant f /\
       (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8))))
       continuous_on (:real^8) /\
       &0 < D /\ p * s - q * r = Cx D
       ==> su2_average
             (\k:complex^2^2.
                f(ring_matrix_mul complex_ring
                    (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring
                        k)
                       (ring_mat2 p q r s))
                    (ring_matrix_map cnj k))) =
           (\t. Cx(&1 / (&2 * pi)) *
                integral (interval[lift(&0),lift(&2 * pi)])
                 (\ps. f(ring_mat2
                   (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                    Cx((sqrt(t + &2 * D) + sqrt(t - &2 * D)) / &2))
                   (inv(cexp(Cx(drop ps) * ii)) pow 2 * Cx(&0))
                   (inv(cexp(Cx(drop ps) * ii)) pow 2 * Cx(&0))
                   (inv(cexp(Cx(drop ps) * ii)) pow 2 *
                    Cx((sqrt(t + &2 * D) - sqrt(t - &2 * D)) / &2)))))
           (inv_frob_sq(ring_mat2 p q r s))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:complex^2^2->complex`; `p:complex`; `q:complex`;
                   `r:complex`; `s:complex`] SU2_AVERAGE_TWISTED_BI_INVARIANT)
                       THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
      ASM_SIMP_TAC[FIBRE_CENTRAL_ORBIT_CONTINUOUS; SUBSET_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SU2_BI_INVARIANT_CENTRAL_AVERAGE) THEN
    MP_TAC(ISPECL
     [`\g:complex^2^2. Cx(&1 / (&2 * pi)) *
         integral (interval[lift(&0),lift(&2 * pi)])
          (\ps. (f:complex^2^2->complex)
                  (ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$1)
                             (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$2)
                             (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$2$1)
                             (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$2$2)))`;
      `p:complex`; `q:complex`; `r:complex`; `s:complex`; `D:real`;
      `inv_frob_sq(ring_mat2 p q r s)`] FIBRE_SU2_ORBIT) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT]);;

let FIBRE_TWISTED_AVERAGE_NEG_DET =
  let FIBRE_PERIODIC_SHIFT = prove
   (`!(g:real->complex) (c:real).
       (\x:real^1. g(drop x)) continuous_on (:real^1) /\
       (!x. g(x + &2 * pi) = g x) /\ &0 <= c /\ c <= &2 * pi
       ==> integral (interval[lift(&0),lift(&2 * pi)])
             (\x:real^1. g(drop x + c)) =
           integral (interval[lift(&0),lift(&2 * pi)]) (\x:real^1. g(drop x))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!u v. (\x:real^1. (g:real->complex)(drop x)) integrable_on
                        interval[u,v]` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a u v. integral (interval[u,v])
                (\x:real^1. (g:real->complex)(drop(a + x))) =
              integral (interval[a + u,a + v]) (\x. g(drop x))`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      REWRITE_TAC[CONJUNCT1 INTERVAL_TRANSLATION;
        BETA_RULE(ISPEC `\x:real^1. (g:real->complex)(drop x)`
                  INTEGRAL_TRANSLATION)];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:real^1. drop x + c = drop(lift c + x)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[DROP_ADD; LIFT_DROP] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM LIFT_ADD; REAL_ADD_RID] THEN
    MP_TAC(ISPECL [`\x:real^1. (g:real->complex)(drop x)`; `lift c`;
                   `lift(c + &2 * pi)`; `lift(&2 * pi)`] INTEGRAL_COMBINE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LIFT_DROP] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `integral (interval[lift(&2 * pi),lift(c + &2 * pi)])
        (\x:real^1. (g:real->complex)(drop x)) =
      integral (interval[lift(&0),lift c]) (\x:real^1. g(drop x))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL
       [`lift(&2 * pi)`; `lift(&0)`; `lift c`]) THEN
      REWRITE_TAC[GSYM LIFT_ADD; REAL_ADD_RID; DROP_ADD; LIFT_DROP] THEN
      SUBGOAL_THEN `!x. (g:real->complex)(&2 * pi + x) = g x`
      (fun th -> REWRITE_TAC[th]) THENL
       [ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `&2 * pi + c = c + &2 * pi`] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\x:real^1. (g:real->complex)(drop x)`; `lift(&0)`;
                   `lift(&2 * pi)`; `lift c`] INTEGRAL_COMBINE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LIFT_DROP] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[VECTOR_ADD_SYM]) in
  let FIBRE_ZC_SHIFT_PI4 = prove
   (`!t:real. inv(cexp(Cx(t + pi / &4) * ii)) pow 2 =
              inv(cexp(Cx t * ii)) pow 2 * --ii`,
    GEN_TAC THEN
    REWRITE_TAC[CX_ADD; COMPLEX_ADD_RDISTRIB; CEXP_ADD; COMPLEX_INV_MUL;
                COMPLEX_POW_MUL] THEN
    AP_TERM_TAC THEN REWRITE_TAC[COMPLEX_POW_INV; GSYM CEXP_N] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
    REWRITE_TAC[REAL_ARITH `&2 * pi / &4 = pi / &2`] THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; COS_PI2; SIN_PI2] THEN
    REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_MUL_LID; COMPLEX_MUL_RID] THEN
    REWRITE_TAC[COMPLEX_INV_II]) in
  let FIBRE_ZC_PERIODIC = prove
   (`!t:real. inv(cexp(Cx(t + &2 * pi) * ii)) pow 2 =
              inv(cexp(Cx t * ii)) pow 2`,
    GEN_TAC THEN
    REWRITE_TAC[CX_ADD; COMPLEX_ADD_RDISTRIB; CEXP_ADD] THEN
    MP_TAC(SPEC `(&1:real)` CEXP_INTEGER_2PI) THEN
    REWRITE_TAC[INTEGER_CLOSED; REAL_MUL_LID; REAL_MUL_RID] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID]) in
  let FIBRE_CENTRAL_AVERAGE_NEG_II = prove
   (`!(f:complex^2^2->complex) (p:complex) (q:complex) (r:complex) (s:complex).
       (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8))))
       continuous_on (:real^8)
       ==> integral (interval[lift(&0),lift(&2 * pi)])
             (\ps. f(ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * (--ii * p))
                               (inv(cexp(Cx(drop ps) * ii)) pow 2 * (--ii * q))
                               (inv(cexp(Cx(drop ps) * ii)) pow 2 * (--ii * r))
                               (inv(cexp(Cx(drop ps) * ii)) pow 2 * (--ii *
                                   s)))) =
           integral (interval[lift(&0),lift(&2 * pi)])
             (\ps. f(ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * p)
                               (inv(cexp(Cx(drop ps) * ii)) pow 2 * q)
                               (inv(cexp(Cx(drop ps) * ii)) pow 2 * r)
                               (inv(cexp(Cx(drop ps) * ii)) pow 2 * s)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\t:real. (f:complex^2^2->complex)
         (ring_mat2 (inv(cexp(Cx t * ii)) pow 2 * p)
                    (inv(cexp(Cx t * ii)) pow 2 * q)
                    (inv(cexp(Cx t * ii)) pow 2 * r)
                    (inv(cexp(Cx t * ii)) pow 2 * s))`; `pi / &4`]
     FIBRE_PERIODIC_SHIFT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FIBRE_CENTRAL_ORBIT_CONTINUOUS THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[FIBRE_ZC_PERIODIC];
        MP_TAC PI_POS THEN REAL_ARITH_TAC;
        MP_TAC PI_POS THEN REAL_ARITH_TAC];
      REWRITE_TAC[FIBRE_ZC_SHIFT_PI4] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC]]) in
  prove
   (`!(f:complex^2^2->complex) (c:real->complex) (D:real).
       su2_bi_invariant f /\
       (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8))))
       continuous_on (:real^8) /\
       (!p q r s. p * s - q * r = Cx D
                  ==> su2_average
                        (\k:complex^2^2.
                           f(ring_matrix_mul complex_ring
                               (ring_matrix_mul complex_ring
                                  (ring_matrix_inv complex_ring k)
                                  (ring_mat2 p q r s))
                               (ring_matrix_map cnj k))) =
                      c(inv_frob_sq(ring_mat2 p q r s)))
       ==> !p q r s. p * s - q * r = --Cx D
                     ==> su2_average
                           (\k:complex^2^2.
                              f(ring_matrix_mul complex_ring
                                  (ring_matrix_mul complex_ring
                                     (ring_matrix_inv complex_ring k)
                                     (ring_mat2 p q r s))
                                  (ring_matrix_map cnj k))) =
                         c(inv_frob_sq(ring_mat2 p q r s))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`p:complex`; `q:complex`; `r:complex`; `s:complex`]
        THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`--ii * (p:complex)`; `--ii * (q:complex)`; `--ii * (r:complex)`;
      `--ii * (s:complex)`]) THEN
    ANTS_TAC THENL
     [MP_TAC COMPLEX_POW_II_2 THEN
      UNDISCH_TAC `(p:complex) * (s:complex) - (q:complex) * (r:complex) =
                   --Cx(D:real)` THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:complex^2^2->complex`; `p:complex`; `q:complex`;
                   `r:complex`; `s:complex`] SU2_AVERAGE_TWISTED_BI_INVARIANT)
                       THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
      ASM_SIMP_TAC[FIBRE_CENTRAL_ORBIT_CONTINUOUS; SUBSET_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`f:complex^2^2->complex`; `--ii * (p:complex)`;
                   `--ii * (q:complex)`; `--ii * (r:complex)`;
                   `--ii * (s:complex)`] SU2_AVERAGE_TWISTED_BI_INVARIANT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
      ASM_SIMP_TAC[FIBRE_CENTRAL_ORBIT_CONTINUOUS; SUBSET_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[FIBRE_CENTRAL_AVERAGE_NEG_II; FIBRE_FROB_SCALAR; NORM_NEG;
                 COMPLEX_NORM_II]);;

let FIBRE_ELLIPTIC_TRANSFORM_PROFILE =
  let FIBRE_ELLIPTIC_DET = prove
   (`!(r:real) (p:real) (u:complex) (t:real).
       &0 < r /\ &0 < p
       ==> (Cx(sqrt r) * --(u * Cx p * cexp(--(Cx(t / &2) * ii)))) *
           (Cx(sqrt r) * (cnj u * Cx p * cexp(--(Cx(t / &2) * ii)))) -
           (Cx(sqrt r) *
            (inv(Cx p) * cexp(Cx(t / &2) * ii) -
             Cx(norm u pow 2) * Cx p * cexp(--(Cx(t / &2) * ii)))) *
           (Cx(sqrt r) * (Cx p * cexp(--(Cx(t / &2) * ii)))) = --Cx r`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `Cx(norm(u:complex) pow 2) = cnj u * u` SUBST1_TAC THENL
     [REWRITE_TAC[COMPLEX_MUL_CNJ; CX_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `Cx(sqrt r) * Cx(sqrt r) = Cx r` MP_TAC THENL
     [REWRITE_TAC[GSYM CX_MUL] THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    MP_TAC(SPEC `Cx(t / &2) * ii` CEXP_NEG_RMUL) THEN
    SUBGOAL_THEN `~(Cx p = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC COMPLEX_FIELD) in
  prove
   (`!(f:complex^2^2->complex) (c:real->complex) (r:real) (th:real).
       (!p q r' s. p * s - q * r' = --Cx r
                   ==> su2_average
                         (\k:complex^2^2.
                            f(ring_matrix_mul complex_ring
                                (ring_matrix_mul complex_ring
                                   (ring_matrix_inv complex_ring k)
                                   (ring_mat2 p q r' s))
                                (ring_matrix_map cnj k))) =
                       c(inv_frob_sq(ring_mat2 p q r' s)))
       ==> twisted_elliptic_transform f r th =
           twisted_elliptic_transform (\g. c(inv_frob_sq g)) r th`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[twisted_elliptic_transform] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `p:real^1` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
    REWRITE_TAC[FIBRE_FROB_SU2_AVERAGE] THEN
    AP_TERM_TAC THEN BINOP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC FIBRE_ELLIPTIC_DET THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* K5(i): RT2_K5_I_PAIRING_ZERO, the route-text theorem of that name: the    *)
(* discrete series pairing of the twisted split and elliptic transforms of   *)
(* a smooth compactly supported SU(2) bi-invariant phi on GL2(C) is 0.       *)
(* ------------------------------------------------------------------------- *)
let RT2_K5_I_PAIRING_ZERO =



  let FIBRE_SPLIT_TERM_ZERO_ZERO = prove
   (`!(lv:real) (a1:real) (a2:real). split_fibre_term 0 0 lv a1 a2 = Cx pi`,
    REWRITE_TAC[split_fibre_term; fibre_monomial_factor; FIBRE_ARC_ZERO_ZERO;
                ADD_CLAUSES; real_pow; REAL_MUL_LID; REAL_DIV_1] THEN
    REPEAT GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC) in

  let FIBRE_SPLIT_SIDE_MUL = prove
   (`!(c:real->complex) (b:real) (w:complex) (a1:real) (a2:real).
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> c t = Cx(&0))
       ==> w * split_fibre_side 0 0 c a1 a2 =
           integral {x:real^1 | a1 + a2 < drop x} (\x. w * (c(drop x) * Cx
               pi))`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[split_fibre_side; FIBRE_SPLIT_TERM_ZERO_ZERO] THEN
    MATCH_MP_TAC(GSYM INTEGRAL_COMPLEX_LMUL) THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC FIBRE_ABS_INT_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`lift(--abs(b:real))`; `lift(abs(b:real))`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      REWRITE_TAC[IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN
      X_GEN_TAC `x:real^1` THEN STRIP_TAC THEN
      MATCH_MP_TAC(COMPLEX_RING `u = Cx(&0) ==> u * (v:complex) = Cx(&0)`) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]) in

  let FIBRE_EXPW_CONT = prove
   (`!(k:num). (\t:real^1. Cx(exp(--((&k - &1) * abs(drop t)))))
               continuous_on (:real^1)`,
    GEN_TAC THEN
    MP_TAC(ISPECL [`\t:real^1. --(Cx(&(k:num) - &1) * Cx(norm t))`; `cexp`;
                   `(:real^1)`] CONTINUOUS_ON_COMPOSE) THEN
    REWRITE_TAC[o_DEF; CONTINUOUS_ON_CEXP; CX_EXP; CX_NEG; CX_MUL; NORM_1] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_NEG THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST; GSYM NORM_1; CONTINUOUS_ON_CX_NORM]) in

  let FIBRE_EXP_AMGM = prove
   (`!(r:real) (y:real). &0 < r ==> &2 * r <= r * exp y + r * exp(--y)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `y:real` REAL_EXP_NEG_MUL) THEN
    MP_TAC(SPEC `--y:real` REAL_EXP_POS_LT) THEN
    SPEC_TAC(`exp(--y)`,`v:real`) THEN SPEC_TAC(`exp y`,`u:real`) THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= (r:real) * (((u:real) - &1) pow 2 * (v:real)) /\
      r * u + r * v - &2 * r = r * ((u - &1) pow 2 * v)
      ==> &2 * r <= r * u + r * v`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2];
      UNDISCH_TAC `(u:real) * v = &1` THEN CONV_TAC REAL_RING]) in

  let FIBRE_EXP_BOX = prove
   (`!(r:real) (B:real) (y:real).
       &0 < r /\ r * exp y + r * exp(--y) < B ==> abs y < log(B / r)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < r * exp y /\ &0 < r * exp(--y)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (B:real) / r` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `y < log(B / r) /\ --y < log(B / r)` MP_TAC THENL
     [ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LT] THEN
      ASM_SIMP_TAC[EXP_LOG; REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC]) in

  let FIBRE_CEXP_COMPOSE = prove
   (`!(f:real^N->complex) s.
       f continuous_on s ==> (\x. cexp(f x)) continuous_on s`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:real^N->complex`; `cexp`; `s:real^N->bool`]
           CONTINUOUS_ON_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CONTINUOUS_ON_CEXP]) in

  let FIBRE_P5_OPEN = prove
   (`!(r:real).
       open {z:real^(1,1)finite_sum |
             r * exp(drop(fstcart z)) + r * exp(--(drop(fstcart z))) <
             drop(sndcart z)}`,
    GEN_TAC THEN
    MP_TAC(ISPECL
     [`\z:real^(1,1)finite_sum.
         lift(drop(sndcart z) -
              (r * exp(drop(fstcart z)) + r * exp(--(drop(fstcart z)))))`;
      `(:real^(1,1)finite_sum)`; `{y:real^1 | &0 < drop y}`]
     CONTINUOUS_OPEN_PREIMAGE) THEN
    BETA_TAC THEN
    REWRITE_TAC[IN_UNIV; OPEN_UNIV; IN_ELIM_THM; LIFT_DROP; REAL_SUB_LT] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM CONTINUOUS_ON_CX_LIFT; CX_SUB; CX_ADD; CX_MUL; CX_EXP;
                  CX_NEG] THEN
      REPEAT(FIRST[MATCH_ACCEPT_TAC CONTINUOUS_ON_CONST;
                   MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC;
                   MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC;
                   MATCH_MP_TAC FIBRE_CEXP_COMPOSE;
                   MATCH_MP_TAC CONTINUOUS_ON_NEG;
                   MATCH_MP_TAC CONTINUOUS_ON_CX_DROP]) THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; LINEAR_SNDCART; ETA_AX];
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]]) in

  let FIBRE_P5_SPLIT = prove
   (`!(c:real->complex) (b:real) (k:num) (r:real).
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> c t = Cx(&0)) /\ &0 < r
       ==> integral (:real^1)
             (\t. Cx(exp(--((&k - &1) * abs(drop t)))) *
                  split_fibre_side 0 0 c (r * exp(drop t))
                                         (r * exp(--(drop t)))) =
           integral {x:real^1 | &2 * r < drop x}
             (\x. integral {t:real^1 | r * exp(drop t) + r * exp(--(drop t)) <
                                       drop x}
                    (\t. Cx(exp(--((&k - &1) * abs(drop t)))) *
                         (c(drop x) * Cx pi)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:real->complex`; `b:real`] FIBRE_SPLIT_SIDE_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
     [SET_RULE `(:real^1) = {t:real^1 | T}`] THEN
    MP_TAC(ISPECL
     [`\(t:real^1) (x:real^1). Cx(exp(--((&(k:num) - &1) * abs(drop t)))) *
                               ((c:real->complex)(drop x) * Cx pi)`;
      `\t:real^1. T`;
      `\(t:real^1) (x:real^1). r * exp(drop t) + r * exp(--(drop t)) < drop x`;
      `\x:real^1. &2 * r < drop x`;
      `\(t:real^1) (x:real^1). r * exp(drop t) + r * exp(--(drop t)) < drop x`;
      `pastecart (lift(--log((abs b + &1) / r))) (lift(&0))`;
      `pastecart (lift(log((abs b + &1) / r))) (lift(abs b + &1))`]
     FIBRE_SWAP) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`t:real^1`; `x:real^1`] THEN
      MP_TAC(SPECL [`r:real`; `drop(t:real^1)`] FIBRE_EXP_AMGM) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      REWRITE_TAC[] THEN MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[FIBRE_P5_OPEN];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `(:real^(1,1)finite_sum)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`\u:real. Cx(exp(--((&(k:num) - &1) * abs u)))`;
                       `\z:real^(1,1)finite_sum. drop(fstcart z)`;
                       `(:real^(1,1)finite_sum)`] FIBRE_CONT_C) THEN
        BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[FIBRE_EXPW_CONT] THEN MATCH_MP_TAC CONTINUOUS_ON_CX_DROP
            THEN
        SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; ETA_AX];
        MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
        REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
        MP_TAC(ISPECL [`c:real->complex`;
                       `\z:real^(1,1)finite_sum. drop(sndcart z)`;
                       `(:real^(1,1)finite_sum)`] FIBRE_CONT_C) THEN
        BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN
        SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART; ETA_AX]];
      MAP_EVERY X_GEN_TAC [`t:real^1`; `x:real^1`] THEN
      REWRITE_TAC[GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS; IN_INTERVAL_1;
                  LIFT_DROP] THEN STRIP_TAC THEN
      MATCH_MP_TAC(COMPLEX_RING
       `w = Cx(&0) ==> (v:complex) * (w * u) = Cx(&0)`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_CASES_TAC `drop(x:real^1) < abs b + &1` THENL
       [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MP_TAC(SPECL [`r:real`; `abs(b:real) + &1`; `drop(t:real^1)`]
          FIBRE_EXP_BOX)
          THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
      MP_TAC(SPECL [`r:real`; `drop(t:real^1)`] FIBRE_EXP_AMGM) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]) in

  let FIBRE_COSH_MONO = prove
   (`!(u:real) (w:real). &1 <= u /\ u < w ==> u + inv u < w + inv w`,
    REPEAT STRIP_TAC THEN
    MP_TAC(REAL_FIELD `~((u:real) = &0) /\ ~((w:real) = &0)
       ==> (w + inv w) - (u + inv u) = (w - u) * ((u * w - &1) / (u * w))`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 < (w + inv w) - (u + inv u) ==> u + inv u < w + inv w`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_DIV] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`(u:real) - &1`; `(w:real) - &1`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC]) in

  let FIBRE_COSH_LT = prove
   (`!(r:real) (y:real) (a:real).
       &0 < r /\ &0 <= a
       ==> (r * exp y + r * exp(--y) < r * exp a + r * exp(--a) <=> abs y < a)`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM REAL_ADD_LDISTRIB; REAL_LT_LMUL_EQ] THEN
    SUBGOAL_THEN `exp y + exp(--y) = exp(abs y) + inv(exp(abs y))`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_abs] THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_EXP_NEG; REAL_INV_INV] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_NEG] THEN
    SUBGOAL_THEN `&1 <= exp(abs y) /\ &1 <= exp a` STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`(&0:real)`; `abs(y:real)`] REAL_EXP_MONO_LE) THEN
      MP_TAC(SPECL [`(&0:real)`; `a:real`] REAL_EXP_MONO_LE) THEN
      ASM_REWRITE_TAC[REAL_EXP_0; REAL_ABS_POS] THEN MESON_TAC[];
      ALL_TAC] THEN
    DISJ_CASES_TAC(REAL_ARITH `abs(y:real) < a \/ a < abs y \/ a = abs y`) THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIBRE_COSH_MONO THEN
      ASM_REWRITE_TAC[REAL_EXP_MONO_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(abs(y:real) < a)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_NOT_LT]] THEN
    FIRST_X_ASSUM DISJ_CASES_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC FIBRE_COSH_MONO THEN
      ASM_REWRITE_TAC[REAL_EXP_MONO_LT];
      ASM_REWRITE_TAC[REAL_LE_REFL]]) in

  let FIBRE_P5_TSET = prove
   (`!(r:real) (x:real).
       &0 < r /\ &2 * r < x
       ==> {t:real^1 | r * exp(drop t) + r * exp(--(drop t)) < x} =
           interval(lift(--log(x / (&2 * r) + sqrt((x / (&2 * r)) pow 2 - &1))),
                    lift(log(x / (&2 * r) + sqrt((x / (&2 * r)) pow 2 - &1))))`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `a = log(x / (&2 * r) + sqrt((x / (&2 * r)) pow 2 - &1))` THEN
    MP_TAC(SPECL [`r:real`; `x:real`; `a:real`] FIBRE_LEVEL_RHO) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; STRIP_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN
    X_GEN_TAC `t:real^1` THEN
    SUBGOAL_THEN `x = r * exp a + r * exp(--a)` SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
                                        lhs(concl th) = `x:real`)) THEN
      REWRITE_TAC[REAL_EXP_NEG; REAL_INV_INV] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`r:real`; `drop(t:real^1)`; `a:real`] FIBRE_COSH_LT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC) in

  let FIBRE_P5_INNER = prove
   (`!(c:real->complex) (k:num) (r:real) (x:real).
       &0 < r /\ &2 * r < x
       ==> integral {t:real^1 | r * exp(drop t) + r * exp(--(drop t)) < x}
             (\t. Cx(exp(--((&k - &1) * abs(drop t)))) * (c x * Cx pi)) =
           c x *
           integral (interval[lift(--log(x / (&2 * r) +
                                        sqrt((x / (&2 * r)) pow 2 - &1))),
                              lift(log(x / (&2 * r) +
                                       sqrt((x / (&2 * r)) pow 2 - &1)))])
             (\t:real^1. Cx(exp(--((&k - &1) * abs(drop t)))) *
                         split_fibre_term 0 0 x (r * exp(drop t))
                                          (r * exp(--(drop t))))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[FIBRE_P5_TSET; INTEGRAL_OPEN_INTERVAL;
                 FIBRE_SPLIT_TERM_ZERO_ZERO] THEN
    ONCE_REWRITE_TAC[COMPLEX_RING
     `(e:complex) * ((cc:complex) * (p:complex)) = cc * (e * p)`] THEN
    MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    REWRITE_TAC[SUBSET_UNIV; FIBRE_EXPW_CONT]) in

  let FIBRE_ABS_INT_BOUNDED = prove
   (`!(h:real^M->complex) s (B:real) a b.
       lebesgue_measurable s /\ h continuous_on s /\
       (!x. x IN s ==> norm(h x) <= B) /\
       (!x. x IN s /\ ~(x IN interval[a,b]) ==> h x = Cx(&0))
       ==> h absolutely_integrable_on s`,
    REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    SUBGOAL_THEN
     `(\x. if x IN s then (h:real^M->complex) x else vec 0) =
      (\x. if x IN s INTER interval[a,b] then h x else vec 0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; IN_INTER] THEN X_GEN_TAC `x:real^M` THEN
      ASM_CASES_TAC `(x:real^M) IN s` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[COMPLEX_VEC_0];
      ALL_TAC] THEN
    REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC `\x:real^M. lift B` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      ASM_SIMP_TAC[LEBESGUE_MEASURABLE_INTER; LEBESGUE_MEASURABLE_INTERVAL] THEN
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; INTER_SUBSET];
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      EXISTS_TAC `interval[a:real^M,b]` THEN
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CONTINUOUS; CONTINUOUS_ON_CONST;
                   INTER_SUBSET; LEBESGUE_MEASURABLE_INTER;
                   LEBESGUE_MEASURABLE_INTERVAL];
      REWRITE_TAC[IN_INTER; LIFT_DROP] THEN ASM_MESON_TAC[]]) in

  let FIBRE_SWAP_ABS = prove
   (`!(f:real^1->real^1->complex) P R P' R'.
       (!x y. P x /\ R x y <=> P' y /\ R' x y) /\
       (\z. f (fstcart z) (sndcart z)) absolutely_integrable_on
         {z:real^(1,1)finite_sum | P(fstcart z) /\ R (fstcart z) (sndcart z)}
       ==> integral {x | P x} (\x. integral {y | R x y} (\y. f x y)) =
           integral {y | P' y} (\y. integral {x | R' x y} (\x. f x y))`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    MP_TAC(ISPEC `\z:real^(1,1)finite_sum.
                   if P(fstcart z) /\ R (fstcart z) (sndcart z)
                   then (f:real^1->real^1->complex) (fstcart z) (sndcart z)
                   else vec 0` FUBINI_INTEGRAL_SWAP) THEN
    BETA_TAC THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`\z:real^(1,1)finite_sum.
           (f:real^1->real^1->complex) (fstcart z) (sndcart z)`;
        `{z:real^(1,1)finite_sum | P(fstcart z) /\ R (fstcart z) (sndcart z)}`]
       ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `(l:complex) = l' /\ (B ==> (r:complex) = r')
      ==> l' = r' ==> B ==> l = r`) THEN
    CONJ_TAC THENL [ALL_TAC; DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM INTEGRAL_RESTRICT_UNIV] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[INTEGRAL_0] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM INTEGRAL_RESTRICT_UNIV] THEN
    BETA_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]) in








  let FIBRE_ELL_ABS2 = prove
   (`!(c:real->complex) (b:real) (k:num) (r:real).
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> c t = Cx(&0)) /\ &0 < r
       ==> (\z:real^(1,1)finite_sum.
              c(drop(sndcart z)) *
              Cx(&4 * pi / r * sin((&k - &1) * drop(fstcart z)) *
                 acs((&2 * r - drop(sndcart z) * cos(drop(fstcart z))) /
                     (drop(sndcart z) - &2 * r * cos(drop(fstcart z))))))
           absolutely_integrable_on
           {z:real^(1,1)finite_sum |
            (&0 < drop(fstcart z) /\ drop(fstcart z) < pi) /\
            &2 * r < drop(sndcart z)}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:real->complex`; `b:real`] FIBRE_C_BOUND) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC FIBRE_ABS_INT_BOUNDED THEN
    MAP_EVERY EXISTS_TAC
     [`M * (&4 * pi / r * pi)`; `pastecart (lift(&0)) (lift(&0))`;
      `pastecart (lift pi) (lift(abs b + &2 * r + &1))`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      SUBGOAL_THEN
       `{z:real^(1,1)finite_sum |
         (&0 < drop(fstcart z) /\ drop(fstcart z) < pi) /\
         &2 * r < drop(sndcart z)} =
        {z | fstcart z IN interval(lift(&0),lift pi)} INTER
        {z | sndcart z IN {y:real^1 | &2 * r < drop y}}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_INTERVAL_1;
                    LIFT_DROP];
        ALL_TAC] THEN
      MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
      SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART;
               OPEN_INTERVAL] THEN
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      MATCH_MP_TAC FIBRE_ELL_CONT2 THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS] THEN
      MATCH_MP_TAC FIBRE_ELL_HBOUND THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REWRITE_TAC[FORALL_PASTECART; IN_ELIM_THM; FSTCART_PASTECART;
                  SNDCART_PASTECART; GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS;
                  IN_INTERVAL_1; LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(COMPLEX_RING `u = Cx(&0) ==> u * (v:complex) = Cx(&0)`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]) in

  let FIBRE_ELL_ABS1 = prove
   (`!(c:real->complex) (b:real) (k:num) (r:real) (th:real).
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> c t = Cx(&0)) /\ &0 < r /\ &0 < th /\ th < pi
       ==> (\x:real^1. c(drop x) *
              Cx(&4 * pi / r * sin((&k - &1) * th) *
                 acs((&2 * r - drop x * cos th) / (drop x - &2 * r * cos th))))
           absolutely_integrable_on {x:real^1 | &2 * r < drop x}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:real->complex`; `b:real`] FIBRE_C_BOUND) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC FIBRE_ABS_INT_BOUNDED THEN
    MAP_EVERY EXISTS_TAC
     [`M * (&4 * pi / r * pi)`; `lift(&0)`; `lift(abs b + &2 * r + &1)`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      MP_TAC(ISPECL
       [`\x:real^1. pastecart (lift th) x`;
        `\z:real^(1,1)finite_sum.
           (c:real->complex)(drop(sndcart z)) *
           Cx(&4 * pi / r * sin((&(k:num) - &1) * drop(fstcart z)) *
              acs((&2 * r - drop(sndcart z) * cos(drop(fstcart z))) /
                  (drop(sndcart z) - &2 * r * cos(drop(fstcart z)))))`;
        `{x:real^1 | &2 * r < drop x}`] CONTINUOUS_ON_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN BETA_TAC THEN
      REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
        REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC
         `{z:real^(1,1)finite_sum |
           (&0 < drop(fstcart z) /\ drop(fstcart z) < pi) /\
           &2 * r < drop(sndcart z)}` THEN
        ASM_SIMP_TAC[FIBRE_ELL_CONT2] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FSTCART_PASTECART;
                    SNDCART_PASTECART; LIFT_DROP] THEN
        ASM_SIMP_TAC[]];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS] THEN
      MATCH_MP_TAC FIBRE_ELL_HBOUND THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REWRITE_TAC[IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(COMPLEX_RING `u = Cx(&0) ==> u * (v:complex) = Cx(&0)`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]) in

  let FIBRE_ELL_ABS1T = prove
   (`!(k:num) (r:real) (lv:real).
       &0 < r /\ &2 * r < lv
       ==> (\th:real^1.
              Cx(&4 * pi / r * sin((&k - &1) * drop th) *
                 acs((&2 * r - lv * cos(drop th)) /
                     (lv - &2 * r * cos(drop th)))))
           absolutely_integrable_on {th:real^1 | &0 < drop th /\ drop th < pi}`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FIBRE_ABS_INT_BOUNDED THEN
    MAP_EVERY EXISTS_TAC [`&4 * pi / r * pi`; `lift(&0)`; `lift pi`] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `{th:real^1 | &0 < drop th /\ drop th < pi} =
                    interval(lift(&0),lift pi)` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP];
        MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN REWRITE_TAC[OPEN_INTERVAL]];
      MP_TAC(ISPECL
       [`\th:real^1. pastecart th (lift lv)`;
        `\z:real^(1,1)finite_sum.
           (\t:real. Cx(&1)) (drop(sndcart z)) *
           Cx(&4 * pi / r * sin((&(k:num) - &1) * drop(fstcart z)) *
              acs((&2 * r - drop(sndcart z) * cos(drop(fstcart z))) /
                  (drop(sndcart z) - &2 * r * cos(drop(fstcart z)))))`;
        `{th:real^1 | &0 < drop th /\ drop th < pi}`] CONTINUOUS_ON_COMPOSE)
            THEN
      REWRITE_TAC[o_DEF] THEN BETA_TAC THEN
      REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP;
                  COMPLEX_MUL_LID] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
        REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC
         `{z:real^(1,1)finite_sum |
           (&0 < drop(fstcart z) /\ drop(fstcart z) < pi) /\
           &2 * r < drop(sndcart z)}` THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`\t:real. Cx(&1)`; `k:num`; `r:real`]
                 FIBRE_ELL_CONT2) THEN
          BETA_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID; CONTINUOUS_ON_CONST] THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FSTCART_PASTECART;
                      SNDCART_PASTECART; LIFT_DROP] THEN
          ASM_SIMP_TAC[]]];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_CX] THEN MATCH_MP_TAC FIBRE_ELL_HBOUND THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REWRITE_TAC[IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC]) in

  let FIBRE_P5_ELLIPTIC = prove
   (`!(c:real->complex) (b:real) (k:num) (r:real).
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> c t = Cx(&0)) /\ &0 < r
       ==> integral (interval[lift(&0),lift pi])
             (\th. elliptic_fibre_side 0 0 c r (drop th) *
                   Cx(sin((&k - &1) * drop th) / sin(drop th))) =
           integral {x:real^1 | &2 * r < drop x}
             (\x. c(drop x) *
                  integral (interval[lift(&0),lift pi])
                    (\th. elliptic_fibre_term 0 0 (drop x) r (drop th) *
                          Cx(sin((&k - &1) * drop th) / sin(drop th))))`,
    REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[GSYM INTEGRAL_OPEN_INTERVAL] THEN
    SUBGOAL_THEN `interval(lift(&0),lift pi) =
                  {th:real^1 | &0 < drop th /\ drop th < pi}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP]; ALL_TAC]
         THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `integral {th:real^1 | &0 < drop th /\ drop th < pi}
        (\th. integral {x:real^1 | &2 * r < drop x}
          (\x. (c:real->complex)(drop x) *
               Cx(&4 * pi / r * sin((&(k:num) - &1) * drop th) *
                  acs((&2 * r - drop x * cos(drop th)) /
                      (drop x - &2 * r * cos(drop th))))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `th:real^1` THEN STRIP_TAC THEN BETA_TAC THEN
      REWRITE_TAC[elliptic_fibre_side] THEN
      MP_TAC(ISPECL
       [`\x:real^1. (c:real->complex)(drop x) *
                    elliptic_fibre_term 0 0 (drop x) r (drop th)`;
        `{x:real^1 | &2 * r < drop x}`;
        `Cx(sin((&(k:num) - &1) * drop th) / sin(drop th))`]
       INTEGRAL_COMPLEX_RMUL) THEN
      BETA_TAC THEN ANTS_TAC THENL
       [MP_TAC(SPECL [`c:real->complex`; `b:real`; `2`; `r:real`;
                      `drop(th:real^1)`] FIBRE_ELL_ABS1) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^1` THEN BETA_TAC THEN
        REWRITE_TAC[FIBRE_TERMS_ZERO_ZERO; elliptic_arc_length] THEN
        AP_TERM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[REAL_ARITH `(&2 - &1) * (x:real) = x`; real_div] THEN
        REAL_ARITH_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN BETA_TAC THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC FIBRE_ELL_POINT THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SIN_POS_PI THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\(th:real^1) (x:real^1). (c:real->complex)(drop x) *
         Cx(&4 * pi / r * sin((&(k:num) - &1) * drop th) *
            acs((&2 * r - drop x * cos(drop th)) /
                (drop x - &2 * r * cos(drop th))))`;
      `\th:real^1. &0 < drop th /\ drop th < pi`;
      `\(th:real^1) (x:real^1). &2 * r < drop x`;
      `\x:real^1. &2 * r < drop x`;
      `\(th:real^1) (x:real^1). &0 < drop th /\ drop th < pi`]
     FIBRE_SWAP_ABS) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[CONJ_ACI]; ALL_TAC] THEN
      MP_TAC(SPECL [`c:real->complex`; `b:real`; `k:num`; `r:real`]
             FIBRE_ELL_ABS2) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL
     [`\th:real^1. Cx(&4 * pi / r * sin((&(k:num) - &1) * drop th) *
                      acs((&2 * r - drop x * cos(drop th)) /
                          (drop x - &2 * r * cos(drop th))))`;
      `{th:real^1 | &0 < drop th /\ drop th < pi}`;
      `(c:real->complex)(drop x)`] INTEGRAL_COMPLEX_LMUL) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC FIBRE_ELL_ABS1T THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `th:real^1` THEN STRIP_TAC THEN BETA_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIBRE_ELL_POINT THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MATCH_MP_TAC SIN_POS_PI THEN ASM_REWRITE_TAC[]) in

  let FIBRE_SWAP_INT2 = prove
   (`!(f:real^1->real^1->complex) P R P' R'.
       (!x y. P x /\ R x y <=> P' y /\ R' x y) /\
       (\z. f (fstcart z) (sndcart z)) absolutely_integrable_on
         {z:real^(1,1)finite_sum | P(fstcart z) /\ R (fstcart z) (sndcart z)}
       ==> (\y. integral {x | R' x y} (\x. f x y)) integrable_on {y | P' y}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `\z:real^(1,1)finite_sum.
                   if P(fstcart z) /\ R (fstcart z) (sndcart z)
                   then (f:real^1->real^1->complex) (fstcart z) (sndcart z)
                   else vec 0` FUBINI_ABSOLUTELY_INTEGRABLE_ALT) THEN
    BETA_TAC THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`\z:real^(1,1)finite_sum.
           (f:real^1->real^1->complex) (fstcart z) (sndcart z)`;
        `{z:real^(1,1)finite_sum | P(fstcart z) /\ R (fstcart z) (sndcart z)}`]
       ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE o CONJUNCT2)] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM INTEGRABLE_RESTRICT_UNIV] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM] THEN BETA_TAC THEN
    X_GEN_TAC `y:real^1` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[INTEGRAL_0] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM INTEGRAL_RESTRICT_UNIV] THEN
    REWRITE_TAC[IN_ELIM_THM]) in

  let FIBRE_P5_SPLIT_ABS = prove
   (`!(c:real->complex) (b:real) (k:num) (r:real).
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> c t = Cx(&0)) /\ &0 < r
       ==> (\z:real^(1,1)finite_sum.
              Cx(exp(--((&k - &1) * abs(drop(fstcart z))))) *
              (c(drop(sndcart z)) * Cx pi))
           absolutely_integrable_on
           {z:real^(1,1)finite_sum |
            T /\
            r * exp(drop(fstcart z)) + r * exp(--(drop(fstcart z))) <
            drop(sndcart z)}`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FIBRE_ABS_INT_COMPACT THEN
    MAP_EVERY EXISTS_TAC
     [`pastecart (lift(--log((abs b + &1) / r))) (lift(&0))`;
      `pastecart (lift(log((abs b + &1) / r))) (lift(abs b + &1))`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[] THEN MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[FIBRE_P5_OPEN];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `(:real^(1,1)finite_sum)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`\u:real. Cx(exp(--((&(k:num) - &1) * abs u)))`;
                       `\z:real^(1,1)finite_sum. drop(fstcart z)`;
                       `(:real^(1,1)finite_sum)`] FIBRE_CONT_C) THEN
        BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[FIBRE_EXPW_CONT] THEN MATCH_MP_TAC CONTINUOUS_ON_CX_DROP
            THEN
        SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; ETA_AX];
        MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
        REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
        MP_TAC(ISPECL [`c:real->complex`;
                       `\z:real^(1,1)finite_sum. drop(sndcart z)`;
                       `(:real^(1,1)finite_sum)`] FIBRE_CONT_C) THEN
        BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN
        SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART; ETA_AX]];
      REWRITE_TAC[FORALL_PASTECART; IN_ELIM_THM; FSTCART_PASTECART;
                  SNDCART_PASTECART; GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS;
                  IN_INTERVAL_1; LIFT_DROP] THEN
      MAP_EVERY X_GEN_TAC [`t:real^1`; `x:real^1`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(COMPLEX_RING
       `w = Cx(&0) ==> (v:complex) * (w * u) = Cx(&0)`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_CASES_TAC `drop(x:real^1) < abs b + &1` THENL
       [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MP_TAC(SPECL [`r:real`; `abs(b:real) + &1`; `drop(t:real^1)`]
          FIBRE_EXP_BOX)
          THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
      MP_TAC(SPECL [`r:real`; `drop(t:real^1)`] FIBRE_EXP_AMGM) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]) in

  let FIBRE_P5_ZERO = prove
   (`!(c:real->complex) (b:real) (k:num) (r:real).
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> c t = Cx(&0)) /\ 2 <= k /\ &0 < r
       ==> integral (interval[lift(&0),lift pi])
             (\th. elliptic_fibre_side 0 0 c r (drop th) *
                   Cx(sin((&k - &1) * drop th) / sin(drop th))) =
           Cx(&2 * pi / r) *
           integral (:real^1)
             (\t. Cx(exp(--((&k - &1) * abs(drop t)))) *
                  split_fibre_side 0 0 c (r * exp(drop t))
                                         (r * exp(--(drop t))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`c:real->complex`; `b:real`; `k:num`; `r:real`]
           FIBRE_P5_ELLIPTIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`c:real->complex`; `b:real`; `k:num`; `r:real`]
           FIBRE_P5_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`\(t:real^1) (x:real^1).
         Cx(exp(--((&(k:num) - &1) * abs(drop t)))) *
         ((c:real->complex)(drop x) * Cx pi)`;
      `\t:real^1. T`;
      `\(t:real^1) (x:real^1). r * exp(drop t) + r * exp(--(drop t)) < drop x`;
      `\x:real^1. &2 * r < drop x`;
      `\(t:real^1) (x:real^1). r * exp(drop t) + r * exp(--(drop t)) < drop x`]
     FIBRE_SWAP_INT2) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`t:real^1`; `x:real^1`] THEN
        MP_TAC(SPECL [`r:real`; `drop(t:real^1)`] FIBRE_EXP_AMGM) THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC FIBRE_P5_SPLIT_ABS THEN EXISTS_TAC `b:real` THEN
        ASM_REWRITE_TAC[]];
      DISCH_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `integral {x:real^1 | &2 * r < drop x}
        (\x. Cx(&2 * pi / r) *
             integral {t:real^1 | r * exp(drop t) + r * exp(--(drop t)) <
                                  drop x}
               (\t. Cx(exp(--((&(k:num) - &1) * abs(drop t)))) *
                    ((c:real->complex)(drop x) * Cx pi)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN BETA_TAC THEN
      MP_TAC(SPECL [`c:real->complex`; `k:num`; `r:real`; `drop(x:real^1)`]
             FIBRE_P5_INNER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(SPECL [`k:num`; `r:real`; `drop(x:real^1)`]
             ELLIPTICFIBRETERM_PAIRING_EQ_SPLITFIBRETERM_PAIRING) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]]) in

  let FIBRE_K5_MONOMIAL_ZERO = prove
   (`!(c:real->complex) (b:real) (k:num) (r:real).
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> c t = Cx(&0)) /\ 2 <= k /\ &0 < r
       ==> discrete_series_pairing k
             (twisted_split_transform (\g. c(inv_frob_sq g)))
             (twisted_elliptic_transform (\g. c(inv_frob_sq g))) r = Cx(&0)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[discrete_series_pairing] THEN
    MATCH_MP_TAC(COMPLEX_RING `x = y ==> x - y = Cx(&0)`) THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `integral (interval[lift(&0),lift pi])
        (\th. elliptic_fibre_side 0 0 c r (drop th) *
              Cx(sin((&(k:num) - &1) * drop th) / sin(drop th)))` THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[GSYM INTEGRAL_OPEN_INTERVAL] THEN
      MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
      X_GEN_TAC `th:real^1` THEN STRIP_TAC THEN BETA_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MP_TAC(SPECL [`c:real->complex`; `(&1:real)`; `(&1:real)`; `r:real`;
          `drop(th:real^1)`]
             TWISTEDTRANSFORMS_MONOMIALINPUT_EQ_FIBRESIDES) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[REAL_LT_01]; REWRITE_TAC[REAL_LT_01];
        ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`c:real->complex`; `b:real`; `k:num`; `r:real`]
           FIBRE_P5_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_UNIV] THEN
    X_GEN_TAC `t:real^1` THEN BETA_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    SUBGOAL_THEN `&0 < r * exp(drop(t:real^1)) /\
                  &0 < r * exp(--(drop(t:real^1)))` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `twisted_split_transform (\g. (c:real->complex)(inv_frob_sq g))
        (--(r * exp(drop(t:real^1)))) (--(r * exp(--(drop t)))) = Cx(&0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[twisted_split_transform] THEN
      SUBGOAL_THEN `~(&0 < --(r * exp(drop(t:real^1))))`
       (fun th -> REWRITE_TAC[th]) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN
    MP_TAC(SPECL [`c:real->complex`; `r * exp(drop(t:real^1))`;
                  `r * exp(--(drop(t:real^1)))`; `r:real`; `pi / &2`]
           TWISTEDTRANSFORMS_MONOMIALINPUT_EQ_FIBRESIDES) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MP_TAC PI_POS THEN REPEAT STRIP_TAC THENL
     [ASM_REWRITE_TAC[]; EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]) in



















  let FIBRE_SPLIT_TRANSFORM_PROFILE = prove
   (`!(f:complex^2^2->complex) (c:real->complex) (D:real) (a1:real) (a2:real).
       (!p q r s. p * s - q * r = Cx D
                  ==> su2_average
                        (\k:complex^2^2.
                           f(ring_matrix_mul complex_ring
                               (ring_matrix_mul complex_ring
                                  (ring_matrix_inv complex_ring k)
                                  (ring_mat2 p q r s))
                               (ring_matrix_map cnj k))) =
                      c(inv_frob_sq(ring_mat2 p q r s))) /\
       sqrt a1 * sqrt a2 = D
       ==> twisted_split_transform f a1 a2 =
           twisted_split_transform (\g. c(inv_frob_sq g)) a1 a2`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[twisted_split_transform] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN ABS_TAC THEN
    REWRITE_TAC[FIBRE_FROB_SU2_AVERAGE] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GSYM CX_MUL; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO]) in



  let FIBRE_SQRT_EXP_PAIR = prove
   (`!(r:real) (t:real).
       &0 < r
       ==> sqrt(r * exp t) * sqrt(r * exp(--t)) = r /\
           sqrt(--(r * exp t)) * sqrt(--(r * exp(--t))) = r`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[SQRT_NEG; REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG;
                GSYM SQRT_MUL] THEN
    REWRITE_TAC[REAL_ARITH `((r:real) * a) * (r * b) = r pow 2 * (a * b)`;
                REAL_EXP_NEG_MUL; REAL_MUL_RID] THEN
    ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE]) in

  let FIBRE_K5_ASSEMBLY = prove
   (`!(f:complex^2^2->complex) (c:real->complex) (b:real) (k:num) (r:real).
       su2_bi_invariant f /\
       (\x:real^8. f(ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8))))
       continuous_on (:real^8) /\
       (\t:real^1. c(drop t)) continuous_on (:real^1) /\
       (!t. b <= abs t ==> c t = Cx(&0)) /\ 2 <= k /\ &0 < r /\
       (!p q r' s. p * s - q * r' = Cx r
                   ==> su2_average
                         (\k:complex^2^2.
                            f(ring_matrix_mul complex_ring
                                (ring_matrix_mul complex_ring
                                   (ring_matrix_inv complex_ring k)
                                   (ring_mat2 p q r' s))
                                (ring_matrix_map cnj k))) =
                       c(inv_frob_sq(ring_mat2 p q r' s)))
       ==> discrete_series_pairing k (twisted_split_transform f)
             (twisted_elliptic_transform f) r = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`f:complex^2^2->complex`; `c:real->complex`; `r:real`]
           FIBRE_TWISTED_AVERAGE_NEG_DET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:real->complex`; `b:real`; `k:num`; `r:real`]
           FIBRE_K5_MONOMIAL_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[discrete_series_pairing] THEN BINOP_TAC THENL
     [AP_TERM_TAC THEN ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC FIBRE_ELLIPTIC_TRANSFORM_PROFILE THEN
      FIRST_ASSUM ACCEPT_TAC;
      AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
      BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN
      MATCH_MP_TAC FIBRE_SPLIT_TRANSFORM_PROFILE THEN EXISTS_TAC `r:real` THEN
      (CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; ASM_SIMP_TAC[FIBRE_SQRT_EXP_PAIR]])]) in

  prove
   (`!phi:complex^2^2->complex.
       smooth_compact_gl2c phi /\ su2_bi_invariant phi
       ==> !k r. 2 <= k /\ &0 < r
                 ==> discrete_series_pairing k (twisted_split_transform phi)
                       (twisted_elliptic_transform phi) r = Cx(&0)`,
    X_GEN_TAC `f:complex^2^2->complex` THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `r:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!h:real^8->complex. smooth_on (:real^8) h ==> h continuous_on (:real^8)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `[]:num list` o REWRITE_RULE[smooth_on]) THEN
      REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SMOOTH_COMPACT_GL2C_UNIV) THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SMOOTH_COMPACT_GL2C_CENTRAL_AVERAGE) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SMOOTH_COMPACT_GL2C_UNIV) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\g:complex^2^2. Cx(&1 / (&2 * pi)) *
         integral (interval[lift(&0),lift(&2 * pi)])
          (\ps. (f:complex^2^2->complex)
                  (ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$1)
                             (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$2)
                             (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$2$1)
                             (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$2$2)))`;
                                 `r:real`] FIBRE_PROFILE_SUPPORT) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
    MATCH_MP_TAC FIBRE_K5_ASSEMBLY THEN
    EXISTS_TAC
     `\t:real. Cx(&1 / (&2 * pi)) *
         integral (interval[lift(&0),lift(&2 * pi)])
          (\ps. (f:complex^2^2->complex) (ring_mat2
            (inv(cexp(Cx(drop ps) * ii)) pow 2 *
             Cx((sqrt(t + &2 * r) + sqrt(t - &2 * r)) / &2))
            (inv(cexp(Cx(drop ps) * ii)) pow 2 * Cx(&0))
            (inv(cexp(Cx(drop ps) * ii)) pow 2 * Cx(&0))
            (inv(cexp(Cx(drop ps) * ii)) pow 2 *
             Cx((sqrt(t + &2 * r) - sqrt(t - &2 * r)) / &2))))` THEN
    EXISTS_TAC `b:real` THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`\g:complex^2^2. Cx(&1 / (&2 * pi)) *
         integral (interval[lift(&0),lift(&2 * pi)])
          (\ps. (f:complex^2^2->complex)
                  (ring_mat2 (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$1)
                             (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$1$2)
                             (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$2$1)
                             (inv(cexp(Cx(drop ps) * ii)) pow 2 * g$2$2)))`;
                                 `r:real`] FIBRE_PROFILE_CONTINUOUS) THEN
      REWRITE_TAC[RING_MAT2_COMPONENT] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC
       [`p:complex`; `q:complex`; `r':complex`; `s:complex`] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`f:complex^2^2->complex`; `p:complex`; `q:complex`;
                     `r':complex`; `s:complex`; `r:real`]
             FIBRE_TWISTED_AVERAGE_PROFILE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
